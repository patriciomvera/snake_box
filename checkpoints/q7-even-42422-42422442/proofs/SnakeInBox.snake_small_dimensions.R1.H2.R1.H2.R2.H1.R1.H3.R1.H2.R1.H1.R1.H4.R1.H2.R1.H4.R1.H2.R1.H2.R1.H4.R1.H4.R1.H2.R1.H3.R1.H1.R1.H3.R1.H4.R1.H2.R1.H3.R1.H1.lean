import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s41802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007257) (lf 747687708834709540) (lf 57349)) (node (lf 105014166282383) (lf 13423370312) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276715) (lf 131955623329876) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007699) (lf 1004407181917274154) (lf 1007699) (lf 1007699))) (node (node (lf 40134926082057) (lf 3260675) (lf 1071984265401319528) (lf 40134926082057)) (node (lf 57728185999399) (lf 1008916280780783688) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953460897) (lf 8265042163909842763828) (lf 12953460897) (lf 12953460897)) (node (lf 1925351) (lf 6493893499862860808200) (lf 1925351) (lf 1925351))) (node (node (lf 9731956875) (lf 3277113) (lf 8707655929791062081578) (lf 9731956875)) (node (lf 16040468623) (lf 9298059812248247402512) (lf 16040468623) (lf 16040468623)) (node (lf 99740291179273090748661770) (lf 8855446073854818779212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145161) (lf 720657313635139596) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516071190661) (lf 3244399) (lf 1071986461069115472) (lf 99516071190661)) (node (lf 7852171315) (lf 112161460944936) (lf 7852171315) (lf 7852171315)) (node (lf 101553901350691461298487312) (lf 1062972117136277518) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913457) (lf 8707745985290935238668) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597575) (lf 16846250171) (lf 1044926383753330726) (lf 1597575)) (node (lf 1008894837821472912) (lf 17047249022) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 483381) (lf 7084369466302363254814) (lf 483381) (lf 483381)) (node (lf 1728667) (lf 950367285326413872) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 3293455) (lf 8781415881189735350308) (lf 110512261111941)) (node (lf 97318121824393) (lf 7084234350616960499728) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747322053) (lf 8855301946572114755638) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 6272631650169745866760) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3293509) (lf 8707908131370195288106) (lf 9346855575561)) (node (lf 1071961176328683662) (lf 105563317338136) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939109294114897932) (lf 950356287525617672) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1044923083876270092) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 3187075) (lf 10268893319) (lf 10268893319)) (node (lf 134152566751396) (lf 138550545711156) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003002018649834406036) (lf 116010289201200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194289) (lf 1071944681774759950) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 4630814725) (lf 14093884494345342271550) (lf 882802294725836848) (lf 4630814725)) (node (lf 99517145063557) (lf 878304193193394216) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216705591) (lf 7084369471799921393704) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353237) (lf 14965932088) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3473695) (lf 855774094523088932) (lf 9597722763)) (node (lf 15772115115) (lf 6198817656675055681552) (lf 15772115115) (lf 15772115115)) (node (lf 5302181895) (lf 9298167921729048674362) (lf 5302181895) (lf 5302181895)) (node (lf 9003074085041038983332) (lf 7231889363602151653384) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417992841) (lf 3244369) (lf 8707746005082144538672) (lf 88520417992841)) (node (lf 12953460881) (lf 7822230218754297856024) (lf 12953460881) (lf 12953460881)) (node (lf 61028197523471) (lf 950340894631034892) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 6494001588452941152268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573028832560971784) (lf 10939924496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015642841255) (lf 116560715481146) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 134155385176180) (lf 1777815) (lf 1777815)) (node (lf 13724904574675183108148) (lf 1044913185855504398) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4764852231) (lf 2072817) (lf 134151156957240) (lf 4764852231)) (node (lf 15503532199) (lf 900827140340645946) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 8855337967672552390696) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 130856044576848) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918813498284261508) (lf 3195179) (lf 792724799251415078) (lf 918813498284261508)) (node (lf 401421) (lf 8855256889685120040976) (lf 401421) (lf 401421)) (node (lf 99135164195684672269221896) (lf 9371900858127027437632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 855758701360300040) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3473761) (lf 134148203872312) (lf 10403094675)) (node (lf 133602810945683) (lf 92369580261406) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843434569) (lf 116007872626700) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 792710505600253964) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959676955) (lf 918841536568459288) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558569) (lf 123158724870216) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 792724799452741670) (lf 6510288921) (lf 6510288921)) (node (lf 9298262528114529304756) (lf 9002749779680795328532) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 90119) (lf 8523849851) (lf 855774099891798052) (lf 90119)) (node (lf 8191210140627843072142) (lf 14227767331) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528610987) (lf 138553498501216) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 1044951123436044330) (lf 1007643) (lf 1007643))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 6494001601647080685604) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 1080976073842098252) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 9298086853637220974644) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 666607517010395144) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3195197) (lf 93463857528874) (lf 113809185431687)) (node (lf 12819193999) (lf 9298077826646756917264) (lf 12819193999) (lf 12819193999)) (node (lf 15772278987) (lf 9371954909019137376334) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 666609714423037964) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3441009) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639445) (lf 131952670539816) (lf 3825639445) (lf 3825639445)) (node (lf 1990867) (lf 950352989795991572) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 1098955282677628940) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597587) (lf 14020088513050675347548) (lf 801734202898137130) (lf 1597587)) (node (lf 1008911880453030032) (lf 864780749256523806) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8389140533) (lf 7084387480700872769566) (lf 8389140533) (lf 8389140533)) (node (lf 9224371956932425629850) (lf 1044951123838697520) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261243017) (lf 3522833) (lf 792723699739787300) (lf 110512261243017)) (node (lf 128104984289445) (lf 98965710602256) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 9298077847537477845046) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 738665111048454152) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3424585) (lf 8707664940288851722288) (lf 44531361898505)) (node (lf 7583703081) (lf 116558433779736) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 1004407179635572744) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 6125057699778824273932) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3416479) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 122608298491966) (lf 974937) (lf 974937)) (node (lf 16175145137) (lf 738668409583337486) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 13221568645) (lf 17114816703) (lf 1071953479075741744) (lf 13221568645)) (node (lf 1026919682362613922) (lf 927833893154439208) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691405495) (lf 8855256902879259574312) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 130856044576824) (lf 778319) (lf 778319))) (node (node (lf 10403045515) (lf 3195173) (lf 8707745998485074772004) (lf 10403045515)) (node (lf 401451) (lf 7084306408210998558736) (lf 401451) (lf 401451)) (node (lf 15503843527) (lf 8855337980866691924032) (lf 15503843527) (lf 15503843527)) (node (lf 7986864231) (lf 792708304966385672) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316510998665) (lf 3424597) (lf 8707908134668730171440) (lf 97316510998665)) (node (lf 132503030800529) (lf 7379535382582227583000) (lf 132503030800529) (lf 132503030800529)) (node (lf 100949364644900102929432590) (lf 1004392886252634124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416012) (lf 6494019602851450667020) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 88520954912905) (lf 878304191582781456) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968418983) (lf 139650460008506) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 792723699941113892) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 765699907515662356) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355786375) (lf 16980385985) (lf 1062953976402378814) (lf 13355786375)) (node (lf 15503646887) (lf 1135014320964337722) (lf 15503646887) (lf 15503646887)) (node (lf 140200551833759) (lf 9298077839840896450600) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 1071986467847127148) (lf 843877) (lf 843877))) (node (node (lf 112159850864772) (lf 3326251) (lf 1044926379994841126) (lf 112159850864772)) (node (lf 892965) (lf 9371783738148436525072) (lf 892965) (lf 892965)) (node (lf 128106595147973) (lf 9372026958916594040896) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1044909887320621064) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3162467) (lf 882809985938522174) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 105563719991326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 1062972117002059788) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718443) (lf 9002803818478277361676) (lf 17114718443) (lf 17114718443))) (node (node (lf 12550627475) (lf 13087522846) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542169) (lf 113263388508236) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777877) (lf 122606687027238) (lf 1777877) (lf 1777877)) (node (lf 2023667) (lf 792714902036152340) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1106053) (lf 17114833147) (lf 1062939682751217700) (lf 1106053)) (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (node (lf 1126004372998078634) (lf 139654889193596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810635) (lf 1071979318270083114) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325703) (lf 3178761) (lf 8707610890496253411364) (lf 92919001325703)) (node (lf 31339370061833) (lf 1080977173353726030) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 7600896327959819272246) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 792721504474628104) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3440961) (lf 1098971775351849002) (lf 10671480971)) (node (lf 16040583335) (lf 9371873810140984098832) (lf 16040583335) (lf 16040583335)) (node (lf 1679437) (lf 950340894362599432) (lf 1679437) (lf 1679437)) (node (lf 8255299691) (lf 738678309214519308) (lf 8255299691) (lf 8255299691))) (node (node (lf 954862087049461892) (lf 3178869) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557072917) (lf 102266661453876) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 116008409497620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 720657313769357326) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1409359877) (lf 16980549869) (lf 93469226434602) (lf 1409359877)) (node (lf 417827) (lf 927848736225869854) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1071972721602969648) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454317793297612932) (lf 3293461) (lf 9002803831672416895012) (lf 7379454317793297612932)) (node (lf 1044931881915957412) (lf 109960827043856) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125907840311429) (lf 7379562422871689527354) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 6272640657369000624136) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 3490125) (lf 1044931877552980016) (lf 44533509398541)) (node (lf 35737416572945) (lf 139648178307096) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970472097464516) (lf 74773166686216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501005) (lf 7010501415318493364236) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 123157516910646) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 14966587472) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 765690005736996878) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074183301) (lf 17114833137) (lf 1044932980823097394) (lf 11074183301)) (node (lf 1368103) (lf 878307492667850806) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 7600923341861002149928) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 1044957721847988286) (lf 1827023) (lf 1827023))) (node (node (lf 13624500363) (lf 3162407) (lf 1098968476817162276) (lf 13624500363)) (node (lf 2885984269) (lf 7822176171160722800656) (lf 2885984269) (lf 2885984269)) (node (lf 1646665) (lf 9298077853035035983936) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375))) (node (node (lf 720655664502898824) (lf 3490135) (lf 1062947375842525234) (lf 720655664502898824)) (node (lf 92487031319406406334308386) (lf 7822320290746845429784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071978770998050958) (lf 950356287794053132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826572574799) (lf 765688907835981836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7969714099905612644488) (lf 1135014318145765392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161190) (lf 116561118134336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1630359) (lf 1004407181514620964) (lf 1630359) (lf 1630359)) (node (lf 16980549845) (lf 1062937482922655764) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11208417415) (lf 16175079617) (lf 1044942876427747396) (lf 11208417415)) (node (lf 26940786663461) (lf 927848738507571264) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592313) (lf 8855392010868080934952) (lf 4362592313) (lf 4362592313)) (node (lf 843811) (lf 6051162634893771505672) (lf 843811) (lf 843811))) (node (node (lf 43432789811215) (lf 3227955) (lf 1062940778772955174) (lf 43432789811215)) (node (lf 12819243179) (lf 8265006115321614434320) (lf 12819243179) (lf 12819243179)) (node (lf 1044953874296258756) (lf 8855355999663247949896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257865) (lf 8707908112678497615880) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 3178857) (lf 1071961172301447230) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 123155906297886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 122606285078542) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 76971183112204) (lf 16040911055) (lf 16040911055))) (node (node (lf 10551960965571011592206) (lf 13087703092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11511056563710617616424) (lf 138552156323916) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272217) (lf 1071979318001647654) (lf 15101272217) (lf 15101272217)) (node (lf 17114783987) (lf 8707664924895688933396) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1597573) (lf 17114816755) (lf 792724804620124198) (lf 1597573)) (node (lf 106113677861009) (lf 16912769148) (lf 106113677861009) (lf 106113677861009)) (node (lf 9224227823600260169882) (lf 8855193846986918133790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 116010288349232) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454789) (lf 3195149) (lf 7010528450110397169700) (lf 92918464454789)) (node (lf 89464347790445215167578120) (lf 1135039060579942512) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 97926090784102505085681668) (lf 7527136373262611120182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 1044923083607834632) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892706439) (lf 3178821) (lf 8707746001783609655338) (lf 13892706439)) (node (lf 1071961176731369638) (lf 92369177608216) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 59928551661581) (lf 950350789967396872) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 87970325921804) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691192343) (lf 3309941) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573477) (lf 113261777895476) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 122606553661476) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194349) (lf 87970460139534) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 1098971778305130538) (lf 2483134469)) (node (lf 1466531) (lf 1134996726899245086) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 8265069173412979130398) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1062965522482430002) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3522841) (lf 90165322645540) (lf 1006739467)) (node (lf 1044931881915941000) (lf 123154966773776) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8412670170696942895236) (lf 9298023806540972556346) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8560036922513145774088) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605734408) (lf 3457359) (lf 855780691592855600) (lf 10035389090457605734408)) (node (lf 11216124835161333628944) (lf 7084306412609045069848) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8707854107422429315212) (lf 1062965519663857672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 8707601870102859120652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 105565599039546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 129757338665068) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 792711605111881742) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 2089185) (lf 10738073656) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325111) (lf 9298023796645367906344) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 122608700489796) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887797105876965343236) (lf 3309863) (lf 9003074047650059616292) (lf 9887797105876965343236)) (node (lf 7315218445) (lf 9371702673355143708688) (lf 7315218445) (lf 7315218445)) (node (lf 57730333745221) (lf 8855365002464456196160) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 74772159856648) (lf 16040911015) (lf 16040911015))) (node (node (lf 792721505079361672) (lf 3318163) (lf 104458973855800) (lf 792721505079361672)) (node (lf 100617462112403) (lf 8855392002071987912728) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412365) (lf 122604942196748) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541573198) (lf 9002776796880513089548) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 972865490711117960) (lf 878301993096364056) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1062965521542905892) (lf 6510288981) (lf 6510288981)) (node (lf 16443416757) (lf 6493992585651732906004) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 40133852209157) (lf 3195139) (lf 129753110380624) (lf 40133852209157)) (node (lf 31339370061863) (lf 1144021520621748288) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 7379562419573154644020) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 630578719991365640) (lf 1925349) (lf 1925349))) (node (node (lf 9961593089371192508422) (lf 3506487) (lf 7010555475006696325162) (lf 9961593089371192508422)) (node (lf 11879637135) (lf 7527172381168909221904) (lf 11879637135) (lf 11879637135)) (node (lf 1044953874296258696) (lf 8855392028460266979400) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388457) (lf 6272532573176966791180) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182981059645284720644) (lf 3195245) (lf 1098986069003206724) (lf 10182981059645284720644)) (node (lf 31339638579221) (lf 100066832859176) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750363153) (lf 1004399483456716814) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 855760900383555596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88521357615255) (lf 13087752250) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341811) (lf 131955220676686) (lf 4228341811) (lf 4228341811)) (node (lf 761931) (lf 950357389318963242) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 1098959680723943444) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90117) (lf 1908953) (lf 765702107344224292) (lf 90117)) (node (lf 8191075032088930599054) (lf 13691543628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276699) (lf 138552693194836) (lf 105015911276699) (lf 105015911276699)) (node (lf 679963) (lf 950367284923760682) (lf 679963) (lf 679963))) (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 1071986464424575084) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624206496) (lf 9298059832039456702516) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990887) (lf 7231763262812585050120) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 3309881) (lf 8781442906086034505770) (lf 113809185431691)) (node (lf 12819194023) (lf 7600977371862391160848) (lf 12819194023) (lf 12819194023)) (node (lf 13893214411) (lf 8265096221399022469198) (lf 13893214411) (lf 13893214411)) (node (lf 16175145129) (lf 6272559594774731063308) (lf 16175145129) (lf 16175145129))) (node (node (lf 117108257235077) (lf 3285391) (lf 1099008059235991632) (lf 117108257235077)) (node (lf 64324987412517) (lf 113260972589096) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 116009215361044) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 1044912086343876620) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1204363) (lf 9372081034555501134010) (lf 1062940782262845478) (lf 1204363)) (node (lf 1008911880453079192) (lf 819744752982736926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8389091381) (lf 7600878300367170224158) (lf 8389091381) (lf 8389091381)) (node (lf 2056395) (lf 1004410480854859824) (lf 2056395) (lf 2056395))) (node (node (lf 92919001391241) (lf 3326223) (lf 792723698129174564) (lf 92919001391241)) (node (lf 128104984289447) (lf 7600743184681767469072) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907840344261) (lf 9298023804341949300790) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 6493992579054663139336) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3342661) (lf 8781713122063677227050) (lf 26939175854093)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1004399483054063624) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1062937482385784844) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282175639) (lf 3219847) (lf 12282175639) (lf 12282175639)) (node (lf 134152566751380) (lf 139650057355316) (lf 134152566751380) (lf 134152566751380)) (node (lf 9002984002601856041108) (lf 122607358967856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177961) (lf 1098966279539032078) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 9463472261) (lf 115457101795695841518534718) (lf 96767761317936) (lf 9463472261)) (node (lf 125906229469349) (lf 878307491728326696) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705567) (lf 7527091329569755938856) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353229) (lf 127557509644344) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403029131) (lf 3490079) (lf 8707718976887310499876) (lf 10403029131)) (node (lf 15771984011) (lf 7600770206279531741200) (lf 15771984011) (lf 15771984011)) (node (lf 13893181639) (lf 7600959383852160712768) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 765686708812726280) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 3342673) (lf 1044931877553176624) (lf 97316511015049)) (node (lf 16174817457) (lf 8264952076524132401176) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465414) (lf 116009215295500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167116) (lf 747674509326467084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520954929301) (lf 13087408144) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 123157785346106) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 1004393987374891044) (lf 1728711) (lf 1728711)) (node (lf 112434676543674628493180980) (lf 1062927584633421838) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 9597689991) (lf 2072801) (lf 882809991307231294) (lf 9597689991)) (node (lf 100616656707719) (lf 918841538850160698) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866527) (lf 9298059825442386935848) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101304993) (lf 130856849883216) (lf 15101304993) (lf 15101304993))) (node (node (lf 918813498284261508) (lf 3244331) (lf 8560081975002093977638) (lf 918813498284261508)) (node (lf 892977) (lf 9371765723749927010320) (lf 892977) (lf 892977)) (node (lf 99135754527523827993837576) (lf 8855446067257749012544) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 8560145008904202862600) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3490145) (lf 1062977062656868408) (lf 12013707411)) (node (lf 102816619585683) (lf 98966650126366) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523123217) (lf 122604942393356) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114734831) (lf 8560081960708442816524) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579283) (lf 1080971123154092056) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558553) (lf 131954818023496) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 950356289538883622) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 6494019607249497178132) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155655) (lf 8523833459) (lf 882795697656070180) (lf 155655)) (node (lf 8191210140077751713934) (lf 14228414548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102816351084699) (lf 139653010145376) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 1062965521945559082) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 84122371432583) (lf 3449251) (lf 747687701855387684) (lf 84122371432583)) (node (lf 31338833158153) (lf 1135019269370642508) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 9298113875234985246772) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 738678308946083848) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3211583) (lf 1044928579018096682) (lf 10671497359)) (node (lf 16040583339) (lf 8265069165716397735952) (lf 16040583339) (lf 16040583339)) (node (lf 13893197963) (lf 9298239993616737894484) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 3457393) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852204085) (lf 138549740404776) (lf 7852204085) (lf 7852204085)) (node (lf 1728659) (lf 950356288330924052) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 8707908114877520871436) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7158066364012550996100) (lf 16980599029) (lf 93469226237994) (lf 7158066364012550996100)) (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 1024065) (lf 9371783745845017919518) (lf 1024065) (lf 1024065)) (node (lf 1810525) (lf 1044957720908464176) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 3178773) (lf 8560081973902582349860) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 100065222246416) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907571875973) (lf 9298086854736732602422) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3195211) (lf 9002812845468741419056) (lf 44533509398543)) (node (lf 4362477585) (lf 123155503644696) (lf 4362477585) (lf 4362477585)) (node (lf 121509793800333) (lf 950367282642059272) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 6272631652368769122316) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282224791) (lf 3506557) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 112162400469046) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 116011631378500) (lf 729111) (lf 729111)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 10000375941) (lf 17114718399) (lf 1098975076840013872) (lf 10000375941)) (node (lf 1026913085091496068) (lf 1135014319756378152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575611) (lf 9297978760649094119464) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 130856849883192) (lf 1040479) (lf 1040479))) (node (node (lf 11476787339) (lf 3260709) (lf 1044925280483409956) (lf 11476787339)) (node (lf 3288686605) (lf 7379454313390888255504) (lf 3288686605) (lf 3288686605)) (node (lf 13893165191) (lf 7600977398250670227520) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 7010555456314998652936) (lf 7449927751) (lf 7449927751))) (node (node (lf 97317584773261) (lf 3490133) (lf 8781695110963702595632) (lf 97317584773261)) (node (lf 1080969475564830864) (lf 7379562404179991855128) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644899552838074382) (lf 950350790235832332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598604) (lf 765688906225369100) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 119307817394325) (lf 878307490117713936) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 950356289404665892) (lf 2023647) (lf 2023647)) (node (lf 16443662517) (lf 792721505279934484) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10134610055) (lf 1974497) (lf 1071961175657136190) (lf 10134610055)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 8265069178910537269288) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 1099008065611399276) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3178801) (lf 1062940778772758566) (lf 1171471)) (node (lf 7315169293) (lf 7379562399781945344016) (lf 7315169293) (lf 7315169293)) (node (lf 128106595147913) (lf 9372081002112122585152) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 1062924286098538504) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 8560172060188781084734) (lf 7748434236364146507923)) (node (lf 8929061901273753084066) (lf 109961766567966) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 1071972719187050508) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 801717703244398604) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627467) (lf 11275624488) (lf 12550627467) (lf 12550627467)) (node (lf 31339638497305) (lf 116561923440716) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 1004407181648838694) (lf 14564368537) (lf 14564368537)) (node (lf 2089207) (lf 8707655917696434176020) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1138821) (lf 16980599027) (lf 1071946882005975076) (lf 1138821)) (node (lf 106113677910161) (lf 16107462768) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126004372998078618) (lf 6715371534432717832222) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056413) (lf 1098994318964588586) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 3211529) (lf 8781397866791225835556) (lf 110511187370119)) (node (lf 57728186064937) (lf 1144027568137027662) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 8264979114614571089974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 87970057486344) (lf 1597603) (lf 1597603))) (node (node (lf 113810124955787) (lf 3506497) (lf 8707718980185845383210) (lf 113810124955787)) (node (lf 16040386703) (lf 8855446040869469945872) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162629) (lf 116009215262728) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 747685508469276684) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087250813060) (lf 3195253) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7852171301) (lf 105565196386356) (lf 7852171301) (lf 7852171301)) (node (lf 102762089264516544363790356) (lf 1044951121959649300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 738678309348737038) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 2483101701) (lf 16980549853) (lf 1044928582776586282) (lf 2483101701)) (node (lf 1351843) (lf 954870333990141982) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 8855301933377975222302) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1071979318672736304) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 3375385) (lf 801730897383931940) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 112159850332176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172896167502018) (lf 7600923351756606799930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 6494001586253917896712) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3359055) (lf 1062946276330897456) (lf 44533509398537)) (node (lf 62126769446953) (lf 7084261376612771282968) (lf 62126769446953) (lf 62126769446953)) (node (lf 990904631520952460) (lf 122604673957896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630988) (lf 7231862344203410636812) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 31337759285257) (lf 3441023) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (node (lf 581655) (lf 127557510103144) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 765690007347609614) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221666949) (lf 17114833121) (lf 1062947379332612146) (lf 13221666949)) (node (lf 10846928731713944436742) (lf 900827140072210486) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 1062972120357503038) (lf 2089183) (lf 2089183))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 8707908128071660404772) (lf 7453250302387237781643)) (node (lf 7315218469) (lf 8264898028930557345808) (lf 7315218469) (lf 7315218469)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863))) (node (node (lf 792713258540826760) (lf 3539287) (lf 1098976173398360114) (lf 792713258540826760)) (node (lf 92487031301390908245950482) (lf 8855355973274968883224) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998018190) (lf 1004399483322499084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438324303) (lf 8560054939110678544396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 972865490711134356) (lf 1144021517400522768) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161174) (lf 123158187999296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023575) (lf 116009483239460) (lf 2023575) (lf 2023575)) (node (lf 16980549813) (lf 1071944682177413140) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13356032135) (lf 1144052859925168320) (lf 1062957274937262148) (lf 13356032135)) (node (lf 31338833174565) (lf 1008913531800387648) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592305) (lf 9298239969427482083368) (lf 4362592305) (lf 4362592305)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187))) (node (node (lf 43432789794827) (lf 3277107) (lf 8707908129171172032550) (lf 43432789794827)) (node (lf 11879669903) (lf 8855301925681393827856) (lf 11879669903) (lf 11879669903)) (node (lf 972888033719779464) (lf 8265069196502723313736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257833) (lf 8781695088973470040072) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182836929063844724740) (lf 3211625) (lf 1098982770468323390) (lf 10182836929063844724740)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1004392886386851854) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 1044912086343680012) (lf 17114718415) (lf 17114718415))) (node (node (lf 10551960982613777399830) (lf 12215148598) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511056563710617616408) (lf 139651667968076) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777865) (lf 792726998475997226) (lf 1777865) (lf 1777865)) (node (lf 16577880247) (lf 9002812830075578630164) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138823) (lf 17114816747) (lf 91270202982438) (lf 1138823)) (node (lf 123705863905425) (lf 16912449603) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362559541) (lf 9371702681051725103134) (lf 4362559541) (lf 4362559541)) (node (lf 1826971) (lf 122607358115888) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499205) (lf 3244301) (lf 765702101975515172) (lf 110510650499205)) (node (lf 97318121824421) (lf 1144046259834699888) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1062937482117349384) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892837519) (lf 3195205) (lf 1044928579018293290) (lf 13892837519)) (node (lf 1071953479747289230) (lf 98966247473176) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827939109294114947140) (lf 1004393985495842824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 855771899526365196) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 3342709) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 116560312827956) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 122606687879206) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 882793497424855054) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630618117) (lf 14093884496544902529118) (lf 801737501433020464) (lf 4630618117)) (node (lf 1351717) (lf 1135014319085289502) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 9371873817837565493278) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 122608297689144) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3359007) (lf 1044925280483213348) (lf 2885787659)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 9371810782835944980538) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 8707610875103090622472) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3490127) (lf 8707718983484380266544) (lf 79724190736521)) (node (lf 12953460905) (lf 7822176175558769311768) (lf 12953460905) (lf 12953460905)) (node (lf 1062970472097415308) (lf 1071972718918615048) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091621) (lf 8781388846397831544844) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330573011789929414664) (lf 1597475) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104703966975552176150) (lf 109963645616186) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827033) (lf 130856044986478) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 8707655914397899292686) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 2089153) (lf 127554087092280) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 1135014320695902262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 105015911309471) (lf 9371810772940340330536) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 1062965523690389572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3326247) (lf 6494019617145101828134) (lf 112709673787531)) (node (lf 401445) (lf 8264952072126085890064) (lf 401445) (lf 401445)) (node (lf 57729259970569) (lf 9298086860234290741312) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1044909887320424456) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3375457) (lf 107757508788280) (lf 3422724115)) (node (lf 133602945179827) (lf 9298113859841822457880) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434573) (lf 950363984375562252) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541540430) (lf 792710503989641228) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269787) (lf 878304192119652376) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 112163608428616) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 1062972118612672548) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 6567779561946705330196) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 130852622024784) (lf 22541666230281)) (node (lf 26940786663433) (lf 918844288233209928) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 7600923348458071916596) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885))) (node (node (lf 9961593097067841052682) (lf 3178809) (lf 7231916403891613597738) (lf 9961593097067841052682)) (node (lf 16040468647) (lf 7600959357463881646096) (lf 16040468647) (lf 16040468647)) (node (lf 1044953874296242312) (lf 8855446071655795523656) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 3244397) (lf 8707908145663846449220) (lf 99516071190675)) (node (lf 64325255864371) (lf 102265856147496) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843385361) (lf 122605076414478) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 8707718963693170966540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88521357615247) (lf 12886237248) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341803) (lf 138552290541646) (lf 4228341803) (lf 4228341803)) (node (lf 1007709) (lf 116009885696042) (lf 1007709) (lf 1007709)) (node (lf 2023669) (lf 855765298430066708) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 155653) (lf 135256306680024) (lf 792723705108496420) (lf 155653)) (node (lf 8191210140627843104918) (lf 13691805772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528610995) (lf 139652204838996) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007691) (lf 116009885892650) (lf 1007691) (lf 1007691))) (node (node (lf 79791760533807327459983364) (lf 3293443) (lf 1099008062188847212) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 1144024269602144328) (lf 31339370061861) (lf 31339370061861)) (node (lf 1597507) (lf 9298077846437966217268) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 639585919246123016) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3326265) (lf 9002803834970951778346) (lf 87420906365063)) (node (lf 11476983951) (lf 8265060158517142978576) (lf 11476983951) (lf 11476983951)) (node (lf 15772262603) (lf 8855446074954330406990) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 6493920523659648335884) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136316053) (lf 3342703) (lf 8781713156148537688168) (lf 117110136316053)) (node (lf 64324987412501) (lf 116559507521576) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 122606285127700) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1062926485121794060) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1335435) (lf 2072701) (lf 1098969579281874982) (lf 1335435)) (node (lf 1008911880453079184) (lf 878301993499017246) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1024059) (lf 8855256897381701435422) (lf 1024059) (lf 1024059)) (node (lf 1663131) (lf 116010288545840) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3375377) (lf 7010555471708161441828) (lf 110511187435657)) (node (lf 128104447402121) (lf 86871082516496) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 9371810780636921724982) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 738665109437841416) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3375433) (lf 9003074050948594499626) (lf 44531361898509)) (node (lf 4362477609) (lf 112160387203096) (lf 4362477609) (lf 4362477609)) (node (lf 112713566560397) (lf 116007603994632) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1071944681640542220) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 3375485) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 102266795671606) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 122607493185586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 6125057700878335901710) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10000343173) (lf 17114816759) (lf 1044931881311469616) (lf 10000343173)) (node (lf 125906229436549) (lf 900827139132686376) (lf 125906229436549) (lf 125906229436549)) (node (lf 69823216672799) (lf 7600878305864728363048) (lf 69823216672799) (lf 69823216672799)) (node (lf 1135030266232471756) (lf 127558314950712) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 11476770955) (lf 3522847) (lf 882795692287361060) (lf 11476770955)) (node (lf 1053944578863022218) (lf 6641584550441164013584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503794375) (lf 7822320312737077985344) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 8560054936911655288840) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773263) (lf 3375445) (lf 1062946276331094064) (lf 97317584773263)) (node (lf 16174686353) (lf 7084369463003828371480) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 122606285062156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416036) (lf 8560036924712169029644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 84122774184073) (lf 878288798419763216) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322675) (lf 131953878499386) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 950352990869733412) (lf 2023635) (lf 2023635)) (node (lf 13724936101521842143284) (lf 1071934784022380558) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 10134560903) (lf 2072769) (lf 104464342712382) (lf 10134560903)) (node (lf 127005875314855) (lf 954870335869190202) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 8265060171711282511912) (lf 12819292319) (lf 12819292319)) (node (lf 15101272225) (lf 1062977069569114216) (lf 15101272225) (lf 15101272225))) (node (node (lf 112159850864778) (lf 3260715) (lf 8707655927592038826022) (lf 112159850864778)) (node (lf 7315267597) (lf 7084387473004291375120) (lf 7315267597) (lf 7315267597)) (node (lf 99135754527527676485877768) (lf 9298167925027583557696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040712) (lf 882780299124572168) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403111059) (lf 3514795) (lf 1071986461069115448) (lf 10403111059)) (node (lf 133603213631667) (lf 100066161770526) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 1044951121422778380) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 8707655913298387664908) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671579275) (lf 1135014318682636312) (lf 10671579275) (lf 10671579275)) (node (lf 31339772715033) (lf 138551887888456) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 1004399485067329574) (lf 15101272277) (lf 15101272277)) (node (lf 8523800691) (lf 8707628896098669903892) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 155659) (lf 8523833451) (lf 90170691551268) (lf 155659)) (node (lf 88521357598865) (lf 14227767363) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001260109995) (lf 138554572243056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827037) (lf 1062972119015325738) (lf 1827037) (lf 1827037))) (node (node (lf 92918464454791) (lf 3514795) (lf 747687703466000420) (lf 92918464454791)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 7084387493895012302902) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 747685508200841224) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3350935) (lf 1062942977796014122) (lf 113810124972175)) (node (lf 16040419471) (lf 8855364976076177129488) (lf 16040419471) (lf 16040419471)) (node (lf 15772246155) (lf 950336496316022792) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 8707529812508821061644) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813074) (lf 3482023) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 139649252048936) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 116008409301012) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 8781713105571002810380) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1089541) (lf 16980599021) (lf 855777398426681386) (lf 1089541)) (node (lf 319523) (lf 900827138461597726) (lf 319523) (lf 319523)) (node (lf 1024053) (lf 7527136360068471586846) (lf 1024053) (lf 1024053)) (node (lf 6510321749) (lf 1062965522348212272) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 3195157) (lf 8707655926492527198244) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 102264245534736) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 9371873831031705026614) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 8707601867903835865096) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3375437) (lf 855780690384846896) (lf 26939175837705)) (node (lf 7583834161) (lf 131951596797976) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 74772361379848) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389533805) (lf 6493992581253686394892) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282159239) (lf 3359103) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 113261912113206) (lf 31339772796967) (lf 31339772796967)) (node (lf 974931) (lf 122608701145156) (lf 974931) (lf 974931)) (node (lf 1990771) (lf 8707601871202370748430) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 855781796473192498) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 1144021519011135528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691405471) (lf 7379562412976084877352) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 116011228069950) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3309861) (lf 1062939679261327396) (lf 13624270987)) (node (lf 7315267627) (lf 7527028265980833103888) (lf 7315267627) (lf 7315267627)) (node (lf 15503777927) (lf 8265060184905422045248) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773257) (lf 3359063) (lf 8781713125362212110384) (lf 97317584773257)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 950352989259120652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399366860) (lf 7010528436916257636364) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 119307280490633) (lf 1008913528579162128) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 112163071557696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 1004399484933111844) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 87970862792724) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11208351879) (lf 1974465) (lf 1098982773421408318) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 900827140743299136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588751548574) (lf 8855364989270316662824) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942183) (lf 5239505895649074839560) (lf 942183) (lf 942183))) (node (node (lf 17043571204107) (lf 3162419) (lf 882796791798988838) (lf 17043571204107)) (node (lf 892941) (lf 7527136352371890192400) (lf 892941) (lf 892941)) (node (lf 128107668906181) (lf 7600977402648716738632) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 1071931485487497224) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3260771) (lf 1044939574134571070) (lf 1220629)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1098994316951322636) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 8707664920497642422284) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 837756402512576650) (lf 13087604776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953443865) (lf 123158993305676) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 1044957720237375526) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 9002803822876323872788) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204357) (lf 16980599019) (lf 1098968479770247204) (lf 1204357)) (node (lf 123705863954577) (lf 16107724912) (lf 123705863954577) (lf 123705863954577)) (node (lf 1126004372998013082) (lf 7084306415907579953182) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810587) (lf 950357389721616432) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3293449) (lf 6494019616045590200356) (lf 110512261111943)) (node (lf 57727649128457) (lf 1080987068958376032) (lf 57727649128457) (lf 57727649128457)) (node (lf 55530505183301) (lf 9297996782744185028662) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 882793497022201864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3522881) (lf 882798990822244394) (lf 13892706443)) (node (lf 16040583311) (lf 9298167898639304491024) (lf 16040583311) (lf 16040583311)) (node (lf 44535388872717) (lf 122606285029384) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 765699906978791436) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3228021) (lf 1237015) (lf 1237015)) (node (lf 7852171285) (lf 109963242962996) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 1062965520469164052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 765699907113009166) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 4630585349) (lf 16980484317) (lf 1062942981286101034) (lf 4630585349)) (node (lf 1368227) (lf 1008913529518686238) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 9371810767442782191646) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 1098994319367241776) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793767399556) (lf 3408153) (lf 9002812838871671652388) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 113259361976336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7822338331541218279556) (lf 8265006138411358617658) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 747672308692598792) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605750796) (lf 3408207) (lf 1071953475719856176) (lf 10035389090457605750796)) (node (lf 62125695639569) (lf 6641584554839210524696) (lf 62125695639569) (lf 62125695639569)) (node (lf 1062962225558880396) (lf 1044951121154342920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091627) (lf 738667310071709708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 48929945329673) (lf 3473791) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424767508519) (lf 138550679928886) (lf 65424767508519) (lf 65424767508519)) (node (lf 974871) (lf 127558315409512) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 8707628892800135020558) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 17114833089) (lf 104464342564920) (lf 13221798021)) (node (lf 10847144912192706764834) (lf 918841538581725238) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114341567) (lf 8265006128515753967656) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 1071979319612260414) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3227943) (lf 8781695104366632828964) (lf 1155085)) (node (lf 352269) (lf 8855193839290336739344) (lf 352269) (lf 352269)) (node (lf 57729796874309) (lf 7822347334334842257472) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 9002803816279254106120) (lf 15638257831) (lf 15638257831))) (node (node (lf 792721505079378060) (lf 3359067) (lf 882803388868755506) (lf 792721505079378060)) (node (lf 92487031319405306755432466) (lf 9298077831044803428376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 950357387305697292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 8707628891700623392780) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 972861642219094152) (lf 13087473688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 131954281152576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 122606553006116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 1098966279941685268) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 1071964474192019524) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 9372026945722454507560) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 6493884492663606050824) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794823) (lf 3359031) (lf 8781695105466144456742) (lf 43432789794823)) (node (lf 16040468651) (lf 9298023783451228373008) (lf 16040468651) (lf 16040468651)) (node (lf 1044945627757707400) (lf 8855365006862502707272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 720654015100207116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 1062957271447371844) (lf 83418980840614172431630340)) (node (lf 3825639475) (lf 138549069316126) (lf 3825639475) (lf 3825639475)) (node (lf 62127843418129) (lf 950352989393338382) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 1062926485121597452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10551960982613777399822) (lf 13087719478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11511056563710483300376) (lf 116562057658446) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14564270233) (lf 950356289807319082) (lf 14564270233) (lf 14564270233)) (node (lf 17114783975) (lf 81369229623316) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204359) (lf 17114816699) (lf 882796797167697958) (lf 1204359)) (node (lf 123708011454617) (lf 16913031292) (lf 123708011454617) (lf 123708011454617)) (node (lf 532539) (lf 8264952079822667284510) (lf 532539) (lf 532539)) (node (lf 1728715) (lf 950363986791481392) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325701) (lf 3211535) (lf 8560054952304818077732) (lf 92919001325701)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1071944681372106760) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3227973) (lf 1062942977796210730) (lf 7600770206283894702214)) (node (lf 1071961176731369614) (lf 100065759117336) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827885064449117683724) (lf 950352988990685192) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 882793497290637324) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 116009886548010) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 87970460336142) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2483200005) (lf 14093884496544902398014) (lf 96767761121328) (lf 2483200005)) (node (lf 3557105701) (lf 1144021518340046878) (lf 3557105701) (lf 3557105701)) (node (lf 69823350956063) (lf 7084360464600666636328) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980386013) (lf 116011630624824) (lf 16980386013) (lf 16980386013))) (node (node (lf 1812062219) (lf 3408159) (lf 1062939679261130788) (lf 1812062219)) (node (lf 10994736881380117200906) (lf 138548129792016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8781397851398063046664) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992845) (lf 3539279) (lf 882802289357127728) (lf 88520417992845)) (node (lf 11879653521) (lf 7379508360984463310872) (lf 11879653521) (lf 11879653521)) (node (lf 61028331806735) (lf 1071979315988381704) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 9002749775282748817420) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560988180) (lf 107213658325027) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407757334) (lf 112162668904506) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 130856850292846) (lf 1777863) (lf 1777863)) (node (lf 68727329169461) (lf 1062927584633225230) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1543626759) (lf 17114734785) (lf 129753110380600) (lf 1543626759)) (node (lf 12282306727) (lf 1144021519950659638) (lf 12282306727) (lf 12282306727)) (node (lf 140200551866551) (lf 7822320299542938452008) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348696) (lf 129756532932688) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787525) (lf 3424553) (lf 765703201487142950) (lf 112709673787525)) (node (lf 3288637453) (lf 6863008529720864587792) (lf 3288637453) (lf 3288637453)) (node (lf 57729796874249) (lf 9371873836529263165504) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1062924286098341896) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812127763) (lf 3408225) (lf 127550328799288) (lf 1812127763)) (node (lf 102816485367955) (lf 9371900836136794882072) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 1004407179904008204) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584176538450182222) (lf 7010555458514021908492) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080595987) (lf 878307490654584856) (lf 2080595987) (lf 2080595987)) (node (lf 31339772813353) (lf 113263120072776) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1071979317867429924) (lf 5973385241) (lf 5973385241)) (node (lf 139104664461493) (lf 738671706507608084) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 40133852274697) (lf 3227907) (lf 134151156957264) (lf 40133852274697)) (node (lf 57727649128487) (lf 927851487487967304) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575601) (lf 7822284277342989189172) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163))) (node (node (lf 9961593097067841052678) (lf 3211577) (lf 792726998274670634) (lf 9961593097067841052678)) (node (lf 12819243151) (lf 8265042144118633463824) (lf 12819243151) (lf 12819243151)) (node (lf 1663051) (lf 8265069198701746569292) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 639588118269378572) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 3162479) (lf 1062977062656868432) (lf 117108257235091)) (node (lf 3557187621) (lf 105564391079976) (lf 3557187621) (lf 3557187621)) (node (lf 62128917192721) (lf 1004407180038225934) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 882782498147827724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 105014166282395) (lf 13087801408) (lf 105014166282395) (lf 105014166282395)) (node (lf 3959840811) (lf 139651802185806) (lf 3959840811) (lf 3959840811)) (node (lf 761883) (lf 122606955462698) (lf 761883) (lf 761883)) (node (lf 2023657) (lf 1062930883168305172) (lf 2023657) (lf 2023657)))))) (node (node (node (node (node (lf 286725) (lf 2056315) (lf 90170691354660) (lf 286725)) (node (lf 8191210140627843104910) (lf 13826023502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 122606955659306) (lf 614427) (lf 614427))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 6272640672762163413028) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 927853686511222860) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 8265069185507607035956) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 6493920521460625080328) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3178813) (lf 882798990016839722) (lf 9731956871)) (node (lf 16040419495) (lf 8855355968876922372112) (lf 16040419495) (lf 16040419495)) (node (lf 13758980235) (lf 9298167932724164952142) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 6567707499954620760076) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136283269) (lf 3375473) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639461) (lf 123156577386536) (lf 3825639461) (lf 3825639461)) (node (lf 1728707) (lf 950350790772703252) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 1071933684510752780) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1597579) (lf 8389566573) (lf 792727003643379754) (lf 1597579)) (node (lf 8265006124671624741008) (lf 878304192522305566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 532533) (lf 9371765731446508404766) (lf 532533) (lf 532533)) (node (lf 2056347) (lf 122607358312496) (lf 2056347) (lf 2056347))) (node (node (lf 110512261177481) (lf 3457297) (lf 7231916400593078714404) (lf 110512261177481)) (node (lf 97318121808009) (lf 92368640737296) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 9298059833138968330294) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 7231862342004387381256) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 3408201) (lf 801737494453698608) (lf 26939175854089)) (node (lf 3288670225) (lf 113259898847256) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 122604673761288) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1098966279404814348) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159251) (lf 3391869) (lf 12282159251) (lf 12282159251)) (node (lf 134152566636692) (lf 105565330604086) (lf 134152566636692) (lf 134152566636692)) (node (lf 729159) (lf 14966587448) (lf 729159) (lf 729159)) (node (lf 16175177905) (lf 6272631653468280750094) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 11074084997) (lf 17114816751) (lf 1062946279820984368) (lf 11074084997)) (node (lf 810740302977712260) (lf 918841537642201128) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11732417495893935570974) (lf 8264961092519480180776) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 794719) (lf 129756532932664) (lf 794719) (lf 794719))) (node (node (lf 13624254603) (lf 3178789) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 3288686629) (lf 6715371526736136437776) (lf 3288686629) (lf 3288686629)) (node (lf 13490512007) (lf 8265042170506912530496) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 8707628889501600137224) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417976457) (lf 3391829) (lf 1071953475720052784) (lf 88520417976457)) (node (lf 106114751733905) (lf 7084387477402337886232) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929465358) (lf 950349690724188172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152652) (lf 8707610877302113878028) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 88520954929289) (lf 878301992559493136) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 1004396186398179364) (lf 1728663) (lf 1728663)) (node (lf 16980549875) (lf 738678309751390228) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11208302727) (lf 16980517089) (lf 1044939577892864062) (lf 11208302727)) (node (lf 12282290311) (lf 1080971125435793466) (lf 12282290311) (lf 12282290311)) (node (lf 17114325175) (lf 8855355982071061905448) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764448) (lf 1071984269629177960) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 112159649513604) (lf 3309867) (lf 91264834273318) (lf 112159649513604)) (node (lf 303117) (lf 9297996761853464100880) (lf 303117) (lf 303117)) (node (lf 99135754527527676485861384) (lf 9371954901322555981888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040680) (lf 8707745983091911983112) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013723795) (lf 3539297) (lf 1099008059235991608) (lf 12013723795)) (node (lf 133603213598867) (lf 102265185058846) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412305) (lf 1062965519932293132) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485263) (lf 8781442889593360089100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550660251) (lf 1144021517937393688) (lf 12550660251) (lf 12550660251)) (node (lf 35737953542185) (lf 139651399532616) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 116009617260582) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 6567833605142233874452) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833403) (lf 1044925284241702948) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 14228676692) (lf 106113677910169) (lf 106113677910169)) (node (lf 855786745484361882) (lf 139654083887216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 1071972721200316458) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499207) (lf 3547567) (lf 8560036937906308562980) (lf 110510650499207)) (node (lf 57727112224777) (lf 1008919579315667022) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7379535399074901999670) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851))) (node (node (lf 13892722831) (lf 3375425) (lf 1071950177184972842) (lf 13892722831)) (node (lf 12819161231) (lf 9298086833846011674640) (lf 12819161231) (lf 12819161231)) (node (lf 8634004080183119200394) (lf 1004379691844468744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 9002677717688710758412) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 100067638165556) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 950367283447365652) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 9003074034455920082956) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 872488965) (lf 139105067245805) (lf 882798996190953514) (lf 872488965)) (node (lf 352291) (lf 918841536971112478) (lf 352291) (lf 352291)) (node (lf 1423205656265441332) (lf 7600923336363444011038) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 6510321741) (lf 1062972119417978928) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 3277077) (lf 8781442902787499622436) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 105562780467216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111747289221) (lf 9371954895824997842998) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 8781388844198808289288) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3391821) (lf 96762392412208) (lf 44531361882121)) (node (lf 7583703057) (lf 138548666662936) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629901) (lf 116007604191240) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 738667308461096972) (lf 7584194637) (lf 7584194637))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508531) (lf 116560447045686) (lf 65424767508531) (lf 65424767508531)) (node (lf 778263) (lf 14161281104) (lf 778263) (lf 778263)) (node (lf 8255348851) (lf 6494019603950962294798) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 13221601413) (lf 2089213) (lf 97867272945714) (lf 13221601413)) (node (lf 1026919682161262724) (lf 878304194132918326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 7527136365566029725736) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 122608297836606) (lf 1843423) (lf 1843423))) (node (node (lf 11476885643) (lf 3326245) (lf 1071946878650286116) (lf 11476885643)) (node (lf 352293) (lf 7600815242275805528080) (lf 352293) (lf 352293)) (node (lf 8486430125394151096454) (lf 8855355995265201438784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 792708306576998408) (lf 16040927463) (lf 16040927463))) (node (node (lf 6493974569610265067656) (lf 3424599) (lf 9003074054247129382960) (lf 6493974569610265067656)) (node (lf 92484965266054652776169490) (lf 9298023787849274884120) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999912930287337614) (lf 1004396184787566604) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 7231889365801174908940) (lf 1957999) (lf 1957999))) (node (node (lf 720660063086346376) (lf 1080971122617221136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855784546461073558) (lf 113262583201856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023623) (lf 122606552809508) (lf 2023623) (lf 2023623)) (node (lf 139104664576181) (lf 1044923084413141012) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13355835527) (lf 1843393) (lf 107762877595716) (lf 13355835527)) (node (lf 1384489) (lf 918841539252813888) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 9371873823335123632168) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 720652915320127496) (lf 843843) (lf 843843))) (node (node (lf 17043571204103) (lf 3195187) (lf 1044926379995037734) (lf 17043571204103)) (node (lf 11879669927) (lf 7600923328666862616592) (lf 11879669927) (lf 11879669927)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 1098953083654373384) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46730922074131) (lf 3309923) (lf 1062953972912488510) (lf 46730922074131)) (node (lf 8929061900174174208146) (lf 116558836432926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535388905489) (lf 116009215311886) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 9002812825677532119052) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302559) (lf 12080930868) (lf 1302559) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 131955086458956) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1843417) (lf 1062965521677123622) (lf 1843417) (lf 1843417)) (node (lf 2023607) (lf 801722101290909716) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1335429) (lf 16980598971) (lf 765703206855852070) (lf 1335429)) (node (lf 123708011454623) (lf 16912449571) (lf 123708011454623) (lf 123708011454623)) (node (lf 1126002723126591642) (lf 7600815249972386922526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827019) (lf 1004400585250062384) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 3326217) (lf 765702100364902436) (lf 84122371432581)) (node (lf 57728185999369) (lf 1144037463741677664) (lf 57728185999369) (lf 57728185999369)) (node (lf 55531042054213) (lf 9371783759039157452854) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 87970057682952) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3547567) (lf 8560172049193664806954) (lf 10671480967)) (node (lf 855780697633505422) (lf 86871619387416) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928820162573) (lf 1004392885984198664) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 792721504743063564) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3277173) (lf 2080579607) (lf 2080579607)) (node (lf 99517816152213) (lf 112162266251316) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 116009483894820) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 792721504877281294) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409392645) (lf 1139548161054703836) (lf 1071950180540858410) (lf 1409392645)) (node (lf 1400995) (lf 1080971123556745246) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 7600959365160463040542) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 1099000916437008432) (lf 8389369933) (lf 8389369933))) (node (node (lf 1138699) (lf 3424537) (lf 855774093315080228) (lf 1138699)) (node (lf 1044931881915957384) (lf 116557896908816) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412634141899923931268) (lf 8855301948771138011194) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 747672310303211528) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750792) (lf 3440975) (lf 1098975073886732336) (lf 10035389090457605750792)) (node (lf 62126769446929) (lf 6715371531134182948888) (lf 62126769446929) (lf 62126769446929)) (node (lf 1062970472097464460) (lf 1044957718224109576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 8560027917512914272268) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48932092846101) (lf 3506559) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638307680295) (lf 139650191573046) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 129756533358700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 792711603501269006) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 7231862348606289805445) (lf 2089201) (lf 107762877497400) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 927848737836482614) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200686117023) (lf 8855301938875533361192) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 116011630723140) (lf 1843297) (lf 1843297))) (node (node (lf 5167521805) (lf 3260711) (lf 8781713118765142343716) (lf 5167521805)) (node (lf 892971) (lf 9297915697060171284496) (lf 892971) (lf 892971)) (node (lf 44535120437257) (lf 8265069192104676802624) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 801715505831755784) (lf 16040911047) (lf 16040911047))) (node (node (lf 792721505079378056) (lf 3391835) (lf 9003074055346641010738) (lf 792721505079378056)) (node (lf 102816619602099) (lf 7822347312344609701912) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523156041) (lf 116007872430092) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666995278) (lf 8781415867995595816972) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972865490711134344) (lf 878294296514854936) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220062870) (lf 138551351017536) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 1044957720103157796) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 6272631656766815633428) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1122313) (lf 3187075) (lf 127554087092304) (lf 1122313)) (node (lf 57727112241189) (lf 1135014321366990912) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362543153) (lf 7822257255745224917044) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 792726996664057898) (lf 9961376916589078724614)) (node (lf 12819243175) (lf 9371810759746200797200) (lf 12819243175) (lf 12819243175)) (node (lf 8560262138234951729288) (lf 9371873840927309676616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 6051171644292049518604) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645083369476) (lf 3342697) (lf 1071964470836330564) (lf 10182981059645083369476)) (node (lf 31339638579237) (lf 98967321215016) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 1004396184921784334) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1098955282677432332) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777367054) (lf 12483584058) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 1004399485335765034) (lf 1777817) (lf 1777817)) (node (lf 17114783927) (lf 1062930883168108564) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1335431) (lf 16846315707) (lf 91270203179046) (lf 1335431)) (node (lf 864779649745617040) (lf 17046986878) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8389140539) (lf 6863008537417445982238) (lf 8389140539) (lf 8389140539)) (node (lf 2056403) (lf 1004407182319927344) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370117) (lf 3244303) (lf 8707628904894762926116) (lf 110511187370117)) (node (lf 128104447402149) (lf 83572547584016) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3260741) (lf 1071950177185169450) (lf 1187857)) (node (lf 1071961176731336846) (lf 102264782405656) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947084) (lf 792708306778325000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 87970326118412) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 99517749035156) (lf 131953475846196) (lf 99517749035156) (lf 99517749035156)) (node (lf 8117540287063797563540) (lf 122606956314666) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 1062937482520002574) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630683653) (lf 14093884496544365527102) (lf 855780696961564720) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 878301994170105896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148511) (lf 7379508369780556333096) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 14160625720) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3440927) (lf 1098968476816965668) (lf 2885804043)) (node (lf 12550758539) (lf 139647641436176) (lf 12550758539) (lf 12550758539)) (node (lf 5302198343) (lf 9371873833230728282170) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 6494019600652427411464) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 3211601) (lf 8560172052492199690288) (lf 97316511015053)) (node (lf 16174686377) (lf 7527082313574408159256) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556239) (lf 1004380791624548364) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091597) (lf 6272640659568023879692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573028832560988168) (lf 138551552344099) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730988573316399126) (lf 113262180548666) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2023641) (lf 134154579869812) (lf 2023641) (lf 2023641)) (node (lf 13724936101522781798452) (lf 882783597659455502) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2617368583) (lf 17114603713) (lf 130852622024760) (lf 2617368583)) (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 8265042157312772997160) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348688) (lf 129757338239056) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79174300680324) (lf 3162411) (lf 792724797640802342) (lf 79174300680324)) (node (lf 7315267621) (lf 7084369458605781860368) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527527676485877828) (lf 8265096213702441074752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 7231979435594699227144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3440993) (lf 129749620490296) (lf 10134659219)) (node (lf 133603213615283) (lf 9298239960631389061144) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412361) (lf 950367282910494732) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194347) (lf 7231916387398939181068) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595979) (lf 900827138058944536) (lf 2080595979) (lf 2080595979)) (node (lf 31339772813337) (lf 116561655005256) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 950352991003951142) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 8707601874500905631764) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 1062977066146562152) (lf 40134926016521)) (node (lf 31338833174537) (lf 954873085252239432) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575585) (lf 7600959377255090946100) (lf 12953575585) (lf 12953575585)) (node (lf 1876131) (lf 720654014831771656) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3227961) (lf 8560081977201117233194) (lf 87420906365067)) (node (lf 16040583345) (lf 8855337954478412857360) (lf 16040583345) (lf 16040583345)) (node (lf 5302231115) (lf 8855365009061525962828) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 8707502790911056789516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283283) (lf 3211631) (lf 1071984262045827152) (lf 117110136283283)) (node (lf 3557187605) (lf 109962437656616) (lf 3557187605) (lf 3557187605)) (node (lf 101553901283135817486237712) (lf 122605076611086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 8560172032700990390284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521357582479) (lf 13423108168) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115755) (lf 123159530176596) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 950363986388828202) (lf 680011) (lf 680011)) (node (lf 2007273) (lf 9003074038853966594068) (lf 2007273) (lf 2007273)))))))
set_option maxRecDepth 524288 in
private def p41802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c15e88df10ee26443e0c8270f8910be8f7800b0536478c77284d91dde08cc217804d04961ae47758e890b1e1a9c01f8487104e1f144cb8883123e127c74b851102960382217c42f00151366005829b04661af4125804d085f39e416a83b585de3b0a1d9c15b069d002e1d98ee100163bbc35e8233076a0fdc1fc8ed70732477a1daceb707663b8426c8ec31db211c41d8800b1dde1af411683b51cf20bd41798eed1d0a1b3402f825b11a221dc483842f05da2094775871b0f4e1d123d7c88311e50ed675b8ed907663b841d8800b1dde1af411691ef1d1208cc1da44d99db20ecc7708eb70762002c77786bd045a47bc744823307f60b5473c83b5809a092c127826f05520e647748ed70d8e056c1a788ef10f6234c12a43b380163bbc35e823305e23b0c16a8e79009a092c137800b1dde08cc35e82d51cf2013412783991dae0ff475b822d1db20eb48f78e8902b60d3c477887b11a6092c1548ee90d8e47ea005ceb71db208cc8f883b11dc2002c77482a90d66092c0268e7905e2480a005ced907623b8411686c70502002c41288271dd61ae43d387450e161c6c76182fd1d0a02fc8ed88d310f6238421282bc80173b6414086c70d3647bc744800b0dd613443e087c5132221dc4688ed90d3647bc74482810d8e002c37584d10f821f144cb8883123e1b9c1da83b307621eec484875d09b23b923aec48b00aa1afc25b44d9a3de3a2426887c11db20a0434d8d311a5a121c01f84d909a6127c2db894f111624dc4d9875d0e5e3baa3aec97d12d21ddc363869b045a34c435c87470e161c5438d86751dda3b0c3d791db107a1d7427f8544a3f7476c17e8e84921347bc744851112123b94243803f093d24268f78d2f0916015435f920909711f062c6858f1dca1eb624580550d7e12e2005ced90d360ec477087c11dae47bc744823312e225cc43b887b11a222b448489930f8a1efc2c6858f0f5a3b9424580550d7e12ec0058eeb05ae0bc4761400b875214b473c800b085e0fdc16a83711d86008c01bc71b0589002e01b8ed905021b1c11683e302e6002c12b51f19d6e08b48f78e8923e209bc1548ee90d361b1c8ff858d0b1e3b9424580550d7e12e426886eb23f625c28ffceb723e20aa477486c70d3609bc3dd91ef1d1234bc8ff8ee50916015435f92070dd6134425c84b7241318fc2f485a0a40f08b44b8897310ee21ec46888ad09f6000490351ffa3e20aa477486c70d3609bc11691ef1d1200fc8ff87770dce25c44b9887710f6234445684fb240f002c0bb51ffa3de3a2401f91f105523ba4363826f045a47ec8ff52058bd2168a8ffc4870d3624644b88991093e1b9c3e285110e56209490351f1a3de3a2476c91e31dca121c353803f0b1e47c477486c7050247fc3e28825240a234443b891912e2127c37385110eee1cac903c7491dd5481676c82810d8e22c61168254910f221c45851ff85021b1c116899123f721dc4688254a3e308cc359824b009a47ec8f88e78a3f7478c77291ef1d12163c35987c11dae08cc124824b009a39e48fd80130f7634bc8ff920385aa3b0a900c9a111bd47fe38d8745058a20d41ab85a5175d47f638d8746a3f739e43d291f185da3baa3e0c22d23de3a2476c815b0f620eb41a988ed10ee26448f891e31dca1a9c2c787c0a3e33b641d6822d0f6247bc744815b06a623bc43d88d304de0aa477486c704a947be76c823300a247c477586b90496093c137829b05520dcc1cb839d1d6e3ba476b8eef045a1b1c1d6869b0f6247bc41287a70e8a1c6c76183fd04aa0d448fcc8d323ef268c47751f180a23b6411982ed1cf247c41b98397073a3b5c777882704621ec435091ef049619e43598ee90f7e264443b88d111da47b475b91f706a20fdc1fe8ec3018a0b128fbc3ab23eb0bdc77051ed84620a041d691eca3df1ec411891ef1db147c61768e7900a208cc12782470d7e47c28f9c14b1d2d47c6394833d01be03a401180c7032218fc29851ef84de0a6c1548eb71dd20eb43df899110ee234447691ed89f6002c1a9453b8b820f5a29ac53b0c2214d28f5c5070a6d47a62fa84f8a3cf226c48ec99d123947963da836ea3c708cc02a86bf0495478639280d10589477e3da836f002a093a8eec6c50dcd1d3631c85e50ccd1d263a486790e99476e117805f04ad47664d788baa3af016c3638256a3ab034431451d38c9e17b433351d184fa09c475551cf8ca246ca8e6d0ad0a2642a2276c0c501bd13a627684e90ba9356e6ad8d5d0ba9472e38f8774a393208440f8694a38f467c10591c583ca00aa27dc6c704b113d627d85bd09e91c7e38f871d0c51470e2fa81d4a38317d40eb51bf92ba46f64d48946a37726a44ae493b8a161552446c88d127546e610e8b68a36f06140ea45af8b6a16bc41e51b58ca2130c281854ea367130c2a951b18986193c2a751af902e20da8d6c5030a6146ae32987f7103a21348d4c30d0829469e7598ec905023b428d2c8bb135e22ca8d1c5f703ad104641e81d9918625944db41cf83b217040e7440f8822189c20751a18d8a1c4c3ab519f834a078c105519d8e721d0434a519b883a2f0a8ccc1e70409465e24385770ae2126a8cac4392321464e32385d90c5a19728c8c19b03e5463e323857d0bc219828c6c5e10cb1462e06180c70c514626346867900a2093a8c3c16306d9) (q (ReplayFast.packedGroup 6 0x26a445e88b512ba07c40dd81290cb5249e4d489269293238c8c948e58bee2392479c99f129123c62c185d90b2a46fc8c948ef83e616d441e48e5841e067c0e948e3a376269a470c1a303a5230e4b288c291ab22ec468c9af121d22660cf91988a1b07ac28686288e9b193c3a648838c7e12842cf4881810e1b6e46889a1112113ee36e86db0ba901ce11a86dd00e512ee344868d02d20dba12dc0071d52096c699442f8096039a1ffc6ad0e8d096e7448ee101d23b5c1fc80e91dae0ffc77787b1000e3aa41c18e891dc208ac12d8ec309763adc17c842f1d0a02fc15e88e3133a23c444144bb84b63b0c0748ed707fe3bbc3d880071d520e0c7448ee104560edc1a888f31306235c47284bb1d0a0c0477687130d9a484225dc0bf00be487415e425b81d23b5c1ff8eef0f62001c75483831d123b8411582f305de0bd47428eb71dda0edc02f86cd06a247e412d43ff800e3aa425d83ff0d3e238225dc4bb1dda0bd477244bb81d23b5c7448ee107f2001c754822b085e3adc33580e91dae3a2477083b70e263b0c1798e8500be096c46989a311de19cc1be8350885f0bbc17d842f1d850ffe7448ee101d23b5c25d88811d123b840748ed7000e3aa411584fb1dda0bd417d83011d863adc74283ff00be02fc15e88e3133a235444c825289f719b47448ee101d23b5c0038ea904561b3475b82ef05f23b0c74283ff017e0af4471899d11e20d441bb8ed8897712ec775800705d23aa225dc4bb23e613ec7745219827e037a27dce891dc203a476b80071d5208ac1be82cf1d860bcc1778e851d6e017c1db827709f6485c11f51f389763a2477080e91dae001c754822b0f4a0df416782e71d8639e417982ef1d0a3adc02f83b704b623444d088c7047e47cc916826f0695484612d800905793a267448ee5a43e3b0a744c0071d520bc4699c2db1d9d03a60748ecf000e0b6c7544d2f819e18a2074ce89243239e40038ea91a5e34cc17482cf1dd63b0c205840d242647cc90c8e791db2001c754822b018a038c1c3802d009e3b9435582ef24223adc468827324410396072801301d148be0c581b107e948b62408e969d1308e40038e891d51232e2fb87eb1009095611588fb120226844c188d1119609541298669000208fa914c239245148ae03585d4a453058c1cd91e4a44f18e42d052258fde488e2f98707100948460038ea905de0bc475b8ee104e64842910c9a1118e08fa90fc007059e3aa290ec66b04b5486e314918b0a4a039a490c9591241486600382e71d51485e69688c6a42b039c909c5270a5e18a2906c4c509f1482e0b191fb809606228eec6c70dd53a2617382cf05d239e47618eeb006f031401b499b8a5618a2485c6d10d292426263802a91db121c2c7849c89771ad40038ea9005a010401e80391dca3a2473c848b0b3612ea44cc2731db1222e2f385d491131e5c384488386a222061d58ed880e701cc136487b9112266a43cc7150e8921de0f581e90055111e22388d090eb268c44c444790ee23ec1f8442f8e263bb21aac875001d0d3e0f4841281df08b41d6835081db21e4007400b8d721d12003c00b1d9e2424445826f085e002c767823305c20b241718e791d863bac02680c50e36093c16283f7241e3b94003848706aa3bbc1ce83991d123b6476b84770462056c8ee8eb7053e0c0c18283071dd23b847428eed07561e041a788ed11de23cc43b887b110623ac48588810672111c07680ef001d4776118888b04de10bc1d6834f11de21ec469921104aa3b8436691fa86ab002c76782e31dd60b2476182e11cf23b6469780c50e36483c77286a704660b141fb804d049e222c137842f1a660d5443b88d111da477476b8397081a102c1ae84011d123b8490592111d6e097c906802b12e6123c43d8629132614bc3e288250e95484611683b104aa094c366805f1dda0c34742520d911609bc0058ecf053e0c1c7748eed0d8a1e0437351dd84621ec4906835086ab002c76784771a5e031438d920f1dca1a9c2438233009a093c16283f7000e222c137842f1a6623ac47d891901be039c08f85110a5e149c19c9207093e1ddc744858d0e8a0e5c40b8ed70c520584203818b1dc206c41d583ee800f222c137842f000a001c01f8e89073a0e5c7778ed70d4e1ec41aa88ed10ee25c44c887bf104a1d143bb87990f463bb48ee8ee8a41f013429680e6a41b0eac1d68ee106063ada387c70f0671482e2c6858f1dca482624584bb8a5a12ea903c4870d4e163c24f52038bce16828ffc5290a4618a2445c00b1d9e08cc8ff888b049547fe00589091d9d22e64d088ec911f06fc44788b8a3f70c2c77651f58c4614da3e1c7c302ee221c4cc51f180de17528f7c48b0975265602883a292f701cc2ea487f92f621fc4ca87bea3bf1b3c3844d31923e265e4c1899691bf237c4d089189a5b2684468497d8466015435f824c876b0ed4468493790fe2352484c6b905c63baa445c04d05c239e2217c373046610bc7448051049e1af444549078e2e1c6431448e18ffe3ba2445ceef07163b62387c8d1134223aa26cc2330d7a1ed4127801506d910be1c48ed8876b21dc4b886e680173b648f78e890712002c8fa800b076a136421743b5845e0ed226cc3fb076910be8f78e8900160a6c8f18ee509b23bbc2c786a7046610bc00980b704961ae477582ef1d86) (ReplayFast.packedGroup 6 0x182a2dbc9530b6d24ae4a785b690fb25442db450192561402007c87d001d4b1640781e125894c963638259845a096232cc6470cb14c8e0cd81f38c9a07ca990c5e10cb7191c32d531f80460dba92dc5e70c7e496a98ec19f040921063258840a32b19348ca459d8c821672903c03f240d479611c91e489b30e6426c493b8ca224ea127c233049d0936119824c8967122c25944b9891612e23dcc5890f7105ae2c5816a849308cc124424b8466092a123c233048d09b611a826c8ccf193c33345a58b0a16922cfc5850b3d168e2c285a28a1f123c28744b5891612d225bc48b096d153e328854e899f123426742c5846e0b122a8c6510aa11536328854c8aa719442a945558ca21552426c65310993aa60038ea89daf03a476b436f84720dba1b8c23906e10db611c836c86d308e41b4436b84720daa8c3c239230d4c6e0d191a28413195410442038caa080a102c6550409081e32a8206a58317b44c4526788b64b023f8c7f124cd00de11b8036a3c308dc8f0519f8caa467a98cc04901554c5e2f9870110094c560d58465041719541055313898a1752988c1f10c0e15120c7c01d031d4c3e0cc918d8bc2191c0df927723194c362f09193111f223c4b347db808602aa2cec5850fb61672985c65109861752984c1d303ae05f495752358caa48d293cc4eb0ba938d62c78e349313193c93c49298f262624494493192ca24c248bc9171355249e493892ea4f7068c93d53078346075207fc0ff020a00aa982c19f25351976323865ca6070d14114530184223b9295cc18525714bfe326819703e54bf62af92e2a50708cc94152fb91a211e297cc81510261a5297bc99f12514bc639d92f0a5eb178c0df52f38e9e0c62978c7350d2926b64d7864b135a20f2977c80f0c9611043f3883ca47348e4976c5ab0b521042975c20d033e19541a2810b02ae080c045809703c64712928c78d0a861ca492852618caa130c93045a18bd616828d9c65523654ba606e802aa367046c8d945938b06164a46ac64d11a94b9e3a791cea5cb261c3c952e3897e13924c4c99f131149262f49248a5c30f841998478a5bf08cc1d0494b8742252c1d14885801e25644424e898c9a3a2294ec35708b24b540f481eb253916863ef85a0a5bb1ab434a52db832e06f296cc1eb0a0e18a28c8c39321713af632684452321252e028824a922f25944a548a9922e22a2757cef31d5e09dc75e4933935e24ca96bc6cf0ee94b5640b923e8383010c06f41b9838216ac0dc48998c9e084444c52498b0a492292dc58524b5220e2c28882931726344c5459d894e1672901c5850c821f7c901519988b606ac8cc52498fa249228ccc1e70caa46644b1820a91eb23d44d792d3921e11e22d0c5850c821682966c19f0caa083410181d703a603fc96652d1808e0e9a8d3d0e3052e469a967c7510f254b360bd92aea597190c41b52c98b0a1682963c45d03ce46ac96052c5888610463258410a587061c0bf802aa58319540d581e704154afe2e885cf07a54af63208836a577140c314529d83460f3c1e985bf255e099c0ea818100550f46323863110124a721e7c3cf0ba60f42208c41103e54ae60d192b78bd6074a95ac6130c2a104a772c6551dc94ace083815691ab07cc46a8478a4771854306923aa56302948e052af812e022c01552ad8b06124c2c852ab8086038a954c9af11e94a9e25f894d935e25342db52a58fe21fd434a52a38c1246ea48ac91712294a864da8939931a24e294fc07d037d49ce326844524e54a7641e922d0cb946a68d49262a537195423191988b4306142d0529987c640f2949d1c9252519662ef85770cb14a5e08691b4a52b1624314529388b2104c20a83651ddd4a4636a8708a51f15e4946c07d04b54a2e8c5802aa51320248dd52878b6606ea942c07d03754a0e3598248a4ff195493f5273901249cc8c852818bbe15e432d527f889a4662924c6410b41258e08582289177243c48989af12ca22ec4b1924903e549f630a8627106d489e2c292269d133a240cb896703e6231648b88c4a4f70d5c3f7845907a549e631d866691ef267c47b527792be22de4cf88b6a4eb1fb43f4869491df26bc477527383b246ea938c45f069a104a937c90f122626bc4b288bb12c607cc2fe865c91a323444d6526d8caa117c8cc526b8caa226622f88989033206c40c8694a4d3012c0c4802301cd499e2c488190f7149963568708a40b161490252638ca62074231884ca4c304342a7525f8b0a18fc2d0525d8b0a168292dc4a10b3949662818532a4af066c4a352558d5a1d12929d05508ee40fa928c4fd0a71493e2c2859ca49b25944b1524b8e2a1e5c1ff51a5a34a06f205ac4c70ba902ce05980110169222636786ad111149262d5865ca48f1da43b78694a48b1f2c3eb8694a4870c1c20748b58c5a160c0cb85e10c9a22d2920c357081d48fe1ab8412a47b17dc0e952398c9648e2477c64b11dd48ee0d58204a47319744ad89af11df22ec4d688eea46f17dc470523583ca03fc101523392c6259448951f38c5a47ca918c809232646ec916c95b244326bc4d6521f8fde06ac90ec35707a5484632587e7087620f28f9c17111e146ee32587e7088a20f2777c2c10d293b9622d81ab23313ade13483d89d13178432e4d33898613e24d3c9a9134d251e326843503c207ca45ac595128e))) (q (ReplayFast.packedGroup 6 0x1f9c420922d0cb51b4636986d10ba951bea37854ea8e318b42ca546f862a1532a36c7710aa1064e0c9865aa8d71ae412741bd833206f2a34c4930b25519e2fe85fb0821519677a8e7f025a3e5aa31c57d0cbd512ea2584f0935b1cfc8d64193935a256a0c6c193002a0632a30c11b2369517e2f9870109e1517600980aca68b0cec9a2545b809a037aa2cc0cb0055515e08d8554a8ab114490f543d889250f2a29c71b001550f63f7943d06ae20141e783a307420144359829f049551468c9944fa546256aa26c0670fb5512e02491eea893123c314544780fe04daa22c967115204daa21c62d0cb551063708792a87f174c1055323887e07844ad91d9264550f62e085bf08924872a1dc8f911ee230c75ec9b31d7950e60f392d4a4730784221880f247150de026824ea86b097415846ff8dea1bfc34a543384be0abaa18c7150d2950be40e8412a85b1c8434a53d981e24f6411f542b858210521ddc95f116e256c9548199037a06fc0b6807707460adc1a6825107754f360f093cc8edb01ec8e347678eda1d9c34a54298d6e12da089c1e50226080aa13c4cf0ba94d4e0cd9352a84b24c44db528983364a243f3892b13650e367b8838d1e69508e2838538a843493432e541f81e23e72a0ec0c101bd506e40e884ca833068c0eb541789861532a0ac6050a3d504e926865ea82302440d093ec8c1713fc305540f8fd21ee2a06c5bf0ba6074225ac04f0969502e2e981d2a813189429b5407809e1aec25c5405897e4ce29b2c62d0bb215ac2499364a8070424015540189721adc29b53ff8416045e088811700554dae281936aa7fb1d942a9537d89aa1b8426d937ca7f7097c03a53f98146073a9fbc0a303ad4fd61b287b8a7e708940cf93eca7e316f42e881d4a7df1bf434a53ed8bee07529f5c705069213d415c805327d31afc8f753e7a0ee407c13b900ca7cb174c0eb53e3927225829f0c19f03ad4f7e2ac9338a7bb10fc0f09322a7b71d442a3823f0b664f6630381f0a7af488449988090ea220ec2d88546a7ab1c543a353d380ce0ac29e8c939136a21029e7c74f10754f3622192fea797013c25b4917922e20a29e4c64b03321f9c43e89b710754f1e2a192a110754a1e27384e50b1e4a1a9e2c63502e21ef42ca53c38fa2493a9e0c6230a714efe13287f90dbd4ef62f387d5094e493a9ddc7f708d221329a9c1e126a54ee603180aca76f24e446040b580d602d29dad2f90c514ece404883aa7631b8427b53af8092010c29a53ad809e12e2968c04525a14eae02580dea753141434a53a788ca4d229d2d19d2747141429853a186b64e7e8ce883686b71fcc1ad87b8a73b181441d539b83e64e66304883ca72f0afc20a5395a316038a951d1d924423af69518ebca7271034314539188624e3e0f3820aa71b008c0c45371888a4dc48dd538b8b6613829c4c01b01594e1e3948790a70b130c2a7538383320f7c0df53818a0e14ca9bfc4bf0a894df600382b892a31b9c4a88972a6f71704105537988d6082a9bbc6b50e894dd62828628933f06b44cf53738bde26229b8c9b7118607da9b7c10f0aa14db60878156a6d71d942a85369901220a29b3d22d0cb94d962c991bd12ba196a446c5430f1a22344c7492789be249c28d5363834a00aa9b0c80910794d7e3128554a6bb1cac3c8535b8fc64d663708804a6af140c2a65355897e151a9a9c80f087e10429a8c6070a8946fe32d91bf0b294d3e0d2816a92a71d741d34885910a254a9a6c141013225e29a5c25d063d4d2612e83d6a68f0314073534584ba0ada9a1c35511554d0639082c4a67b4cf40df533f80aa1afc127533d916e257c330533ba3b2256c330533989fe150a99bc397053e0f5299ac357079d4cce0538707262213e2998d24f24ba061c25b532f8216499a996c5030a9d4cae12e83cea65317cc383932789ee4c462e78804a61f1d442a1530982164942940c70709e949be3f78804a4a30cf40a9416f806205bc04391d781da224a8e8c4c309e1471e1f2930ea3731eec41451b7808a01242cf51ab80d21752256c4ad249d26be142905a93530a3481e49a382da168a4d0c0510b45267e0d3802a933b156c395851b0a8624cc49649938c9249424c6c649262126162f593089307191c93748bb8c8e22ea4bcc655238d23c631688f092ef11648d5496f8c8e4a024b6c27b23a10ece11883b292d70a0c8eb49658bd646da421c211237107d632681f484a708b412946618c8e19821a9c23106a50d46118835084af08b412b42bd845e0af224dc48709351276243849c8933121c24c449f890e127a2a2c6490a8916562c185948b23160c2c8465f8c8e197a41ec64b107907c632681f083ef19340fb483f8c9620fa41dc64b1075152e32588428a9319242a545478c9215222a1c6490a8508fe3248546845708ac11f487d92ca21f2007c99d001d23fe4ce88fe92a3268c4a8450193461402076c9a301d925a64d189929237268c48d48ad934622b2464c9a3119125664d18978914f2634453492b933e24aa46ec99f11b9253e4d4894e925f26a4497460b935e182a486c90d1309255e4868976928724344a14923921a248a450c959114122564ac88949203260c48048af930622ba4aac9a112a90d564d083548ceb25b433a495592d219d24a9c96f0ce925464b586748c172554305494f92ae) (q (ReplayFast.packedGroup 6 0x349aaebc14115a15756ab8879d15ad574e6e68d23051e38aaae8c6d504d9573e03380630635573632a8b68ab9703c46b855958ca61954aca95cb2b0e560eac18c34ab975654329865518423294ae4c4431919571eae38e1b1b9a09cc6f255c7ab8e370c1428de8ab8f09e41388dceab8b1b54ae1c06704d9570614a8d16ab7f345c13f8dc2ab7b172c2e683d6ab7756ec6f28d2304ea3732addd5bb04e209ec68b55bb9a360a1c6e155b9890236a2adbc751090236f28d0c53d234148fe30d8619247d56d6ada82970516375aadacd37051a345aad9c045015d55860659560ab630e6440255af93da4abc55353538fce4d4aad6c651170555863288655060a0abc0a09560ab570ac4ab8831eab53485cab955a79c3e11dc71d55a588e611c470d55a388e2369a731c7510aca398aad0c2610561567e2ef8cc4ab3b20c41d0559b8c6248e2accc7b10f7d565632a95952b2f10f421d8437183d565632986552b2a325c21a8c26ab2b194c32a8433087230aaac9c6530c9e20c443955919b4611dc6d3558f9c6611dc725558d82f6088aac5c62d247156262e586530b9a1954236830f07a9561e22284411851561602d956eab0710fc65d558188da0bdc1ea557f8c9e19540a68224aafb1ec41a8557b80b6096256bc6190ca6193c3068ad710e555e63288655018204ecab055778f021b143745575823e0382ab9c05f2add30ee32886530caa55cc61d8441184555ce3288653088610fc6564c918ca2194c65f8445192155c636786510ca61c543cb8774aadf1b3412b55458eee5512ab6c64f0caa088c6cc556b80be1b1c12b4c6d8ace15f4636556983aa088aab3c65f0cc217e4ab34ad98c36186456c55678b4e1512ab2c70109f154c63ec9530a8871764a214ad986ae105a56bc7d3106d2b46327865504492b065608ad915a62b1c568923115ad558e4ab88daaac3018c08e555faabe391470d82891b9d0efe0cd844528760efaaafd55f1c560a346e6555f850a0a4c6eb555d85120a3c764555b8be617dc05855598742166c1cf51e78076126c8f380d8aaaf021c49188969fdf555c7f783912165555e1bf837d1fb95236229948caaab17c410d8988aaa712fc2af8544aaa317c410e81d2a91b084ca46554f8236499aaa6c3410432120aaa5c7b506d933d667a8cf10abe33faaa4c16707860db2676c57119d9551e2ad856119dd33b62b2857719d933d62ac856b19e9551638a8742a78717a432093c2a76b190c9da554389de1ac402484b8aa6317dc0c2925f2a62168a993c5f3264d55062ef855f0cb554fe0b080c90055535e2ef94d6aa7b177c330553b835611441098208aa7315943a893d1107616a42d8865b27c6150a9e8c9b5136e24e492685430b4e196a987c751261e1f9c9e855378bbe15dc0c955358dfa2012a99c7b101dd54c63f781a3100a0754a97c0490d6213bc25b552d8e3654ae35c8746a103420c8248787210154a602680e6aa4f051c2995525aa4a42ec847827f1d555496a92827305163ae2a92cedb04ea43a2a91c98b12c15486320864323dd53ce00b802501bd3ace759828904fa0a5474f4eb3a9e60a3c13b8eb2a9e753cc751551fa1620b9c7b4551daa3a0b2416d909caa3b42ac16790feaa37546c7b182db1e6d546e17382e12155546616a82cf1e69545e7a882e7213554561d3951382c60dc2a88d51105aa0b9c84f55119eaa0b3c79c550f827e153aa86c0130046062aa85c011003a062aa84d50922260b547bd550985ae0bb47a65507aa0e0b6c17190c2aa0f4294174913a951f1ae41254a81952a2a042b08a8ea37f17648df55059152259aa81c20f0409540635e8248a9ff3c541678f10a9fb2ab406b8bbca9f7013412354f9818a4d02a7bd18b275553d6048802aa9e70a0c84454f1854e091aa77c023032153b68c594bf01bd53ae35c8248a9d3012c0c854e780a600aaa72c23f29c717e432d54e18c5e196aa6fc45701fd537631785710cb5536e02885a4a9b3014402a859ea89f513c32e4c858e5a1cbc64254d78c62196aa6ac6050a85509627f87510a3e509441d54d38bca18e4a66d24f299a4972a68c1e70441533e92e924f02c653360298188a997184c30a8414a9931c1427c54c7a33e531c10589790c4a132c2a754c78ba206a42a794c58a1600aaa61c5530aa21744312820a9107179c44154c18bce13e2a5fc04b009e167aa5ec08d020e053a07fd49f01fd52ee12f831681ff03fc8e2d49f0412081c0d491c4a9730404083802aa96f0264046802aa96b0134a3554778af251daa59d33f0565505641480d7282952c62f0865ca95f15940c9548b8426522aa56d03b07fa409aa55c6230a6152a635d8694a94f11340f38412a94b079c10354a38b82174427b4109899604242a75483814e520aa50c7e707a1527e0f181a5040952763f383b8a69f078c9a7549b87020ee2a4cc89512e9525e0f18628a92b13fc11f5493902e104aa48c7511081523e3db836ca6c706a49b1530f8ada13fc25f930ea91b042c1034b658332065c5b2548b88a652260858208a90f114c10452a78c924a9aa42c6890e8d520e38284f4a903520416d82cf05ce3d22a40d4811e5a0b5484a548185920b84795547f9ed20b54882418f8022063aa3ec05128f71af412751a5832e469497f547980a647baa3bc07d231951d62fd865ca8e7) (ReplayFast.packedGroup 6 0x28c41dfc7e7077d2b5e3818a819c8a56946938d5908de18642e585bb2c0a2b5ca9a88050de61c1cab8958f2bde04f4b008e411502587411b84010e361ee434a561d88de3914b0285bb0b96193c32988050e0e2b5cab8958f1ab257bc09e96011c822a0437988731a4e186c30c841704720d7c18d829f233a35641d3804b2c3a2a466e682cf1bed2a06328864f0a7a2a04548857714f952a630b85c90b96183406282ef0582038c36f8531091652a2706c2cf05d23832b15c7270d2925ae6d182db1b3108b6116896aac5317242e693faa42f366c6cc8d151b6a08b4019869f12d6485c11556278c361864afad5f50825589617b82ef082951360a4944caba7019c0554d379a6e574ab11c61b0c32104c1818416ac430b6c713561f88562e2ab0ecd5905920b6c9a38dc6ab1308dc162868b005555b600b80e69a4f194c237864f1a4e55b4ac4833d067e57bc56b88732c2a0aa4b04cd9f059e3662b02d59315ad5626237959115a25644ab686550ca611bcb04846d1a4e09746ac813d028e0c6caea82b6aadb1954329846f2c1211b42e685cb1a4e09741ea8359047235642e480c505e20c2416295910d1657bc0a38075055e35ee026802a9a4f35ecab68d270caa194c237960908da172c2e683d52b120c44b00958f2b5a14f4720ce2708ee39026bdd56d2b2211bc568865508de35ecab695911ab2193c2e685bb028e57f41cd9568ab03172c2dd87992c0935eeab695910caa194c237960908da3564aea95dd1af600dc3d1959307420f04568813d063535ee6ac95dd2ada11bc56b95d52b221954329960908da356430b864f0c1a1ffc37b870107420e9c1e0804b15a204f4111831b030a031425c8d7aaadb11bcac0956d2c371ea456b556d9ab25604aee846f2c120bc42e685bb2b82052c0a481d72ad95866025852d2786062aac0c46f2b025854aef561788de17342dd81d32adb55b41678d9eac2b172c2dd95d790622012ac0c5cb2c1211bc17b85c905fe1b7cac082392bfa582423782f10c2e186417f87271ab2183456b8345248a009c00c848b0a62038a6f4c5cb0b7656c2693c46f2c12172c2dd96152b22560417b8d272b62370a693d60908de5854ac8958108623564aee95d69a37346c0a48de91b9e09d4693561588de356472296132bba345c0a38ad0ac27557c026824b0d7a57f2722c46f2c2635626f6c7a5151e370e7228dc31bae09cc6f64dc385020a346e14e459bd2391413b8dceac27052c56856118d7a092ab06d60d1ca600dc70082cf1ba2583e0268a8eac1b0b5c1748e011ba20314162804d0cf2092ab04d6092b45379617182c91bc9582e2ec944eac133564237864f0caa5694ad3c14b04495696ad295a6abdb57b411555dd8d6656fe026824a9a37571c0a495bf051609cc68d55d78ca619546d48d991b4e11b413983c11b35379672980371c0135ee29880e69ab337946bd96011ab235ecaee8de508de575cad295fb85c2387aaebc61b0c3257ecaeb96092c0d35666ac8d7babba37942378ad1028a34fc6bd847105ce35f4af18d72abbb37946b88d451b4e57746d38da308ea0b2c6d483091b3d58261cb95ff2b1158066bd84771af157fe1848416abf757ecaff8d731b9a0b2c1848dc6abff0b741688d79061237daafdcd3f1aa6352416383091a9d57deafb8d5305b63522afbc2e705c23732af7c46f15a1578e30d861915a20534b0383972bed38de0f092fe9c37193c32a95f10449385e329864f0e0621ca6fec6b32c013796af195ef1bfa03ac23783730b96194c2e686552bf657fc11986b91c36582cb0695d50f465804ac795932c0e38dc1cb8e1712961ec4137829f266e379423696092ae5583635c8ad10c9e1954b0680472be2092ab06c5cb0b76581c1ce8804ac1711dc70d560987ee234c8fb80eeac0f193c2e686550b7655a270dd5ef1c363562b02d593100957feaf195ef1ab257fc70dc2e11c3557feaf78d5908ee0b9c6e655fb9ab211bcafd95e89ab3356423b8d52abf72b44afd95ff2c071acc0a9960185565712affcad70b96194c2e686552bfa0e641ea846d2bf21eaaafdcad715a257ec18887aaabfb172c2dd8804abf71acc14f81532b8b011c12542a5854a5712afcc6190c360c2c20b55ef9bfa03ac237861b0c3257bcaf995f7ab0257d61788416abd30b9caf455f395a205343278655044608e430c85c90b96173430685bb03aa0e6c0b18181106e1e9c40282f700ea1ab430d86170b9216ec178833d01a600ac342848b09e61c22af7c46f0ca6193caf78872ab03172c32985cd0caa5602af7c46f068a2b42adad5b52bde373a6fecdfd1aba11c46ac4dfd9bfa56946fe95a6abe3028c1114dfd88de37f456855ef9a4e0a3c72255ed912a2332af5c6810e8d37f60a6846f0c9e173432a85bb05ce37f4af395e9073a55a2af4c2ed1bb5579e30c860d106e57826fec46f0c2e172c30685bb0f4e564c40282d51bfa11c46e895e71c015796af2952c9bfb185c3068dfd1b9e579ea9682a92bcb478c29955e39a8a56446d395ddabba11c46d455dd85aa5772af0c5cb0ca6193c2dd88730f522012aefc6530c9e1e9c43955dd85e2367aad1d5a31b5157063d2834a9a6f570469b82871bad570614495c0abb71b6413655d989fe2024a9c4d17abb2345c6e6828b1a45345e14882851a2d576670d8dcf050e)))) (q (q (ReplayFast.packedGroup 6 0x346c402815109de14ca599caf70c9e194c51488732c0a2a041a582fd029657cc1d04af794520bc457187a71c192ba61678e0695cb30e46bb4ae394520bc417f8a3115ba2a0417e82f70ca2371c6b982d71bb62b8c3d28dd50a7a370c6284ae3946228a41788dc705aa352417e8d7305fe2b7454082f70ca20d2c6ea853d1a363142540ca2905e20cec19e8a8115a2582256ece11059e3772540c33f06760aa42e585bb2c0a2012514ca291c7628c45728a290caa2a0419f834515c62ccc17982ef1afa37ac56e8c1501e22b22540ca3115ca2a0451486510c9e2ba472a8af70ea2335c599833d15de15f47274b3394622b94514865115c62ccc6284af795ca28a45188af715c6315c599c2ef15ba37aa57bc65119b2193c671833d15e6159c7274ae985ea380416b8e532ae25602572ca292b712b8e30d86191c021054b068ae185aa3572540ca81090228a46d4847d15012b7e6cf82d7059e32d256ec28104e609fc7288dd11bfa34a2540ca29146219443298cdd15ba2b7c17882f51afa3954614853d067a0d145408da895bf2b7451886530ca233743278ce715be2b841a28ce90aca381c16a8d6295c328c4329865119ba195461a8af715a2572a56fcadd14622b846148d7715be30e2570c6530ca233743278ce7068a052c67485651b612b7e329865119ba193c673833d15ee30a45714add946228a430d86190b92172c32985cd0b760bf41798e01082a0b3c16b82d5197637447298d5b084a583467582a92c292a0630b860d0296358c17682e71cbe57946ea4a2994622b74514865317b128a656e8c37086228c4328861b0c32195451482fb05f20bbc20a8d771c222b942218c2f0a7a381a514cadd086228c4328861b0c32195456f8c2f15c256546108413082a0d7417a82f3057e28a45998a81067a0d1460a8c3307ca1d447254a818caa193c1138caa945328c432a8a2b145217242e68ae903020e5c015807501224abc60a834b01be37b45404ae98b9a16ec0ea957f03a52b8621895bc95bf2b742188a310b9617341eb84450862194430d86190c9e565464d8c9f082a0bd41798ae119420d1456f80f115c7159c6bf4ae18c9e111464f86511cc6326a56ecc3708620d045708ae3195a56f46098443088a32445748adc982710c465695bd06860cec328865518760bd465b8c13184630943a88df11a12392a571cae1186e2b8c656c2ef187712046cf4ae3868210c432995bd195a30ec5718ae9890233da571cae9087e2b8a67bd5cb05e6367a61dc6510ca630ec65f4cad886256f4329865519ed2b86218861b0c32194c32a923f082a0bbc5708cad19ef32dc6134cad995a2b8430d86190862105417782f3247e0d0432984812b9632dc5714cad95c2186c30c8431082a0bbc91f86510ca632dc6564ae18c361864218841505de0bcc17a923f06860cec1a0865119ee11142408dbd15c231146d38d9b04fe09cc1408d151b3237f46da4ae1ab961d445704d0984fe09cc1408d3d1bba37f47334cf78ca2195467b8cb7184533de32a8cb72b6e309265bc4811957369c1d88d9a986f32ac240861b0c3210c415d8415186e0b3c16b82d5196b36646a2960f1b7132ae30d861908620aec20a85cb0b9a56541eb8a310c36186421882bb082a30dc17d82f918720fec5724c298ca2194c32a8c3519ba03c457b4ae58ca2194c3278655197630a465a8cb301e22b941a28e63196d30e616782d705aa35cc6c0960f1a7d30de21885cb0b9a0cec9a4959496230aa41254ad9872e104a561c2ef0dbd2a06af48d4905d235a2518ca312b462a04ac882f12c112a065408a312b2211bc1548ac32bce5854af04ac3950228c4ac8846f067e5812540ca312b22349c6ac846f15022b0caf38ad708de28c4ac88d591a4e2a04561961b2bce17342dd95b51b8651340e9839b2c4d2b0e30d86190f4e577c1a596152bba589468d4a81946256446938d5908de17342dd8a810292075c56187a72bbe564cb0a96272bba1ab41ae83a72c321d1c38d9608958728c4ac88d5908de579c5618ad7809a5842561cdb905d23662540ca312b22349c5498d5908de0dcc1a587a70f421ea4b1395e71bd20d7c1cd961705de52a40219216946311bc3278655044a356451881471c8a390409e96011502563c29e95ad1a2e5774b094a819c8a5694693846f2bf25754ac084012bfa0e6456c4a319c8a56946ac846f15022b5c561848b2bde051ca418e411462563caea8311056d2b667068dcf08ee373256bc46f0c9e195411286191a4e186c6ac80c5082e2a04722846f0c9e173432a85bb028e036c720822303aa25941cb93eb057228c43ce958e95872b0c6938a931ab211bc32785cd0caa16ecaf78147027a58a4015804b2ad12b0e693846f0c36193c2e6865506ba56340b54a938c36186452bc239046e105a518ce452b4a11bc56b8a310606386c15b4a31950239143a78ad70f56349c6ac861b0c32105c56c823906be28c401380c12c020c6c29e825104c24bc41a68e451ab219442e585bb100a0e6415c814714ae2a4c1df842b19552a4e328864f0caa2b0c61c8579186d295e32886530c9e2c44684857919ed28c669386190c36105c1ae834d0472391456c8d59146257bc0a3813d057258a46bd4a318ca219540108a31027a0472518c74f0ca2194c32a9601063614f41288a571526) (q (ReplayFast.packedGroup 6 0x357627f95529ab7161c24685f70fd617526acc80f2a713526929847108e640f26a2d11d0592451269fc341090534f62e988049a5334a41c58393217934de68a8a8b0e5e2a62694d167070e4362693c0a30e11346e3f395369a2b1cc43968a889a13156ca124cf7889e0c7a675c5e50c72493a674c48f091a043c2a74c9b99363abc141828f212507160e285d499c345f48a1877d22fd334e153824a99373bcc87a827521a925b67598c9b12da423c1438eb89997528c8e04cbbaa32545a65bc443196b20f40f9c5b503e532b611d82e92a21101e203862898731fdc61c4a87902e18a253eca870ab215ac53e4a87950e157c53d4cab8916123405285f509e532867ad8f75059a3d2a64dceb31da242ac13a90e29933122c246945e99230aa4aee4c498bd2167a61dc5f70b0e12343f78c398346175261bc0c50589245e081850b0a9d165631a89170b2930b62ba935c985318e42cf4c2584ba11641eb4c238b3612e2609c6f327dd1c76367871d0d292cce1978ae58e5a1e4256ec0a90e0e0ae2540c5fb0c123a22538c4b90a610a961df847b09de2a4438d82a50cfa29c4418886d0e8929c6152848b003211ec27795f7152200dc30c861b077e2a4c209835d018a18342dd83a7249e062caa680de854b11ec54895f7018a13bc15283bf1526120cab095ab060e097c01b86190c36104c1af835d0e3608dc5388a80854b11ec1df95f709de2a445498c13006e48fc06282a506e62b945998add18461d244188af69847373427795f70ca2193c288852d15c6388c3558041045623344909197093615846354b3390da0efa57bc42f074d2b9616d95f709de2a445498c1310da2b745728ddd2ae2375c3c58ae295cb2b743c18ae295bb194c32a8c491832111463a4a9195220b2416d8dc69527112c01b42a588f60a94ae34a7188f6186c30c80432af20c74062802b058a0d7420942a5877e11ecafb84ef054a345caaf844f2af255c491f803706390a9623d8a71054a557a538c47b1a2d13be27782db05d238ba277cdcd05c6376a1dfc47b09de57dc5728a71077e2a4c56e8af7184625ac0a395bb1a6e588c36a82c905b60b8c1af826d1b8e376c01082c125b92bde23d84ef0c9e195457b822512d52bde23d8a3109de57dc57283bf0c9e31543288c510b9216ec57185650abe315c6268c37014a559256ec47b146213bcafb8dcd059e37dc56e830b1c660c246bc8ae5077e194457b8c510a7a2b8a57bc47b09de37341678df715ba0c0cae34add88f628c427795f71b9a0b3c6fb80c515ca29c454983bf0c3618642098c1306ba30b456e8af7186e4abc68b4af78ca6195457b8c5a95bb11ec27795f71b9a0b3c6fb80c515b92bde60a844518812b7e02786b724112b7623d84ef15ba57dc0e08ade95cb11ec27795f715ee373416782e91bee2b947174af788f613bcafb82db05920b8c6e38ddb15cb00dc22c923e877f11ec277896b08f613bc53883bf15ba386c56fc5cd0b762b440eb4add8c9e1954113896a95030ae415786d504be1a5401586af00960e9a538c6530caa11b4aca8c12877f28c423d84ef18722b7c54082390ca2194c1ae8c2908020efc0158a7114f2309415c82af06222b743a8870314e90efe277847b186e028c518847b09de036c540834d055e09445718ae515ee0efc5994c378c9e195461b4c398c9e173432a85bb009602640ea8c37844625aa614ca8106be0d7456f823909de28c423d861b0c32304c20a80c5058230b40158c29013209841574c2d8ca6195453c8a2b088a2942614c02b0d2a012c04c83a70d5e0ae256fc4ef08f60234a194a8189de11ec56f8a8106060abc6118c25828e25aa611c4ef08f62b444b54c139ba20b6c70f4b338ca2193c64d8c9f0ab2326257bc6510c9e19546178c310ab230b2572c6510ca6193c6738cdd0ab2334a571d6211ba92b863b0875f0d2913be2778ae315c2386cb034ae189de0e5c5728adf8c3618642e585cd082e2b7c57b83d32b2a2b847004af78b96194c2e6865508da09741ea4adf8c32186c20b847b0b96194c2e6865515022b7c1ea846c95cb0e741cb84ef048608cc23d8ae516660b1438d8af69667172c30c87b90ca6173432a8027018a2bdc38d869504c20f5423695952bf63572572c2bf15c92bde30c860d106e385cafe4ae5872e186430d841315c613bc1848241046628c432786551c36088cb14817b13fa00aa571c4ef04de11ec1b98da314520b241718d9f1b7200dc1fb8da715c60e5c1ce8da515023704181830b06121ec46cd8dbd1ae203bc8fc957295c711ec6d18a3105c636e451482c91b3e03149078da71b5a00dc328860d0b76167c6d88ae307323694540830306160c2422c8d9b1b7a35c41d6853d19352b8e51895cd1b0a11ec6d182c91b3e28a41718db9006e194c1d18dc108020d5c2c78da919c2111464e4a818c3618642098a8095bf11ec30d86190ca6195420b8a8104ba11b2540c5cb0b9a0f4caca8de51c3d13be23d84ef0496013402880472c0e28a66d182e11a8913be35e86b32bf911ee56f834108f62a0451482f12bc613ba56fca2908fa28a41788a8115a213be6cf82d515bd11ee51482f109de11ecb0444ef950228a417f82fd05e20bdc5188add15c62b9457b834b2c0a2ccc574864f0ca214f466b8c5119b215dc2b88cc31996185c2e5860d0b76) (ReplayFast.packedGroup 6 0x153208ac115282959fe2e78074aceb09a418f53d9acea4f62b3ec6e9093659ee48d8972a7b3159c9ec567781e259dab3cc32f21254e1e28196730a6e1d3c9c35677a7b259d62d98546ace7140ca0b54e380fa04da2a2c8c123b224e44ad94e30a894a5634a91c9252907c60f893d90bfa24cc4ad9320a9cb23048ec893912b653929fec4c327f9598e2bb96629dd33ba4865827521dd4ace19e92b2ac4b0cf4b12567188ce3da41eb566f84ce3942b36c565179d59ae2b28cc2acd3141c484528b8b8e068494553e58b7e4f929cbc877272d599e3a88bce9d6f116475b53a5a316039a3e6c643014e496c25087cd09ea1bd49d286feaccb0cf4ada56638abe3362b30c6b723dd5576194955cacbf058cb2ec0510321564612e95909847014c611565b84c601d2b2ccbc508362e7a8ebd1d70105595e2498baaa3f315dc33051a5a34a4b6c2fe91f8acab243446d5653897e54f44ad893327bd5086a108912aca30144123564f92b225fab26c4591a913abe0bd8eae976f10e421e8bb6ac97066c21c81f6ac9317d40c18056ac8f0c04adb4c2b887a30aab22cbbb08362e52b21c7cd27e959062138b9cac7f09ecac24ef3811e06b4779563d847208dc20752bd8fbe4af2b1dcbbf0ab22ef2b1cc17117294ff608793fcac6f042443b56358202055ab19c2bf064158c635b86b5249d58be025818a927b24f446281f0ac5b1adc3a25629972656f45be56278d021d12b12d4b9029d588e3468744ac431ca465082d905ca43dab0ec4a10a6548ae04c814e80df01bc9154e898c623a22b0dc0630055586617e8150a6a72f1c9a98bb4ac2f300c5f2849317e13abe0f48eaea80350042995615813a06040e75397a72e00aaad1c41f178952fe192832b065a2b52254c51b2b4620a202bc4a9236e52fca6c8056a80b155ca025613a48e56dab08c5c30c51583625085e71212023c27956098be2199ab03c1d703a60f5c13395b2ac0b1a5439b96018a0a0b0439355fd8c621972afdc7632b6d57e61968ae4abe7107c5c855ef8852579aaf4c55b17f5579e20d8bc6abcb1e64a0d55c9888a57228ead1d50c51578e22c825d067e0c7aaf0d1b703a911763fb845d283512ce35b84b29c67130c71951c38152470a49bc7dd0f9e1a5244dc9371135577e1969092a3ab20748ea95d5882a143e392850ea44f1d3ca0d45e58bca489a484c48d121157364528136ab8f229409a55bd84ba465aa25c4c30bda512c8c155b98d6e1ab427855b78fee119c42655b584ba0abaad6c7650f5556ae2ba80d70e5e147aad1c4910f7633aa657c43d087232baacbc10704be0cf46e78037063556563ee87cf248d564e26686deab23116418f558f84ba0cf418b558d814e13e2ac3c391217d560630e8554aaff1b6415b557989f609b2ab4c2a715ad55961eb83cf0fe60dba9f4c05527d1558635a91fcaabb1cbc3ca555184820e9aaa3c05128d55456a8a83a0aa7319e433d8822aa67058c1b755298cfe1a343a355198e5e0cbc06b8f64a90b19eca4245218e360b1228ec51d0bf21482a8bc10704be0c6aa81c163082553c619d8482a9ab16fc2e083d2a98b1ecc41154bd81e21512a54c063015551f6a2f8dfd20fd51a682e945f9fa206cc74d43c584ce0f5a1e1c3c5078617522ddc5bb0c51513635a86b70b4950e69e88840a867131c27c54038ab2538275ec103280522fe45f8ebca84b032c18f5415823200aa9e9d3d30571502e26286de8a7716fc29d53d3a7a602b29fdc73101ae147a9f7c0eb0aa94fae4048192a78b130c48b537180ce02ba9aec7311a894756329881d23aa1052978c9a7125e18dc3989414a5bb08cc1cf527f8ad62bfa929ca81107948fe12183a6a42f18bca5852098d7a20da8fcd277296146fe13182b6992f16fc2e08c24985710e421a8c96984f565c6138c2aa30717b46994ffda3063ff42c79174a32f116499a49319262263a8bfd0ad059e440287acfad059e3ed286cc48d0b0e1752849c72f0f213da617d82f710993bce08382671c753ace17882ef07ad3abe1ae816a9ccf3da42c78f049cc7398c17282cb2231398e8a082d921f505ae0ce816a9cab429c17491409ca716fca054e51834201d2725c1071c8b131c9fd4e41847208d41ea4e3b898e01d2613c435184d38ce27c84f30d6247ba717c043015d2c2e2ba85710ab62c2a70fc5830c66253a70dca0b141e00aa708c9f513e600aa706c18527f119d63d786749c031d94a0b4df183464fda6f6c4670fee068c9a44deb874e0e7c3da8370944b045449d4a23944628940154a39947228ec0154de988be52926f2c10f2709377621b8433176d376e0d584650411375e33385bd0b82153c31282029ba318cca344c27886610dc6134dcf867a52f26e3c19b26e1370e21d958699eb33b467a4dc18aca551a6dec28d2ab936e61bd95328a0318b48df4489891214026adc6531ab5308e35d8c229b6b20249084dad854251326d4c19f2a05369e06295289b4b011ca784d9f88b650e26cdc5dd278935de0cf8d76985317946144d99873a51f22cec5e70b3936161af87f09b03068caa84d7f8ea2535441f4d7d8aa6154426594c49af719642bb89611af3262c3ca4d77841e49fa445c585111535ce2af84bf0a8535c62e885c12991267627f8637133935a60f38655102e190c3144d63841a067c0eb9235255d))) (q (ReplayFast.packedGroup 6 0x5b96b8b895a9177243cb7288bb24424e662d49398aedb068404991c0aed723449774cdd99ba32dc4ad543fa87e2132bb4c5c70b720752bb3c73d0d295d960d58963840a258c105576388960b12a26d44d0b4a497429685e7279558ae2c385890c3a187cb154fd5aec63f341c58fd4aec70e241ca9060aebb1a9cbae57618d6212e2bafc51309ae126abaec58f11da34c669887c4aeb71dec29e857eaeb31a04384502d87f20ff481655a98daa01c6039826d00e21752115d5a904555d5e06f90b58186080a7f9ccc70ac6335a1bfc01b002602ba1bec37f07220e4c1be8ff286ff5d5c1bf839521695d5e7ed83811fc15d560928f16aea7006c00980aaaa23544417682d71e555d460a4974f808613b20bac15b02e95d363d8835291cf03e445088e6ae97004c12557498d3e08aab96c3ad2e595d1e139822aa54306ac9508627041506f61f181bca53f178c94f57458bea2424015809309e54c3e222930eae87078c1015677823608a46ed55c781e259dcae35649814a17d431f84a111065924279817d1212036c9c0574182ea22bc24f417382b605cab9fc0270032038a57fc78b09ba2bfab9ec16103d95cee3a89716ae7318b43178beaae6f08cc11a82aeae6b1dd418e5733a972055ab98cbf10ab22feab97c21523a55c3e2b980d72e0e5416a828134935326a4b87572d9a5a22e4abd866d06a55cae2fb972983ae074c03180452a7d5c9e02397258d660932b91c58b0b0a0642a43c19f041e521a116c69d045a5c8624d891b11a55c362b39350935f5c344d751d588c6079c40e865323a95c7e03f856f000d5096a1282c4ae3b079c40e91a8a59317ac96440578bce015a8a9c723058942fe85f90b5070e454a85fc37506fa42fab8dcdaf1b6218a2b8cc7ef18495c5e49992211bad5c5638d871708295c4e033829d01615c4685190bb04fa422ab87d005200e0a4c807570d85b60ba41738f64935f26bc17182ed1e5926be85682e11e7126a64d48289135d26a64d49044ae1713eca1357098fce0ef29c3d1b501d60cdc9c357078c5e15cc32f4543930e263c499924d0cbe19842fc85a70a85182e324862f0c155bf60b08188a3071c1c0549182a9c715e4a7152a18fee21326ebc547047e16c49ce493d821a375c10a86110c2a153c2e882028a971d94b4745498ace59dc4ad96fd127907d60fb81f50b6616d430386090a924a842a557058d120dbab81c02f0d321464966c4db09353fe608f9693198e15ec6714fdd9ff20e4c7ee4d63a59a078c6b15701843237c2b79c43d197d584e0d187ef1c810c568da967306260c541eb52ed9032584a66ec1e1101e4bb43304cbfa4424764b794cb39966110c21a8cdc996732cc21e8cbeacef24cc8ec9676a88f0cc4a2354e5918253949dbc9390b4e151a49ec65f0cc217e449e53518c62197a99dc5671c974d444ad93b6895b1f542f484ac9c6f4cec71b4e45812a3912615c0a71c95309e6158c269baf08546eb54718bb251c20b5c1e902d55a362ec968ca7eb1fcc9fa4dd18bb63742943c5e3250d56be4f595aea9db1614a7652898c964a22b16d62d0a651c9e2828726adff1f4492d53cf87321ed43f044e58dc604dc27280eb097a16c49e78554addf18c42f0895f116e25744d388292d9e0e5496d4cb783c248848ec880f196d5ad621e875103e54e1e09a80d5270d52f60cd96b4a76f03c42b396ef0cc217f42fc85a703ea4edca5e55ffabfe104a49ec5ab12795bf62fe865e927b03c449e823eadf71facb7556f98fd65bde3b996eaa7b303c42b396ef0cbe10c44ad884d23b224cc3a793d8adc74a8cb7154678cc2197c2d585a928cd23be21e88eeadeb159c9a856f383ea07dc30485aeade315e4a9e56ef8ace197c9a8895aaddb1e8c29a496f8de2131427845458ace03c42ef896f097e256c2a2893313195bae230941aadd3159432f41f3a3b2488441f88410c1207cab73c6bd0fc15b9621e890f1226260c910924d28ea16ba6bdc6e31af55b8e4ad865eadc3304c15c56df8d665b76028824eadb7098415b56d9a4ee06eab6bc6b50fc15b561b183d2ada7207c4108c1323921fb440256d1891e122c29c56cf871620a2b66c70305713ee677e812d1f715b2e2c5858906d95b262e1854ead8f1dccb4756c587c211e2b61c8410b6235fab60c2bf01a55ae645988b723b2257cb5c56ad868a5ab2b5fc8b3037d59ae8da83012ce5598eb359663199159ae2bb966aad7b17cc40256a980f65aa2b5dd24d11865ae6a5885fd25fd5ade2f08197088a1f9ca278a810bfa1042b5ac7e708215ace3f78703192e2012b58c5e924bd5abe38084f4ad5b52e40a95413a82626da8e3c081238d5aae7108628ad530f940df53519266476407881f703ea16cc9a856a7832e07dab52c5d107ad5a8e05487050bea528c0ea43d98b820f62b50c50701a51f769d087cf0d2a1f749d054498b0e5122b4fc1c9056d5a762be8660ad372bacb4cc56719855a4eb498aeb0afa3322b4bc2cf1c095a562bc855f15dd32e62108cb8ad2715e42bb8af282d70d8c0b5569184ce465a96ec23925b95a3e0879688915f22bc48f568d8c5a1642b45c58b0b120dc2b08c5032c221552728c25f1ca15a262818550a577194495d44af895e167ab43c5031c014cf62bc807d26795a1607893daad07220c914925aad03120415c54158a4e) (q (ReplayFast.packedGroup 6 0x405c02d89688dd7414c80191e30dd6405c14d92908dd71a84829900323c609bc0ba84d100b61bac7e480310366022444b895705c6409c15491dd206522ae0ad972c8dd71a84829900323c609bc02a86bf049e05d4268839720520b8c1d69027055240cc3639563264905d6829900324323a3c948892304de0aa414d9033202e40ac34c86c70dd640bc35f80550972093c2c6837302ea40e445583972052209c1d687c52af625d669689909157015435f824f02ea12e4b58875c82eb0dcc02a86bf0972163461183991f9240a401881b302b605d4b9688aa8dd74a44829900312460aa4819829b202e1b1c90c8e8f00b640ac137803509b625d41b986eb207236641cc89979f9240a40d9815b12d30224b9688908dd70dcc26d8699104e5e143758fc912e60e5c4b49599205125d6394905320064864948892304de0aa481986990536405c3638e8f09b600d402d902b017640e41c588270dd6320c4b8897510ca34b444a8c79264a0f8c0444923a0a6400c394892320665774c014923a4323a3c829900323c640bc01a86a325221ca426d89971b3240e4c01902b104e0a5c4918c6310ca21841a54997a4323a3c829900323c640bc26d80350e523f243e09802923f18fca6d47c1a3c640bc351804d15ae091c81c83730b1e23b448f89970f81486690c929185c6409a90cd0532006011c39482a7300605241bf80de915f481c01f858f115d414e394981a876b017c1da42a385464a42491c11f027e3e5481880592aae5d7a1aac0c1243102eea808d990d7a51eca1b826f005a015402397fb2ffa605cbc3829b124640d47e89073301241fca349023045e02ec24386c700b602244488d2d06aa55ec0ad83a909b2414a491c2d91f9240bc819902b202e136cb8181b300b6248c44b8088aff709bc78097fb1e463c74737978705361a8c7908f131e32136c363805b0366022444988971236255c24d872f0dd1600ec018f1505ae3c8ac0ed00305ae4042c0dc2e9059e40d21ffc7a507fd606636383b4a663604c9989802b02f3a6c16c8e8ea6634cc4c0086b919a60b547474cd3808e334a998d33130256056363957ab0270b541739002a6630b5499858118d121f82c02c6eb29320222998d33127d240bcc0a90390d4e600c35c9801300a6044028954704960e5c137829b055240a480b90330d8e0eb426d9812b023601403b8fc9039e6042c0ac0771b323f240e798113009603ec078beab02755ecab1d5630dd560460d98b2501ae2a7ac07c0d7156d4cc6c00933130066036418980aa66301dcc00980326624924c05c7a70e914cc62f486b900a2551c12582a9100a1e9c2e78749106a13e49985809a0fe136c839580785aa40cac02c2d52055600e17682d520696006072980105c20b2478a580181ca409c16a8f16915f22bc0bc57ff89a202b23e1c58f007e056c3d883850f855ff6bfe82e505b2409abfed0350596411abfdcf171e460b3478a57f98146468ab62c3312d895fde08b8978afeb478c2d157f38fde4d22612c1a3184945de21e81f29ddb3bb426d91769baf23144dc88c1127203c43a88dd6917b26c445e880f0b5e251abf8c43d03e64b4a2dac5b52fdf16a40df54db80aa536abf6c10b1bb55fae1148225033e4e3abf4c3470146053abf3c80f107d4fee27f93faadcb5b94a214e198c5a18c46454e159c3238541d68de2a73b4e746b957e589865f8e2f984f2afc3084c241539388164e4a02bc18700ad5f7e2f4924eafbb1f64b5857db815a096abecc63b0a655f5e38397b6afab1fac91157cd832a5f3292ed2c324b95f4e3208628afa3079c0cf820d04095f3e0cf97cd88be4e3ab08c6432c215f2e2fb8d62af9302740ea52c98fb24b22be3c40f082a07a4aa557c588625532be1c6d10e115f06a82865eaf7f042c6f457bd83c23a22985c5f3261548f60ce923cac1b5ee4312861511065874b2481612dfa036cb0692c2af77173c27957b98c4a185425280dd0a655ede2f984f8af6b08e411a83cea59b1a7496657b383ce20742318414af6317242de85d10b861b4415697af89d61c22774d7af211a0a0c77457af84760a3c77443b5876a095a742cfc11d0a136c7df4ec3a22a136c76157ad89b64312bd5c63f094214c2bd4c46b0236213431186270aaa174410557a781524702bd2c19d02f648f2bd1c1170612527abd0cd5b14f15dee1ab8449266a5dec2074d2fa3c21c6c69782c4af3f0ae415b824104be4e5abcec239046e1062bcdc58906dd581e28d877909bd56ce0d19606a97f019cad9484b90960c6a4e7c32b139d315ea5f979b18ae0cbc564579b864e0ca457957999e2e048474840859246225c0424c398ca630e2b13c6772c4d4a2e0ce928aaf2f116c90f4df18be2086c6f857958bd212e2bc9c10d2a755e462ed8594af1f0794101578d81ca190c8c5578b802a0dc2ac3c44d08a20dc27eecfdd072a561a859c39321655e261c090beaf0f0aa49415305841a4c12a07c69523921f2c1af940eaf0b00c434d84db0b1e1274b3d86eaaf071d442b48809185a261cbc0c93324424ce42d8883aaeff1fbc1e943d18bc20f42bbec1a307a55dee1778482aef311241ab9335081e09a4160924528795dde08d94c2aeeb15c432f5773a46e4c6c0228190aee31124a78572bae5608228d4c1e7103a1fac8d4576fa6ea1a5290ec7ef2439) (ReplayFast.packedGroup 6 0x41324e3c9c730b1288e2af85651402326450a49cd883a27f24e3c41d13fa271c52888390d161a14436877513861a1401089cd13d2084cc20834102160c7cc14826c939b006401480270042114c2278a22938f271c4e684410fce17844079857140e5f14a578a3590da28524e6ca511072615c1fb868b004e1a144e68a3508a6042c1a082c510da5cd2528c9c7279a23144dc9857140e5f14221886d2472612454a49c793aa10fe54d89c3087e615c4e38a071422216c5288a20952f32b4a884a7384da0c5a52ed0bf21660e2c85f4a59815e075a21fc41d140e615c4e38a9b139610fc515819f2f4229cc528c5672f8a28fea0992ee887f29cc2b3843f1c95271e54d85f730ae107450380270042271c4e58a51187660fc515811d044a572a4e3ca9b30ae28fc2278431140e00640148027004229644e385672dd128fe4368a0730ae2a6c51f8a9714b2271c2b380190d1600a4013868500422eccc2e8a2310b6083c52e877518731d4483d4a9783465fca51fc86d153617dcc2b83f7140e161c2468a3f152a273452c8569187260fcc2d8a97146a10c40fa4a3f953617dc1fb8a07003200a40138021309a616c5d98a3f138e15a419a985d1446216c107819f27c2082452e807701d61d44b8b95ccb0bb392c221885b14b9616e00c868f005219f40d18c3b0fde0f4c1b7824b054961362188a07003200a40138021089e2ecc4e385692dd3392c2298a22953710741fb89fd2dd22a6cc26985b10da113c5d9585b843221b42fb868f00521a1433e8bb303461fbc91b83d325620dbc1cd8709100961362fb970110da2eca54dc41d13fa086469f96e9083a27f4c26886d08aa2a6ac26c431309a615c50397c530b528e624580190052009c0108a33278628e2c2dccab30b6177c500585b8fce203c500855f03256136c2b841d13fa5ba44368a94af8b613450856e9940e5f144ad985b0aca5ba4a21985eb0b76174c2b985b152d5ba6be2895b2dd2281ac2ed7c512b6615c503841d13fa086450885652886617c32c985d30c2068c9588a00b0c332ac529585f8c62611ac2ed2ef0aca510c3a886930cb24f4427f8a0f140a5924500585b883a216c4fe57c5940e10744fe97c530b16136318984caf8b4884be29848b0b310744fe885b1441615e20e985590de27f2c29c21513116146502955513855fe610697f8b09f10dcc24584d8c5a611ac25c19f1ab54bf625f855f25fa06fc270869d07da2542c24c80f0ea220fac23c48b003200a401380211c364f0c50e5845891600640148c2919d6610e3ec8188b03b205ca2450d98bd21fbc86c57fb8fb25feaa24c65503ce5122bfdc5eb2ff55c9e1559726b037606cc0e584184265fb2c1fc7ef0caa06ac86c583d8c3e18642ea52fd8bbe4bf2a82c0dd013605623add5050cb51d663ac866b0eb560ee320924e91d3243447449238e1a248ac1cc90724a9267625f849313394f3e35e93ceb06f01441255835830a220ac19d8071e4160c60918e6ea56f061495b582fabfa16a49b0582d9e823d6c1398f2c92974b7c4a5548b8426195408597bf291a522c1a0982d0c4207942e085d300e21a0436c82c5063960b6109810b2f7e52341a08317063e07949a0582b808e02c2c14c34709055fe60cf97f8b04f190c95d58258ea25e02b72c5650ea25b92930c2030c4a4982c11c2152f7d4b4e19b843b2d524b4ac10c11b26d5607eabd821eb02f09cc89858098c4a14c2bfec7f306ca0f4abfdc1850b455d36224954cae5b5dec22481a32ee60d8cbbf56718fee59c2921c35724864cd2b85c1852fb95c0e0cf820d24d950ee0cd943b2e115b0e21d92a307c64b4ab3dc5692cf517963ec85e4ad53488449987510ad25b0ab3dc43d03e9375e085820283eb1d446eb80f103e94a6e0f3929b08c6174cb8e8206ab33046c6f4557b83561fbc9d3556387d205c496d52858bc64a12a6cd4d928f5555e11a8233056125ee4bd970a871b0e347c455138b16525a4d6c6431359539e810828d20014fde9fb912f21ce09c485c53f7a7ee42a413c908ca7ef09cc14290e0a7df37f400352f58a124fba777ceef0639106616084189623544c1b883a7002a2c42966c0a525625db40e7819d29cd4a4601a92cca43708649fb5219a1d20a2486f51ed81024bd28eec2872001414e03d95cc990717840cc96a88f2f1ab43cb874498f3017c8ed80f711422362372c69d09aa1dfc24d967b0dc9318e38a879b26ed265e38a879b0e8d25a6027921a91cf02fc29e88e705790ed636382810769248e3bd86cd0a7a03e43ab890d1145021602c80350d46135cbaf8129010923b600a836e8f8317ac92746eb8506406a0bac14901c902ee02181492839001616b902b0e52414c801817509a21bac81786a3017623b481c9803009a57741c588270496091c81986770f823f241cb90290f621efc4c889991a5a22e449091ed202e248c24d8005006a5d3474783a92b85248e375902f0a2640c23e0c03f0f8123b635e824b009a600a05dc6eb205e05d4268905320061ca413782e3204e0a9c14d8e8f202e00d402d88ed017636641cc8373132d23b6829900305c6409c37582a7265205d244bc03f11d91bae82990030d7e1bac7478cd325211bae81590532006015435f824f06e6478c137817509a21bac81c8d9907323f24814803103660b8c0ad90270536))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4345867d0e86151c4e487eb103a288c7e18a27146e2a2431793d8944f159c5138e4b0a9210c49134a27945e1cac51d4a238ace03c45178a37147628acb7583370e9e150c61649c98cae21ca4dfc021004e047450389c310ca216c4df80f1145e28dc51e83af147526fe33e868b0e86159c69b8fc28a8f19f4345874314c629a45138a6701e21cac7e140e183e2270c5038a231392038443688650ace2a745458a990ea2150cb3c40e181c227f22a2c0eb08be10febf58de881c307c44e48547140e270c2b386570916006434580270d0a10fc9e1973901c215144df87751442197c4ad8a4b1512295421d96a89497159c22f80d71f0e3de43a8843b176526fe430843f83e2270c4e485471446281c2b38657090a2a744df8a8b09fe18bc32f895b12ba259c4999221125e24544398777087e296c3f3843b24222104b62880b101a1d54525845f0e0645b4520c9510d3a1a6428d49c98a8e288c50389c30ace122c246885b0fd6215c427984b24c62a6453b8a8b13ca1d3c19b85e1217e150c3c98a830dc217cc2784547944603a45348861140e270c2b380e909160064246802114ce151c4e48a6112c217cc27984f113161b8438380ab1482612c19a92cf14d5288e0748a07091600642468021144630e45318a670a8e0ebc5308a6b0be613cc278984b0e0e02aa61cc8250cfa1a2c5118743140e270c2b38c391a2a41e261ccc39144618c450389c30ace006434580270d0a32ac42d877501c2356c54489e1151a4c843a8895b2e2e3e1c2408123228d356e50a83af144132ae61c8657045130e64128a230cae612c6bb8872944721b450389c30c62159c32f895d125e288c9fd8a6e9447209450380e9138627e4318856710ae197c4ad8933087e2574497922127f6288a52fc5f309ed288e5468db514a910fe32a8a071386159c00c868f0cfa0084c1f979724ce30ec2f485f30fc203ac05696b304b610fc4f08d5d13bd151632a8ee5187608a21d7c62f2bb107c60f88a23138507c6511865703e20ebc2a28c391442288c2a28657075e297c112886d140e15243a88a149873216c1124a7f90da28aa532c7e719551516503854501e2297e1d789e88a8b00845118027075e047450385671f390ebe7278a23140e49ac2fb984b091e161c6b48d77307e159c32b97c50cbe256c4999221075e2a7453b8a5b08764844b54860515323264541845f2aa603acbf543afb09628846bb85670cae5f1432f895b244217dcc1f880913da48444fe41f193aa15145118019004202b40f88a070ace0ebcabd843f04b50ebe2f08a070ace195cbe2865b12be22dc4ad80192b9a288c01080ad0c9227b40cc8a5f0b06280425f807d253e25341d78ed694bf4a3453f49ed803200a401380211c2115160f885f3307e326424785871c9e35a42f08a070ace195c24580190052123401380212f8a196c4ad895f244222dc50a8a1d1c22066464189ed0e0e13dc03b81bf07c627f442d8a210ea21f9c9d941f19c9e288c32b8a07003200a40138021023a5f14ae682210316151464c89e90bc2159c32b97c50cb6256c24580190052009c01080f103e25bd47cd8f910e9e10c470d8a150b1e1d447d18a210ff6506a2a2c9e9032e15145004a4f8ea21f9c41d49c98916510c53293c326a229a22a3c0e914ce281c4e493db13b6151c4ad96f08a8f12fc2b38933149e151caa98751187217e45358a5f1ab64e72527d221126617dc07580f1144e612cc1f948714d6293c51a8a5ea7b713444e48567003200840d8807d2fb5393e07489f89ab7393c4ad80f10a8a5bcc0ca8d5b14d5393e2b3848b2e1a393a9ced84b144d288e0748a2313f1393ea218a692786299261cc751187132ae3a8939c9873216c5354a35887635fa511ca072b9632acb038a351876288c5108c3913fa10f422c8e4e987330ec30681a30bee047c24580190052009c33e844904325064b80921d2ee656bc1268341249e1ffcaaf4a35a95e572c32b8c390446581cbe28cab140e288c32f895b12c24764499898b06824f6c51a56e99b3627c29edca21140e006434586850cfa1ddc3a893db0eea03acac889ed04960ca48578793051a44d261cd5cb1956281c34586852dd21dd45118a2118722852b74c86d13fa0d14b26560b8dc64b8a655d5cb0cae281c00c8029004e0084be296071446288470884450fce582c40481930bbe32aab05c6572f8a582cc235607a95e27a2afcc74f2bf157362458019005217a431f924f3086312631f8c48ab971facb75874f10b6215c4278a071446150c4fe8a1d2bf22852a57d4af2f7d32ae50085e119562752a88c5432bf153963dd88050dc21cb43c654af842627f424785871ad252262158a1c83e3065c078856729ca07c2a0fc44f2a9936a622b8da8a8271574a0f5103a2060b6c85052a1a1fa0b6c84d50b3841a067c85950bfa9ba4f8ca0250b388d65222614c5652886257c97b895d125e18b42ef84bf09fe124cb03965295370834bf64a3f842a1d324e6cc291b3233aa4e3c469254103a620e80e913f910fe03e807b148903a642d80e9139a219450e40e995362884318923913d210fc4ea8a9b0c62281c4e38a210ace00640148027004228fc7088a9b140e271c2b3843f139a047c00c8021307e11440d585f32efe02b4500807d01d12a6ec2b8a10952b1f6492d4a51a05a) (q (ReplayFast.packedGroup 6 0x42ec141908a895f18fc2574845908a2204854827d2195220613b82712285211687790e1051242323f2c77b17651d563aa87e5234e0a4c1488eb88fcb1d5475a90df052a43a23aac7550fca09ec13e8eda8fcb1d54764828322611d5613c828104fe3b423a9c7550ea65c4413c828121551d563aa9219050a0a348714755a1164224149908e8ea709c413b98168d0b19e4c08465b8ab22c32324cf091e1e0dec78345b3a10216cc3be878120fd16ce82387792089169e2d186448b3f17d404f81d08a8f06acab245438e9a18ec9608a7089831dccbd4449581464fb2242c46b0ee6046cbd48845287d0ef63b9819f08d6046cbd4820b0b9e4d7a0fbc5652a2107d62e797b683e317dc10793e082df064401581a1130903de225954c81e3493c1ce859e81d30e5c1cc85a481c31904c0e407980f227a424a80e901c22882074c1f10982281cb3d89c3140e10f40f880f10c9e30ec07480f7087a27e44ea92ff03b65224327848f0b0e18f454340f78ea217bc245848f091a230446289391372524441f85b1101235fc2ad856110c62a2c54189890c76549c27940f181e227d207ac56903e903c60f8885903e203c44318a1c81e3288421c819b1b6a26dc46180f5104a07c4503868b0d0a19f40fb80f130a2270c288886b04361d0c50a87750ea20ef207acdb5137224544db88c3136622dc21c819b03e2281c24280190052009c01089d5137661141f192ff1c3607dca1d84790c06077c2ee80f101ea4a240de81bf097e09ec0b7407980f203dc5084541800a411a07bc4c10a8217bcc1f849501ee03a4503868b0d0a1ddc42c87751442270c3a882110ad2150c4ed89d90876117c8b845438a7e27d22a0c49501ee150442c8a208a8303a44fc88391386218c2f7983f140e1a2c342926b09821ddc3ba854114b614fc4f24541866e006401097830a824b040568751066e15a424590751d3a150c4ec89df0876136cb5492e48a8701f429f8a528a83278452a853f87c64b4a260c86b14291256c2a81f0877b1cac84141f180f2284207bc0e901ee5efc4fc40f780f2085450840f38bde614a070c07910b2284203cc1f101c201e407980f710ae28820c9c8b7037903de5028e4f140e156431784ff03de047c32b8a210fd6213c931881d0e9e512469b96530a86191432f858d12b62574499892f292a4f7c28d851f098202e401d80f7113e247424e869d0f1a2852079c0e913f207c40708079140a281c2ac862f09fe125429f87e728721f9c24a85590c5e047c3a88193077a03ccbdf4193892a15042ef84bf0ab218bc324865b0326256c4af86011266357449580eb2f991506b8189e31932277a1dec7e70c9217840cc83e30cb6064c8c6895b12be259c30092a9116e24544a683bd037a11e425f84c12c7e00c413d88808a7f4cbc4fa4495a65e5efc4fa843b01e7084c4fe407983e2281407489f903e2038403c8a15092a1fac50385590916123442d884f2dd61d3c079872b0a8217dcb2985430a7e29b43c680a52761150639585590c5e122c246865f2ca6150c4ad895f0f221e3449988b70dc24f7c2d985a70a7e277453685f309ee01dc05381bf0526290a29fc5592a2103ce3f596eb0e9e216c2ac80f314ed125624a8a1489bf0cf4ac844958d161a143ba8a07092a137c2ac872f2301137e33e868b0e8d12565038751144103ce2a195de80f301e453f8861085628ea03cca0701d207c40708c9914fa151c4df886d13f2215c03c8a2103e2326453e80f314f6294c31796e281e7326453e953d12b64a8c4f6407990ae32643bb89d70bc2065c5178079092a19844ad80f32de512565468a85280612fc4ad91d912662634079c0eb2bc501e60cb8079151a2a14526862f01020fb48c64079832e178424287550ea610f4540866113065aecb5c895b12ba257c4db96f311de24bc97b925301ea03cc2a0853f0bfa07743f28a37148e29144de8a4125fa01e4442849509bd28de1f6832508f128be0cb85e10362006433e802114da29bc25f862f2806256c4af91d912664bdc1a2898d01d6578c52180b104960204971918d14570a4c1468ea293af326400c867d13ae29b453789dd0bbe30ec0d194032e32257c1a2845914864bdc90e824d1a2e557c4f3c0770dc24b8a4ebc857193228ac4ef89e72a7a10f44ad8cbf068a1164075959113ae0c9489c4a2b98760d1422c95a4937f326442b8a2f10da28ac53d8a8514da18bc4df865e9457594c5158a2714dd28be64c8a2e8a8f326453e8a070e9e151c517ca2f2ca628b22a3cc990a8e29ec3a78a7d145628dc513d53d137f45dc4ad4547993229f4503874f1932594c50040e183e2281c01380211386038408e8547137e159c5138a3b10ae2a744368a77087a392a513ca27145618c42b3935112ba24bc9fd4a2b90ae2a32513c631144e159c515935112ba24bc9fd85671c9610f451bc86d14dd28ae345867d145e5cfc3a5873101ae3bfa513c0f1147621b42158a2a944718bc27f93d12f0220ec4ad85a90cb526fe4308547940e270c2b3848b091a26fc2a38825144603c45178a37145628e442783371852510c51e8a2d12c21d442f984f113165102511c547137e195c0108027023a281c4e185670d161a14513884f0eea3f143a88a3d14462a32513c657146e2a24511c2252825151e4df8021004e047450389c30ace) (ReplayFast.packedGroup 6 0x377c6fd8e0900b61b1c1638e0309b623044488d2d04b20ea41d684d91bf10b1e02d80331b8a36646c480310b0a1eb499f84d106e60e6446082c71bf10b360198dc50b8a16e470982cd06ee1046154880486ef00cc6e280510b8a16e412586b310090b366fd83511a3a362401880331b8a16142e385b903660754166826f05360aa46ef8e0900b61b1c34d97851c061eb42689804859b0d4468e81b300663714119861f0c3a16142e185c523c6380c2c78b3b04fe0a5c6ef8e090d660be436a82fb1ed20b34707855516ba2d643a88b5686a300cc6e285c50b72334c6fe83398d7a2012169c4d101650b363d2879f2c550b2e36782ca845f183c2dc814b0ccd08b626d822c806737ec019822e859716242c386ad286100ce01984811b3900ce0198ddf05ee37fc23886210c3e10542e382f9041635d42e1861d05f6155470785c51ed216242c582cb06e209741668c15185e30d414687511c121ea461942cd996614f470242cb9bfe11c42e285c71bf20f4c1fc83ab1919057626e8e04817b01640938086807317142dc880480670e1c0ae82730b0a02f4466889500661aac35286a90d3e380c7058e131c122b7caa18d4d1a3a00e402d82cb010e020c26881b318463622019c15d00660bf41174033806608be16d8df4806709cc05e80331c0601046ba822b1c1e0bfc0ae4033806608ba165c121025a35d417e8df48067233c4ab88cd112a09cc2c2804f1c0a0b2c70495432ec23474268803300b6022446081b1010a3622165c58515be382c36387850dcd02f605e8585059505762c2815d05971aac3528e031c162b7c117c2e71a9905760ae88d3119217142e3825107ae08bc05ed747005a00cc01e8d1d1b1202f46ce415d8b8a171c12883d7045e37fc1d882730b0a057445c88c705964c9412c8e090cd25d1c02080331c06550c68e42cb84e61614000805b2e8e5d2468e86ab1c12550c701422f86e60ddcb658df882bb37fc1d885c50b8e09441eb82730c42187c2c4858b070e10541b88df911620fe4336835081f7010c2c3858b0182586a05ec5850b1607240c540b7816e376416b8dc4816f0ba41678e0a810b16142c5962e80c334640d98d86801f16e42dd40038f461e743d48a770006003c7b2914d228a3eec05c81250a7a01848a089af1bfa478c769826f053e016411790e480c31ea43ce87a314ee000c00784912dda01846fe89ae80c33d948a285151f76453429e812502a63b4c58184d7239e2be2007c0030f52003c1768f60801f000c3d487a314ee003c1768efa801f000c3d4879d0f461ddc00782ed1ecd003e042800f1e820c0c7a482d31e5a1acc6fe829f23c6092c73a8f5f005a017609480bc801f14f438686e108620b64175851701720494030889f113a228c05b89590912250c48689b1136616042bf83390eae1d6497b86470cd219bc33886cb0d921ccc318880901f624ac4a7805d02ba003c01d802f09c503ee6f083031be5018609280b90a2e14f407c80fb00020164030805d05960b34208897e859b145c38687570eb21b241668339127e104643a80d8867316042ef857e859b19342db887d118a26dc9cd42cb9b9237f468f40b78e1a22744518959121a1d5c3ac86690d924d8439940858a7a1c3436680b70eae260448e808501fb0494491408584de26bc3598dfd23c6092c73a8f5f005a1a8a001c7a90f3a1e8c53b8777010a0c0c17082e3000502f62898940816f1b34ab996550ead000e2188f851f1a3d1c77f812b0a7a017c36689af1bfa39f413d963f11a6236446d8d2d23ee2254450890d11d603f407c87590eae0ce405b8003017a1c2c339871101060b140cb83f7080210447b687e7084e0d42163c8ab112108beab988d9114203e2042c7a90f3a1e8c53b831b058e1b543598dfd053e054c8f1824b2dda0044016805104da0f04537808505ca0b2c731911d1d8e3ed428a812b05222b32042ca7d052229ec0d9822f059a3be47a880851e9d08be7c28f551f023bfc7b6812b045e02fc243805902b6475a53dc2e31e1929de1848a7194e229dc53d4a7d9ce60b3473e4a7b85c60b247aa4a7785c229c653882ed05ae3d22538cf6505aa4402537d62119420b2c88642c7858e0b7417282cb213d0b1e5378f39058e3d52537c2cd05be3caa535c5dd0b29146628c8e5694d3145c72d4a678af215f46784a638bb64ab2530ca610aea15c457e4a6195f215f467748d188f2234441f4a5daf12297252dcfdd07120e1c1c58fe08813234c8fb8350880f1024203492380be248a4a0c6a309ae24744a0975a924702e44914a5590e6242e3ff88368fe71fcc4854a5382c6062a526ce671ebd292e0f3942e948f136c7754a4589b6127245dc43d1175290e01f975c948304cc57f4a3b88c65c7251cc21329bd08b601a822c945f10d466e4a078bc64cf23e1c6a70f8527d60488e5093db0864bf446a38d465d7a3cbc7150f2d225e353889693cb011cb8949bb903e26ea4f1cce900f1143e068850e895b18fc25647dd8c861f724f0c6432741277e2b4968493bb15d4b3c49db8bc246924ecc5df23f1275e2f092da937f029ca6449bd811a4aca4ddc7f32c8526e63fc8eb6931b18fcb0e4985887a57224c1c26907ad23be021941c9187207c9fa48c183660222006c6a70b1e479c0069740910b013c56f852d298250a2440c23d1d4a))) (q (ReplayFast.packedGroup 6 0x231456a8571159923162be857318cd230602895330cf6093245cca51205a0fec81448ad8432025c0e748ab86ae099c1e748a386be1ee2450c63f2fbd0a1e143828b052242aa143d131050e42ea44fc5ef0ccd2276107819f2e564c7244bcb6116f2225c5bd81e110b649cc5c6489796f6107c5be48878c7e508a43ec4b70b4521ee312861501ba0434299804902a103b6076889c90eb029c99447bfa7da073c0cf82248f5f1dec3c190468eb3063452983a08e23462c21746e7835611949ff46dba586220a364c46314951aa6354812b026639fa354ce9102523e5a096d0431d2e04b478f42d18d72334c16842c78baa0b1c354408381061b6cac242c78d9217542c28143058e0b463d691e3055213e2163c1451b2e0b4417982c68d9305142ea86c91b5d1b2e33b95ea8d9317541a286a9027e18743078533028613cc0a286671a2636ac26b851519e233bc0878cec8d5304fc0a28d428d4b1f1c3dc46a38c8614da1b0c3610f711a7e2f485d48d3720246e346758d660aa438446738c8614ca338c3e5176519b652d953314b9161e11a8237063115fe009938c89c715fc271881d0cda216c2c3466f8aee471a336c57f103a19362128b908b77020498645b788462d9a2c3c4231771160612e8b768aff2044271885b17ad02be00a80ae89c720442718ba1103a138caf941d1a55e0742271c42909c5146602897248a2f58b43a444e3903a2044af344898356042c105448786622af21fcc58b2f350fd622f93fe86ef0e2c1c488f081df03bc28c8e5c86a70d4c3be87891cc10d4e73487831cb90b366228c6f088a305a118cd951cd6163c72d4179875a2eca0b9c2370b12161c38d86b90d29057638a86b510621d120adc5c5100903ee2c285c30b725984259804909f103be28a8a688067056c07784250066371416680fb073a384c2bf858507f22b7c70186a7090e0e5c6fc87b104620dcc11985890b0e17142dc880518261efc14f82cb0e1626446ef8e0f0d9a25520adc0331b8a0b3407d839d06ed03be0ad80331b8a0b3407d839d1c260e5c6fc87b11bf6187c310841706e60b1c6fa82330b8a171c307815d1bfa0a7c99b8d1d1bbe0eb40778c950f5e20dc46b82cb2c7e383a0aec26f058e37d40198dc5059a03ec6fd8477073a384c1cb8df90f6215fc02683730b0a162c704869b0f7e21ec482922e82b700cc6e282cd01f60e742e285b9100a00cc6e282cd01f60e74709857f0b0a209c7058adf1c061a9c24386b92c1e20941cb8df90f6208c46fd837304660a7c16587a31bbe383c3a280ef0d9a1c2c33a40fb858e37d428b817902b600cc6e282cd084a3624310861f0b8e16e46fd80fb1c1237f468e81d5036605cc1fa8b4681f715fc2c282c71bea056c1718e0b15be170c2dc86e102ba13c41a9826f058e37d40198dc5046615fc07d8d75053a377cab588d3123616141718e0b15be380c24484d51c0912262bf8585058e37d40ad80331b8a0b341718e0b15be380c0bc84251b12188430f8cb1112e0fd620b83991c2505763708dfb1b12171c2dc8d1d03aa138c0d9815d16950d4e0bc815b006637142bf82c71bea583c70588271c2637ec3ff8e0905262df20bcc2c71bea12242bf80331b8a583c0ad82cd058e37d42e285c71bf611dc0bc83991bf20d4c14e8ddf07aa0eb44188ca286a736240bc815b058e37d46fd84770b8e16e468e81d5036620c45a74179858e37d46fd84770afe161456f8e0300663714b07815b1b12171c2dc8e1306a6163c3538b4d0b0207520adcd89006637142bf82cd0b0a171c2dc815b0732384c0bc835307ea380c2c786a707f2583c2c081d510ca2d6a2c0c26f0afe0b341b980331b8a08cc07d8dfd053a35d47048ddf2ad625d43e243f9858e12246fa43f58afe0b1c6fa858515be12221a9cdfb0b0a17142dc81b31a3a0d4c701954310090d4e70982c71bea00cc6e282330afe06cc68e80fb1aea36740a385850b1e2adc0958e0482f3384c6fd846f0afe00cc6e285c50b72209c705960f02e606cc68e82ab100905ce2bf80331b8a209c705858515be380c2c7803f2c1e09bc166837302f2221c48183f482b736246fc858102b609bc6fd857f059a0dcc0198dc5046606cc68e8d9d01f60a741558d751bbe38241d6956b11a647dc1fc83b282b716041378d891bf2056c6fd846f059a0dcc2db8ddf075a0fbc47d88fd1a5a22e4456835302e619b400082588b6f16040198dc50b8e16e414e829f1a3a07542718e0902ba2c8a2c0c0331b8a0b341d186bd2b7e15fa1fcc3f908fe37fa2bfc2c71bea0b846a6451788ee37ea166c0331b8a16142c5965d0b16162430f8621059a105c1b6841508920b1c6fa8dfb08ee36241c48b9286a316142c585c70b7206440ea42cd8b12162c1b782cd1bf637e40198dc50b8a171c1ba83d506a23474023829d048d138e2e185b909f112261718e0a859b16242c5836f1bf200cc6e282cd1a3a011c123829d1bbe37ec1d68375171d0b362c4858b06de37e4166835180ee00cc6e285c70b7237ec1a88d8903aa06cc58d43518b0a162cb2e42cd86ea37ea163c3511a3a00cc6e286210c3e171c2dc82cd1b321af46c482c70496540400883991bf2105c6fd81d503662c6458f827f052e10741fc8ddf1c122c846ff844f2ba10b1e1a88d1d006637141668d991b1200c4137829b0552) (q (ReplayFast.packedGroup 6 0x5c643f7921d170a0f5c1e98b9b07ce0d8cbb989df18020ccc6e382252fd6553c17c831317ea117489a87511809371e4ef8c010346116490e87ef07a60d8c1b283d704d2099c5e88b9b2e322e141f385f71416283c70192af1c36075406e805100a6371c439881d1ed22a1a6e3ca0b141e467429a49df8346116490e8b9b1c0a2f42132c17717d62f046bb8b6f1b8e2adc6da8baf03465c643f7886d10b62e146008865180a0cd42be8c0310124d444ad895f12ce4764499922125ee22a44ef8bf50a060c541328bde9b8f36d4ba68bae9b6b371c5b78d7703ce067cb81845f17a2082c55b80eb02362fd42b38db5180238048d48c049c03159c3f3843b2d5252443a8895b136a4edcb4e4db590ae30144308c031b6a48b49a84dc79c122f4421c8dc7156e3804600857d1c962fd470792a32df23012707c57d114a256c4c396f128c62f7c705c62b270d380621c8857180a4a8c99d895b17ea5bc42818e0117bd371e7048bd11b8e30047058c0508c21faca0d96c7109e1d3c5fa81f71805382e5e88c01087217dc32b88392546243c4ad92e113b22e145ef80a3067a1c1c15b97b704a2173ca1d880507b621cc3e98b9a9b8f380c7048bd11416283c42b854b068a30145fa8e0525462e6c4ad8eaf10c24abc6018631101255046e38bdf01d61c040a997b701ba2422704c85b180a111407b8ab726764a8c5fa895b0a065bc45ef8e01236a3004075857d1b8e17ec32f4e05885221846014e0381b6141c0f581012d8137ce39b9766940f02a4beb43398d660ce2272c55500f109962ef807f09c905de5f581771782281c5e882651bc310ac6014265940e282c5078de1102e190c1ab87d3235e27841d0874104c9281e59485e110b630144328c03140e3b94933821301d62adcafe895b2a9e2fd42b393d710da3002503c65710ca300c503842d173537262b29716940f1124bda8357079e103cbbd82c104d20c1c110943d2d1e01e4922417797d637245038b291be605dc5e044858fd621320bbcbaf0bc2195c0bb81e718062f44afe895b12c248844c58db5180a118c4b184850ba6215c5fa926318021594afc4dff821637ee0a98a0d81b64ba2504c5d30b821c0c4024177833217841b98a09141a300c5e88b6f2bfa0f8c21c96b912b64b6c0df8e8923b200c40ee81df2c9605dc02c93429be72f045d78b290bc2300cafe8df516de37cc226895b24421f9c404883b0e9e21b46008a4f17ea140c6fcc11b0aaa37de2e8938e9beb5adc6f9c85b1809281e6e48beb16522e6c6018bc1140e10a45e84a07975e06641ef85e12bfa256c910885b180a1f9cb5b880910762dbc3a781e7291a2adc5038bdf2ce621b45fa8751180137264328b2917a22ebc6e4884f180937264308c01065a10ec1f185e11b9137865cd842717a1377e2f0921107c6361c0cc89b3136e22dc92681bf026619826e4cd8708f217eca104dc5a7ae1d444c38b329b3b068c7594d89adaa5dca6c3d21107c64bea634c72f18d135d66ba82e905da3cda6bacf8b05ce434a6b4c8090fce066c22291bb136226cc4d388f710525b3ca4d45ffa78e17fc9e444a98ea2202431b872b09fe5e0449689a50951357622198489ab7178c040960a9aa735345c94d4f8e060ac26a6d5f31741347e2b5953c9a3b30541a494b702ad345622f8d14966f34741f483db166d347662083df167134660848503196134563b294c299e33fa489b8385224d33be59d94e899d333a416d951e99d342c41708f3c98cf4a841678c6699bb576c18b4cbf84324fe2387c27d0e1d32ce16790fa9963004400d80e699570b3c75f470f8e1e55aa650c5bd0b7e1b7a64acf051cea06cc7ad4c8d902e105a60ac48f182931be7af82d521f5319e95082c92151311662282cf05b6409a622d0050592400a61cc48d091e153403c4c35986a30e416482e3213d30e685682d7212930d616d82e922fd30ce6198f5b05c63dd2619c2ed05c244ca1a7c35d069d30beafb862894ff031453f44d389a6146a616c0cb02a930a67ae82db1e61298e06297628c6718cc5314c17982e43dc16d9096982f0b3c16490a291cf1c4c4734c15891a153c03c4b5d8e1e22c25acc76500f22b825abc0252ad909963fc894b07460904132818b034e0f525a7d47f05c20b247ac4b47968e354c16a8df6968f0b241708d4e9677008c00a80e6961b1614be941cd84da019c9f241c5839a5c8c0e24aff803a00440c84acd818a562254cc00520b92a3608b91c495175ed4bc9807901fd2a26bf6948b021648aa543c23d0652428a537c5eb14dd2a0e2b684930a3929fe02180e694fb001481a4a7b808623bcbab4a7788a62272537c641267e5364c1d4a69a9b2493a528c16903d9292e00a81692429264614890bc92ff13ec368875292eb008c00a80de85bf0b7c7ae4959802653ba4abc1c9008a06224aac6790cf64c7c162494f8d7a50da4a1c29f250525060238246927f4afc2aa4923864604cc0938fb885bf3dec16f8f30923b41fc83984d520f11fd63b787f52dd5243648694e720352436486905b04e6403a486c2770502401a482c57d288a463a481c04b0eb123f63bc8f2091d73f447e987791f9d236e31d9608919f1de483348cd8afa1e52464c40f291e10521c8c8c9200e0e447e648c9870e0e247e348c7918e0e4c1c59006918f41841c39014918b) (ReplayFast.packedGroup 6 0x2dfa6eec5dd2ac5370605394830e0a52ca657ccaf19ce111464f4cf3acce2f62220c4411bba2f2421d8ba488832ee45ec8441174d2d2e6e08cf30ada33f259cc56d16092a865508b4b00fe2ce297dcbf309262f9a25dc4bb0c513c9e7938bef0e623032793c72d0e5e2fc234cc69930313c767808f1d0b1e3c9a974c67b0d121d12972c72310454b8e0029082a51701f42f192f7116e4a2a96fd1af106e454c61a52cf83125bf4a8152cd80864e2406f52c580864f4a961c941048e01440e74b5f867209224c1c7f913052d56281963725752d4e5aa8b5f0e622d4a5aac72d0e5e2d5295fc9af290258c48fe4fb5a1763ed2959d72904114ab6a6794cd034e5dfa871d0bb21c54a8622294bca53f46940eb4aeba53e2b240408aeaa53f01f403d8c4ca51b140cbd5528ba7164a122ffc5610bc61f9c2ff44a98ab612a22ffc751097e17fa44ec4512f6a195444e5289809e14c2931c1a503c6258a6fdc503021237ea92fc33d027a0c6c14f87aa9d6f3adc3fa8643233a46bcaca91f9126d49760bd8359269d0fd60f383f4a4b30604aa8524781ca18fca7652278026489a919d25f0eb948be39f87aa9b931d446e4522da03609d4803522b88765242913c5072801487672297f69447156451152198d9a1d5a6becc391af947ae06d91eaa42b1f5ca9a51f9904258026cec7ef1b39345608d8d149a9b57bc6a6405d806a01728f3c13d2839291634e8a44a3431dfc8d0468f891a1a3a460c3971181228e40f88a28d4b1fa435248ef827623ba244c465091105763cc815c97a305dc5e850bb8bd642ea8ebd7372f3d2c46588836aa38f58f49cb51c5ae6e5b828d3c48b259946962e6928a98f302fc63c48bd888622f28c6c2372f4545fe3289610a26f5194bcc8127306144d648484f89ddf2d64b3a8eee95c347245709604a26307a443b94b904be0c7a880c4e32bf543a69b1902c9dd3061c2574d5d9dd2096a0ecc1d91ab905ae0be816aa17f0fa40dc4fb5af56141c44184a102fa5d12455c4ff217d07460cf820d246a0742347c67d0d1e3ed2272c48d091e139243ed6b110f9106622c97b50831098e0d6826307a910664618459232e22ac13488770831438e43b9014a06b029c94049d787d2275a20cc357232e116411a84189ca717dc3ec81852e165fec0e78e532069436603c865121b13bbe5ac8eeea17f155c9bf50bb830612ba84fc4672b6e5ed47304d859b0a425673096eaa11f08e496f4d878876361a260c7eb098142062bd928ca0eb140c6fbc45f023637dc2a75067a4665b12830c5e90fb24972373c5d324450f4e03d83ed037d0d8e78380790bd21fbc0cf845b07a60d8c1eb85850caa175493381e71e0e1b9c7e9897b013e4fc2816c1e708be40b23f8c7f11cc140d6a978804a05b5e749ff50158b0a12b431f8fe9a3925dba7e9c17d0306045a52bc7ed24ea47249ba40e181c21f640f385850caa205c52b86411fa5295e40b81e714ae195432081e70b0a49249e180530fa217a479e91af2852241cb1892750d2a1bc44024fe180aa13d24d0d33f1341268e24889a29fbb08d411b83169fa74f0c8ff91ae9fa3496c3844fcf920e1d127e6c07929713f1e218921c9f6b2d64247945700f13e8e310820a9f371fbcbbe4f91833e3db623283d307ae0d6413397f69ed31b3c18d4f598342022c0eb4f3d902e1fa41af86a49e5b190c92c4f2b8a6a14dc25193a89e1f1fbc6124f09a4ea2012783c11b2f9d3bae23297649daf11646c4c1a30fde48746c44eb983ce117c4b14eb78f9e361275ac1812f913a260f38463103a0bd420a4e6ba33e0db2733ce6724c539a6235831c9ccf118c2e9938e9cc700740ce94268dcb1b143724e618ee601e49234e5d8fd628ea728c7eb0fae1f2c923884d063e098440c4e4f821a4cb2725c6e30f25386e12096e09ab715846ad4e13820a01d2507c463087d282e0d5848902163bccbdc89789263277449895aa872b5ee443b4177872a283c505817714ee2dba0bbc86510da05da10ec2190892120a0bbcc031802381442d8c051c262adc0bb8baf088a386a0bbc17717d615d442d8c0510120e542fb872b0c6e068c3f7972d043a2ffc32f971912ba25845c289a713160cd441487951c671eec9ac4e139806381442d8c05101230041ca85f702ee2fac3958637043221bc5ff83af17ea5cb45d784451ad21f9c5cd9537115a384c5ef4e059c0a300a70dc44b156e300c0bb8beb18021cac3a480e501ae3dea709c0a51c6538260d18449243937d60d081d68833472420c8694915b0604456489d98762272685c7310e5e342a1cac86f10ca21b46018b2917fe17840bb8beb1c123004a6e895b244237d42268395175e216c60283af0fce4ecc5fa874f2eed0e567048df517fe05dc5f58b290bc23004a6e895d134e300c39585710c5e51540c68b9b10b6301440488292d9e0e547fa4df597fe2ca45b78e131bea2eba709cb6f17fe05dc5f58b290bc23004a6e8c030e56282c5078e0910b6301440496ef2ef22e6a707c6230c4a104a704ce0510ca300a702c4251781371e08d8dda82ef21bc288817717fd36d6227977e9a7f113c69f417782ee10745e88865084a300a2d5ccb712b65a742d585a92589349e30986230a65277e186815286270294693426586825f820bbc65717d605dc5e08db5175e09945e884590346)))) (q (q (ReplayFast.packedGroup 6 0x5ba44ea53f5a7ea2a7a49dc93b0ba2132c4bc493b9276155431292c4aacb15d45f853138be64c4aab1d3512bfa15f42f08b2caabf15f49a85537aa6e2e42aaecaad154a2af455c959b157d554e5c38b8b16f62e34acd8b60912f114c44b5279a4f25f0aaa8c81d10ee1052aa0c5bd0ba2075a447c5e100f6223c8c75537974648e45b1433595520cd45cf55358ae615f45f74ab5956a2e1aa99cc1116ea2cbcb5b8bb4956b2e3458c8b612d6e2de24a9c5650afa2ad2373c36d14b906160c285eb0fb2254ca8f86e72385547e1d3951f074554be2f08197111e52c2a93c5e1032e5b64a585233872e48cc2d1551f872e5fd2a88c4492c7a4cd2914d52326a1263691491e5015e0752273c5e10aee020427346db91063bcc0bf86db141a141c4c652ad8bd24ab2a81c7150ee936d60d18db4a9eb12047b040af803a02ba9cfc643273d53be110977aa973060496881ce93eb04644fa542d88960d041d1923f074e0d7c1ae8241238e52e4046825f23ae0c7c18b86cf285953b61608316a66b112c99a924104d20c1ca1e83050582139492254e785da1e42a6fc5eb12ca3ad4a7a4e5d9cba283a92ec7d7074d27d626589f49f230ce41d340938caa30eca20925d033e11947c881172fee173c049966e92a706143ec97fb2e16254aa6cd6952d352bb62be8aeca99f159c66c44e98b0a1f449e184e9100949e63fe9278a4c3043493054cd88a62a320b7c011003a05ba8a3c779228d4c4e3f69312a98f213c6a954c190c2354aa5ec07b066a2412945c57925153c263e98813102a545460982431e113a2674496eaa8630f5ca8a53a9823e50c299ec55b304933b60618cec9b830d246e04363ac260d8a6efc43b1bbd2d2e60a94c691cf04a447345579696155a530c11f14c14c7e6fe93a8817b0a5405e5131835a596a4b7c5f312dd346668c93a09517084c5454fdd85424cf205cc29d017129be2d08a6e8d2714b498f468f8d261a3a352c8130d4905be0b781889ddf3f7477745878b0e44c252bc5c514ad386e00b8e1a9ca33f747284dff8d1e37fa006c03b00193caeb688f2a9c8339047b64a8988a62a229a6c08d2699292e0118a4a9cc7162c7314a0b88ca282a0e2c04503892a2e2288a8aa5d71a3c97554bb9146304c4024117823601e408b542b904250aaa59d4810a4226ba6fcc74f1bf109962298264a95f140c08492bb03ca078c43d802aa93f17642f08b28a88317d4a20521d833e470c0bd8181022e4872a4dc00520d14d9e19e94ba917710f445d52b3a6ce4bba764c19f25664c7265ac0811d910bae17282ea9177243c45d91d9244217f42fd8cb4a93315c4aae548fa4722dd2a46c11b1569522e91c8b72a90f1cac5de547f9fd645042c7914ea8cb1764acf4d858fd642543e58d84a8bb163c8205287810215dc3719286a8af510ca918ae4a8931f642f4926e86b71f2c1ad544584c2502a4d1c00f1009139e27389a30375393e0868e4f0ba20822a20c1a30302027c0ea543fa8624bf403f8b229cd7499c7355439a8722c6c1ed8b1ca87755ec5bb46338f7618caa1cc3e307d22e3aa18c1b100f64bf29d3c809101e2f1a613c7ef03460f524c2cc271309437e3718b189f6f06ac9d34cf399e62f5263ccfb721ee31e486f542f93ca0f52175c2eb2149509e1f39158a84318e49644ca387ba328aa09d3311e45356e2f89418994b283429a49298dc624a46ad4c21867250da4c2c9852b0632924c2c98518414f362228bb29b8715a45e74a8da93e2a320ecc1d9279930866e18c20a8131d4459354038b9e488a9fdc333066e2a9a9fcd57b17114fd65548d9b156d2cce3a8856916654f862b4973aa7bf042c0a84efb9d22410426d90449d9704bc7654e6d825604c47364e93825e3bea375ce930dd6416a9ebd3d70aa54f6e5e78aaf0aba2f329ecc0051d354f5e2a885bd0c22199a473c05911cd2bb62b88aeca7a71ae43a553d18cb62c4a67accf51999480e0bf9202a76f27940a94cf5a76e15ac2ac8cc2948b00d4522455799ea33ec68085571a0933b64ba81ec995f4b749224c31995e30c25a5cced169501a62f9806909e14f2e0d29742a793006ca2e53c7880e0c7a955c0c525554f060fd8320a76f331c2ab8cd698db53cc8ce80e495ab2b5463685792cd631829d8c573189d4ea6359829f0496004402893072ba14e86008801b01bd4e762e9967ea7370314a2d51ab80ca46aa9cbc61530114e362f485f30f5947d630991f4a717184c9e053898c2a50229c3c22526eb067c105535f828a600a9acc229040d266e292899aa6870894c0d51df8d66477a99ec14900864dc2530c57b14c14cdea8a836aa65b052cc0d53258b7e5eea34fc5850d3d342e6858bea890f121c5eb52c5a6c6082a8f8c40d0f6e0dc257dd2c5057102e602395d2805f02e40174897912e2e2a567c04d00aa14e253ac0cb00d7047403591f0939f273c53a418f831e556a551cacf1546020457d406b80d60472990c4d1096d02f626d80bc960f08dc8e4915281b31c543cd86ad0d9e1e5cbd8884f0a9e1dd2017c02f02420362020c6ab008209d402d84d72e4255ba44dc00109350366ab9889b01b102f601a869d017a5264abb4af995f2299e2b98a668cb7196c5835219ac7e595490c527f8d72334a57ccaf90ae249fa57ccb070aee2be298fc6b727954bf65538b1900fa) (q (ReplayFast.packedGroup 6 0x30349958c9706ca0ce41278099268a1c1c6098be5058227642bb958f12b603ac087973b17f5069e224821d2f6a108c0b58a1d2e3259940d38099296e2ce415f958e843b108c1a0886d2a2208740b585a3267e54044a09283264e2e845978b8b181a2f941f583291969168e10e816b17422cbc5c585a3181908762118341043a108e42d842328aa195ca778e0908450dde1bb8c3288472194211488f800a2472211c86d02d62af46088657181a108c7878b2f231e256cbb8822124ce03ac6e4954f17f51e3e16a90f8884705ac6068ba1157a2e2c2118b2f07d652f444780eb032e499c5ba4423884612040b5844903465ff45c58abd181a0cbc50e8a191742260c3f785f707ae099c5af85f7047a428c6e6837707120e2c0bb8fd92162438c2cc80e5257d108e0d184492586120c2118d888b6f3c5c16d8f10884717a43f7963d21b2260c75994cb3036604cb1892932392186c92394fe866b17ac211416b866a610442d886d089e32143dd87ef02d60cd45728b330c6255bc396817723262c5c212895b12c20d045e4922113161e3c5bd9349244a17045dd85770b6e1d3c3a8934b021e2efa3c7d19312c2262c4af88b725ee1eec1949287177617cc93786e10f1e1e543a787511fde59cc5df4c8582d62ccc318956f02ee1cb43189193084a25745e489a726d12cce43684492f6a4cd40b58177232625744d3842d12c2262c8de895b24421124bda87ef066a2b94318956d1b3632145cf83410f76230c599825d192e48944028b95182615dc16092f30b6d2cce3dd8b1b173e464c4ae91bd2ada257c45b92f70fde2ddc9438b950be63bcc40286fb0de253941ca929295cb507c19a4a87ac4e1ab418948e396720c7219ac85b10da0cd40d584510fde4d240b5817711c646e419a889d150e10945e24a87a32625844c5896711521cb4212857d065e2b943ca8bc9163e2dec3a787510dc601ec54348e3866a22740b5817728aa464c4ae8961237a262c9fa8d9b085a2e7c599954f17310cd642d886d104a195c31888e3044205ac0bb833523265dec58b955d12c2262c4b388a92ade1cb4212857d065e113ca788bc916f6515c599807b1af61d3c543cbbf02722a1c5dd48e390b6238a8dcc4251559238e43688e28b2b20242ca84250e5a2f12471c16b02ee464c4b0898b12ba269c19a88250c62195c2fb8e092aba55bc396832f084a23345e486e1101246e4937433590da195c19a88e30442113ca7848e383460cd421684252e322e4219ac85b085a2e7c19a8b770dc62e543f785f311c638cc19a464d885a1932914c9af09da30d285dc399246534a617a981a94d34cfc5344a87ace653f24d5d81329fd139617a82f309c926363968d7a91c7238c5cf416b90da05aa36dc5e10bbe2c8a0b5c6db02d6250e2168b9e82d71cb40b5889d0db6216c412984112862634404842d1745250eabd98410b0a06ac32a85e908a21fbc1eb84fb113a201495689431fa248ec3a48d2901ca12045549519172d263631887bb105226ac9268631259d108e0c195e082d7216c36d84232452507c3ea844f0fde068c1eb826704ba260c86c8db52f6a17a454390bb131a05ac8e491c6931b5a0c4c648e38c6232144719498950f1b6c21192290f76507c54389ab249a52c455d970717dd52c636d842d2933557c5545229889e108c0d189830fde0f5c12e85e9100a3f4498f86e10db62094a0f83351a521cb43988bee9fa312b47e84d298e9234a219acb9f16ee2aa439683350afa48a4466442388461eec36d9499085a2c6aa4cc631296225744d3842d190b2e7c5d1872d26d12a1e318842d104a2e7c5d18c8526d1168e1f58a868847113c36d92ad0c7e17a43f788050c62195c21182210b464b3eab194b1153d168e2278961131653c43709283118e5262211c44f0db64ab431f86150c2617a43f788052f6a0d0421188c3104a1d242f4942b0b46304c94194e516362cb43968d288b47006424592cf0b45539631894b112c2262c41287490dc24a0ca4c8a5b24d226baa4ccb9f172e52645bb44238c62209458b84232a6d1b6e36d94a38bd260fc0d587d9211e1fbcabd8f6d030e547a36dd5110db610945b346db889e2094a8887d92a62216c2f486310cae1b6c11094f1162e5574a8f94a32aa51b6e22786312a22216ca98956f28921b843ec908f0bd20d0458b94b1032e549c4af896129ca0ca497b88b71316139c39684250f2a2eec4fc86db1fdd549e3ec85e90fde488c99592332b6a0e9c03b816d2a4d53965b08b7b24722e32a43cb1f2d6e2e92893c65929ba2f6a3e0c63f0f813fbe5e2857117791f8e2ad933d0ea2261c3c645b7a7661f8ca72442388464e9c2db85e12bfa256c65b96ef290e2f12211c42317913f6e2509034962f2c7c58b923916613f36250896e9b372cc46cd8ba29a371f644504b39821e3f32589cba5178a346c5dd4afd82ee18b45e38b752472304257cc8032f8529865308af915fa2ce45894c3f8de60ada562cb35158a01f461f4cfb8de65b6a1bacfef070e0e241ba8fda94cf187c30c86d125f117ee2fd92a087030e048934a6194ce298467d856f1a01528e0b6807b2a4d29ae3de817114d52b7638397a715ba02a49f494a2a2bb439c8ae82831db155de5c7844516c550ce04a94329beb02446fa5573874e058c1d0556f981e2dcc91c8bc4aadb) (ReplayFast.packedGroup 6 0x196e4e2865b139615742b38d0093974f444e2cb0b138a15942b48b04938b2c2c581857d19f9196e682865b0ae633fa4e1d0ff05c23d4a4d6d34f022d1d0e00290788d171a2c3a189fa91cb464c93b8ddc8e87109c4f7468f846e08cca40468b8d1627bc2168a188d171a3c4f7847d046e08cc61a823304721a2a347c2370472103c4fb842113dd1a2e4188a5c8327064c4d9467d922222dc487922123b24bfc9cc92da8b2b184ca554555803208dca2c416fa9d6091c0268a70803f007c045816f039d13964318b9c891f0b9c84e416f8032006c0b7448d856e5b7c157448baa2a252cbc5824a88eb4acc5e241f18bba18b432e8967122a256c91092a90b0606641f187e708764844b84930d08f22104953880d243102b65b98b2d181e5adc21e8bb313b605b492483a318020d5c316956e80f3083c00c8d7711ca216c0b680791ca621940bb85d914ee287c8478a190f76165203cc0191aee02b400c81f111ca01142108078815b27dc53b407993de5332013cc3500431204c0d401993c600643a18a108033009c27289f100f200644e585550d1e271200cc0270d1e009c64c89f108ea29b42bc84e500fa195c4f48019004202b41138e9688eb139403c8555004e32644f4868f00320084056928f145901e624589f10cfa18c40138c9909ca01e4247848d150a274c53c807d0af2535c4ad896723b222a42a780eb29c61a3c51e952f08ea5a9a33ec857004d122e245802710c2009c42b8a9c8917009c03c848b0cfa26b450e467d8cfa1634c23467d804e19f443089d08cfb281433e80270d161a3c519468b89ca195c4f480190042009c64c80ad13e2122c345807d09263a5434782268d17009c64c8a008cfb13944f889fd0aab10f4b5d8a81136e20fc3a78c3889cb27a44ea417189aa3b8a09cc171217d00a64048d86804f27c44f480190052009c4e78c1501be062c4ea867d045204e47808fcb09ca0b547e4413993d227540148019182a270c4f8818b0cfa5f1450a8a1128c625844c58967115215f44e78079091e12343458905027203ac2aa874f29cd1a2e4f489d50052006460a89c3142a27c40c5867d142215f411481b320b119f650a89c30032009c06f868b0cfa43a43a38a0513f2438c39780d719a63c347ba81b31cf93056345867d09164f0c3a289f1139e27a400c802701be6114ae682291a6e411c272980293e327c403c811b182927e64e18a152a3228124f8c019004e037c33e89f9187629c419d89f0987721b4345867d1c2127e6436868b0cfa30ec4fc8e1190ca1d1261dc02700321a2cbb189e90cfa092ca788a2190de08824fcc019004e037c87149f18496438a4f4c9e910de27a44328a1d13d210b421289f113f235dc42d914693d327f4a4488632296284441280790ca230ec00c8029004e008470889e9308e51444278a20a297218c50897c5104a01e43288c3b003200a401380213096384451098470bb24acc78389f8a28f5f1403c86511876122c00c8029004e0084bfd8177144228442ec8e11289e27a2871ca9709ca26ba3a1d0e321d201e4345867d182a30e44318765061a0c043a18a70a1d3122c24797d8a1c7006401380de939f273c197832d13954366b9c865ea163141448385309fb336147c8c7d71f213eb622c92409e23205c3e893c3106e4894a144ef38e025eda67bc26719ed10661ab83a108b21064a6a83389dab11644c192929d0f090c92e4d898e0e17cc6c49275288937361f685d90c5a19744b3891512b64aa421d81992e1211e413d930c8b770fb42dd4d9b8a4e5c6a6c4d275195e52ea6bdc1ab08a2082267ac63127d533861fd9026999308a41044cb5857e43a264bc90f122624cc9269566913b0c8c44e88dc990b301c3978bec96bf15a42b18cc8966743cc13a8ef0962f59645ea4afd8842109c5dc4ae581b6141c3514a8babee13bc5488401006d2496492914322921dec8a54925924a1e143bf914c924b451c8a248dd99c21e0c3c49184913b1e043c591808b57536467a45a385063ca22a0c2d71f4d139e2738ef705da3eb2273c2e905ce3bfa221c44305d20b9c79144439e220bb4808442385923c0c2c78f4e84a30b8416a8fe30b1e43ea0d3c541059229f20c3c27f1e2505ae43281872af609440c3842310b605ac0d38b75165e17845e38c1115fa48e465b862f12b621b45f88661181a3f6c2bb8be4884705ac0d38b75178e2af44368c0d0b560a6642d8c1084a3069c0b58bc7030e05ac42d889d0bee21b46088b752e0230342d58abc830f216c2218187034e05ac57e81ab08a230440bb87ef2efe0f5c12897932a7621b45fd80eb2dca3032128c25110da3032128c177165e464c4b388a912be23745c58abd00f60c9c32a8bc7084615f4a5e813901d60354104820b0c2a1884313848104a20dcc273823b23c64f3c1cb80b905323a1c76a8ecd0dc6290a273c9af1a5e5202221c85b02d630440c381770c5a05ac0d38bc7113a523a0c3c1a702d62f1c2d19531165e2e2c42d886d0bd21f64a248c11181a547c370818715ca2af45458b752472065c2218cb70c5618bcb5c8925249e2fc427384a117c92b960b5886d181a216c60885ab29462dd22d1cbc7084710845d041a790b6069a10ec21d05b60ba4823421da00a0b8c80841a790ca0874ade886d034e112410e97b502d6108c3f78c11143a))) (q (ReplayFast.packedGroup 6 0x3974ad14b17a0ce284c5b98ec9157634dc237926b162d3b2641c846f1d9221cc60688992b453ad60cf8eb503a637d40bd811721c75e3c0154ec99426218c2fb8c0721b6256c910926b178a4bbc5d984651d91419e41c846f16e608444398b7320ce10745e250678bee067c40b9067084e2e7c780ceaf1d6a3c0286dd1932e0e5bc46008bef21a35bfc5f15067841a2aec1088c071712419c85fc427173d419e2d0979718022ecc8c9843b20cd42ae58990399c2220127e4c03305920b3c6e54f8fa5be031461a4f39829207026f0cde117a13c3631e883681e303c45344f0385c20b8c7c54e739e2e0b8c7914c95992a2d0e5a182e1059239ca64acc9505c20b547864c95992a0b247a581b31e053c763e995009e1b43dc0d98fe2968739d416a8ebe967f0b5c87c4b0b967e2c2c8a44b3f85920b8c8904b3d884605da59ac9d320f1108e21182e105c63e047c7858f1e19293678e82d5205e3f242c7903884a309445a74423a8fe0bb4526425184a2108c5264a7fa2ba09fc14b90ee9323366435e95c5039d03fe06e80fe86d305a42058deb06d1022661a89af018a03dc53f842f01ce00b4027821d027a02244c882e31caa47345cb4991935e30d406280e7009e29fc06a8f3921923ab486684d7132242f40d98b43167e2cd459e857105721c145cf4991932242b2044c2e905b639547f58fbb228a3b4c355805909ae44cc0d9828b2bda022284ec72104f93ce679c92691fbd10663f7899f07ad006600c84189dab006476a4d898032362265ac0191969299e00c8a66822b006408a493b803224ea830c019273d40b600c94cca02b00649764fff803250b27fcc01929bd3db600c8f6c9fef006490e4ff1803252ba784c0191e113fa600c94ba9d9300647644a8d80322a32636c01918d932be00c8cae960f00645834b5580322d527e9c01925893ade00c8eb69bf700646fd4fb580323ed27abc0191fd13bbe00c8eee8b0f00642c341d180320742570c01915c13ca600c8fd29e0300648164e4180323902771c01920c1295e00c8a569dbb006480a4e1b8032386a1cac0190729394600c8e50941700645054ebd80324a72506c019141937ce00c8df29c6b00649a64e11803249d2706c01927fd0fd600c83f48fe700643f94ddd803252da6eac0191d79374e00c960c9b1700648eb4937803224da6b1c01926c534fe00c918c9a6f0064be54d0580324692680c019238d33fe00c940e9473006451c4cfd80325d12671c0192d59331e00c96d28fbb00643ee4cbf80325652610c0192529278600c89e08f9b00643e64c13803247124cfc019133d1c7600c871c962700646094add80324ed24f6c0192a7d21de00c887681ff006407f46ff80321bfa3b3c0190ecd25e600c92f8915b0064922489780324aba40cc01925491a5600c88188b2700646b1448d8032472222ac01912f10c3e00c919c84fb006434a402b803200aa10cd5e917e103de436801f90de09f410c834701ee120c432801f061e2f0c2128c08803f006413e80a30432468c0ce85f71bea0d1cb9b801f141a22b4b12430f84fa086418780f710ca1154706864c88ab09f40518219234606741a380f7090611542278865086232fc0b6817715ba5ce42ec848d224e25748de85932c2e4bec21288091625123600c827d04320d1c18780a32e6e2e7c4569732861f21b413e80a3068e32fc1b9848d0432120c181830f13da09f410c8347090621941b980a327ca17dc610801f0e9230d200fc01904fa086400f80a3068e32fc2469737243606741878a0d13d909f6432954d0896086469f8897068209f2652c67f2c453266750908704fe425a61dc2ed217a424413f8eac98730ba461c8edd04e63aea61cc28b04ea43aa616cc2d05d239f41458f74985b39c4794827f1e5d30562dc85c703ad2d165a290d3059e44825a2c2e905ae427259bd17d21e20a048af4b05803255424eac9d505d20bb479a4a778032052406e929e94c7052429a4a3d947a0b6c1749148947b434c17190aa86270b24750427d84de08642418313258622b412586790d721acc53b8a3d14c609f45408b0516170b5c87f4b0585ae43dc14090da950344cc540914884fb2c1413c827d05c6458a582c2e321e60a4c8754a3d947a29c2581d14905da3d8a54ec01919492a1e16b90fa950b0b5c17190fc95030a048724a77862609bc10c92c3115a092c2418677089e09b42fb8f5886270864241886d14ee30d44d780c52ec619e434080c5046e09bc18187530e120c4c95891a7146529de43688650e92589c10c848304de113c2fb8f5904da1d4c92a8a870d5a1e5c384868d0e36075c18d950514ed29e6abb8ba28c9b19345d04a77833a2ce2536c30902ad28f66169762946717442e084f2945b10b42138bd6943f0ba41768f2e943b2a5c17a89ae87d70e1c1c590d087bb2cdc1ee83e707d62d1250ac4d10e112846216842718b12816b318cc719ae15846714a01ad263fe457849fdab861d4a4fcc5f7100927c66078c0716e605ac9e649ef8b8a172c90949e99c4238d46c544bb87f212ea4f1c29b2b7d276e85082e71ead275686682e71f09274e1768f1e93a327444e99151070a459a4e9c9d1071e0de48ab49d19ffe3fc41bd8ff685bb430c16f82dd2275273e5d9872f0e5a32a2322c5990c89272e6e98dd50c5127165e4948716cd) (q (ReplayFast.packedGroup 6 0x1b6c330403b849a00ec44e947b0c86175a44ec6430fa6175e2ca8836815b358c101403b80ca093444e93c304661ae439c8831105a51ac1258e11137a24942938507007600ac6ee810524a100ee119806528d61ae412587391c2226f449285071ac6140c2938d37104a14441b0830f162640e446e8eb90bae1b0c27e946b0d72092c8f0803b14a64c241198d630d72092c13780ad023e07bc0a689e5285e050471a8ee908621d3c51f832d18f234c46c4862d175e0f8c5944d898cba256c20e8933177e35cc5dd4d3197620f8c5954a3f940a2f445e9862d174e51cc5ec403b815a0dcc984814d169e094401d832d17a100ee63786a71a62127c903803b1e0924963218655124a18a40f281e3005526f62dc85892155249669b87390c861954082950b011a0e8c49289bd0c52003c7f4968a937b041400e801b0c42079c16283710d0626f40fe9366937b3fc43ba9596924b27842669130913b190c10a86670b8248d444e86b9105a092c46e89bd146d23762e086251bad227610a86430cce170411985350a6216547868625129e36641cc8203269e0414506424d80ca19543d68585147e18fc439824d0a0e0794314882d15c9093603287ad147e4e3443986bf046619546b1824d267e478c0708a6721763c2435292bd061e1ce42668b72849b08cc3d68065147e21cc3e896b1271a18fc2c286bf0caa3b8c015824d03c6058c3528d8921551e1e492889d0f0e23726c4c6810a0a2b725b9ce110d3d019608580650e7e419c5b981530a6a47d499f91e3257a36225b9c06520ce08cc39f810b1d0e436c5b986bf1c12204c4bc86ef16b248ba704c06516e64cfc39f810b20ce3a1c86d852504662b946b18643146e4af472287ac96e7019439f810b20ce3a1c86d823315ca358c70481470c8614c42ca8505106e419c119894f126e1bbc5b9922ea1b7190c8f1824b0b2a4822833c6430e7e0d248f185350b2a2b5c41b4065868a042c119906704264f2c0aa815700ca38260858e870466382410191e3151e4e5a85fc0db03ca5a82833cabb02163a1c11981e708be380c7e9406580ca2832704c15501b638227dbc7030f553ba614e852106353a1e026804702a538269e58d1c9b13029c3d64c0f8dbe09f25b9c6ef2afd2c5e99f8530957727245dc842517ad28de32a9513142708cc0158a0d142528c63118613009a284e02a8532939310ac4a1c41d178d11d634e84d50d8a59f21ddd6310e950bae0aa95f102a507c61349196837702b4704816b1766303c1758177037601e4a288b72837707c46068943015a0bac6078e0903e22cb40b58bb302ee30341dd83e5171248c45b981990c5a17642c187e71426191c229826506762aecab192b312b6257c5e29221129a22dc0f3942b276612f43a7847500ee06ec0b68e871b122f8c96692a720ce2fe4120811b127511d655d97d7251e2f8a1ddcb2d02d62ecc9188b73033218b42ec87e71426114c1328abb2ac651dc959930d17c62f1403b807b03ce50ac5c4833b0e0e33ec45683ba85d702b443282eb173e10b460642eb981e02b4704816b17660bac5b981852d6e2cb2175cc0f015a38240b58bb300f22cb42f081f1181a18c423a85e90fb2303403c8b2d0bc21954509816b176611340f395fd12be0994a1588b71576320c5c48fe90676174c3f487ed1c224e3c76e923f048604442178749135d07c643280ac832717a43ec951f07460e9c38390ba815b02b45ea40198fde0062056cc0f14260bac55d90e9217e02b45e281f1165a17844e48193256619745d98967122a2cb47db8a3727f1064e2f08a310c5a18c43178c01181a2fbc924816d14ce2ecc0c992ee94cf12b43ec85e90b0a06aca248a670da227824e4c1f1165a203c7db8b73291628bcb5d97bd0c5a18bc4db8c0d18022fbc41f85e924923ba4b7f874f02fe2f8c2af8bf91baa5a220f8cd3716e648e4315862d25923002056cc0f21b62ecc3f382eb15763edc85f90e913921f4c58b8b2d07c6178405680e1180237348c981f11712259c5f189150e0e11e419183ba962f1684600862d162d27264e490e8a1b743a432b8873217e43463f787d300330d5c1d183a100a200627dbc437087610f45e28bb3265e2dca58bc5d9289e5c0c5b942eb85d63edc5d990fb07c62cb48748c0f0cae2c5c43992a312b6436a7dbcc0f21d243ec32b811f1f6e089486895bd08b20d2c6a44fb78fde07bc7db8b8907da2c5c59650d1978a2dccab78a2f0c5a18c42bc95351802434460650fba1d2303c87f8bb3217e451c89390faa28f10c421b843d178a487c5b95127921e244c910924d21b660bc60650ff981e43a432b88730876436c4b3891521f70cac23c50f984d222b2877cdd51af943a66038e0917aa218c2158c0c9c1321bc6034449889249026b4c6210c36189c06194f713e307040e748f591ea10eca4e43c588b2340422c83c485d72e7c2138bd4803f3b240f7801f10de216c43290e91c122e7c603816b17660bac55d8c0f13e2303499d863129422fe46b496e30bbe1ca4a9a928d17c543a60f78c07181a18c4ab74e099c1206141758bb2a0cf26bca40871b26ee296c1d38b9e85d705dc60385d90c5a513c60742dfa742037c43b80c508290b7616f82eb05b93b267648bd516e635dc03c8bc5180e21a42128c0c9d932c5c6078b7308de213c8598c0d10b2) (ReplayFast.packedGroup 6 0x3b327e6c2bf00553f1e5fa856317bd3ee603a802a9f270e5caa34f0da316516a77aca5b14ba06340b194d292fb25f4a7d94eb0a69376629b91e1152d2bae26a84dd1d820b3c7534aa195d62a82579caf3212e0ba48864af3859e0b5c85e4993881a4b92354c30b0f5504c60988dcb05c63762098c2db05d238b2091c1230d523bd40988f968d5304acbaa41278d52410c7ce81271d2d02be8e780af1af9248e4c9800712462bca784cbcd17962abcb8f8b7c9d0322b44514af395e63a02774c3571c1d0cd62e893f1066a31e271ac99304b62bcc71a8e8095e33ba48a2499393262bc274fd5251d3e30e4141829721153a7e61c95251d4a0a0474f4f059e0a0b8c1748ea29e0b3b4c16d8eac9dd30ba48544c4f989a15bc6274ed985b6431a749c2db1d4d39b616d90c48b6f39b417085b69cdb16dc173900484e33a3474882711d15398620f8b8a9c8b05a41d147139f0a0b8c7b040bf8e2602fc15e4e37818201b40154e2b806a11d2691c877082d343e37796da924738d449180069a1b343468786289a43348c69086289c47388cb5545bf9c5238ac31443d98b7e0f6271ac9231cd9374e367909c9a7b3f3469e8dd31db9384e57e8b91083a2e4a704c7ef13f133be388864119dd38168ac82f12211375e78f82e72019371681483ad2055206640c95e4851b1edc411428985120a4c14690a4851342dc144912c9b1313440584d7faab649ba681c1c90451333e26d84d51db10a161428ed0999b2fac55b85730aba340a579c12b024a39d24c9c12913252bc67dc81331d250a561438295051e428a577c31d07820c6a576c58b00550a5614a82868707413c1c1907c8247410c78f81231f3928065778aed14012bbe5778af10aea301a577c5730ae22bca576cccd15de59cc5768cce95df2bbca678af2999b301c666967315dd35ce40c96ea9ac715c42b28be89ab3088c0ac4aef95de335c2b48af095df15f42b28aee9a7b1f2492d4d31a026402c7c98e8b00ba40321b7c3f90bee47941b789f90cf649e266ec9070d6e1d2a63cc17d0055302e3f5941a968315a46e24b3f8bc238da562cd5d15892cae8c98b9a964f17642f08b409327248c7dc81211ec1221e3599787286e29c23b7c76f22760b24889476f85c62cfa364cd631c2600aa1efd43916422e4c1ef8ba681ff00ec23582330d92478c3b788870a6a052c07f48878076019442787928edf1b2401d87690ede11ac08580650466195444386b90f2653ac73086950496190c3ee8eb70b1200446978cdc910f1b248f1803b0ed211ac08582331326221c06d80dd272e3f4a443d1e3007611ac085919f216629c48f082c50a62004c44386430496062c35e84231c09264e36491e3007611ac085876904665ecc54485348d93042c19e8e87007608cc085846b0ed2467c19e80650d921e4c4c98a3f1c062aea51fca3f05892a2606d80dd186e28fe0f38fd2946308cc35e87ff115a0adc023824e932729c49b38a0c8d9300ec40886430ede08cc4c988370d7a32fc730824f129e1ed45678a710d9247824c9c10b04660c3c2c489931d0e51aa4c9c03b1022190c235810b233e08cc32a82411d6e34bc85f9367005524a68cd8bd2924b10dc21d8a3117851e4e35c88788baf0cf412541d19e5a583c8d6413983ce117ca4940f38a6a14cc35c85050e8900ee119803b0426114c816834101fe2a2201dc03b009a011c079821527bd03ce03280f3007606ec2eb805527860134796889d0f2604e45e88bd317b22f3c5e594430dc6256c5be893324422994abd8ba682731e4c370806501e600ec02a804d1e5a4f0c2eb8051037624a444e8233002a07441968993027228fc3e9892512b6259c4999221122a2c9c5958bb18b8234f2595cb2b16fe2f9c5ee8bdf07da3734c27847917523f1c5dd4b2b8dc62e0c5c684bf0ea24d54c278d7f01d64e445bd4b27a1be2c8a0e8c5f703a128fe2138a37972a1b8c5bb413980aa0134796806503765fe41208139084e2e6a09cc89d027228dc3a88427173128de2138ba2946b2f9c3a88bdc8273510c4af88b712ba46f44ad89330c861e443948539271613f441b87bb28e25a3409c9639164504e66b984db164e04e45cc499380ca00ec0dd87930bae2f843718b87048259023c9c06501e600ec02a804d1e5a4f0c2eb8051037624a444e801504661e4c4c9832d17a5264e02a804d1e5a01940dd8a3512522274321832d17a22f2c6799443097e4f8c4c94a35865a2f3a3c9c0f30c8606ec9e18f2d0f2a1e4c3948875271620dc3dd87d31002074451a875117322c9c8f98bf4946b2e8c59891f3180924a644e8987126648844948bd318162fdc5f0984f097e5cec51a8bc301d628c69338bb09253263c92689871266510c6028bf517be1d4432c85f91ae5249644e8233048234dc4928b2928862caa492c89d049a237644e8bf717c22e1c43a8928913b22745fb856117c122762bb856517b922363ca95230cc1175e03280f3007601549e1804d1e5a011c00a80130022190c119972f14622a7451b84f50e521ae427e86e10de21c1cbf1830f049212f40dd8f3d0bae10748cd8bbf179215943a8888c90eb302c3a88bf680770194079803b0be623743e988752666478a43ac8dd0fa6227443a8a8e91bb4cfc81a824681e703cc43945d783762f445dc8bd317b22f3c3168d58849b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21645ce4113805206e401481130e9e1dcc0fb8b988373213c5d041138b525bec014c02916c62e8c0898b9f03720b745ca85df0aee27645138a2f12b61d3c3a88b9125465bcc5cc8b8f01d60f4cb478b97065a1cbc44684df146d0f4e014846f03722d8c5d18113173e0b745ca89d912b64a8c5c78577145e2e4422c8657087a089483242dd83720b744ad8b2b02262e7c0dc82dd12b606fc5cb96ff20250b760148113173e2e8c5b196f32d6a45dc07592e7173106e6272901282272184809402983722e3c0148b9f10d62e7416e8ba30fce10ec0898b1b07a221845d042dd805208fe42b8b9e8227044cb8185a88227404c554823f173a0f4c5cb8029173e06e45c7846f10a21cfc3218ba3022610ec5c8845f027246bc40b843f2f8e552c26c82f312ea0b721e9c32b00522e7c0dc8b8f2e0e5c3c215895b12ce03ac5d09221122a21445d1843b25de11e45c897cf287108fe014886b173d044e0dc8b8f25de26dc926880f0d16377cb8396f123262c6c5cb8b951f6a2e6a014c1b9171e11bc0898b1b07be00a45ce85e1040a19844b38915047e2aa4114833708f210cc21d8b9125362e8a11fc46f02262c6c0148b9d03722e3c2f082050cc2259c48a896113160f7c085823f172e0cb484984790e9e10ec7098e67174508fe0898b1b00522e740dc8b8f0bc20814330895b244208fc5cc83311746138c235884f0fd62e84426836f8e9e07da198c7e7245508fe0898b1b00522e740dc8b8f0bc20814330895b2442140cb638df717464bbc5c842058ae215f42bb8565172e08145544029847e2e6449e8aa9066e044c0dc8b1b171e21644318ba300522e8211fc113163606e45c7823f155214fc5d18853202508fe43198231a9908165ca92971731044e0dc8b8f040a2e4411f8ba325de26d44db88a7131649341988b9902262aa41b78b9d083e218c5d0436f8afa5c1cb789463172e382c5ca4113833e083449e9261173a044c5ca4331847e2e8c3a88205172206e45c792ef136e49344078331173a353451189d923262e5c5ca96ff17350cc643182051a9908fe102884f1a9908160dc8b8f2f9e5c0c22f8f07113203ac5548b99173a38048d48ba2837306e45cf85af174608141e98aa9066e08fc58d926701d6553cabd8b9916ee15a49f09052847f16bc5d1820524ce03ac0dc8b9f26022e74aa7836317325b945cd4205866211bc5c8820503722e7c1e98aa908ca06ac32a8ba3086e08fc5ce82290fde17dc7cd83f907ae0dbc5cc897b2d52354c4ad84e916550dbe102846f03722e7c1e98aa9047e2e742be81ab0fde11941148f9b07f255ec5bb86552616046c5ca919f00fe0dbc12d423f840a084458d8b911746203c21b81b9173e0f4c554833708ca06ac11f820b233e18842a388d108f21d4448789111732488445b87ef2af64c2c41e93a90b69151e23283ed0b02151a11fc46f17222e8c21b81b9173e08141e98aa9066e11940d5865503f6046c5cc85690ea245c46a983010c7a38744c191ca840b0f4c55481b9173e11940d58ee504122e44075811b173215a41028ba3086e61243a8973b136a256c49c823f26aa52542fc8b95172e518c9608b9c840b06ac23282050c4e3b945c8820903722e7c1e98aa9066e4eecb23830d19c240fa1e9d7ed07a62e8c9978b91101e10dc0dc8b9f08ca08541068b9d1636178408585ad12b64884c27883f1732182e3a794c28b5b1a2c4ec94dd0b5916be963833087a74cbc198c46f298d06e60dc9101174506e60dc886b173906e60d5846f0cae0cc40dc8eb9172106e64208b9906620f4c554868b037215642af85ad972e282c5ca41b9901e10dc4208b9906620f4c5548b1b0bc2195c23281ef0d1611bc330895b12be488445b883f0b5e20f43a785ad02160d1424492632af60c7c0ed8b7704ce182c0dc8dff172d0f4e58d85e10cae11bc08f856704521984772895b12be2e4491088b7086e203c2d783d328750cc64208b9908ca06ac3458a9b1552159c43d81e724ce03ac4308ba126a23c3c3f785f712ce2ddc76a83d711520cc419c830505f204d406a948090f711bca604841aa9e16a620e8b90837f18bcbba411382261a2cb788d1f15522e5c086850304064f2c084887b005506e603b83ed037205b413781bf23da16a42f093611082235443590e891ab17842ee8bff24923022420c5a910824d842f081b11072524446a8be10e9e2dc48d9887491ab1d3c46a80b310c62dd48d98bfa91ab218c5ba893d17f518260cb843d08f2235448789110c12488445b97ef1079331e8478cc68d231a4474046038336180a23ac77f08e929fe03b8a7e937b423c4de4419af6a106286fd08f207121f62f4887c996b08dc65a466d86e619b285fc247290142ee0839366a16f116492149938f6e264a71bc2351c6d374e11b8dd2a11f423c34550b3a5ba1a2a855c4592c7a1234209942b06ca09f2777c2390f6a09f26c5c34f1b1537fe1a28dfe9c8311647774587867a161a52bc5cb14ad292e2c58a4a896b06ac72044b389664fa425a89aea14b107c5dd46018c024842301d0a50c06180495050a58c961f9c49588bea13b10ac55e5097a4da2aea845c04f01bd32ae6558ea2a0cf00cc16482d71c5940d6185820aa05708dc34086890e363caa814c11f287d3ba677491e0a02710ac5d04ff1a9021e9c54b4e939d26) (q (ReplayFast.packedGroup 6 0x1aac139822a8cd7096cb35866b0aa22226179885fa0620b3c806466b82ba0e9c52d866a81c70d0419d800901ca149c010847d09da5074190815d01c646d42a788890d9b16f498840e380120d04a0e802108fa13b4190815d0e9e53cc2408a8d01be074c19d93a10fb6096c072852d0a5e583c06a872906860c8c42f857f0b4a296c0bb8b9f0f22263c92694430cd6038c56d8c1d2b8e321a335c8891589074e004802106760d041a1847d09020af433585af09da037ca0e80e50642141c296815d0f821b3442f8959039e0dfc06c85f509e217440e9485f82ba53cc23d83a710be171c2e285890c3e0b7ca18485f8e2a03942978ce129ee19dc42387748d9b141c8da854f06fe5502335c481067600246eb82bda4fe2e6c0e7400989021b3449c80090cd6217c19d89912972092c359802106821a6447e82bd0902233a47ec2ed1e41217e49c84810682217c9cd800490bf008449c833b0902002433586cd132252e412586b30d310af614082bc8d9b002449c802106760d041a184810d9a2cb40dd885f180e061c0b597531766516c1f288fb919e4172366c009067624e4010834109021b32475c2c50cf21a2424546cd830e37f4ba9945b30060bd436686998d324172366c2ed11fa3c920c3c6cd2bba22c40c388cf85da3c62458d05d204609fc74d46cd8dd6061c34cd023050241fa0c3c00505da4e6c0c38e6e8cd70cec010834309024a0c96189412ca253ec1f886eb30062e7c58d82f528d223ac17681b31cdd002619d8939090200241f8c3732ca254047ea40099272008423e848100122a6482e901b05ea0bcc176905f1f323c6402f8c9120b61de434c4009867621941a0834300120ea415e83b1075a526c826906905ea1364176906b20da3c6c4138c91119e31ca15ed023000a0bb49cd8f1280130cec432846f07e223ec69692010012408c00282ed1e26013456b80c5083240944138c4a8013094c458800900be19ac36689cd14fa0af41fd949a939b0bd41798fa09273120445c48dfa1960ba48be48b9a01a0ba483c4851a2a618a236ec5c70b86162c7dc40758b7a170403a44ada00e0ba482e4255a2be0ba485c4209a00209fc74541cd876209541f840e3a582039205cd0f505d212b2038caf31872150464c827f05ae4242010c3410686120417782fb05f201c410481cd004202e454b85af01c6031c2a8865b02eb05d416b82e9213505d688e82cf219902e617c807105f60bbc23e84810dba0cec240802125862644a5c824b0cee01c4177834102e9008603882f905f60bbc1a0847d0902008405c86dda5c6526c53e93d9000a3e7c1fd88e70e8505d60ba95c30bea23841cb8db4839b144403882f905f60bbc19d834108fa120401091e3039a02e4971949b14fa4f64c0180051f3e41cc1fd8c9120fe02fc46f9290839b4b0c4c885f729724c7c1258e0913f219dc0e6402180e20bbc01045419d420b5c75644ad8a8243d2104c07105de1204c0d848106820cec038885f041212b496086dd23c6273431d864f05de600c19d834113c624e49d0867704d91b760e788512586264433b8397129512b6240807105de12b4c0144eb9f0a0b5488e44ad86820392104c2ef06760d040ba92c101ca600a0bacfdd26e2011c54b407180e205d41a0834301ca25d4104804b2c5e06242c2847b095a3382104c2fb05f20d040ba80e52d1214b4293852f274201c46d6833b2c1e0bbc11a834308fa12041c8886f10ca216cb1381bb041209b40b587ef173a11ec1d3839f266a20043ff88ad078e33b45c984f50e2e25ecb8d877f1b7505d6177833b068612044d591e310ca53ac35c824b1736589c3a4801104da05acbbd8481135611f44378c4902ee29349e788b9178501c6177833b090230ec2fa807113564c7c60a4071890230ec2fa82ef046a0cec1a083432c1e1b7403895c302ea068c29789751ad22e543fe87ff1fa213acbb9983d08f6484c01982cf1b2d2e56bb6852d0b5e17d427885c3172a1ad46bf46dd8daa1b7261dc2ef090231a42fb8c3a99c3039406f852f0186462c665c82d1f9d31a693f8fdd135530ee240833b068601c4616c8652c4d30568f1927f19952e6e35c9836972b17d429685270a5e13c46b485c915ba3f3a36ec6cb0dba14b42784071982a075c9f294190b9a01c2428c64f0be2214460a93e51ab601c2104cd7b041206a41364b93b00e40cc79082cf2c1e403a595cb2b1ea60bb48904b2b85ae0b547c54939867621948f182ef06822b5c02695bf29f619e433d977b104625d406f81772c5e462c01982d70461123e24782d512712a6e06b8abc946f448c16790d6943f3e3417390d6927b3be41678ef692730b3c79b49139cfa09fc7a349119e760b6c7b348d58e364f4a468c2c91ec5229e50f8f7505ce42f244cc72d18d121ee0148b9290a302cc03394bf1b0209b2247c48f1ea5210638d9762907f069c41f82e105b60b2480194b51e2920fe81382d5059e3c5ca5a90048bf30b5c84345b58b6a0b5c16790c28b6b426417491128b5f010c02581ce8b5b17641ef45a9843a160654984828a8f30b461c8c3a89d334c480844e59d1e0b3c74544df82de5202219c02910da2e4a1efcb631746513c5c743d381d64c5216ec43b08f2243c4899221249a08fea3a9210837310f4951890f2d89044e1f691ec805300a411f80290226) (ReplayFast.packedGroup 6 0x1eb46254179990e098c616933f23c60b441cc82a902f21f9471642638b8616e427c8c87185a16149f486bf046618742c485c50c1e478c6698263053a0d4c9cd902b0a6e09f40ae86de98732ce40a942d18b8616142dc8c2d05a2478c1a986f502e50d4e2c2803320ce2b7c61c42638b8616e4ac6417985c630b48f1832300aa1afc11985890b1617142dc8e471c72419c63f8d67018a00ac13194330e0a0a7c6e98def06a605e2643cc2d0b8a488c8f147e5985a478c39480550d7e08cc2c4858b0b8a16e48338c7f1aa20314712802b04c650cc382829f1ba638543f28e30990331fc6b382e31aa131fe17082ed1c5931ce14f95dc98d70b5c16a8d6698d347f416a803298cb0f8c5d74c5f904e35b2625c61f0c1e20dc62f823118960bb46b64c5f8b0a3782625c23105da35042c78d5e88b7188430f85890b16105420b845b06d930ee0198c3985aa0b246a84c2d8b8616e42798c1d9bfa13c260ac16b06d913de2c285c30b72350c17682d505c236dc0198da10d720b4466982f31a2635bc09084f70552570227bcd131b56170c2dc8db309ee136c5584b31859e351a587cb3121320b9c58749fd93fa21225cac5851a5e217497249c385aa270a5c9c93d05ce3e9a598c2d5161d2ace2b8857d156523161708c6e8f1f23143c74b17962e3cfa593cc6f05923d3a468c8d11ea52c5e1648f40962b23147ae4b0f9e9a0b3c7984a9b95362fc2584cd5105b6351a580cb0105ce0b848514b019eb60b6c79747818f020b84488877f05ce42ba488c2e721511e0648887810efe53d256dc8cf2ae6058c52e843295af0b6c7994ad595aa2f6c2bc8ab295ab15cc2b58ab095a709440bb4acb82d205841d14ac590ee03244f68e4503d92a669988f1e93b7276c16a82cf1e7529f6a048b30949b170c4e64a2b90da21943a44a219d560b3c762431399560b6c1898ea28b9717142e589cc93e326444838e270592381a4c8c033059238923fcc7f92d4a1b7a49cd46b162d074e340867703a5232689c82e11ef1231617082c91e99138e43684e290930a5c51544e3804e138c0048c6702ba216c3ff951d03761aae3c5877f1271138e01380091f9223145488991109221b4a40886f0d56338435680e508fe25d43a080df0186254c8c584e3074e0724b408677283a4e847048a7289c7138ca9c8e0911911aae004948101ca319c296804300964fc41d38a5b173e5f8c35548499322009c004948110da23147e48a910b5e33840049481132216bc013886d12a623147e48a91109220b43a093949093254c42494f7231627c2424c00909062124225953893230024013948110da254c4628fc915222884241899129ee189c424882d139a54e420283a1107d28864628a20939b254c4838fcf0e8e20b49094991874e20fa49cd103059e42ba467c3a714b610ca462c8c5074e21b44674403880a100c90948fd8012120a467c009290203dc025875910ca009c004948111fa1d22462c0f70012009c49c8027118a233a4a9c8350a5e1d2249cd48124d2063447ec52d1141233e07b886f0866219442d8749173a5ac40b58b271c320f7a462c0f700125204444c37314ba482c52d4855902e0b7a375cdb705d2365a355c6ab0afa15ec5f046ab956215dc55c4699a1860b9c7bd4671815212e2272c7850efe287a256c4dd09ae3dfa240cebb05ae3ac223ecef105ae3b1215ec4dd199e456a139c77f1c5508ae1158953041315a45fb41d38bd2437a06cd06905da3c6a010cdab1b06163c6df400986860d0419d800910de036417a82f303a6082401091e3273614d2104c65b239e2982010c86f06861a64603802102d62eca010c48103a612b4010834306820cec004886f0d321aac139847d05d240241d8900083a703641a183410676002443786990d56301c01084810e360af492a8855037503661a183410676002443786990d56301c010847d0902001413982bd03a626ac10480bb06420364293924a84131394916828b04110af648682bd24fe05ac59686710dd51aae6038ad50cd51a66432886f00120cec1a084810d321dec3968005139a231411b82f505e6049409485690afa3c9474e8d07008602ba34cc86f0012008419d83410686120434c86ab0ad215f42bd888918be59ac635488989020d0c1a0833b00420024437869908fa09cc444966b119e1e5c92a87ff0e360c840e989ab118e030464388b1a7560e9a0e9c33b03a522264378be08d5712041a1834106760084004886f0d3211f446288b1111209cc355890d23c6583c07180f3299646e2444c889159522c6240834306820cec010800910de22c434c48cf921a478c93f84f491630d04004886f1161074e8f1960f03a522c6b35822a8d3319ac3a48273a0ba408c34c88b104e637f480848c5962a15c42b2857716122c3cb358b00911315dc2bd8ad28cd723146038c650aea2b4a08cc4cb0232153a1c8c3910ac215dc64343919902159463f422b92a62ae20e9c6ab06760d0c24089ab10ca2e6c3a4888302ee1ffc52640e390ca514a004c0e300120d0c2408dd71e3e219416a94532061038e004833b0902583c07182f510bd038e24083410676008400481d32c1e039429393a10fb6038c025866b005a004c296847d045622241c846ab86760d0c616926487230c84a52803684570474837901f0722403482c8f9d20f6))) (q (ReplayFast.packedGroup 6 0x5714adf82f105e60bbc42b80d9030f21841a28343067e24340c38b61176e31042228c5a921b0d0c6f48aba8fcb1e9c27b84428d331a6417682e91e6113de27b80718f4e0d141a1833f10d601c43ec87cb0fca56fc46e94f312ea08a45ac962f303637ac17882f305de47e45708d73294a1bb44868ab491bb1f9443585f7067e56fc3e5847b068a0d0ca7993a116b216bc05b9343033e2374abc86151ad207f49e048dd86860d142d780b729e64e844ba85f708f6218419f819f2af21fec2ea88dd08be2aea46ec19f06423834477804b27e116be17882f3018a13b49d585af073e0da49c347e590d60d141a187e5152e0bc417988dd12324e249ba4919844a110a46ec86b068a0d0c43ac22908851f9619f841080e31e9c19f908f129601c43db848b15c2189c309908f14ae1bb40e991f50b2a4c5c9d64071867e252c84787a70fca56fc03888cf15b60bd417780c5009623ac01591f906be384413e86ed2b251f9684787a7067e14d49c491e3119e2a5c02987a90fca12e42f4863f100a295c6ec47e5867e17cc98b90df0fd20b042454071867e252c23d8861068a0d0cadf88cf016e01c402594f70c7e294a038c0b708f617dc9d0981b0392070c3f2957900e2587a3f2c0b70396070c5be957900e11e96adf879b818a4eac4674715ac3e15066278ac8859b0b342a08ac70ace311a2a0c43b0872306a27bc34501c9120602690da8823478c29a43d5844a23ea1a9c45f29950d461d0843285a30ec462042cb81662a8412d42bd9fe615e4b4c4263a7623152118c005282508be112940c845b25b43cd82f5036f2d140db828f04ee12020dbc1b50bf20a0c2a041b5a122434c1418eac82e705cc17682d71e9505ce88682d51ee903be2168cb8810b2c2417082e71b9501863908715186900e6048802a80431614010817702f2018401c82a702920dfca2d403980c2013401c861f0c1e0214bb483511b320e5c41b82d115750216030804d0466021416b803305de031417986dc810b01840428c91007200842c281790f5a396c7238e651a72365426d81b316a1018601c80210b0a05e43d6861d0c1e14e45f580ef1abe359c2898d6080731e9c13186b90b0a05e43d6861d0c1e06dc03080391aae14cc6344039a4fe34942c281790f5a38f401c86b9004232444f1822f1c86379c71f82bd156e33e42ba822c80c349fc119861d0b16170c030804d02e606d408a854e836b00842c28039045e2adc0bc8fc682e736440d9800680c31ae4010858502f21eb430e860f180214cc4cb86cb18d235ac33a8d650efe358201cc03924fe098cbb4872900420c8c0bc82330b0a34946c680611c860aa416586750696392436596272d1e213c5948c01113a21d40da888c80c349fc692858502f21eb471e802109b62f7a01cc26324fe00842c281790f5a00e40b98297036e06cc6c784db148a3174662891905360f8c696981500c106de93f976900421614594417384c649fc35c858502f21eb46958d11007e05cc3a488790a2234ec372800682e71b842e285b92bad00e693f82632ed21ca4010832302f208cc2c280391a2234d415482cb0cea0d2c36596272d1e2ca4600884f036e227444688dc807349fc1319769004216140b98d9303662d34215803910622d6a0b9c58502f21eb430e860f192219d429986ca804308c41ea960f067605cc118802110622aea010c23107aa52d40b983530b0a05e43d685890b160e8c1b880210b8a08c435c89e30b8e0f5c93f83532ed218840a582fd262a087a1eac23106a616140bc87ad0c3a183c299980d07aa00cc3d3952c82e708c493f817308221f94179800902a213da208c173046249fc1a986b90b0a05e43d682330c42187c02694b513c60d5436e80c5082e0e6401041738466187c0b98411009a052c17f82de882305cc17a87e482e708c493f83532ed218842e185c50b8e104402687e505e605cc178820b15861c6c3d280e324aa218c11147e586a608c42c281790f5a188430f8033082e0f5441893ce87ab0b546af83d51a81104611886b90c42187c2e185c50b7251ac12582a905361b7c0b995b1082d0d4e11882638b8a2e6c2dc8d99082108c62c2858b04c60d4c131858502f21eb43f28399189608c416b8b49006530b6160827c96930314177804d04660bcc79c86dc8fcb098c30f85890b1617142e383f906da1f9402683c48fcb162c2c4826306da0fe42c281790f5a08cc31085c718961af476a43d58b1e35b2118c2630b0a05e43d68e4707aa08c49e783991b2a0e241fec86510f50f562c2858b06a701441cb819084c7098c71c8e470b0a05e43d68e5b0c3a183c1a985390b8a171c635803305de0f546f783ad2cae2ea2131c35304c60bbc635803284c7098c2e285c707aa1874307858502f21eb41a985390c3e0ff43f28b491b320eb441b82ed0b0a05e43d68d5f18be32a42498ca684c70d4c61682a704c61af4ae24b8197022f341f08baa985b0d4cbb485c50b8e0f54310861f0c3a183c1fe87e516920eb458e82ed1a8206cc6864b4985da355a3f2c2ed1aa90ff61768d4a86a70b441a98d990b8a16e4648880486a70d4c0198c910b0a05e43d687e52ed20b5c72d8e471b2a38e47328d3909b606cc1fe8b488fcb55a41d18da486a7013411982ef018a30dc179867919a61b72168c6210c3e57d2131c58502f2) (q (ReplayFast.packedGroup 6 0xd0c19f877703ae21ac10181b100e21e843d387a902ea2d1442b85f710c200141d481a32c261fbc5798805047a10cc23d927b017602e41338c2707364c1c02180af129622b438582830d8a14f43ab898111fe16bc1f94283946e0b5c17490a084cf02ecb0981a304cd08f6430823c84cf0bdc13380e526864c5422a86150c4a4a2205dc2f905fa030405d853b27564c1a117c375073e10ca038c28303ae031417982f5040621ac1a2834327560af403880050cf230dc733822f2dd50af66ce820285075d440eb4263902e454a116c45b07f1080e43581d7068a0d0c19f87a10f4e1ea41168202847720ac411422d80ee08a4c0d82f309da013c27a84e9205216d455342038f4e21ac0eb834506860cfc9d082290fb63a2c1748e9a824b04a40928e7d05d239c20ebc34506861e843d38ff113aa0bc4179869910d621d448c819f2f9e082ca6181e527120b1433c8071138e4f6c0eb8925086e58ea0ebcbfd157e15745f941a98c4e34ba0c3caaf01ae2f3206cc22513550016435800510c201c433f8679068a0d0c19f80d9030e1e843d387a903ae0bc417982ef0992467ca6185d103520a0c3eb86c126325edc1168a3f0406031415e89d4845b01c43d487a70fae1b0402784b11aea275411d8263036a08b41768e70850710cc1ee8a1111021f6c45341d78f4e0d0c19f81d708660f7457941d78f4e1ea4038867f0cf61f5c0eb86c0845b0a0c116423b90c20d141a1833f04761504165420383ce117c08b96331fa5075ea8a83a72ae6014c5d883f4830f001406c886100e219fc1a18a2d157610ccbe78eaf022e0604467867f0cf219dc45640d9800a2184038867f068603645168abb08665f3c7578245022d036606c8343260503661a1807110c2001435986bd1762425a05fc19f04060bf498e4069809a516c1aa90b4800b02fc19f886b068a0d0c0eb8227000a0fc42194005867e0d0c1a280710cf2001405f86b910d6075c11391e30cfe091403483d501ca165416f4069817e01c4122833f06860d1400286b910d6075c11386b30d7a478c43080d93006261417982ef0a8e0e8c1ae8993030e340403480b28a8f21ac1a2834303ae089c03880bf0d72600c17782f3000a03644c28245067e0e5c0c392b5015602cc9de950a87ab261461b949a83af01c405f86b30d7a0cfc8f1886b068a0d0c2fb81d7009a27e42e985cf09e208949d08a5883af17dc03880bf0d661af435c833f23c621ac00288610cfe0d141a184110f3e09144fc87a10ba6173c278822507aa0364c0181d705e602bc23885ab166902fe05f886b068a0d0c3d38918817f02fc3d2807084c701c437b88610b6a08ec13140bf90d60d141a180bf119e012c2769342876b2b6c3738432817f01c4435834506861f5c9a183b512ea02fa1dac04b09d902fe219954b06e90016435843105e21e9c1a1846d07ee0bfc17e80710d2e0cfc3bb87a90f7e478c35e8005076a44348b291631f7a02fc8af43b585ae442c8888e051f62443c88388270d8a1c3429e85130a8d00161a1834500e20bc417e87a70f520bdc34b8777044a00147cf9023076a41fa3dfc343068a0bc43d393428f4b0d1439e80e48f3f28b42194715846e0b046b945f9a11a0ba487842bd8b5e0af455745af883a10ac5738cbd0ace33022a3c7572c9e1cca1b4d49305e23232166c937114508c657995bf02e501c6038836900e208c211dc33f2c3d08c619f854680e30b3411d823100e20d1419f85af0f4e1ea44538af30f4a0bbc46e92ab1d3d16be166807105d21e9c3d485b50b5e458c13b90ea8b6b0ba42da82ef16660a3e14782771d7516d617482cf04762d141478ec68b5f0bbc6d68cac859b21ac166833f06d2151e21584f790c22e2a1b4c343067e2df2116c7a70f52151c27b87a106d206d47d282d70a7a04a484382f10459151e17982f9168a06d414185f889ef05d41778d5c86d3326c86b82ef05ae4282116c22d068a0d0c19f84f7044e0da227bd4c319922a8c2e88ef2845b0bec3cf822c89930bc41798cc8859b08c4038833f059a56fcae2824b00a20d141a187bf04521e9c47d42cd868a0d0c16684c90b5e1e9c57944c9868a4e841a1833f04521f6c74587a70f520da6c0d900f05de0a0c80042cd8f4e229a131c34506860cfc62a8ac90ace15e41318c512d0e313205fd1a111d202fa11ec343145908c619f8249086601c41a2834310c208c4213842d15ea21ac3d38ce515e615cc2b382f319a24dac66d4231867e0d0c2198249217208f45084071867e0d0c43080710866109c2168ca3142101c64358231068a0d0c11487a700e20bc43f284f7152d01c611887a7068601c466981c909ee0e7c54b869910ae0da4179937509922612038c231068a0d0c19f8071049601449f94071830a01c443087a7068a0d0c19f84f7152e1a6417a82f305de215c2a387a913aa0b34a3c96af0e290b369f893ed0aa65edc0cf82cd0b55132685985f7046201c423d87a7068a0d0c19f942b1c221e843d48805115a16d466981c712960bbc95586df0d32275426484c51219252e05b8ff123564c4c71745b580e21e9c1a2834327e25edc36f82ef05f21f942a985b502ea243623885aa8fcb0cfc12580512b8a08c41a283430fca17dc0ea819f10d608923f2c231068a0d0c4358228846301c43d38345067e1f94adf8231067e) (ReplayFast.packedGroup 6 0x2aa23acc62b10b61d6452d83a70fe216b23acc009145614bc58088650a52520438d828d2a3621b4974885b031a54343ac852125a2386c99a88491569007e43780891456002400f862b106a14bc294863f290205dc38d828d2a36382442d886d25d22c0499b84011aee120c2d681c9057221245c385d916c22de4a278b8c8b5b05dc52d83a70b5a2e72146d6ed24a9007e0448009051a520400f882d10b6264a00fc089145621141468009010a4aec2db800929021c6cafb808510b62194436801f3072589ca8d83438eea1e02146c089108a28ac293828d006e0314206800f10d2484c2e6834290d3171c1a1c0f706850a36515852d108a002454884e31f9242c46bb8da9242620b4146484581ee002430a882309c652041078d689047189c30d86210c2a102c69745a5818a4e0225dc81d22a502260048c35135e031425d88691f1e190c21780e514b60e9c04444bb801230d425d8401081610344d780c5026213bc2d2804b275610bc07b899b0cbb22843ac45a5801204c427789af0cba18444b485a510de05dc52d83a70b560024a8384830fe22e84396947f065e216c53c8213155119761d38a5b0012541c241813109de18a431586630fe2216c32e820f14f119765ce85ab1636178432e895b24422e8c5c78ba114f220243f38a4f107637e45cc47f182d62e7225dc009186a26bc06284ef23c230dc8a98689266e19b4227848302d61fc41d384bb0cc62e723f8c0c5268208e40b1804b27562b3459c8cf68bd71a642f58df48fcb011ca3547e38cf250da16ccec105b239da3edc5c30b12303a3ead1ff19b91efe7c28f830ef23e1a3dec50b00551e9605587aa8ed33b6c6de8ea48eaf17a4402470daaf60fe2373c0211e19182e235810b04ca182c12294a48c17182c235884f10ae55ec3b4833d1ca2545433d8745186a53e44d7460b8466090451c884f157517f61f183af865a0b7203cc85b00f22d9c4368bc510de2f0c0b58ba5179217f47f785fa80f3216c4378bc310da01e458f85e110ca2f1c5e2816b174a2f242fe93a70fce2ef47f794dd075e33d44ad8bbf0862488408d860b107517fe39f8a2a8bfb21bc5e1816b174a2f243738aad0afa17fc5b385fbadc617f42fd45ff8dce2ab42ff8bbb179221bc5e1877702d62e9403c8b1f231e256c9109461177e1d5c52746e78bfe2eec4378bc302d627dc07b89c5042640b41a095048bff2f244378bc302d62e9437380f7163e27143868bbf0bfe1d5e43293a68e1b084c2298e4e8dcf2ab4197886f178615dc2ef8bc90eee05ac5d289f713b2256c4af893324424a8c45b8a6516ce2efc03c811b08a6467c58f807d0332320c9c1928516f62e440b688651bd65f745e3824102ee515c3a7893a8d8307240aa4699830631e234bc7a328a519fe02686b3049d192600d801d2e0a0b122ddc7f10e290e16be8926319690de60b0862885cb27441c282e506f233c21c2c3850c9116be0a58a768b5710cc5cf45a785ea12122cfc1e708be0d3c65a84148abb202439587e284ef28b443d403f89aa1e1c3c2830d060e3fac7dd90ad21ca00fc13b805f0d8e5c8412b454790920a521c7c32718e10dee1cf8375173d0de61bd838f06f244aa1bdcfed06f63f9a2a0c7750f0d0e161c28f6f06f23dda1c2c38f070a3daa29dc9f9044d13a64a78a70899b1e1c0dd44c9867a037a258c6b5006e05746b9445ba9d21f048fd43f981560d2a1f9c9070e8d0fc69f68dfd074d0f6638b882287ab1f6434587c90faa2dcc266827c87030e2c1c043a9846608dc61a439babaa18a21bfcc5b187a31646298c4d10121ef4bc84345853a570a1a1c1c12756075219fcbd5179a156c5e742f797f615845f2425595e20b8c16d90cc848b1184b1e88590fd636143eb867905ee3fa442c82f70fd65bacb7b84612c7a36143eb8857109e20741a782551d125ecc51d8307196a0afc50797cf271e004412281950ba20d0c19f89af141a013c02585a6867f1d244a987972b7218fc19f43438fd628ec9c785d10b8e065442c8a0f2f660c1c33c884f2c7a3b8c8ea8a89143a1e5cadc833f867e21141688b7d065a2e2219fca05113a301c5968b89180216ec5f142d192223d8212ac85905ee1facb7590b72dee1184b1e8d850fae215c112822311963e4419c86b10df61ab40e48a1d0296541c61a8f05060e095472a8af1113a135c5f1425584aa281444e8325171109569fb82550bf211dc16842f78b8217dc75c822285972d7c66c857b19850af610885f11d69099e0558e40848f1ffc27a423d8af2159c5e591d1179d075e4628b2681fb011c7f040ab8f4e001605580af05de0bc419f807123c60d1407e800503460f3c29d8eb31182173c0ea8cd31bfa19e416284f106fd03f600280af05e602acbe782ef067e01c41a283430346465c07e84331282091c0eb82250b3e25f42138f0883af10cc1a18867145903f68cb9650815721ac0028345068602bc11e822705de0bcc17882f5067e01c48f187a904ce02ac27a939b03ae001c74e8e8d1d3639fc07e8e6e8157478c0238da5016602ac1ab84c707b213c2133d1e3273624a429a826719a65d4c33c82c484cf13d40eb8ad5000d001642b8004847b06ac26442038d66092c028930683af40a454f8ab101024bf205dc1151af902be1a188610f3e215c002886106863eb455d4071868a)))) (q (q (ReplayFast.packedGroup 6 0xbe7d9911f21ba3d4413f802e8d3b0bc4238916922e622bc7fd46698f2a261c34e8669193d1a76a32888c8cd32dc49518ce68b6706ec36584eb05e216cc3978b808b6745bc8788ffd076211c464e44eb89d60bb416b8f508b5329fc0034581af5a3aa224dc67b0d061c220c7c5e9031d0d0e1a18ea289331414567444597b22e9c2228b6882e305c4770916909b645b20b8c1711dbe13748b5417189ae05c2241c40710a111d61948a8088df383c8f0445385c239f2228c2e305da39d2227c2d721f909ce17182d71fc50966139825887df0b24763410581825074082802a87673f941648fea873b109403c425984b2453a139c2e30592449212cc2d72209094e87e82d51ec108e64e188d082bb097c11c403d809a1ae467040018012120c0048253000211440628841043a00f412c839720760e7482587b1208e1a8441397630e4241241b9870b1b4e144482187af10fe1cca01ec45100020314004803d11fa2104bb187e3043900f642d803d08a200040628da7001216041298fcb10da120c0dd97632fba19e439081772b7e16cc3ff870720961eb4a2e403d8012094c7e584510002007c10e9005074a28ac296871b007a20c40ae93770a22410482190490f461b94822425388a20004004858108a200040628009043a516c1298a6d09050966420976323120872129c451000200242d4800108a200242c08dfd018a11bc24197630cf21c84adf85b3053a0b8c83f902306123e7c3878087823e4e6a000c009034e28ac28884510a5a00fc622960f04de120c00082c9206240bc1298e8f0266135c0439017053e40cc1398311206d021e01a805b1b8a021c44888931a5a246c12c86690935094e13782ab053a40cc80b869d09aa1e2c3638dc50dd225c44b98d2d1236226c12c40018012069c228960f04de28ac288852d2082410c12987770f461e6482290490d3a1354362847504e61ba40008e9112e20a7469682572031094e00481a708a240f4b07826f04a60aac14e9019076623bc7cb43b38012069c01f903b075a41143639027107e0dcc237844723b5094e0048da308a2069c35c8da1139a076c5159043207a00fca56852d208240ec241960f04de144441f83731d22135c3c7829f20320eb402d80350a2211bc2258453089e094c6478c1f11a6235c46c92c123ee246c480889519260ecc6dc849907de22d4043478f9d2209bc82282b704e60c448244451801211441ecc3d905c20b54813445180121a5c2db886508a11e066a182e11b411d660678013099a169234bc697208e0b84791469785da39ca2e5c3972cbd151e9f492c10f5908e6ae782b681d31e8c3cc95931be500fe2a38169003e03a40268239018600ac3138a2b007e3e4ca5a960f2742172c7ff81ec8b9728e401d454781d2007c515803f1f2614bca26852d0d7200240bb85470d2e1d644e6885d10e2172a3acc64f0ca6172a34bc033059227a22e5c01f145600fc07485470a5e583c35c80090d2e219443685cb0376002c911889d13e11a5e51580e90a4e007c35c80090ca21a5cb44854f0f32293234bc04d11de507409e936c8a8f52d4b078f93047200dc2068fff273503a643280e8899b148c8ff8b0d02f250021eccf1505923c5a074c01f01d2478c1ec8397145600fc26697dd244a1eb2266c01f07b2002407491e300aa28ac2948397047221b400592e928a61c5c5a38c3b0faa05a41b881eb10ee01549c697dd0f5a0254383913488af1e3c58a40e9803e28ac1ec80e9072e00fc004817704a21146436945281d318fc07443d987b221b497443d99456007c01f946b123e0054aa3933f00120db4569946b008e53ac34b9344807f36643da839910625b9c99f8c48803f002400f803f290226bc38d883108a100fe00f87b5001200fc266883109062a2c54984e308ae1134ac383d914951336004821d007f00fc0048a2b186a0314073804f01ca007c3ff8780807f007c00485110eb230d42778131099a1034205899b10da1ffc0048255186a031451e878127560704782968109ea13742a38a4118c2395434e803e8f03002451e8255028e3c14b4084f509ba151c5bf44cd80121d6461a80c5003e4d0400487ff10b621b42664759803e002441886b50a5e14b43ac803715223f243c092131f9e42c442e94c48f0300dc271800902ba11fc0fd831c8eb31d6441181e709c51d6600f883108fe5c54228c86d26ed0d0e13f9088811300dc2069212803f02245158009003e161431f834308fe1d6432a821308a25204296944d009653dc927941d0c4e4dea228c0891456114400f4759803e022451584e308a32284411871b145618fc2c280090a5a148cafb8629105a10343db8b950a2d0e46194982c851b0e442d5401f803e21bc044800910b6219443681bb25d20a341a1845109c65204109888912ea58bc1d38c1517391146432808910da589c42d8a2b0e36208c4c9925508a2149c4f789a288a328ac00480852bee546c95d91cb0f010d0e044886510da4ba4004848308a20d0c2714451889a114499b428d811228ac004852f051a16da1a1c4830802113c99b428d811228ac297800910ca14a4a40871b051a546c308886d2c4e216c0dd801f10de08e423f875904261fc4a8685211bee0d0a3f8c86d0112219438d874525d2216c0dd8a5b074e2e8c4aa8ba11cd603ac08d8b991682) (q (ReplayFast.packedGroup 6 0x29ca90888512d213144bc4351827e052403a42e58e321c6c38b89cb2d2e2ba448342c38aae43bc53042a3828e3112133c225188903be6a98d4d01dd08c6a5a894f046219fc1339045208e410c3c285ab071640f2133d4b5129e08c433f82e320fe41e43c585ab07164172118d08505c6412a0f8c6af160e3bbc20941af834246ac0ea406990d621b403487d70f961f6443088570f762aec0d7842b155e2f4c5b48bd913f62f44118923103e22e9a0d7cc1116ea2f5c6048c0328a2464c5da895b2de603ac13340698fb21eec436886b10c201a455d81af04622fc454d8bd71812300c3178573065617642a2875a846310ac5e98bcd17a215cca2192f112b907c60f88ae080d321b443087d70f961ffc034823113f602ac5ac87aa846301a45eb885717b220244358bd30c6227ec51684330e521cf43d187371c2208c43dd87d9105225245e84231957628b42199797174e2f4c0d789f904522c845eb8631157656649368bcf1412159c3b68b7c80d321ac55d8857145a10ccbcb81af08560cac6088bb5143201a439e87a30f4e1cdc708823113f208a494c8b2e8463302450c8a1b142e1ddc3dd87d9115a300c361862d11e2464c2ec816d12b6257416e9221237a0f841f192110b222e2c597880d10161244b518be50af2125c4a8914280d321ac0d7842b18122aec51684332f2e2ed442b8c11065601a43ec88011806464c2ec895b05ba48841f083e324222e2c5978807033e3c02034cabb145a10cc00880690a6a47d402a859e80d3004455d804d00d25074be741afa13a2aba034c86b00224e6c11481a700d228241fc41ad844a08720b9ca5d06a105a62168c0880e302ac10e4011801a02ac3cd8c3480071bb437b8703000657744678adb009621b43fe87a910c213bc61a8131018a00440c8842f1576423c4518ae080231bb437b80c5160e1c0caee88cf0096423c56d802b002210cc52e864908161b142174011818a012c1d0842f1142266c20581ed096a23aa001c86d0005003603889ae80071bdc381800d04964a0c0018994801b1ea44d740038dee423c376870304964a0c028800500060d7c616400594e2001454b8a7105520fe46fe800d0022213c0b480028023003454b86b3110e2aec54b82331b0a21ca006ca9714e20aa41fc91e30a6a17bc359824b002a004408f8021110e0efc1b98dfd10c6000c0b983f71f5a608cae88f27035a08c410d8145035e13ac368867509a20a8c17f9509001a11c416a891316f90a8e00682d51cfa3e344738efe801b44647f28f55224a3b1c0d98515001908c600a8011004252e48e981af0da219d20d6c6632c32532a0b4ca7110e646bc1a99803044600bc9f640038006001400180090d6605a41258013000606b433a8681058a4a0c1d1849b16221b4c8ef82a310060fe4941847b00420f0c9af8320835b000c0b4928303261acc12591e31bfa08cc3708009035a08c43f79441058628cc75942c3957649f44318eeb0446600a118c011002a00241fc8a9d2fca0c8c00988eb04622aec431884f037624a46b19443170225843978d78835b0054009801107f22a745f58abb24fa218c600872f035a5f8c9f88b2904463bac5e888eb18ca08c20d6d4b928d22ca2001c1692506064c359824b0026478c6198a71084623ac8a982c5268256dc34080030e0251040bb81ad10c62aea101cbeb1a16035ca8c838f1ec906b611986e114aa21cc30a89e11dd62fac6008b2904461cbca3e40038d6605a41258013250629c447582c50d021c24435886d077e1fbc9a091e123c6108c64081931bfa200c00181ad04060c141eb85d1035615346ac8a7482d337f438382a914e21edc3d6842302d21a2416280cb035b248c0a98ab682d30aa438387b70f5a108c0b482e5074631dc20e8c7d10ca10946454169855229c41198b130e461acc6e98dfd02d2216c42c848508ce0dc40b393ed08d6088c34b41698d661f046fe87030de61c1c15487b714e208cc58988030ffa1c8c3d684230dc20d6441b817705521acc3e08c8104821ff4538823316261c8c8f08e170c520b0c0b4958906e206b47b681ec86b309043d68423186608cc1ac8371260e1f8c31e886513c22fac0dd8b290e5e517c25a822286b30d640b393ed165231945e847e382ee21cc31d86631652342ca3e47c191da093a3dbc6b30bd221f40c989a0831f01140c747b5aea607023b4ccdf19aa15645f54295852a1da23c7c5750ae6301a399d1ff2cc11c3e9f18d1e831306243e081908e17190c40b868b1e5a014cb918b548dd305241fc46e5833e40d2362c99b11411a86111803b04510d6e1ad827c8d3b0ba48674669902e384a2e9cf0f303d16ce38d848b24aa49ba245c6b5038f1c6c3a2419d856e098415c8243091a362a017c0ab0386071c2e885c101ee0cf401784f323c60672017c1c301ee00bc0ceca5b074e21ea017c5d3067a2ec424d8145038642cc0d185d10b82086c10680f70362478cbc391df0cea0ce490283730aa61a042458d73037621cc44e8825005e45847fa915b1486163c4578b6f180a2fd49878bae805f2ec410d80f70ba2051419e91df0aa6174c2e083392f0e126c0d1848b038642cc33a86811ae606ec44e93ef06e6478c90285c70b9a56a4370814b064606740d0820d036216cc2888a9d0e5219a434e802f05aa3df47c488af1e15) (ReplayFast.packedGroup 6 0x213c0dd818906963cb408583fd278602bc3e9908f1a6e520419e840910c60a943218cbb0ce62274312896f1416472c4ed853d17ea2fdc5d68bcf14fa2ff46e68b8286970e2405787d3211e126ca408359109e06ec431882d01b20d2c4d5870d078608a42209259161e045c17f81fd22fe08ac65d4189871202bc3e9908f074e126c2048359109e06ec431882d054a47fc0298cbb031203644d5822b022e07f45a54189815e1f4c1d38053093610241528389105a47fc291908f109e1ce432184b5021237541658b5500561f740f28188896b126c1c48cbb015e1f4c1d380530e721d048478e1106b2213c0dd8863105a22742f996ff100a062c3788cff0b261f740c4449b815e1f4c84783890a5a4f0c05787d30e821ce4708849b13f258bc1d344b18296217a24dc0af0712126c29693c306b2213c0dd8863105a1f4c152864310060e9cb17804b09624eac01585af1a32227463344b18e821ce413580db2f1a26f4ae0449b8e721d04708852d278620b43e982a50c865af437883a7061e58bc0258589231633f20f1c58b03c6273222dd11b059e432a214c22313550ff649e82d517250f0e0f3845f08290e261c48643015e1f4c41b8813235e218c61a83c307bb1f4c386951487874d0c1c4c3c318690d6639f8358870f17cc378920c8597140ca364189930a11b458740af815e213c0c481bb0e7e3fc49968c348313218c0c48cbb10ca0ff40578189152e20c452d842715fa2f4c385966c831321943348189015e30d41fe868b0c8620dc40087d10b5e2bcc0c68386831302bc06e877707fa1d04418882d0a5a0b2c5488fc9139a0f740c48a5a85972194293882d015e0ff434586430296109c57e8bd305962f3c2b2885e85970374a8785c316a902be057883107fa296c52e8163059614b422d42cb8712213c057873f037632ec431822b20ea0b2a210c7f318490b2e43280d8815f0ff432180af106e46bc409866c815f02bc3ff8b44815f30d40578c3510ca05d41fe82cb2cd6108442781ba8843109c6e18aae859721940ba8a9707fa213c34586430596140c298804f186a2a5c0dd877f05060bfc213842110aa2ee2165c42705962aba204c03305aa2cc21c4c8651c250e1e1c483871fbe0b5c7eb43dd949605841be43c3a65a2a5a1bfc3c1045d0d660558c3481130d6431440839046022201cceaf0071016e13d805b010509a63ae93e903ea222a12bc23301ba036c12b970b0f59095e3828d7123d2470c0bd8908838b011c1a2829d0cee092a0c8c3b10d8e2d72074cda70439017e363805f076e102412b40b19b3208eca40871b10624ddc4368d990476520438d86b510621d2c9bb80852bee1a3c3d181c509a2308c69380b10b2e166413485331a5e18943fd87c90fb23b74580837f0866568407491b7078502c60e284d11846366411d94810e3620c49bb87a30d6a1d2cafb8abb0ff620041bf8045096202c42a5818d2dae06443418e6286ff2c04a8d82b910920b445be84dd09aa11dc76641c59b3208eca40871b10624ddc35a874b038a52cc065826912b2543403486c102a509a62cd85990b4907166cc823b29021c6c41893770f321e8c35a874b2bee1a3c24d8c23038a166429985a50c4a1fec3e487d91dba2c0421995a101d21a641ee826908b21fe20e2c49b04763664a40871b10624ddc3d1951b1602071405882b910922dfa058cd990476126ca40871b10624ddc3d180852bee1a3c02282bf0ff6200445691ab2b4200ac75780b0838b08ec6cc8b011062126c5f294810e364ddc3d1951b0d6a1d2cafb816d0e5210cc0c688572dae2bfc3fd868306fe12c40e2854b099d0dfe15c884908520dfa24dc515093612c411d8d9929021c6c41893770f46546c5808849096914566cc823b29021c6c41893770f461ad43a595f70d1e166c27a8d3d096112d66cc823b29021c6c41893770f4621ac3dd816d093612c415c8b8711e22e12258cd990476520438d883126ee21ac68185b68937366411d94810e360214afb868f09360114052818b031a057c98988ac8937366411d94810e3620c49bb87990f461ad43a595f70d1e054c27a81f5060a014c2918529020e27b4a058c20892f109c14642d185a20b6c1708f3488f708942db426b818a030c5488fc9242508ee418823b0096366435a826b0e9232949bb887915223f24633852d0a5e1c5c858918b02c200ac7e48a910ff620043ff8c172356547442482b90d562e221bcc5891f9208dc38d827c84773664418826b15223f2423d823b06f111ee41887170e6e1c44435864484cb09942714379906209ac6cc86b50e96149c7e4852f15221e8c025838f04fa22b43d987c906f206421c7c2352aae1d4c4f5423b8d021a1c34186b50e9614bc2938d9904d63f24548804b0ff6215c074838f0476462c314816100550e3e6cc87a32b4209ac60b86870d061fec074880110ae21b4435847b1f5a01a4506815f071d11ee341886b04d6012c6cc96d708660f0c06d80c10afe5f3c13343c38d0e00ac34c815f02c626e41ee426b8096366435a82370e36122c61b80c50e9621ac3d184b104d61a0c43687fb100203a4ad0802b02be058c4dc879f071f162c1528eaf12fe3ae455a426b846e21b4456879e81d309ac07443598b8a1f6a1a9c73f009a039c06185ff296a0efc072960f04661cec0bc87052906))) (q (ReplayFast.packedGroup 6 0x403d886f003e05a41a38079007e103c11982c102d606740bb881f06ed05de00f8233162505ae4378079003e000401f840f057e05a4121807b30520d1c5158233053a37740a080a7063e0e741a7881f160e2d643b88556800301ec1a0886f00f2112c000813d028e007c119816b0d6619fcaee829f29da064a0b5c07b10b60d0443780790896000409e801f009a08cc0b58a2b1b4e32c459d80e711c6419ca65831710ee340436c8619091a1af443691cb0d9a245a0b5c07b10b60d0443780790896000409e8147003e08cc0b591e305be583cadf8595069e21b433b86791bf615040dd416b80f6216c1a0886f00f2112c0008147003e013411982b7033a097c436933f296a21dc0dd8595082a057e1838786803f21bc03d834102ee01e40c6816b02be0d2c00f415f840a007e4d78131186a01e40c6816b018a01e4b1e82a500f603dc00f92b51c1e0e841cf842f0a62308c35d95592c5e0d3c0af931309190816102801f042f08bc109c0b102e508161028079031a05ac245801f07410816132807a831b01ec22697e082d701e4225885b00f205ac03d80f7003e4ad4707838914ba0dd44d7818d0b3614c4934416b973a2d8c03d80f7163605ac5c796b7174505ae0b588650935080e14682d080f721bc03d40b38cf25d6203dc20310ca01e4059844b003e21b4207846f256a1c6c28b807b0406219403c844b01660cec00f840f10da071c37e848b04262bec2f994032b71080e03d80790166080c00089af026213bc61a80c508960b0400f886d08de4ad410994d10c52207c0e08c1284070cec03dc86500f2080c004800129a221b405980af003e103c95a84130c3e186403d8b01135e122cb13838930720e84a8d820513fa2dda102d4d50b6501ee03c80af0166007c2078203001221b406293ab06ea0e7c1bd807b2c4e0004059822127422e740b5820516ee09b49fb407b8166007c0048079015e103c06293ab073e0dd410187b51e0a2c6c5bb807b1551080e00480791aee21b442d80b30406084c4d7871b0896007c4328f9b0712122c92a83a12a3629e41448b76842701e46bb82030bee216c05980e5018a07049d580df2ed2075425785cd0346084c0579507003e0e7c1ba8a788427216c041839f071221945ce848b1c3216b2101c0b309c5070e77e82ed1f8502ce00481c301661acc12582df01c721bc3ff82128167085c0e1836d016621b48f180e3015e21bc01f807908de4ad429c40b381660db410b886d04061d541838345060a28ac10b81c305be02bc437803f1dd224fc1fe43458386085c059836d145621b41018755060e0c14039886f0aa60ff2101ca2b06da070c437866b073902ce1b6821703860b7c00091e310ca08cc02395c50cee1ae435e8c33015e21bc42d886d007e01e423792b5074650f429c81c9068a5344a54975301663f4c9de83df1582080c1d58c0717663064a288c7487570cbc44c9519225244ec1d58c4287bf0f7c1f28a9f16a60c9c54043df9766273c23a436da736085e0e180af10de0db4adf867700120b7c03c804d0892085a1b6c079007e103a16fc86f29f605a210bd41d274229ca109c04d00a200fc1d1420fac1e069a0e1c0af0385072e314882f1f9d070e0e1886f00f1070e0e582430386013400080090466479c9cd82df091a098418b41cb83860134119886f286e19ec9cd8975081e2154109836c838721bc03c803f081e0ddc39181690012090c1198e11103e2c4c24686190c3e0904107800104423abc2fb81c3035e3f320e1c1cb2d3e070c27d420f800208cc10b807902d200fc1bb82430482103c391820f061a0c144d68d99091a207c5898ca1198d083e000821700f200fc20781690482083ca688233057e3f4a1bbc079046605a4121803f081e002420981eb11fa529c1a7824110ee0fbc1ef872106ed0fbe6ee809104410f7e0b48241046601e401f841310ee002420782430582097c18f806306ef06740c9cb1319f638443484177889601e201fc16907320e5c03c8009007e29c41bb824302ee064c2f482c121bd05de0b483970732002401f886d14e20ddc120824310b608cc0bb81bb084612e491187071c221c843c34377a3c6481459e421382d6126a0b4c00910ca084c0b4821307de05dc432837710da0f7a109c3ef02ee219499f8433174218d41ef849b0002084c22093cf08450f7e99f954728a6002c3428250842705dc2ec816b0b5601e400080af256a383c29c8b972a322aa4109885b07bd0fbe1f7800110ca110424d816b08fd126e0b48b9c88ff0fbc99f84d924091106b2896dd02c619ec3598957268a461a1f7c0af00f24ad42f48a6887670ecc1f78ed287670b5c1718ebe84e709cc1d9440988a23b4a1fec65b073b0e741768712873b45141708f8486b30d6416b82c922650a6617682e1227501e603c816b07f901e6436886500020e746068c0905322ed403c935325de2dd44db8213041e493455e918f165d0ff6432839d18110e261ba80b114b90d6687b82e3221906267dd82d71f5d02be23f8000804f009c0c480af069700fcace4027804e062605787d32ae60d6442781bb10c602bc3e983890e821ce4152849b2902102484783a71c2206241a58f2d07fa10a42fb8181088200bc65d86730baa59a444e4441815e1f4c1d381810bee423c7ac802b0a0e19ca1fec49b06b2) (q (ReplayFast.packedGroup 6 0x52c37543c58a5a1494295862900020efc99f80ab09dd08c610e82310d2d0f0605281aa852309fc14890e082cf059c1dcc4f503550ed6000898508da1dba1d7c0a903550eae96081aa87134c8c0df437f865207da1bbc50306eb505c0d5436f8ea607da1b6cdf301c90cd6189884f066a109419d436380024dd49ac4357884e00a219ac313066a213c19d4335866a21641a2c00108562f4a19ac00110ae0d1419a831308c6302c3a7863103560bf42bb865912b624cc1b1926706ad0d8e00080eb021a4d545e74357800206ac2318c0b05fa18c49828b21174e0d5c33781f686af20943058220868b000432b8e5d00020cd65dc831388561074000884f178e4a6c1228220835706ac189834517c50aae21a8b3e835706ac1898be710b22f841558be5066a1facb7b96eb06de2f7219ac357055706ac4278be683570c4c0d5841d177506ae00081ab0626109c43d41ab85560d8c59181ab16d60cd45f096b721a22ea20d5c2ab10c60c4c1b18b2303563b945d483e317c20d142f083af17c50d8e0d5926b055616844318b6b17be06ac5f085d90c5a513c76b8ba885570aac1894357862642945f2434d900e49c20d5c1ab066b0c4c215886317c906ae189834d17760d145f18be103562ea419a835716461b6c2fe435786260d145f18be11e0e5c0cbe78bdd156203ac700433580020c4c0d58ba908760d345dd834517c62f844ff8b6b0446089445d85fb25464b8444e820512b607dc08785031c06464c05189f50a9e2f7c31f833483570004189834d17760d145f18be103562dac1118f0f24f607dc43d83e706660a0a0d5c313068a553c0d5434d883a0c4a004c5c30c3a39340048e24869711ac242417d9e1e05f21a3c0ab2c990d1643082ab88562f92126c43b07c6066447a41ab83562f745f18be1049a256c1558be708d20d145dd81e712ee4e3a1a2cbdd17c62f84126895b05562f9c20f884f17c909365f08177049a2eec1a2841f17c90d165f1824d1776510c5ef89ff0caa2f744278be7146a203c5118bdb14ce5912126d44317be0d8c12642aba4423724c2780eb24ce2eea144c001045108fe1f182dc83d710f441c8861037607ac4ec94670afa2accb7f8ab083d7000441c8861037649240b687d10c8217a42c2895b12be32dcb799177254622dc0758751047e0a2443d89d70556205c1a28b1d175a17ac32882bf2316142c0f580d2868b205c92493c300a61f4432087ef13761d5c78886f320c10aae58f8ba52832382415588c68513256c9518cb712be4f0c248924902da1f442d08289163e2ab45d2928b244a2eea144c5a1107221840dd92492786014c3e886410bd2205c8d7872905121fbc3ab8f110de62782144c9611316256c9519221087a2aac58e8337119a4d6c929423f846e1a2c4f98fad13ed07de1bb828906ee07dc5c68347170e0d145bc823f06962d84951895b23262e140c2836c869708fc1bb81f7171a0d145bc8347170e5f3cb818f0701d62a9c5c18e01085613dc5c4423f86ee07dc5c6834516f21f9c21d8347170e2c6455a85e103320f8c1e8845f03ce2e2ca49834d077223e447b924d136608fa1a2c00106ee0d1c22c83450696088c213802906ae3eb41e782ef1a910d2e0009198868b000422c8377068e27ac1a28b8b0696109c014835725aa3af4a6a969110ee08940c088e086970ddc1a2837517150d162158376851310745bd41f78fd60a245c1884f17160d14b75874f068e215c5c4837703ee2e1a1a2c84f06890a263f583772dee213c1a58b8a830700042fb881d08c20a24122834f03023d64680417d8bee068c91b87ef08b23b5c4c1817d030656cc1e28613277a12321bbc00116f90d1e431834686eb367c1b6c42716ed0d2e20f8b7a868f0004b0f8b7c868b00045bd8e6116f90d060218047135d0cee0008bd6862700045e542fd80022f5216fc61503ce34ba152c001044616da109c001179e15a45ea416798ce547426e83128163084c11a94811f922a4415280b1045e0dc40b38b3b1be6200427d42a5aa2a0ed2109c37f0782084a146c13d188903be00080ee85131fac7ec4283887a22ec23c427780022f3205cc0b902ea14f414142658cba0e9a110c00104ed08162b8857717b50636000892882ef22745f18bf90abe301a0b5c4372ed65b1203dcbc72b16300a01fc0f7007e1af412487d3000203dc35e803f049221cc000868f00f503dea4089af00f320c4245403f8002366401f8399048201e4538883126ee21cc40d80f702d3000455d40e38002038a084c001044a0f6207bc0010d1e5ecc691941101c7088c1ec40af800230342158bd480f3000401f86bd0d1e01e4419887300f7361455d4079800200fc35e868f00f221cca298d8523c214da03cc7d3007f366499f8c491b324cfc01f80790c8651ec02386bd0d1e20c424c87c719f609f203cc00128f6004c35e87e10d0a1a0c3f482c5146221cc18396ea807f29c441892e918925b5a00fcf4305da43c2004c2fd0a9d0006057800910de01e400f8001007e383c20792b510ca21b4a298536801321b4004816b10b6038c0dd816b145621bc03c801f000200fc707840f00f603dc3c38721061a054c15f95c5021219dc00e87751bca60aa071c86f003e00040b486b301c6092a084c86f145600041ce801f046601ec0a98e8700560424047855682d7) (ReplayFast.packedGroup 6 0xdc11b86ad0106484c2038b550b764b5c2c3455b9ac62fb42ad8bf68bd71b749e345e990620c3c1d1835f14a1174e38e831a8b9b185c1df8938897712ec131822e82df05645198707106252040b78b9b109e0fc401d82228b671b2c38445af958a093a1ddc6130e2e25e41dd437f8d1e47fc038805510ed092638d874704923adc1bf81ba8b5b190c13188368a1f047c072440b85121a5a032c1530a0e1adc07d879901961c6c3a5810f04c620c441a850f0b5a054c28380cb0a421c6c34781f500ca09f445187b91b8209242058c2e8b5b1d7403845a582aa048c07045a3890a08ba0a7c14f226e03822d0c66509e5083e1078c448b371e8c35691fc8b334d1c07389530e92165e5488fc9105a462a2c9ca87228116469e590e28b0b0f7c2b0833f0aca06ac96083488a8f1d342a342bb87f2478c15d8149029613d40d585850b1a135c838458d87f20aec0a590768b0b0fe415d814902963a6215dc3f9057639ec0a68f2085770aec7a982ef1e8a07dc13f8f728577478c15d8b2b24fe39ec7c184f5095a06aa28cc4db03550756b93851903a915fe8f481aa8a8b02540d542b38e060672089c11303550a0e26181aa81c30acc84e88630566427407081eb90c202ba070c54505662ae455f80e1154a22ec21e82250afe27042c28ab703d607dc9fd92e105062aac1f6817d153d16161128aa50afe15141598abf1572163431685d9289e2aac76b90d1153e239401440e18afe15141598abf1572161401480e1156e117c21f80eb2dca52322c2c427056515fe556841d05651516159884f2139112e51d844a8a8317b40d543758ada0dd229ec55926b914ee02b81aa815f06ec42780ae8a2b02acad642d989d62cac26a84dd05b23b9a283c7ab061a29c2000c0010ed10f7600083dc89f700043744429800210a227bc0012b4d06b600081ac89c7000435040058002001223dc00108f5036600080d884cf0004133438580020e1226cc0010ba5133e0008c30888b000422242458002091219fc001067d061e0008186847b000411e44b5800221d2257c0010a75126e00089188933000443d448b8002340a243c0011c2503fe00080fe88ff000450044758002315a236c00115a111ae0008cf288d300044c244638002121a226c0011d71112e0008a0e8893000452a443f800210fa220c0012ced10ce0008962884b0004b1443bf80020efa112c0010449107e00089fa87f300041fc42238002088a10fc001043d089e000822687bf00045e743d5800231ea1e7c00119ad0f160008cda869300045e942eb80022e9a159c001155d095e0008b20846b00045ec422f800221ca114c00116d106de000846c8343000464f407192da0acc0fb405386be348a012cb4309b6075a00bc1612c5d0036000886b001a1854310861b0c4e005c05580250a5a01c4a4080cf05be208c69781e908f60a9444b8ce300a608ba038c0250e6e1adc00b933f23c61c0c9c68e1108821e643ec88ad0f5a1314906829d0dbd0096006938901560034435802500e206843d587ff000506860008c3501864d040f3822880e300340d0807103ee02ac0128c35002e06dc1868234836f068400b92eb036d08d630a8627009e341461a80c30c3601849a0830703d221dc44b896d1c76000c1ea9760836f02ac012800d186a030c3d581b72e7a102c3ff8172836f30d40db840b045d06de528822e80e306840558025186a01c47db8147060e0aba038c02500e1068600680c32115009600680c3009e037c00091e3267e0034061804f0156005c42b86270c2a21ac7db875f004a30dc18681e910ee34743508d05034230ac3d640258002478c99f80ab10ae21ac0d3814704ae1a8200bc2eb0f4e08cc11b82eb002e009411a800d0c4a2a5c3d487a129e60d5479c83490aa202e40db8a4885d70ea4296868e834306847fc42298446087210bc35f081d00361e283df001a1adc39b87a70f461a3c10b933f271a11043ec88ad0f5a10cc053920c842f0f7c00683c50f4e107c7f887a7079e1e8c3d38521286a008c8f887a7042d01a6000933f07a20efc8ff406599424832006c001001a0f7c1e2886b00d20d240328a7105d60c347db40698002003435f933f07be0f144358703271a01a422088050a0a173c29b863f0f5a5f5c5038cd304521a5a006c3c500190f7e1e291e307be02ac20f428f9aea1094174828e884b35d40da82ed0b4639c220fd5f7135e02148ff43df81560f7a1f7c5f32f290f7e1e291e3290247d439f88571326085a1e7c40d042d0f16295852d078a0f7c8f583ef23c6107c0558c35160e1d841e7441fa3c614ac29691eb0d7602ac61a92df0976264c0b943ef87be14b41a483ef0d7e1ac461a87ab060e353a1f7c3df069214ac29691eb078a0fbc61a841f160d0fbe29683df0a560f1499f938d0c32187c1a483a90e061eac38f90df0fb222b4a0386d7137d0f7e1e2852d0a560f7c11986bf23c60fbc2128979091a1a5405586190c3e3edc38f94c508831c0c86f44258ec21092219c06921bd10961ef91e30dde14b43d2441f8ec23eda1f7d38d07bf0f1429680110d7602ac00887b3075230d40628b0716b20f3e37687aa878b00042968525009e14ac00783c50b86162c2c283d1026202dc1e78237018a00441fc802b280e0254a6443cf878a0f3c1e8c58502f21eb21e7c52d0262))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c182822c812700c450c809281f303e45da80310676250c23381a30fee0f5c2fb8f9b1bda07dc93d881d06ca126484f967106060f9c19c8c1681f3215c19d8c0d01f20c4c5ba4135ad8a11e40fb83db1fee126207cc859181200c419d8a1903de10e411280ed23b2495c5e38183044103b619d890f12b64b848c981bf13b207dc6018bf11fb606aa02cc7eb2d8e5bdc5f88389178d00c619d89c900b22dd40f3845f00622ed4597833b01da302414484330b82174407c8c11048a088207cc5e10c8e066419d87e7047e0cb41928c0d03ee34544df8bfb035612fc2af866112b64884300894c81db079c10a80e1065621646088d87069a093202cc031176a2cbc19d81ef04462164608886b181a0cb4b614031965e05c40d2813516ea087c0188859182100c619d811f10d630340b28a1b142e10f40e096a725fe07740ef832d2fe2182423c875100b219f407c803101d9070619d843d02ca4764487832d08f104d60d281710676085493381e701c203acaa7897717f630444358c0d0ea24f842b488a5130e0cdc3c882ed026906960b88223265e0a220b8c9c9067505961f683e903ee56f424c4161a892300a00cc019058243e2058c2e105ce429a056c5f5035501aeba5852080c308cc35986ed19fd014e13e848d00a50056a408015051a070200acc350cf21a041bc80150ca605840e0806b0e2e0184a40831b063a39a423080ad10b2254c4e6918b03da294400e816504da12541cf8223107d02b600a8061063a118461a873502d100560e08c350e320184344868d0d02520400a80ad015e02c4a8b8a0d26de1d24431818a8163070405680af186a1c64344868d0d0219e405881710e1237940c5cc35045e319c187855a82e3018414340b1815a02bc0308287015a1a0433c870910c602b400a81c1186a1c5c030868d29021d24135852d141a037496089092b9e1682056c1c100d60184344868d0d02520461a8df3196202b4136828d063502b60e082a329010056346801d002a02b443b80b1186a1c5c056801d002a1a3469194810c1a292a056cc3529021a04346868905720c640e080150046058403580610316185405681a5036e11a4117863915be05c4217836b0529069600a801d034a08ec117418b8b1601ac61a87170e32062c0db8655292d062e61a948106321a04346868905720704030831d027a062a18cc6890d1a1a046f98b3a85730c3c59d418b913e08ba0b0c18b02c20ae405840ad8d1a23bc0a3831d015a06da15ccc352902062c2978b3a8477042c10a8590831719e4340868d0d12018461a871700d6520402581c10316238c23081690ca6520461a830f06f233bc11d9514831752040258c350d121a34340818b0e6a0c3c2cc418b83820c64a40804b186a14b415c823b19d655540c54319986a1d24030948100961a340e08b39063601ac3408cb104da0a8e15196cc857330d439b822e852b5b5c1be864c838352040e082b91869099e2ba856917d10706133864f186a5204344868118da1c5c03086790a5e0de49d094f704d607040b482210786311410f829508060e7a14ac31d023a4fc49ab4267986a520414a86890d0231b438b806104ce0d2c11742b9852a1a243408c6d0e910a56344868d0d020db2058cc350e2e1c64340867906f22a44314406b8d121a0433c868d202a0184a40806b2b9e23bc18d831d04ba1164a4080432ab60f341e58c3500c21a24340867906f22a4405885d503765ebc143d51d0d56319a035c28700c2520403583a12ae60e9c577804b0d1a030459c93aa80d756d40fb8d17050a30d438b80610d0219e4a408487215611641e18621018607a418c840f063a38dc1e383c90096233c38485f326160a3403542878ffe0a1615c81f7052a212414382851d55112ebd285f71eb200aa217c7ff2ae50dbe83c907b0efa410a158c2b106dd09964d78c3504ca3c14062866f0381099603b89af04ca30d4062804f01ce0034057815f0ffe10ba0afcc3502be01c2217c9af04ca30d4062804f01ce04c41df868702d214ac29293930741099634381690d161a54132801108961ff434e42658d2a1a2c3438169186a26bc06283a90cea08bc1d3804b085e060c132469d80ee19b451e869989ea146233ac0770cda000cb5786748d2b1a643458ceb135e1a54481868b074d1a663458c35135e0314458469584360872345c0770cda091c345444b845e112c0d6469183ce06b2345c1ab09b61ffc51e46878fa61a1c61a89af018a2bda343cc35135e0314342c2630fa64b2a33ac1ab09b628f2337c147043919b672a82e31caa0b6c864466b9d860b5c334458189ea06ac46f866905d21602334ca4722e9017602e84dd09aa3a9c1748ee680bb198c17490c721aa3aac02e8faa8cc73bc426b917a8cbb137426a8ee705ae3b0232cc4f503563a1426e84d51d05192634e918082e305c41dc4645801a349a31fd11f059e433a31ac4f505b206aa316c5d10b82478c60e409da4f606ec11183468073027401c4303860e0c0c24246278bbe223426d8c6e8c3344f426d91428a2f52044d78d2f23c21c6c41685168b67134428885b28977031425d45438a4a150a30bd1e300aa1afc1549521106e20541f790de8c171dfc24745ff92121b222fec33d23c516ee30f86190c4e332a0f1c0170bd104160f1810502ad161e29380dd0e36) (q (ReplayFast.packedGroup 6 0x394c11040d390d600c203dc857006101660188059067600241a3405980f62dd40188009178e215c608886b1812562c6018059165e068c95b80ee80b30cec018807b16ea2f1c42b8c1110d6302491c862f17e2562c6018cb712b622cc0cb841b0932016454a811303ed01ee0048031067611940558d4880b300c44358c0923261c0c0b04031801201ec07080d3176a00c4bf68b748063034c5da807b01c200c45fd8c0d00b230443a8800906765ad44c380ed03ee0cccbf883ed165e068c95881ab05ee392a076c03117f6303402c8c110676002403d80e101a62ed419e8d49045e11646f88bc703b22cba069c07b01c200c45fd8c0d00b230443a88009067610ec19889b52442262c0768c0926e62fc410c95de81270024bdf894280f70164608803117f63034004833b143259ec5ba807b176a14fc9698b2f07c20f6c0fb84990bee3ad203dc03117f6303419d8059182259ec5ba83370ea200247728bc7086e11946ed906b060240fa02cc07b00b22dd203dc03117f6024c070833b00f62ed43fb885918124cec2a484350e9e5bac5e3407b867610e499d807a81270cec606800910b2302402c8b7501262ed421c80ed23b24f748ca8bc703b6207423084150b4e0cb481f4093867600c45fd8c0d10b2302402c8b750aca024c5e3845d216e0d5a049c46700120cec21a906480ff4a6c5e3405986260cea018cc0d0062038403f885918120cec260877316ea01645da845d128501fe608803101c2303419d8093176a10ec03f4093982200c40708c0d00120cec6e38b75087a01fe117810f00124dcc2f7874d0cce4f5c5f886111bca06acb0b856d20de419417f84b280633034004833b1432047c19b8031181201fc60880931b8e2dd407a8b2f0be2034c4c480eb17e215d40be833b066e00245e38cb7114a04dc03b941881eb00246e38b750676250c21e845902ca4152069c33b00fe30440048c0d066e00c460480931b8e2dd408f8a1902fa00242f8898917e2068c325833b178e4e9c0f08cb7117a25146a692b711c2300c0b68e1f1ba213f48d881aa81273044004833b14322ed40498b752b322f1c9d3816b0836361c0fb8499057a2cba049c33b176a10ec08f8009143222fc95196c326a606e4479890f165e07dc2f7847913ea460c4c483db0356126475794212c2a300c015811510ee024c15f80e501a501fe018807b90b23022018c03103565bc44ad91d900f60cd45ba833b00fe2ed492b96f9178d01fe19d807b0ee611744e4407b8cae08ba018cc0d0afa0cec19b8009006259ac8214031898630342be833b066e28645f88031165e01ec608807f07c60fb41f48bb503ee12643fb85f32faa1c1c90a94490f761f2c60185010ece05b40d993bf195e4bd4482407f837e259c48a857d06760cdc23c807f176a10e42608b7480ff2cbc32b811f06761fdc22096f716ea0aac5e3407b8cae20e41174031981a2fc40df865706760cdc1178967122a256c8ec833b077a1dcc5ba803108f210c421a8c0b178d00c62618773144a002419d8a192eda00c4054809f03ee00ac1f3923d02f61262018c3bd16ea002419d93e523825bdc0ca8947178d00260048bb501f230440188a1900f601fc5ba92a312b603d460482250bf6464c601813503564ff4b249730826b347c2af8bf10a962fea07ac86b00f501fe0048bb501f23044018833b041a08440708c0900fe2f1c20d92ef093226dc92691932e0e5bc46018bf1306a06aa03fc0310422302410680e100122ed407c8c110676286478397cf17f603ac2b38c9700fe256c8c997072de2300c5f881ab1e52220a03fd7cf01d6117c21d893324424844302937f03560cac09a407b81f2304419d8009176a10ec0188c0d00f601fc0fb92e1121e4884951833116ea3c1c5fd409d8436038203fc0f9181a30440048bb50fce0cec21d864b006201ec03f821b042203845ba80f5066e066c45f92a317f623cc48789f5230611e40d583db0af61264a108eaf1806160c2ed892b097a024c2a6946f0a9e0c0489c40939432142c281802b17e218cc92c407f81f208ba03dc0f900123044018935316ea08441174009806201ec070821b181200240d5807f17f6024c2bb856b181a152c5f84093806201ec070821b181203e4608833b041a2dd45178bc724f60d5a03fc03100f6038410d8c0901f2304419d820d16ea00240d5855f145e289c5e38751013a0d5a03dc7ef006217dc00481ab03460cec08f846d00f62fec2b1807f18120894b78896711521194abd83d703ee25eca23862107a501fe03d8bfb006203e4608833b04222dd4b3d886b181901ee08f833b00f607dc26c894280f700240d5807b10d630342bd833b01f23044018821116ea10f40b8927b08b2509c24c407b823e00240d580f9182200c419d8c09044a177cb78857912b6257c4b3922125ee22a403d81f7288e01fc0759267178e4e9c21b97e7107a1d3c2d88d4d09c254c4b44961680f7047cabd8224801300c40498b7501f2304400480e1043630240c1953124f601ea0c1c357067500263f78031067603e4608809316ea10f40d1811f044a21ac606967b066e2fec98583152aca0022049c0310422302410680e103460cec3f780930932060c9858bfb0ace1194abd83d703ee0f9c231819924ce579a0ccc2f9225d060e3f780310346188423293151f36) (ReplayFast.packedGroup 6 0x135c16b911680bb02ac008819715ca07640ee85ad05ea077c02e8d7509ca02ba02ec0ab0356052c0a4813f01ba5a2402e81770d76150a0efc19715ca07742d68011000206fc35e853527464e5ca1b8c3707320da20eec1d9032e00440d5802703ba0a9c0ef814b111e00440df861683bf009c0d5800105b247d40df883683bb009c8f1848114c618d20ecc19715ca070401382a9192210420e0c7ff0b59065e0cb80010e8202ac2dd41979062065a0dfc7ad0fbe4cfa0ded8270a065b220cbc19701560044057819510c605dcc1385030b72171c2e285c3058e153a0cbc625015600440cb802705ea4dbc0dcc86302ed065e0cb86250e8202ac00880010372052ca5a89e31596284c68c8351131205da0dcc6250bfa19ca0cbc6250c361884000918b019e19cc2fe8026832b193c32883bf033500460ca833d0022065c0dc84c512de1bc43f691e3004e0bd45614197802259ac05580af10c6065c79e819a8373218c008966b032a0cf40d280ab015e00041878ae51e5612040138685033506961198237004d066e1ab819987be15941a44197831a15945df841d07bd065600880ab2cd6213c431822b0375060e37f86f50b122b720bec4c3239e4f542f995b882e30bcc17a91ce82cb130c32883f902c20a9c15482690b8234ca008c863002202ac09a414584ee15cc1a4413581c21e3c5f68ab317dd00464318010803f182c4ed4011815602bc000855b098600440a58145029a473cbeb97e32f6e478c9258a1c802302ac057855b00224e148e7862505ea0bfc103801f02920294214927f3005007e9c286250c461874261865102a225a4bf14011815602bc087855a80031844321863d003e059400080ab015e156c6f28136800320d4320864300224fa400f800102e204d40d5817b09aa044a0bdcf03160504d6321801f002219049f48835000204d40b286110c7a05c434b814114e2185405380a50c5a088c9c2820b0ab61aa40574171906a190c00f80110c824fa4000813502ca369c0a381a6826b13d40d581711b4e1974585400182ca20d4320864300224fa400f863d1bfa1acc00081ab026e02bc0b881352b7d05c608984d702d7102422884528227044c17082ed228104d66fe804d1b4e039c3ce925f2c6900060088dfd0c82190c9f49281002237f43598165106a190432193e9003e18f441281f72bba092c0a980511066043c211813500022fac08983250a263d920b2c8350c82190c00893e9003e18f407080e5017e06ac0b0840b106617d40b28dfd0d6613cc2618ccd0e0e60dc211416581c202fc0d580e527d2058420585f509e2173c4fc416187f20a9c15484f4817f15e42b78bec802320d400f863d0c8620cc05f80e101ca126c25a80110f1e07bc7648ab317d902fe05f801f0c7a190c3088161135e0ea461a8b3b196204f40a380c500563c14027866d09ae06ac9c2855b03d502fe05f8835043902fe41a801f0c7a190c30a861102c2039424d80bf0969058605580af0ab604dca0b9385027e287209bc1ab040a15b45f6413585c20bb48a7914101aa29c42118feb0f862f44894841d178230cc2008471053101fe06a980f0846122c34b401f906a01fc06a839d09d62754177801f054e37f40fb811585da2cda00fc6410c8601fc06a89d527d2001c1769175003e13d428c917c803f01fc17680d513aa0e7427582ef003e001c15481f704fe457a076cda7034d01fe41a864300fe0394049814b01d903e60a58742812709546d3809280ff03e4191807f0c7a1904321862b0c2202ac0578bd104ee0d24a21872f12ba2584497898b0a3e2a0c3c884ff03561d3ca0b83de82273d7c1718f8081f320d41ce407f90c2190c03f80e50c7a03e4070832b106a102c7b28a710c56185430883fd190a5f0478b80eb044a1b942a840f9906a190c03f80e513aa01fc1fc864301ca19049f482a701eb0aa4069cf7d1cf21a647c1407f8c8601fc069814b106a03b645c8da70e85034e03f883501da034c057832d0c86369c077c44f1a89034e0558643106a034c6d380ed84ca0d5a069c0ab01272a146a2407f90c218f4321807f190a20d47c2407f815e1904321807f01262fac069872f106a3c8a03fc07f1e3d024e2ec8f1f0c7a190c315809304462db4213841d09322ef40768bab289e213c5f940ed8c86280c75e407f81a6510c4af88b70bb201fc0b686430c2a083443080af01262c940de84891755034e03f816d0c7a1904315861517fe2f4432f895f116e034c1068b29293e06f42448bae81a718f4315864100fe2ffc32f8961131625744978bd10c862fac419822303922184057872f065a024c28e87950bbe124437093270355024e315865f12c2262c397832d2bbe024c446407f8c82190c03f8beb0c7a18ac5ff8bd10cbe25844c58861015e1cbc19695df0f2a024e3a786e1106a1efa03fc83300fe3e2478588350b1e275430b8f7c80ff19043218835135e4fa4211407b80ea4e74402405981c2051409e8a708063215c0574019a32e00647d6400980120cec03d8b750062304420e807e806300c402c886b1811016619d8059176a034c59783e30bc20b74049832b01c1024e19d807b01262dd2069c33b00f62dd402c8bb5001249ac5e392ef083626dc24c924d2326394c601407b80b22ed400481ef00f63044951895b01a63024a9991931806))) (q (ReplayFast.packedGroup 6 0x1eb40df829b00f62b9477141618022001401780b3023201740d582d71c0e08340a8c02f0166008411980f900ba0004072945b0dce031c06185950d7e1eb40df81d315b9046688d82d722f903e60178005043102ce01780050022015a02ec02f000a01741fc80b30552009c0728a96816701741fc802f000a004400084eb02ea058407e94f301ca037c01082a70d7e173429280c3070e2b7202ec02f000a004407c84ea80af13ac6488174805f00140088057004e1d0493f80b3005e01740a882a919222e6c8f1824b10c628ccbdc883102e20fc408c417182164de401d4151805e015c02e8005004e1d0407e85d680bb001402b802701660fe4154802f24fe1d0400884f50a5a148c0138241040900be0028057004e49fc39c8741034a00bc1fc82a902a20172017c33d005d059619a803a805f0594057802f0356001402b802703ee583c371983282cb00bc0028057004e49fc00882a91922218c5cd884f0076073c08c402f81660efc0028057004e49fc01087390e8206940b2814b00ba0aa442788631e3a138c0178af880bb06ac008805d00aa06fc0ee41658356001402b802724fe00441fc82a902a201743d68a6f10c60a220a8c00500ae009c05983f904820efc010874119c102ce0028057004e49fc0089787296a4cfc07a800500ae009ca75933f24fe059202bc0b300ae4cfc93f94eb02a20596418932882a302cc02b80012a521b2c35c8979267e49fcbc3802101b2001400880f580ba06aa02bc00101660084a9486cb0d7225e406c927f000a004407a80550482015c0d5926500b9015e059927f01ea0154431800100ae02bc02880212a521b2c35c897901b21ca40028011064613d437087952fc6263c9f8924d02320f0c86c818c8233088c81882d51e3d03d643180f4822b07ec0fe845481eb02cc35c824b0552000401095290d9625e406c927f000a004407a81ab096e017207ac00101660084a9486cb0d7225e406c8005002203d40b0966114de0a2454c40f581661ae42eb40d9809a52d41df93a48167001400880b3096200440028cba8167039465d4005823203641fc80b305e60bc417782f5000a004442788630002045411280f50cee19ec35c8c6d1bad045632a843f06c604540d440f58e3608dc0008e110fb603d432a843f03520d8a07ac71b046e38443ed8001044a36c483d882d106234bc07a8cff19423fa208cc0d907f202cc38d82f305e208dc008800105520ffc35688630de62c4c4bc86a510460d8c1128d9b1bad04562e38fa281b3036419e81f705de004408c811504b5046608c908d04fe42e208cc28b04ea439a08ac149029a375a07ac35708d5036605986b905ea0cf4035871523c62e6ca75960f24fe54b40fb82f305e20bbc00881510ce611bc1cc85a910c6138c01783f0816702cc06c939b1b4e0cf424040d9816603641fc82a9054e0bcc17882f50022038412d81c302423de47b887bf08e20bf206cc0b305de0bd400880af067a07dc06c81150f7d036600086b30496004c131890a816700444ea80110002031479c8263106e02cc276804f0ffe1602059c0c51e720bbc008833d03ee1ffc6ae405d847e034c16a8ec2800b03d406c833d03ee0014009805d00220524026811905de05c40598d5c8233001402680d9067a07dc057805d002205d4365811924ca06ac371823a81eb036419e805d01ea0864365811924ca0364057833d03ee03d410c801100ba04640d586e3047d0466087817c81eb036419e81f7021e02bc002801300ba004417a82ef239e06ac37180b301ea1634a96804705da43cc8b1827f1de103d602e80050026036419e810f05ea473c05980af03ee06ac3718011040d02ce131800101660ffc48540d9800a0174008886301ea130c0b2811901b105961fc80a100aa0aa452f40d980ba218c0728a9701b2521441683c307ba121a07ac0e507f2046465d875d054e09041ab818701e9046607282f505e20bcca61822513a6375ca969078800b017400881df02ca001407284eb00ba077c0b2800501ca004465d805d2a52194400080210d721d1c4cb8719120e154408c811b045908fe7c182d5223500160d58011015e0cf40fb86e3000a1b2c932823b151e123a11dd60f08b50016008823b01aa05d400282ba84772a5c0028b2a82cb077c02e801102ca043c9e2817d01ce13aa0b2c1df00ba00440728cbb00ba0592116c8310b5d086600884ea84171f4ca3d41df80ba1944008800105e2077c30e862308de4e94105883713aa08461cc947a84170bcc17a820b0aa50836057833d0dc607da105c05d03be166cab0952d00021944311861d274a0bc423791e1046e0bcc17a893b0b9e132c261884d1a0206ac0dd835d00220d5c10386e303ee0cf443184af030e3c7a103d0cb05ce3e0a0e8c001106e46bc4bc8243090d0176281800103be009c02e833d23c6074202ec50303be009c08c801107f20aa402e84870486090410281a50ca20004373941d059625e2102c1a509d619cc39c883103bb0fbc81c405d8042140c0d286510002205cc1386e710ee01543394011802206ac02e80e10af6077443581e190a606ea0efc2f505e615420eec01103560174070857b0af202ac603405d80ba02ac00880af10c604da0eccaeb1442135c86382cf222d0016aee97870d66092c3e980510009065e32e847d0cc6) (q (ReplayFast.packedGroup 6 0x44fa052c4f50356019474984dd1cda1862032c4d509b6096a012c017000a0094a4095f700020214431882d1a5e02940d5951b05a2135405880b502a60c14087810706fe01942ab40b181622b5c7af40b5801e0504002802505a2218c052948105620c1c43080af02ee5a2409b40a5804a00141428005004a000400b882d0136029443194812bee0214697803ba9020a9422f8384804b005c35c802501f200ec0128179002e0014347800f000220b441880c90e7e03f427a81f502a651ac9f483bf016a480c2f38629019a44d2064c017106220b401d802502f21ae4002868f001e000407e84f503ea054ca3583bf016a01a41f940b5877e07ec11185f5016a2b1201dc02502f2005c35c80050d1e003c000864f042a219c2f680fd105a20c4a35824b014e50cc27a81f502a6483401d84cd061e03241b0839503d900eea3586b90e8e2b14483402581ce218c00b86b9000a1a3c007800100762d1c61d802502be011cae2808d0382038c08a890710c21d1a08ac1f902290706002886302ca038a0afc0e7007600940028b47002e20b40d5800f0002054c5a184dd00ba01543ae84cd03f605464318222804b06ac00b86b9000a29bc0a887ad004900ee00b86b9000a00ec182815f02a2054a01dc8630075039e43180e68113450c0448ed0837f034c2568e7a82bf0c149db40d18e2a11aa01dc00f002e0004002868f105a00ec06840e78002003c00b80050d1e20b411c803b02a60c14068c755056e07da044c4d7227d00ee38d86b90fca011c0a889e5077e088c19a803b0112167c162408983ca008e35c871b2a5a03443cc8088802f001400b89af00461af4073815f037e141c07e8153014e092a0dfc005002e057c0738023135e3c7405780a714e2277c3c3415f8ffe008a073c005002e26bc01180e703561d7408981b90ffe05ea011c0e7000a005c53889af0752000441b82630026057c0898023035606e40bd86b312f21bcc12541b989aa0e72011c005002e29c4000883704c6004c4098815135e0ea401180b38d661bfc1254023800a003c00b8a7124fa000441b8263002617cc1d489af01ce057c43184f10ba229c4065802300260ea41ce81530166029405782230f560c2c70640f18bce03c20afc813102a001435f84b723c625e437f80a72db5039e00b800101ce03a68fa883681cf001453889af07521a8c3928535001e00140df800d267e478c01f87cf126e029c33286ff2419005e0078005028e005c0738c350902057c0dc82b71056001461a8d9901ba084427484810752098412f825d126e28340748727269e32fc1da41b982be003c00b800501ce30d4240814707525b6c0e8415f800a039c61a800f027a0ea400086b318e6057c41b88130ba5057e0af800501ce30d433f8c73001e04f41d48f69126d057e0738005186a005c24083a90d021ffc0e840e7802e036c2d680e70fa6253a073c017001e051c00280e700e2057c183922f015d039e00b80db0381005e0078147000a00040498017018a098c6d380e7106e3c14027866d09ae06ac0078147048d005e431801682b730d43c38c730635005e0028c35009a039c04980b303d5003e002800f002e069a074c005186a0ea40008817235e084469140b3826e4f142ad4017801e02cc00b800501d1005e00780170166036c342800f000a069a00bc0b3000a037400780db02b6005c2d6415b801e00140008c3509d2019e8d78486802f51ec10e400f81660014000806d002e003c06d873f02b6148413181d300ce162c0f4896b2425019e06d806d1bba283468c808f00ce07dc00281b927ed07761df858b03d2120c1a741d381b6148429380432c1e52d42e6808d1bba0d3c43b858b0905056e007873f01661d0406d8017008601b400080272c1e52d42e68ddd020b162c4188acb1399003e05980170086039c9a381051bfa52d41df80c3018e000441688312316003c0ad4105800a00042cb401790c202cc036801703ba369c38d81050d2606ac00287470d5a074a0eec0b300da005c06282630a42001439f80af01ba055c59c83090b1607a41a7921328d606560ca8ae280db06945ab401783ba077c01380b301ba00042e6800502ae52d4b0787390a4e1d0408286930fa64f0c2258165105a26f431480170b5e17a40368c3e83bf0774059800501ce013462241dd800a58d2082c0b3000a0414296804f2c6a039a082c0010166001427a86ad020a08dc062871b0a42055c9928305020e058438381f72b76166c293896f072a30820b0d60f296a1bd416686fe820b20b427a86ad01660014000816104660134b0794b506a605e40ee86f5077e036c90987cd1466470408281e283bb05e406c41d39df6070c16d8e8b09b6402a0e6c2db2015070e80782db208906a686582db2285061e26a904082e3403416d904282c30014622415998ce547426a8cb3214d02ce00280b30d2d03e605395c48167001407c878101660f620a8c0a32b8903e60028a28816702cc00280f9102e056415f86b90d1e011cae287e51b9e377443b835d2bfe055207cc00101eb20b469740b3800a16da02ec4f501e900be7b88f791e6a3d0c23881cc8023116c27a825b0356136c76182cf218900160558011000a00bc0ba81610022001401780b3023203e40268355046601740d580011cbe054405781490dc619a40fb933f0eba) (ReplayFast.packedGroup 6 0x74002800f01c206ec197822500a33a4478b812f025900ee14483d8805300a400e800510c254b45a38c3b00021ae43a38907001e0384491980103f600b6431810880530074430800f01c20014538816b00520c34427839d025e04cc7b28f670ef606ea014c01d001e03840028922803b003c00e80e4804b00b40778129031100760268861001e0384002801d004a0efc014882d01be507401e80c3037a05e44c881ab02ee15ec0f04029804a0efc00e800f000a0004833802910563c32016c2e302663512014c861001e03840008837102200a419781ba8053000441b8813102a01341198029035602cc99382330d7e0e1c4bc4029803a00141d98861001e0384268807d00521eb453780ef0af62cb2014c001106e204c40a801d000a0ecc119859309b62c2c58995dc804b08cca5a943729f6253c33b81d0803b003c9cd401b8c3a0f44298401781ca003e430806d002e00943568005104a006c007948109be092c8f18b9b06e600b40eb8831169e094435387c51332248424e85b3093d003e0368017000a000400e80852bee03d4007801700da001400e80250d5a1c6c3a3868f005233fc36a86cf063e1004431803f074100a6007801700da001400e80250d5a1c6c3a3801b0d1e218c01f884f00521c2413e91b511861a940a992d72b86100418f4029900657dc04286830da61b5436786f10da24d5c18f954914ba080a007c01700da001400e80250d5a1c6c3a3801b001e0504182802910c600fc6748b01071616ac0fb839106520b9c1a14029819601b4002801d29660b4400b810f004a1ab438d868f005233fa00ec017004a1ab438d874700360014036868f23c64a0c0358f2d03ee33fc12486d5003a00a643186f102ed00769f78291225d006e002806d0d1e005c01286ad005237f400e871b00a2093c01d801b03260b12028c01700520074a96871b004a01b4356800f000a004c02a8241058a3cb4b01830d02160c2438a815106ae02bc347821b0842066c22288c88077005c014801d105a00946fe806d0d5a00141278153006b1c6c065855506120d3c162401d802e20c401280291bfa01b400780050002218c01a801d044600ec034401d802e0014036868f005220b400e803500a230ec5a38831004a0004537805b04a201bc120835717a101be356824f0de602d202dc05510ee1cca028c0511f26348a01ac025005200140368c3b168e37f440187fd00de054a00ec029090e090401a801d004a37f4002806d0d1e30e201ac029004a37f4243824110c60634002806d16860a7c05786e1002e1ca4007811f00d2088c0d88a6f0e0e06ac3d685772a7a189c0eb896105c200d44c58b1700b61e32034c863000a01b461d8b47002e20b401280291bfa1a3c356800f00020454483874702ca01a40b740b590ee241c029403b80aa0144a6d8251192a2ca2014c017004a1ab4036800529021c6c3a380012bee0214057882d106234bc01482af00da0014a40830502a500a670180850d1e029c6ee80a301320b440d5957300762d542b08ef500520f52036c001002e009403682332c1e52d43d183bf18e6013405a800f028e04f43568005105a041443186f3019a492c9d282c32a5a2642066d4b5077e013411980db0a4e1ce40b286dd15ba33fc0f6406d802e0094066806d0f461b2a036c017004a003c09e80cd00da492c35685510e321e8c3a3406d80da03663d180ae80db01b400b8025019a1ab400287770e8e521438d8863109e062a066c0b5001e051c09e8017004a1ab40028001034a036c39f852701ba009c13180af006e0654066870906f20c3c3e38586819b1b5436785ea816b0094378800f028e005c01286ad000202d40d280db0a5a1cfc293873901ba4c94066960f296a31cc0b085cd030604142ff81ec819b02d400b873f015e009435681a5061e001406c8027032a020c35240b5800a005c01286ad01b2033405a83bf296a166c54840d982f20de205ac017004a1ab400280b5009a166c3d180150e8d03364168016816b00049d24025802e003c0128147016a1a4c2968adf009e1adc44280fb0b9213145ab85e700020eec9d240c99d86135426e8ec0817b446c88b84d71d8902d60078025028e001404482db059213d40d58017016a1cfc3cc80bd0192033426b81a91b4e446a066d0c71b4e445a064c14705b60b247558da71d8902f60a382db059213d40d5813d0cb202f426a84dd1d4e369c76040bd828e3bb47618ea9017a369c862408989ea06ac04480c90c323b3a064c4d509ba3b32044c4f5011206aa05ac025002e003c0028147016a059cb07882d00020324164803301b20adc00b94b5077e1ae4b07823304be0332064c025002e003c0028147016a059ca5a83bf2c1e013441684f5035600040648739274a38a49be8e208193009400b800f000a051c05a81672c1e08cc09e952b0192038c07c8a0d04be545c8df80ff01cd03e6a5a83bf0d720412073c84b036d038e00b94b5077e1ae4b078233217603360828a0c8193009400b800f000a051c05a8167296a54ac1df804d046620b409e80c9296a583c12f8831273a08cc03a8fe8819328345258d22816b005c418882d001e00940a3813d000a000411b80c50e3600dc052960f296a54b429381dd141a097c03a939d1fd1029627a81ab014a06a405a84d71da20b6c75540b59db2)))) (q (q (ReplayFast.packedGroup 6 0x47c06f411d823e04720bcc11f05a505de08f822482df047c1444169823e087a0aac11f07f103860aa80e082af055c070409b8136038204fc09f01c101b603680e082cf0f0407040dd81ba03820a5c14b01c104f609e80e0827f04fc070414d829a03820a4c14901c1026604c80e0821f043c070410b821603820b2c21501c1023604680e082c30cf4070413b82760382083c10701c1043608680e081b7036c0704147828e0382045c08b01c1025e04b80e08207040c0704101820203820a0c14101c1050e0a180e082bf09e40c8415380021f52079c00101e5024e049839c82a358f440c41399042143209bc60d0b9904d630985ba8267083c1ec41318bee063a096c0ab1a1d04a6b1e8b048037183c00d412384660e3a08ac001038d04260008792801700040054105800221e207fc00124a903f60008c6281f700043a540f980021d1207bc2a709f503d6000822081e300040b440e980021d22073c00119490396000962681c7000497440cf80021e5a066c4d1097102fe27c81aa816713c40d540a9894206aa053c4a50355026e04d81aa81471c140d540a18e0206aa04fc0a70355025605081aa81231bd40d5408f894e06aa042c4a3035501fe25581aa80e31bc40d5406f8df606aa036c08f035501ae04f81aa80d3179c0d54067898e06aa02dc4c5035501462f981aa808300047e7403d8aba002201dc5c32b0100ce311850906b500b638381aa804f028c0704023901200760008008802f248c007c15301c100161d08a53074d0006002800f002e008c0138005002e008c4d7800123c61afc00e834114de19c2013c8630815000600b8005004629c44d7801d06820ea40078001004e4e2c29c9423106e4784a3d86bd0b3e092c01c821f0d2d009e00e8005002e008c4d78dfd0682003c0708001004e092c01680f10152102c4278867289606ec133839c805b001400b8023135e00740898dfd02f606e40d54027802e00140118a71135e007400780010d7a20dc13180270b3a29bc9e44027802e001401189af0d7a009c121800f01c207dc1938017000a008c5388001106e098c00e9753135e37f40bd88631c1230cc03f81c505023d02013c0170002019a011c01d000a005c1a0800f2452218c0008017109e2184002801d001e03846fe8023106e46bc40984bb04b2009c0dd8e09065e0ed40cf8a7b12ea07241b8838107461262013c86310c2000400b8023106e12ec00780050512069a011c01d000a005c1a0820a802f00cc016871b058a033c8f08027000a005c347801d000220b401d87e50d720efc3ac8022807702146174023819e004c3f2824b053a0efc0114033800a005c01f94810d720074023824b001e00cc39f886701c202fc1d7803a806720c44168005002e00fca4086b9003a011c12587e518762d1c007800100662b2c48386292a56140c431803b015205da019c863000a005c01f94810d720074023824b0d1e003c0008033005600ec09a8a6f0152489a019c005002e520435c801d008e092c0078091007500b6430801d005a1f9435c80470496205c0028017001e03844318033035602a404a8289007600d4091403390c6005c00780e1000a00cc6038579007a00fe12982e105923d4201ec86309a200b435c801d008e092c3f28817000a005c347800f000254b401e8a6f244e00e201ec0e12772167c11381228067134400e802d0fca1ae4023824b102e001400b868f001e0384197857b04a60afc2cf8039044e4ee4091402d90c6005c00282d1006600b401e80272a360214afb881729020b7c8ff80b109aa06ac3a080f70e361a3c70896bc807b003c530865b023605f2019c005002e520400082bf2bee021440b873f10ce00b416f845f1a2a0e6a016c017000a003c23d40278f46009c40b8017000a00746fe94810e361ab43a382d12bee0214007886308f607bc16f98270b6e08ac7648288804f005c002801d1bfa57dc04280010a2d005e00e800f2e9e0074021800f000a000400b873f004e14b429385cd007a00a66fe8179006606ac16486210c3e388471284d50b7d00764318029003a21840078005000200b440b803f00a2039428881a50e8214b429380a51006016c02085c90ca20efc571957109e6125c23f40419842273436a86cf0de611d46e58d211c4638946f180411c61016e002801d005200fc0078861005a03942968027014a00044188741102e0384310861b05be208ca7b83a50d4a0dec11283571ba60cbc23f904280a300a4007873901c900fe0168817003a003c0028001026230d4277803f0e4a1a44314403f805200740028c35018a00b400091af102e2184007803f186a06b403881e708be0c141b1403f986a11243fa84610d2207c2016c029003a003c002802d006e009c072402d84ca121a014c005003a5204430800f01c20b4471a830d0612218c23f832b160211c47658c28803b213c00e8861001e038400281bb065e00fc5388b43105a00b4014892300a2094c02d82010ad204bc20a8457177e0fec7a44029805a0074002803f14e220b40148c3b001e0384427886103760cbcc13805b924607ec028402d807e001400e800f005900fe4318029003a21840028001007e03a400780e1003a0014491805b10c2213c0dd8029003a003c07080050196148408d813904563e4c09684e303fe4fb202dc861109e) (q (ReplayFast.packedGroup 6 0x4fc0a58d2880af0344aee81f700ae04fe13280f480af0004004813f029602ac0a49689015e10ac396858504b6015c866827505de17e2068c001001214d400691e30d6202bc4d78a970e5a0bcc17a8a1f01e210acb4480d0834302bc35b91e3022a06820f6c2d101621354a8d409b8136029c1dc41e982ee00da0ecc57b03b2099a0f3c09f001d079677280f083c7296c1d3849883c308d413b84a907bd0246048805a82070d242af83de81ef03c475780f680670a0c1df87ef28921a7c038899f0066040c2a741df844604ca0eec1dd03ed032e53880cb002d07760b7813283b305a41d541d7846a08a412b8bd105d617740f983e52d7d073e2be8208817b02f41dc40c9815604aa05ec0c90179073615f80f083971adc07c41c785e60c040d0c9db091e1dfc65d40a18142060a0cfc051016501062b18040832f3f147e087791f8506060b7803682531184078411f9afa1dac3b88cfe823356f4078410b88c204a207bc19f07e9031e01381d2812f5e940158181012e073a061cd8501e102e60858de901e102de00c80f080971fac4658805023e0142009c1970cd60462008c1a70296143c0d081550002004c0b784f7045e067c00687a90f4e1e842ca9397002203dc47783af02ea5a2405c80418af22fda008c0f101ea4fb40088397082d004e0a581a102aa199405b80f50026037c0258241009e0e9c3ff8011802207641dc401380020024215841f02aa03d4078850f0c7621ac3278013018e030c06081c700420aa412186290082331c24685950fb2033402dc05b017d071e00080090856107c0aa80f501e2071c17d82ff056a085ca158b12838f21acb44846b042618fa05bc14b0a1e21ac332863b0c9e06840aa80f700863ce415682a111de031c06180f50a1e02dc31481c70b9e1fbc3f487ed0ff6153c8e583a12a2a101419041c78c52000400480af242a20140e587d90b2a05d406681c3885607062b481ad07bd02de05785c50b8602dc90a852d01f202cc2bd82e4834f03c412280f4834303d4177814b02aa021cba882b5018a012c3ff83a682e305c4215842d07a905c600083c5084e3222043c0870295054602680de8097012c264412b8d72045205dc7650175049e2e085d1016503b6086815681d34dcc1174037806e217c01b903101da00043a182d524fe3c7c64880e90a5a602a074d0771d2e1a648374037806e017c05780ab01d900de01b8dd680bf1ddc01b800113a6514c83c403781da0bcc7ce80ed05de0bd483d8daf1b62407c08e871b006e02ac17883f701d2002c07f807920ca020c806907727ce41f41c1904f0f62017a08ed0791172324483b8779032903b603190428147173c059406383a6018c07680a3188a16dc10e871b0a5a0314093830d0256071c0528545013e025408e412b85065052093c0a3188a16dc03181d3024e027c04a815e814703b403181d302a2028c1ec852d02e2027c47782c9206204ac7ca4171805a0ee2051c00128a6028c00683b90a8a011c3f2809f02be1694322803482bf031406f415180c6074c34b81a7009a03140a8830d024e037c04f4151838206f409dc0a3015d03b603181d302760544076869682a3074c031813b02a2000446a815f07b2028c287809f024e0ee4060920e827731142db821d018a1c6c07480fb01461adc05280432aea027a031c1d300c6054409d8c45043a1c6c07480fb0df2073209dc06302a2074c0b88697046204ec0268243264105c603181510002235435c83d9009a4c84164902f09aa135c8198dfd1d1d0546000817105c60b2483c88d52061018e00081d300c636c46d7817105c60b24170823320f240c478f86b90e36514c01b804d296a14bc29384072b7a05448328a8d08e61112031c001038608cc0318697034e031409d800d267e151c35f80af03824d046c2822e82770b8c48e90731bfa135c74d4063838608cc0e9815f001a1cdc09d8d270b4a0f64182830d0612509407a82b30482018c01a415f8d7202bc08a81090f060b2481b413b8386013409b85270a5a14bca5a86b90466074c3bb886b0f460b243cc813b205e36ac83880370e2a137420395bd1d2a2a3483181c508e6133c80e90570af2057a09dc5270a5e52d426a84d71d3236cc819829d010600dc82d902120a2465c2038477075a0c7c0d085790275070e62285b7043a1c6c29681c70385074e09981f6839b1adc0e1c1c309aa07320e0c36f0f5e41243c49082826704cc0e0826f03ae074caee81dd1d220b8473741dd83ae09bc0e0813303a657740ee901905c23c4a0eec27f04f640f20e9c27103a609d413d900483a704cc8ee9018823b34fc08e414fa3563622099c1c103a637f40e0826f03a604ccaee814e826709bc182813283af074c6fe81c083a7074c1378132824f049c0ab41d38382087438d81c78f4603fa0e0c26f13520704822903d052e3a440e381d18d7257120e0c26f038226a40e882932c1e0b8479041d184de26a40e0960f05c23c620e3c1c1208a40f4140901904de04cc18381bc83830b8c82e829320fd06f63c387ab015d06ee2b585710373028405741b78a82199a0d6c50302f906ae14185528353027446d41a590d602ba0cdc6311319065605580ae8323016c059418f8dc202ca0c6c10f001d062e0008189885600220c1c051050602fa0bec2830a9d047e08f97fe81bf) (ReplayFast.packedGroup 6 0x15a400d8025005a0314074800f019e0c340d680a8819f0314074800f06ee02a60b8815104c900b6012801b001e15ec00882f507560ddc0e74025803603a4007857b0a6a02a4aa18025005a0552012c00f065e26bc0b58017025e0c347b2877b1ecd006e007857b0002006c01280cf06ee032a012ca9714e20aa40aa401b801e04a400d8c35009a37f41d980250183030406f401b82aa0aa400d41359a0e10ac1e74129801e15ec067811d86ee0004065c0090856052204bc00f065e025c7138e250196319c077803f009a14bc005813901bd032e04b80e901960e72074c6ad0229032e062800f012e054412a409781d2003c0aa82a9012e0bd4065864913aa004408e40e9801e0554154800102ea32ec3568011019e04d407481290909054e2a080b2815f1ddca8140198eee006200ac777002900d63bb80348143028405740bb817602ba085c7770b4503a63bb80e881e3042c078414d8eee072a08fc11f01e1014e02980f0827304e407841358eee04d20a5c507015d00e601c80f0801b003405741498eee084a001c003015d050e96c80f0827b05cc05740798eee01e2096c19d01e104563bb811482572b6c0574119919e02ba084cff1015d041e3bb833e820b1ddc084400b8eee002a081cfb7015d04061fb8c3681ff566407840f98eee0412073c77701cd03ce3bb846a81cb1ddc07240e39eae03c2070c44d01e1037678780f081b75f3c07840d39be602ba068d821015d032e3bb80fe818f5bb405740bd9a0203c205accff01e102c6b8c80f08157109407840a590ee03c204fc48d01e1026e1b380f0813310340784097858203c2046c79d015d022e3cc80ae80f71c0c0574077882603c203ac41701e101ce1af80f080d7100407840638eee08ba030c45f01e1015e035809503b900ae54b801b8022606a00cc1151975005635b812b00aa4cfc05a80f08027022416480bc801f00540008009001e0c8c0558161015e07dc3968013029605249b980f101ea10ac1a2841f0336006402883b9017e478c29680730b6a06d2009c00f02c207dc05580af0002002400a801323c6006c07880f50856107c00c80570dc635d435b802a80af478c02880bf010a01cc015828e8037003c0b0801323c602ac05781f7002a05340a1937300360214221802b820a0682009c00f02c207dc05580af0002005429a8d2701ce004c0a6814324fe4dcc00d809b00da049c0b3859108520bd417885a280370c8c00080090dc6066c103848f0ac20bd4b448bf68027349c29a80af0002002421583b90dc606fc16a82e7017a0bcc17a82f102565a2486a848508d5003e0008009002a003c435800d0026006c1dc842b031a01d200dc0f1001e004c3228857001a14d443580150036027c013809903da1f94271859f00c5006e0fb81d12a360b4405884d5024e059c22681de8027003c006886b002a0374015859501e206f43b185150002002400d83b901ea10ac0448013216e167c222810305c60c2c8b7402b801e003443580150e7a1cdc02b82332c1e52d40788cff025a006e00d814711de00aa02bc00f10d6003400a80a5028e23bc00d80f1005737a4030401b828e031a007c0010012005407880f50856107c00780dd01b6006c297852d005602940a388ef1bd2227c030808b012d00ae07283bf0d72583c084812b02ba032a00dc00f01ba0004004842b01ea03c4057872d002a06f4132801b1a3616549cb8bd100560c34185830715b20d3c2098d01042201ec68c8ffd028e1612015c00100121cb45858d45082e1e2c10885cb28fd006e07a8265002a06f40078001001210ac20f80f123c61afc6c280e9028e006a007c0f501e2005401581bd0a6a47d41328a71061a0c2c8f1800f069e0232015c001001210ac20f80f5077e03c400a80e5006a00ac29486b7020a045424681a1290230ec0a9824102ba21da01ac2d1025600fa015c001001210ac057802b01e6042431d80568057349c07a8d1b01e20004004842b083e00640578015014a546ca4080b100ee1dfc15f84d5013601b40b3809f006a167c015825703ee03841a78b65048a10c40eb408d811a026468040758112040c17080d280c7018401381d080c3077c0fb8063006e027c0c3904480370adc188819c802b006c35680150156058407c80e5142a1c64030863b035206dc00887ff0a6603d47e891e3014e0012030c01b0d5a005405580e301ce000411787fd212a03c200ac01b0d5a005407880f500ea018407c40758036000400a80f501e208cc35686810d121cdc38d80750c760344026805501e503461df8233019e1ab4125829f0636041c08080cb95da02d203ac22f0ffa425202bc3490aee0ddc0cc40158d5a1e8c07c81150029006e02b8161027e032c06d80dd00ae05841d4801b0d6637f4127829f026e03c408c8595272e03440008009085603c41d483b306b2105c1ae8397005609cc0838075273a06bc0d98256823300040048dfd0856032c06e80570d66093c0b0800d015e1cb40c98d45023204f408785848233015c06580dd00361acc6fe824f053e04dc0068193015e0004004842b02320bac07881610752056c18b86cf08be11842468229046a266c0ed9272832703c40b083a901a30b040c940cb80ae05841d491f50a6a26bc5388dfd267e015400b80f10196041c184834f0055015e06895dd00ae))) (q (ReplayFast.packedGroup 6 0x178400b80d5083e09dc0018195003600641ef810d00264f2c02180ba8033347c4af92f712ba24bc4ad89330ad618bc27f8019280a147c075874f0e52055c4f381bc803706941a480030036005c20f8003021a004c0be93cb008601b43de40178006065400b401b801e00da00cc70f1155005e00380010d2e0f6446a85b68027000c0ca80ec8023001c00181a503d600241a48277032a079439880112636059c91b816d26ca2f4495c80f48023001c0f58009006208d4404822904ee0d2412b81df242e5bbc055400f800e003a001c0030026065409f8013002a00440ca8019000e09dc00b800b0376052a00cc0070026065400080150022006413b8009012614f42b580a107bd00660038da68027000c0ca80110cae0064003801b0d72000446a80d900264fa402a932100d202fc2e8896501c2088a00dc0070002235499f80d9002500660ca80d905090046008801583d60622008c1a50691003e13b855907bd003611a8229069217ec1754003801e051c0a0800d032a000c0f58011037a0054084831b008e097485f4015800e065446a871b286a005435a80fa802b49bc0988118802306540458a7106820c2c18381cd0831003e0a381950d1e02dc006c141028e07ac0ca800b000600344d7834102f6003c0f380512b8a478c0518338801f001c4d784d502261afc990400d800e0654045800d11aa1c6c07d86b50d6e04f408c812b03da0264035804500da02f2006c1950212071418d400b800e000401f82d111aa0e72003c00f00160654003800d002a00441d5801911de007a00cc00b005a00560058195002a039c003800f02aa00342a28095054e006c65d801905e201e435b8d27014a02f403b816303c5006e003800f0016055400682a7032a006c0e381ad002a03942a280950042123c3bf89db01fa012c0574021800e003c0058155001a0a9c0ca801b038e06b400a80e70a8a02541d782f1022a1adc093845503b2001c007800b02aa003415381950036071c00fc1ad039d0056007800b02aa00341538195003600544ea8d75152e0bd42724015800e002c00883ab001e055400681950a8a0254000801501e2018a00ac00b2ea20036003800b032a006c00083b9010a008400682f105ea00540628011160e0eac085401580160654003801b07720214006811505e6005400789d5024a139a006c015000e006c1dc80850922002c0ca800d005614b407c801e8043001c00d83b9014e0214005800f0042055200ac00700360ee405380850016003c0aa801500430fbc0484015800e006c1dc80150a56029c09b800b004208cc042800f01be027c0a14015804a001c00d83b9014e04dc99f800b004208cc0428195005218ec2a0805b017e019c00a85370a0a014a00ac233002900a6003801b07724cfc0058233010a065400080c300c50096005819500020bc417a80c9004a47d4085800b019200949c482f1000e006c1dc80a7026e4cfc0108233010a18ec2a0853700b611bc03980e2804b001c00582f3035a006c1dc81950002003c043852b036e00942b4857d02690096005805f0329001e0058195001e055400d857b00520a9c003802505e60bd40648197024200bc3df402580160654007815500520a9c012857b0036000401a84eb00ba1ae499f8055019a0024215818504ad00be043805e8053002c0ca800f0af6006c0148207002241da014c00b032a003c2bd8029005a32ea014c00b001e05540148065054212440ca857b005a002c17882f3032a003c0aa826f0a6a01e401782e71f5242e484690c12ad60fac1d88471088d00be1c6802e8053002c0ca800f0af60034014803513aa1c6c0a6403580160654007857b005b004401b40298016003417782f105e60654007815504de431472b8e591f7e45a487682e905ce55ac8ba8f7d11a61c6c03c8101010647dc8bc915507260edcabe400d997605d429690c5059e4452005c00f0016069401a8177005a036c00d802d0016003401483b9006a048c0e4800f034a05dc056819100ae23bc4d681170a6a026c06940358052002c006801b077200b41d781d2805b00a400e800b001a069400d800f02de00dc1a2842b00a208f2014c0f5003a002c0d2800d0036003c0168089068a10ac2bc841f03d200a407b8180805b002c0d2801b001e0c9c19581f7083e0d242bc81e900c200dc0b780db022200e40964029808e010c168400b801e0cbc014857b005a002c12a804d02be03ba014c02d001e00a4027815f005a00a4005800f065e000407780cb009e003c06081ac8053002c007832f0b2a4e5c01a80ef186a15a401485bd0b9e0a0c0b8801b2b6201d201ac00b001e0cbc00d8089275e057c016400b805a003c197801b0a5a0224021815f005a003c197801b0a5a0224021852f01ca002c0ac8a911f92319ca8e86ab00520a0c0578847006900a600d819e801700b4007832f003614b404480430a4e14bc005813700521c5c01ad18b01bd00b600d8001001e002401681bd073a29c4215857b061a0702016c0010012003c01a857b005a0414a40830d038500b6007857b02390096840800e8037003c00d81a5004a00b40bb813300f607da001c0d90ffe000a016c01b0329009600d80d1003600b40128195034a003c06c808d00820952046c00d018e036408195dc805b006c04640258372006e00780970af6) (q (ReplayFast.packedGroup 5 0x8c4128839001d0006000800b0006095c0028843013a107c0048637000e003417592732546181c4968028801b002c00480210c6e202441487bb013a005c2f881a3016e0374704849903aa5b3c8c840078012107c4d292a30035000e0018005907200040074003801620e4002800700720f7c00185bd0b9e12f499c8935134e00040058009007a008431b88091c6620a2001c00b000e0f7c27f8839007200142f78863001200f401086371012000c370803517a224b4017851b092202ca003c007001a06c4008816902360184a614011800e00340b2810f0452154c2a881ab007616f42e885cf097a184427e85e30c060bac002864f10c60024058800b0c6e00842f181b103ee0204009825b124e053c24991b717a1001e005874f000a00342f788630012008431b8809000e059408782290022178c00f89b1136a24bc4d3898b105200543dd86e1100a49bc2e782eb0a9e180c27e84d2803f0024404841f003d004600588090c6e008420f828302fa13f4008801fa376006e01282ea8023002c4d889b5125e262c28d80150922063a003c00b001218dc00681b102d2046c003817d09fa00c2003c00b001a06c40b48009101201f412d81792af60bac3f3883b136a262c015400590c6002c004800d002e059401f801b000a004431c80090452107c2f2853b0fb205fc675808f00660bac34d80eb023d001600580091012008400681b117a229ac24c80070fae0012003c00b007e006c20f800700e202d4005801b002e1a24284804102fa009c6e98058800f002c01f801b000e060c024801e800b002c00d806f000e00b403f8004801b0034011c0370016005c00d803f0a82043c0114025816e00462168498801b002c0088229083e20e41a48019001a007400580190bc253840108809016e5bbc24c40238cce18440be40118172002c06b800b03ca0bac3f38001004603fc00483df004218dc01240078022006c00c803f06920a0c0a94003800e0784001403d807a000a020c375000500fe0018007020d00e60798002806b4cf400140319262000a017c99d000500b600393e8805727740014029ab56000a013c003000e5512012cd09000500863958002803f001c8f7401b8ada000a00cc5710005005e2ba8002802b1e3400140138dc6000a008c00704ed003e03180028017001c000818904ed000e0058007002a000c0d281448017000c0ca80070a1e002a001c18b0006003c05c8228801f004c0d28349001e004401881ef0019004e0038013034a0d2413b8003032a04cc01b81f70ad6009c09d82830afd004e0d2834900220bac12b801304525adc01882348027001c0d2834904ae) (ReplayFast.packedGroup 0 0x18b000208d442c800b0692006401b8001034e08d2000c01d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41802 : (runProg 6 (evenMask 217) (s41802,get4 s41802 0) p41802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h104 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3090 124) 128),(R Z7293 u16 16),(R u1 Z3 1)⟩,⟨Z758,(R (R Z4156 u14 14) u78 78),Z758,Z758⟩,⟨Z1503,(R (R Z5179 u14 14) u78 78),Z1503,Z1503⟩,⟨(R u45 Z2307 45),Z6420,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z161,Z3323,(R Z7389 u16 16),Z161⟩,⟨Z998,Z4604,Z998,Z998⟩,⟨(R u128 Z1671 128),Z5620,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2511 113),Z6736,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3585,Z7574,(R u87 Z329 87)⟩,⟨(R u87 Z1184 87),Z4874,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1913,Z5828,Z1913,Z1913⟩,⟨(R u124 Z2671 124),(R Z6901 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z499,Z3821,(R Z7837 u104 104),Z499⟩,⟨(R u30 Z1314 30),(R (R Z5080 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2073,Z6156,Z2073,Z2073⟩,⟨Z2847,Z7018,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3151 109),(R Z7315 u16 16),(R u65 Z27 65)⟩,⟨(R Z825 u78 78),(R (R Z4188 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5248,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u109 Z2324 109),Z6466,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3388,Z7420,Z183⟩,⟨Z1021,Z4741,Z1021,Z1021⟩,⟨Z1768,Z5668,Z1768,Z1768⟩,⟨(R u49 Z2527 49),Z6780,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3639,Z7623,Z354⟩,⟨(R u87 Z1200 87),(R (R Z4911 u14 14) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z6927 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3866,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5125 u14 14) u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2204,(R Z6246 u16 16),Z2204,Z2204⟩,⟨(R u128 Z2875 128),(R Z7065 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3236 u64 64),(R Z7336 u16 16),(R u1 Z45 1)⟩,⟨Z923,Z4272,Z923,Z923⟩,⟨Z1585,Z5353,Z1585,Z1585⟩,⟨(R u109 Z2361 109),(R (R Z6548 u92 92) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3464,(R Z7462 u104 104),(R u65 Z221 65)⟩,⟨(R u87 Z1083 87),Z4768,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z1802 43),Z5745,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2574,Z6811,Z2574,Z2574⟩⟩,⟨⟨Z384,Z3691,Z7669,Z384⟩,⟨(R u87 Z1235 87),Z4985,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2015,Z6034,Z2015,Z2015⟩,⟨Z2777,Z6947,Z2777,Z2777⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z3978 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1397,(R (R Z5142 u14 14) u78 78),Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R Z6288 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2970 u60 60),(R Z7158 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 (R u124 Z3301 124) 128),(R (R Z7360 u16 16) u92 92),(R u1 Z101 1)⟩,⟨(R u87 Z969 87),Z4520,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1613 87),Z5386,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6662 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3519,(R Z7506 u104 104),(R Z295 u78 78)⟩,⟨(R u30 (R u22 Z1109 22) 30),Z4845,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1859,Z5778,Z1859,Z1859⟩,⟨Z2628,(R Z6857 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3761,(R (R Z7757 u92 92) u104 104),(R u65 Z437 65)⟩,⟨Z1290,(R (R Z5057 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2055,(R Z6078 u104 104),Z2055,Z2055⟩,⟨(R u87 Z2820 87),(R Z6976 u104 104),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4092,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1418,(R (R Z5160 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u43 Z2249 43),Z6353,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2997,Z7200,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3108 45),(R Z7299 u16 16),(R u1 Z8 1)⟩,⟨Z775,(R (R Z4165 u14 14) u78 78),Z775,Z775⟩,⟨Z1507,(R (R Z5185 u14 14) u78 78),Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z6430,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z165,Z3328,Z7399,Z165⟩,⟨Z1002,Z4636,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5636,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6758 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3599,(R (R Z7591 u92 92) u104 104),Z333⟩,⟨(R u87 Z1188 87),Z4881,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1930 109),Z5846,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,(R Z6907 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R Z506 u78 78),Z3828,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1319 30),(R (R Z5084 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6182,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z7025 u104 104),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3179 u64 64),(R Z7321 u16 16),(R u65 Z32 65)⟩,⟨(R Z829 u78 78),Z4214,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1532 30),Z5258,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2328 109),Z6474,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z187,Z3399,(R Z7428 u104 104),Z187⟩,⟨Z1028,(R (R Z4755 u14 14) u78 78),Z1028,Z1028⟩,⟨Z1772,Z5685,Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6787 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3654,Z7639,Z360⟩,⟨(R u22 Z1214 22),(R (R Z4915 u14 14) u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1986,Z6000,Z1986,Z1986⟩,⟨Z2734,Z6932,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z556 107),Z3875,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,(R (R Z5129 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z6264 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z2884 128),(R Z7076 u104 104),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3241 128),(R Z7340 u16 16),(R u65 Z65 65)⟩,⟨(R Z931 u86 86),Z4286,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1599,Z5359,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6558 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3489,Z7470,(R u65 Z231 65)⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4789,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u107 Z1827 107),Z5757,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2586 49),(R Z6819 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z391,Z3710,Z7678,Z391⟩,⟨Z1246,Z5003,Z1246,Z1246⟩,⟨Z2021,Z6044,Z2021,Z2021⟩,⟨(R Z2784 u86 86),Z6959,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,⟨Z1401,(R (R Z5147 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u107 Z2235 107),Z6301,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2975 124),(R Z7175 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3306 128),(R Z7373 u16 16),(R u65 Z118 65)⟩,⟨(R u87 Z980 87),Z4548,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1617,Z5395,Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z6690,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3525,(R Z7526 u92 92),(R (R Z299 u78 78) u86 86)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z4858,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1866,Z5785,Z1866,Z1866⟩,⟨Z2651,(R Z6869 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R Z7797 u104 104),(R u65 Z449 65)⟩,⟨Z1301,(R (R Z5063 u14 14) u78 78),Z1301,Z1301⟩,⟨Z2059,Z6088,Z2059,Z2059⟩,⟨(R u87 Z2828 87),Z6980,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4124 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1425,(R (R Z5165 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6364 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7228 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3134 109),(R Z7303 u16 16),(R u65 Z19 65)⟩,⟨Z810,(R (R Z4172 u14 14) u78 78),Z810,Z810⟩,⟨(R Z1514 u94 94),(R (R Z5192 u14 14) u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2315 109),Z6440,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z175,Z3351,Z7407,Z175⟩,⟨Z1006,Z4660,Z1006,Z1006⟩,⟨Z1731,Z5656,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z6767 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3616,(R Z7595 u92 92),(R u87 Z340 87)⟩,⟨(R u87 Z1192 87),Z4888,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨(R u49 Z2692 49),(R Z6917 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3842,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1324 30),(R (R Z5116 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2176,(R Z6210 u104 104),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R Z7037 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3195 128),(R (R Z7326 u16 16) u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4228,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,Z5272,Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z6482,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z191,Z3418,Z7432,Z191⟩,⟨(R Z1037 u92 92),(R (R Z4759 u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1776,Z5708,Z1776,Z1776⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,Z3677,(R Z7647 u92 92),Z369⟩,⟨Z1218,(R (R Z4920 u14 14) u78 78),Z1218,Z1218⟩,⟨(R Z1990 u104 104),(R Z6007 u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u22 Z2754 22),Z6938,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨Z1365,(R (R Z5133 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u43 Z2222 43),(R (R Z6272 u16 16) u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7097 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3292 128),(R Z7348 u16 16),(R u65 Z69 65)⟩,⟨Z936,Z4476,Z936,Z936⟩,⟨Z1604,Z5375,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6612,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3498,(R Z7477 u104 104),(R u65 Z239 65)⟩,⟨(R u22 Z1101 22),Z4793,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,Z5766,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3722,(R Z7693 u92 92),(R Z401 u104 104)⟩,⟨Z1276,Z5023,Z1276,Z1276⟩,⟨(R Z2046 u104 104),Z6054,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2795,(R Z6965 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z613,Z4044,Z613,Z613⟩,⟨(R Z1408 u92 92),(R (R Z5151 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2239 107),Z6320,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2984 124),(R Z7184 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 Z3310 128),(R Z7378 u16 16),(R u65 Z128 65)⟩,⟨Z990,Z4564,Z990,Z990⟩,⟨(R u30 Z1626 30),Z5404,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2498 49),Z6716,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z309,Z3557,(R Z7553 u104 104),Z309⟩,⟨(R u87 Z1176 87),Z4863,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1884 u104 104),Z5792,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u124 Z2662 124),Z6874,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z475,Z3793,(R Z7805 u104 104),Z475⟩,⟨Z1306,(R (R Z5068 u14 14) u78 78),Z1306,Z1306⟩,⟨Z2063,(R Z6108 u16 16),Z2063,Z2063⟩,⟨(R u87 Z2832 87),(R (R Z6995 u92 92) u104 104),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4140 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1435 u60 60),(R (R Z5170 u14 14) u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2275 107),Z6392,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3037 107),Z7244,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3143 109),(R Z7308 u16 16),(R u65 Z23 65)⟩,⟨Z820,(R (R Z4182 u14 14) u78 78),Z820,Z820⟩,⟨Z1518,Z5204,Z1518,Z1518⟩,⟨(R u109 Z2320 109),(R Z6454 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z179,Z3373,Z7415,Z179⟩,⟨Z1012,Z4716,Z1012,Z1012⟩,⟨Z1753,Z5664,Z1753,Z1753⟩,⟨(R u49 Z2523 49),(R Z6774 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3632,Z7614,(R u87 Z345 87)⟩,⟨(R u87 Z1196 87),(R (R Z4905 u14 14) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1962,Z5974,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3848,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1342,(R (R Z5120 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2200,(R Z6236 u16 16),Z2200,Z2200⟩,⟨(R u128 Z2868 128),(R (R Z7058 u16 16) u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,(R Z7330 u16 16),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4246,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,Z5293,Z1578,Z1578⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,(R (R Z7447 u92 92) u104 104),(R u1 Z195 1)⟩,⟨(R Z1041 u92 92),(R (R Z4763 u14 14) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1781,Z5715,Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z6801,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3684,(R Z7661 u104 104),(R Z379 u16 16)⟩,⟨(R Z1226 u23 23),Z4942,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z1994,Z6014,Z1994,Z1994⟩,⟨Z2768,Z6942,Z2768,Z2768⟩⟩,⟨⟨(R Z586 u16 16),Z3886,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,(R (R Z5138 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u107 Z2226 107),(R Z6280 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7112 u104 104),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R u124 Z3296 124) 128),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u1 Z89 1)⟩,⟨Z960,Z4496,Z960,Z960⟩,⟨(R u87 Z1609 87),Z5380,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2456 u64 64),(R Z6632 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3505,Z7484,(R Z269 u14 14)⟩,⟨(R u22 Z1105 22),Z4798,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1851,Z5770,Z1851,Z1851⟩,⟨(R u113 Z2614 113),(R (R Z6842 u92 92) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z405 u104 104),Z3756,(R (R Z7742 u92 92) u104 104),(R Z405 u104 104)⟩,⟨Z1283,Z5043,Z1283,Z1283⟩,⟨Z2051,(R Z6064 u92 92),Z2051,Z2051⟩,⟨(R Z2811 u23 23),Z6969,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z617 u92 92),Z4076,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1412,(R (R Z5156 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u43 Z2243 43),Z6334,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2988 124),Z7190,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z156,Z3319,(R (R Z7384 u16 16) u104 104),Z156⟩,⟨Z994,Z4588,Z994,Z994⟩,⟨(R (R Z1650 u16 16) u64 64),Z5608,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6725 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3578,Z7570,(R Z323 u23 23)⟩,⟨(R u87 Z1180 87),Z4868,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1888 u104 104),Z5803,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2667,Z6888,Z2667,Z2667⟩⟩,⟨⟨(R Z485 u14 14),Z3811,(R Z7821 u104 104),(R Z485 u14 14)⟩,⟨Z1310,(R (R Z5076 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2067,Z6124,Z2067,Z2067⟩,⟨Z2841,(R Z7010 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z751,(R (R Z4148 u14 14) u78 78),Z751,Z751⟩,⟨(R u30 Z1467 30),(R (R Z5174 u14 14) u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2299 45),Z6406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3045 107),(R Z7255 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3095 124) 128),(R Z7294 u16 16),(R u1 Z4 1)⟩,⟨Z772,(R (R Z4158 u14 14) u78 78),Z772,Z772⟩,⟨Z1504,(R (R Z5181 u14 14) u78 78),Z1504,Z1504⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z162,Z3324,(R Z7392 u16 16),Z162⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨(R (R Z1672 u92 92) u94 94),Z5623,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2512 113),Z6741,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,Z3586,Z7575,Z330⟩,⟨(R u87 Z1185 87),Z4876,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1918 109),Z5838,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2672 124),Z6904,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z500,Z3823,(R Z7838 u104 104),Z500⟩,⟨Z1316,(R (R Z5081 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R Z7022 u104 104),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3153,(R Z7316 u16 16),(R u65 Z28 65)⟩,⟨(R Z826 u78 78),Z4206,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 Z1526 30),Z5251,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2325 109),Z6468,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z184,Z3390,(R Z7424 u92 92),Z184⟩,⟨Z1022,Z4744,Z1022,Z1022⟩,⟨Z1769,Z5670,Z1769,Z1769⟩,⟨(R u49 Z2528 49),Z6781,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3641,Z7627,Z356⟩,⟨Z1201,(R (R Z4912 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1975,Z5984,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z6928 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3868,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5126 u14 14) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2205,(R Z6248 u16 16),Z2205,Z2205⟩,⟨(R u128 Z2877 128),(R Z7066 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3237,(R (R Z7337 u16 16) u104 104),(R u65 Z62 65)⟩,⟨Z924,Z4276,Z924,Z924⟩,⟨Z1588,Z5355,Z1588,Z1588⟩,⟨(R u109 Z2363 109),(R Z6550 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3465,Z7464,(R u65 Z225 65)⟩,⟨(R u87 Z1084 87),Z4777,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u107 Z1815 107),Z5754,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z6812 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z385,Z3696,(R Z7673 u104 104),Z385⟩,⟨(R u87 Z1236 87),Z4986,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2017,(R Z6038 u16 16),Z2017,Z2017⟩,⟨Z2781,(R Z6953 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z592,(R (R Z3980 u14 14) u78 78),Z592,Z592⟩,⟨Z1398,(R (R Z5143 u14 14) u78 78),Z1398,Z1398⟩,⟨(R u107 Z2232 107),Z6296,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2971,(R Z7159 u104 104),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R u124 Z3302 124) 128),(R Z7370 u16 16),(R u65 Z115 65)⟩,⟨Z970,Z4524,Z970,Z970⟩,⟨Z1614,Z5388,Z1614,Z1614⟩,⟨(R u128 Z2477 128),(R Z6664 u104 104),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z296 u86 86),Z3521,Z7507,(R Z296 u86 86)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z4848,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1861,Z5779,Z1861,Z1861⟩,⟨Z2647,Z6858,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R Z7759 u92 92),(R u65 Z440 65)⟩,⟨Z1292,(R (R Z5060 u14 14) u78 78),Z1292,Z1292⟩,⟨Z2056,(R Z6080 u104 104),Z2056,Z2056⟩,⟨(R u87 Z2822 87),Z6977,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4108,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1419,(R (R Z5161 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z6354,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,Z7215,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3117 45),(R Z7300 u16 16),(R u1 Z9 1)⟩,⟨Z776,(R (R Z4166 u14 14) u78 78),Z776,Z776⟩,⟨Z1509,(R (R Z5186 u14 14) u78 78),Z1509,Z1509⟩,⟨(R u45 Z2312 45),Z6434,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z172,Z3333,(R Z7401 u92 92),Z172⟩,⟨Z1003,Z4644,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5641,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6764 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3608,(R Z7592 u92 92),(R u87 Z334 87)⟩,⟨(R u87 Z1189 87),Z4884,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1931 109),Z5858,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z6911 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z507 u78 78),Z3829,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1320 30),(R (R Z5086 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6186,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,Z7027,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3185 128),(R (R Z7322 u16 16) u92 92),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 (R u22 Z1534 22) 30),Z5267,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨Z2329,Z6476,Z2329,Z2329⟩⟩,⟨⟨Z188,Z3412,Z7429,Z188⟩,⟨Z1031,(R (R Z4756 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1773,Z5691,Z1773,Z1773⟩,⟨(R u49 Z2532 49),Z6788,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3663,Z7641,Z363⟩,⟨(R u22 Z1215 22),(R (R Z4916 u14 14) u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1987,Z6002,Z1987,Z1987⟩,⟨Z2748,Z6933,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z557 107),Z3878,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,(R (R Z5130 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u43 Z2214 43),(R Z6266 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2889 u104 104),Z7077,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3246 128),(R Z7341 u16 16),(R u65 Z66 65)⟩,⟨(R Z932 u86 86),Z4308,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u87 Z1600 87),Z5361,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3493,(R Z7474 u104 104),(R u65 Z232 65)⟩,⟨(R u22 Z1098 22),Z4790,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u107 Z1828 107),Z5761,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),Z6821,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z393,Z3713,Z7679,Z393⟩,⟨(R Z1253 u86 86),Z5012,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2022,Z6046,Z2022,Z2022⟩,⟨(R Z2785 u86 86),(R Z6961 u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z604,Z4012,Z604,Z604⟩,⟨Z1403,(R (R Z5148 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z6302,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2976 124),(R Z7176 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R u124 Z3307 124) 128),(R Z7374 u16 16),(R u65 Z125 65)⟩,⟨(R u87 Z981 87),Z4552,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1618 87),Z5398,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2495 49),Z6694,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3545,(R Z7527 u92 92),Z300⟩,⟨(R u22 Z1114 22),Z4859,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨(R Z2652 u60 60),(R Z6870 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,Z3767,Z7798,Z455⟩,⟨Z1302,(R (R Z5064 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2060,Z6090,Z2060,Z2060⟩,⟨(R u87 Z2829 87),(R Z6982 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4126 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1427,(R (R Z5166 u14 14) u78 78),Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z6372,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7234,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3137 109),(R Z7304 u16 16),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4174 u14 14) u78 78),Z811,Z811⟩,⟨(R Z1515 u94 94),Z5196,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2316 109),Z6442,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3352,Z7408,Z176⟩,⟨Z1007,Z4672,Z1007,Z1007⟩,⟨Z1742,Z5658,Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z341,Z3618,Z7608,Z341⟩,⟨(R u87 Z1193 87),Z4894,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1955,(R Z5966 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z6918 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3843,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1325 30),(R (R Z5117 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2177,Z6214,Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R Z7053 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3196 128),(R Z7327 u16 16),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4232,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,Z5273,Z1573,Z1573⟩,⟨(R u45 Z2334 45),Z6484,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z192,Z3432,(R Z7434 u92 92),Z192⟩,⟨Z1038,(R (R Z4760 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1778,Z5710,Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z6794,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3680,(R Z7648 u92 92),Z372⟩,⟨Z1219,Z4927,Z1219,Z1219⟩,⟨(R Z1991 u104 104),(R Z6008 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2755,Z6939,Z2755,Z2755⟩⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,⟨Z1368,(R (R Z5134 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u43 Z2223 43),(R Z6274 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R Z7101 u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3293 128),(R Z7349 u16 16),(R u65 Z70 65)⟩,⟨(R Z957 u23 23),Z4480,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1606 87),Z5376,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6616,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z244,Z3500,Z7479,Z244⟩,⟨(R u22 Z1102 22),Z4794,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1840,Z5767,Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3724,(R Z7695 u92 92),(R Z402 u104 104)⟩,⟨Z1278,Z5032,Z1278,Z1278⟩,⟨(R Z2047 u104 104),Z6056,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2801,Z6966,Z2801,Z2801⟩⟩,⟨⟨(R Z614 u92 92),Z4048,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5152 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2240 107),(R Z6326 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2985 124),(R Z7185 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3314 128),(R Z7379 u16 16),(R u65 Z130 65)⟩,⟨Z991,Z4572,Z991,Z991⟩,⟨(R u30 Z1627 30),Z5413,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2499 49),Z6718,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z315,Z3559,Z7557,Z315⟩,⟨(R u87 Z1177 87),Z4864,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1885 u104 104),Z5797,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u124 Z2663 124),Z6875,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z480 u14 14),Z3794,(R Z7806 u104 104),(R Z480 u14 14)⟩,⟨Z1307,(R (R Z5069 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2064,Z6112,Z2064,Z2064⟩,⟨(R u87 Z2833 87),(R Z6996 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4142 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1436 u60 60),(R (R Z5171 u14 14) u78 78),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6401,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u107 Z3041 107),Z7246,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3145 109),(R (R Z7310 u16 16) u92 92),(R u65 Z24 65)⟩,⟨Z821,(R (R Z4183 u14 14) u78 78),Z821,Z821⟩,⟨(R u30 Z1520 30),Z5207,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2321 109),(R Z6456 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z180,Z3375,(R Z7417 u104 104),Z180⟩,⟨Z1016,Z4720,Z1016,Z1016⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6775 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3633,(R Z7618 u104 104),(R u87 Z346 87)⟩,⟨(R u87 Z1197 87),(R (R Z4908 u14 14) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1964,Z5976,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z6924 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3849,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,(R (R Z5121 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2201,(R Z6240 u16 16),Z2201,Z2201⟩,⟨Z2870,(R Z7061 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3232 u64 64),(R Z7332 u16 16),(R u1 Z42 1)⟩,⟨Z883,Z4248,Z883,Z883⟩,⟨Z1579,Z5297,Z1579,Z1579⟩,⟨(R u109 Z2357 109),(R Z6540 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R Z7448 u92 92),(R u1 Z200 1)⟩,⟨Z1042,(R (R Z4764 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1782,Z5716,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6802,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z3686,Z7663,Z380⟩,⟨(R u87 Z1232 87),Z4946,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z1995 u104 104),Z6018,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2771,Z6943,Z2771,Z2771⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z3902 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1384,(R (R Z5139 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u107 Z2227 107),(R Z6282 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,Z7114,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R u124 Z3297 124) 128),(R (R Z7357 u16 16) u92 92),(R u1 Z91 1)⟩,⟨(R Z962 u23 23),Z4508,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1610,Z5381,Z1610,Z1610⟩,⟨(R Z2457 u16 16),Z6638,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,Z3506,Z7489,Z277⟩,⟨(R u30 (R u22 Z1106 22) 30),Z4833,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1853,Z5772,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6843 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3758,(R (R Z7748 u92 92) u104 104),(R u1 Z414 1)⟩,⟨Z1284,Z5045,Z1284,Z1284⟩,⟨Z2052,Z6070,Z2052,Z2052⟩,⟨(R Z2812 u23 23),(R Z6972 u92 92),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,⟨Z1414,(R (R Z5157 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u43 Z2244 43),Z6336,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2989,Z7191,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z158,Z3320,(R (R Z7385 u16 16) u104 104),Z158⟩,⟨Z995,Z4592,Z995,Z995⟩,⟨Z1659,Z5610,Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6726,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3581,Z7571,(R Z324 u23 23)⟩,⟨(R u87 Z1181 87),Z4869,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1889 u104 104),Z5807,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u124 Z2668 124),Z6889,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z488,Z3813,Z7823,Z488⟩,⟨Z1311,(R (R Z5077 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2068,(R Z6132 u92 92),Z2068,Z2068⟩,⟨Z2843,Z7012,Z2843,Z2843⟩⟩,⟨⟨Z752,(R (R Z4150 u14 14) u78 78),Z752,Z752⟩,⟨(R u30 Z1468 30),(R (R Z5176 u14 14) u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2300 45),(R Z6410 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7266 u104 104),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R Z3102 u92 92) 124),(R Z7295 u16 16),(R u1 Z5 1)⟩,⟨Z773,(R (R Z4160 u14 14) u78 78),Z773,Z773⟩,⟨Z1505,(R (R Z5182 u14 14) u78 78),Z1505,Z1505⟩,⟨(R u45 Z2309 45),(R Z6426 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z163,Z3325,(R Z7393 u16 16),Z163⟩,⟨Z1000,Z4620,Z1000,Z1000⟩,⟨Z1678,Z5630,Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R Z6742 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3587,Z7576,Z331⟩,⟨(R u87 Z1186 87),Z4878,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1924 109),Z5843,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2673,Z6905,Z2673,Z2673⟩⟩,⟨⟨Z501,Z3825,Z7843,Z501⟩,⟨Z1317,(R (R Z5082 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z7023 u104 104),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3158,(R Z7318 u16 16),(R u65 Z29 65)⟩,⟨(R Z827 u78 78),Z4208,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 (R u22 Z1528 22) 30),Z5254,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u109 Z2326 109),(R Z6470 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3392,Z7426,Z185⟩,⟨Z1025,(R (R Z4751 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z6783 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3652,Z7628,Z357⟩,⟨(R u22 Z1212 22),(R (R Z4913 u14 14) u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1976,(R Z5990 u92 92),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z6929 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3873,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1358 u94 94),(R (R Z5127 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2206,(R Z6252 u16 16),Z2206,Z2206⟩,⟨Z2879,Z7068,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3238 128),(R Z7338 u16 16),(R u65 Z63 65)⟩,⟨Z929,Z4280,Z929,Z929⟩,⟨Z1591,Z5356,Z1591,Z1591⟩,⟨(R Z2381 u78 78),(R Z6552 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z226 65),Z3467,(R Z7468 u104 104),(R u65 Z226 65)⟩,⟨(R Z1093 u86 86),Z4786,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1818 107),Z5755,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z6813,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z387,Z3707,(R Z7674 u104 104),Z387⟩,⟨(R u87 Z1237 87),Z4992,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2018,(R Z6040 u16 16),Z2018,Z2018⟩,⟨(R Z2782 u86 86),Z6954,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z593,Z3984,Z593,Z593⟩,⟨Z1399,(R (R Z5144 u14 14) u78 78),Z1399,Z1399⟩,⟨(R u107 Z2233 107),Z6298,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2972 u60 60),(R Z7160 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R u124 Z3303 124) 128),(R (R Z7371 u16 16) u104 104),(R u65 Z116 65)⟩,⟨Z971,Z4532,Z971,Z971⟩,⟨(R u87 Z1615 87),Z5392,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u128 Z2480 128),Z6674,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3522,Z7508,(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1111 22),Z4849,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1862,Z5781,Z1862,Z1862⟩,⟨(R Z2649 u60 60),(R Z6863 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z443 65),Z3763,(R Z7763 u92 92),(R u65 Z443 65)⟩,⟨Z1293,(R (R Z5061 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2057,Z6082,Z2057,Z2057⟩,⟨(R u87 Z2823 87),Z6978,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4116,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1421,(R (R Z5163 u14 14) u78 78),Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z6356,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3011 43),Z7223,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3119 45),(R (R Z7301 u16 16) u104 104),(R u1 Z12 1)⟩,⟨Z808,(R (R Z4167 u14 14) u78 78),Z808,Z808⟩,⟨Z1510,(R (R Z5188 u14 14) u78 78),Z1510,Z1510⟩,⟨(R u109 Z2313 109),Z6436,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z173,Z3337,(R Z7405 u104 104),Z173⟩,⟨Z1004,Z4648,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5653,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6765 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3613,(R Z7593 u92 92),Z335⟩,⟨(R u87 Z1190 87),Z4885,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1936 109),Z5954,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),Z6913,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3830,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,(R (R Z5087 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2155,(R Z6194 u92 92),Z2155,Z2155⟩,⟨(R Z2861 u64 64),Z7031,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3186 128),(R Z7324 u16 16),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4220,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 (R u22 Z1537 22) 30),Z5269,(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u45 Z2330 45),Z6478,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3413,Z7430,Z189⟩,⟨Z1034,(R (R Z4757 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1774,Z5692,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6789,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3671,(R Z7644 u92 92),Z365⟩,⟨(R u22 Z1216 22),(R (R Z4917 u14 14) u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1988,(R Z6005 u104 104),Z1988,Z1988⟩,⟨(R u22 Z2749 22),Z6934,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 Z558 107),Z3880,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,(R (R Z5131 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u43 Z2217 43),(R Z6268 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2893,Z7078,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R Z7345 u16 16),(R u65 Z67 65)⟩,⟨Z933,Z4312,Z933,Z933⟩,⟨Z1601,Z5373,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6606 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,(R Z7475 u104 104),(R u65 Z233 65)⟩,⟨(R u22 Z1099 22),Z4791,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u107 Z1830 107),Z5763,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z396,Z3716,Z7682,Z396⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨(R Z2043 u104 104),Z6050,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2786 u86 86),Z6963,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z606,Z4032,Z606,Z606⟩,⟨Z1404,(R (R Z5149 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u107 Z2237 107),Z6304,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R (R Z7178 u16 16) u92 92),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R u124 Z3308 124) 128),(R Z7375 u16 16),(R u65 Z126 65)⟩,⟨Z986,Z4556,Z986,Z986⟩,⟨Z1621,Z5399,Z1621,Z1621⟩,⟨(R u49 Z2496 49),Z6713,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z302,Z3553,(R Z7546 u104 104),Z302⟩,⟨(R u30 (R u22 Z1115 22) 30),Z4860,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1877,Z5789,Z1877,Z1877⟩,⟨(R u124 Z2659 124),(R Z6871 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z3771,(R Z7803 u104 104),Z459⟩,⟨Z1304,(R (R Z5065 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2061,Z6094,Z2061,Z2061⟩,⟨Z2830,Z6988,Z2830,Z2830⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4128 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1430,(R (R Z5167 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z6384,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7236,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3139 109),(R Z7305 u16 16),(R u65 Z21 65)⟩,⟨Z812,(R (R Z4176 u14 14) u78 78),Z812,Z812⟩,⟨(R Z1516 u94 94),Z5198,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2317 109),Z6450,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3357,Z7411,Z177⟩,⟨Z1008,Z4696,Z1008,Z1008⟩,⟨Z1743,Z5661,Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R Z6772 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3619,(R Z7612 u104 104),(R u87 Z342 87)⟩,⟨(R u87 Z1194 87),Z4896,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1956,(R Z5968 u16 16),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z6919 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z3845,Z512,Z512⟩,⟨(R u30 Z1326 30),(R (R Z5118 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R Z7055 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3198 128),(R Z7328 u16 16),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4236,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,Z5276,Z1575,Z1575⟩,⟨(R u45 Z2335 45),Z6486,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z193,Z3433,Z7442,Z193⟩,⟨(R Z1039 u92 92),(R (R Z4761 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1779,Z5712,Z1779,Z1779⟩,⟨(R u113 Z2553 113),(R Z6796 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3682,(R Z7649 u92 92),(R Z377 u16 16)⟩,⟨Z1220,Z4939,Z1220,Z1220⟩,⟨(R Z1992 u104 104),Z6010,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2762,(R Z6940 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,⟨Z1369,(R (R Z5136 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u43 Z2224 43),(R Z6276 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7103,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3294 128),(R (R Z7354 u16 16) u92 92),(R u65 Z71 65)⟩,⟨(R Z958 u23 23),Z4484,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1607 87),Z5377,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6620,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z247,Z3501,Z7480,Z247⟩,⟨(R u30 (R u22 Z1103 22) 30),Z4795,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1849,Z5768,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6827,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z403 u104 104),Z3733,(R Z7712 u104 104),(R Z403 u104 104)⟩,⟨Z1279,Z5034,Z1279,Z1279⟩,⟨Z2048,Z6058,Z2048,Z2048⟩,⟨Z2804,Z6967,Z2804,Z2804⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4052 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R (R Z5153 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6328 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2986 124),(R Z7186 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z139,Z3317,(R Z7380 u16 16),Z139⟩,⟨Z992,Z4576,Z992,Z992⟩,⟨Z1630,Z5414,Z1630,Z1630⟩,⟨(R u49 Z2505 49),Z6719,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z318,Z3572,Z7558,Z318⟩,⟨(R u87 Z1178 87),Z4866,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1886 u104 104),Z5798,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2664,(R Z6885 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z483,Z3799,(R Z7819 u104 104),Z483⟩,⟨(R u30 Z1308 30),(R (R Z5071 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2065,Z6118,Z2065,Z2065⟩,⟨Z2834,(R Z6997 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4144 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1439 u60 60),(R (R Z5172 u14 14) u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2277 107),Z6402,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3042 107),(R (R Z7251 u92 92) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3147 109),(R Z7313 u16 16),(R u65 Z25 65)⟩,⟨Z822,(R (R Z4184 u14 14) u78 78),Z822,Z822⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5242,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u109 Z2322 109),Z6462,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z181,Z3384,Z7418,Z181⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6776 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3635,(R Z7619 u104 104),Z348⟩,⟨(R u87 Z1198 87),(R (R Z4909 u14 14) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R Z6925 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3854,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1353,(R (R Z5122 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2202,(R Z6242 u16 16),Z2202,Z2202⟩,⟨(R u128 Z2871 128),(R (R Z7062 u16 16) u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3234 u64 64),(R (R Z7333 u16 16) u92 92),(R u1 Z43 1)⟩,⟨(R u22 Z894 22),Z4252,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1582,Z5342,Z1582,Z1582⟩,⟨(R u109 Z2358 109),(R Z6542 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z205 1),Z3462,(R Z7449 u92 92),(R u1 Z205 1)⟩,⟨(R Z1068 u23 23),(R (R Z4766 u14 14) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1784,Z5736,Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z381,Z3688,(R Z7667 u104 104),Z381⟩,⟨(R u87 Z1233 87),Z4982,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2006,Z6020,Z2006,Z2006⟩,⟨Z2772,Z6944,Z2772,Z2772⟩⟩,⟨⟨(R Z588 u16 16),Z3910,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1385,(R (R Z5140 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u107 Z2228 107),(R Z6284 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2965,(R Z7133 u92 92),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3299 128),(R (R Z7358 u16 16) u92 92),(R u1 Z99 1)⟩,⟨(R u87 Z967 87),Z4512,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1611,Z5384,Z1611,Z1611⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6658 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3510,(R Z7495 u104 104),Z286⟩,⟨(R u22 Z1107 22),Z4838,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1856,Z5773,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6844 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3759,(R (R Z7754 u92 92) u104 104),(R u1 Z417 1)⟩,⟨Z1286,Z5046,Z1286,Z1286⟩,⟨Z2053,Z6072,Z2053,Z2053⟩,⟨(R Z2813 u23 23),Z6974,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u45 Z631 45),Z4084,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1415,(R (R Z5158 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2246 43),Z6340,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2990,(R Z7192 u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z159,Z3321,(R (R Z7386 u16 16) u104 104),Z159⟩,⟨Z996,Z4596,Z996,Z996⟩,⟨(R u128 Z1660 128),Z5611,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2509 113),Z6727,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3582,(R Z7572 u104 104),(R Z325 u23 23)⟩,⟨(R u87 Z1182 87),Z4871,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1890,Z5818,Z1890,Z1890⟩,⟨(R u124 Z2669 124),(R Z6895 u104 104),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z489,Z3818,(R Z7833 u104 104),Z489⟩,⟨(R u30 Z1312 30),(R (R Z5078 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2069,Z6140,Z2069,Z2069⟩,⟨Z2844,(R Z7016 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z753,(R (R Z4152 u14 14) u78 78),Z753,Z753⟩,⟨(R u30 Z1471 30),(R (R Z5177 u14 14) u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2301 45),(R Z6412 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7279 u104 104),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3105,(R (R Z7297 u16 16) u92 92),(R u1 Z6 1)⟩,⟨Z774,(R (R Z4164 u14 14) u78 78),Z774,Z774⟩,⟨Z1506,(R (R Z5183 u14 14) u78 78),Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R Z6428 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z164,Z3326,Z7398,Z164⟩,⟨Z1001,Z4624,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5633,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6752,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3598,(R Z7590 u92 92),(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),Z4879,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1925 109),Z5845,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2674 124),Z6906,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z505,Z3826,Z505,Z505⟩,⟨(R u30 Z1318 30),(R (R Z5083 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6178,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z7024 u104 104),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u30 Z3176 30),(R Z7320 u16 16),(R u65 Z30 65)⟩,⟨Z828,Z4212,Z828,Z828⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5257,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u109 Z2327 109),(R Z6472 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z186,Z3395,Z7427,Z186⟩,⟨Z1027,(R (R Z4752 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1771,Z5678,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6786,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z3653,(R Z7633 u92 92),Z359⟩,⟨(R u22 Z1213 22),(R (R Z4914 u14 14) u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1979,(R Z5992 u92 92),Z1979,Z1979⟩,⟨Z2731,(R Z6930 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z554 107),Z3874,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5128 u14 14) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2881 128),Z7069,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3239 128),(R Z7339 u16 16),(R u65 Z64 65)⟩,⟨(R Z930 u86 86),Z4284,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1593 u23 23),Z5358,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3488,Z7469,(R u65 Z227 65)⟩,⟨(R u22 Z1096 22),Z4787,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1819 107),Z5756,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z6814,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z390,Z3708,(R Z7675 u104 104),Z390⟩,⟨Z1244,Z5002,Z1244,Z1244⟩,⟨Z2020,Z6042,Z2020,Z2020⟩,⟨(R Z2783 u86 86),Z6955,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z596,Z4004,Z596,Z596⟩,⟨Z1400,(R (R Z5146 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z6300,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2973 124),(R Z7173 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3304 128),(R Z7372 u16 16),(R u65 Z117 65)⟩,⟨(R u87 Z979 87),Z4540,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1616 87),Z5393,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2483 u104 104),Z6680,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3524,(R (R Z7525 u92 92) u104 104),(R (R Z298 u78 78) u86 86)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z4857,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1863,Z5782,Z1863,Z1863⟩,⟨(R Z2650 u60 60),Z6865,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R Z7764 u92 92),(R u65 Z446 65)⟩,⟨Z1299,(R (R Z5062 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2058,Z6086,Z2058,Z2058⟩,⟨Z2827,Z6979,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z660 109),Z4120,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1424,(R (R Z5164 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u107 Z2270 107),(R Z6362 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),Z7227,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3121 45),(R Z7302 u16 16),(R u1 Z18 1)⟩,⟨Z809,(R (R Z4168 u14 14) u78 78),Z809,Z809⟩,⟨(R Z1513 u94 94),(R (R Z5189 u14 14) u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2314 109),Z6438,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z174,Z3339,Z7406,Z174⟩,⟨Z1005,Z4656,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5654,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3614,(R Z7594 u92 92),(R u87 Z336 87)⟩,⟨(R u87 Z1191 87),Z4887,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1939,Z5956,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z6915,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z509,Z3831,Z509,Z509⟩,⟨Z1323,(R (R Z5115 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨(R Z2862 u64 64),Z7032,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3189,(R Z7325 u16 16),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4224,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 (R Z1542 u14 14) 30),Z5270,(R u30 (R Z1542 u14 14) 30),(R u30 (R Z1542 u14 14) 30)⟩,⟨(R u45 Z2331 45),Z6480,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3417,Z7431,Z190⟩,⟨(R Z1036 u92 92),(R (R Z4758 u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1775,Z5701,Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z6790,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3672,(R (R Z7646 u92 92) u104 104),Z366⟩,⟨(R u22 Z1217 22),(R (R Z4919 u14 14) u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1989,(R Z6006 u104 104),Z1989,Z1989⟩,⟨(R u22 Z2750 22),(R Z6936 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z559,Z3881,Z559,Z559⟩,⟨Z1364,(R (R Z5132 u14 14) u78 78),Z1364,Z1364⟩,⟨(R u43 Z2221 43),(R (R Z6270 u16 16) u104 104),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2898 49),Z7095,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R u124 Z3291 124) 128),(R (R Z7347 u16 16) u104 104),(R u65 Z68 65)⟩,⟨(R Z934 u86 86),Z4472,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u87 Z1603 87),Z5374,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6608 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3496,(R Z7476 u104 104),(R u65 Z237 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z4792,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1833,Z5764,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6823 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z400,Z3719,Z7683,Z400⟩,⟨Z1275,Z5019,Z1275,Z1275⟩,⟨(R Z2044 u104 104),Z6052,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2787,Z6964,Z2787,Z2787⟩⟩,⟨⟨(R Z612 u92 92),Z4036,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1407 u92 92),(R (R Z5150 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6312 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2979,(R Z7183 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R u124 Z3309 124) 128),(R (R Z7377 u16 16) u104 104),(R u65 Z127 65)⟩,⟨Z989,Z4560,Z989,Z989⟩,⟨Z1625,Z5402,Z1625,Z1625⟩,⟨(R u49 Z2497 49),(R Z6715 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z305,Z3555,(R Z7552 u104 104),Z305⟩,⟨(R u87 Z1175 87),Z4861,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1879,Z5791,Z1879,Z1879⟩,⟨Z2661,(R Z6872 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z463,Z3773,(R Z7804 u104 104),Z463⟩,⟨Z1305,(R (R Z5067 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2062,(R Z6106 u16 16),Z2062,Z2062⟩,⟨(R u87 Z2831 87),Z6990,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z724,(R (R Z4138 u14 14) u78 78),Z724,Z724⟩,⟨Z1434,(R (R Z5168 u14 14) u78 78),Z1434,Z1434⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6386,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7238 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3141 109),(R Z7307 u16 16),(R u65 Z22 65)⟩,⟨Z813,(R (R Z4181 u14 14) u78 78),Z813,Z813⟩,⟨(R Z1517 u94 94),Z5201,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2319 109),Z6452,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3359,(R Z7413 u92 92),Z178⟩,⟨Z1009,Z4708,Z1009,Z1009⟩,⟨Z1745,Z5662,Z1745,Z1745⟩,⟨Z2522,(R (R Z6773 u16 16) u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z343 87),Z3620,Z7613,(R u87 Z343 87)⟩,⟨(R u87 Z1195 87),(R (R Z4904 u14 14) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1959,Z5972,Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z6920 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3847,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1341,(R (R Z5119 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2197,(R Z6234 u16 16),Z2197,Z2197⟩,⟨Z2867,(R Z7056 u16 16),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3209 u94 94),(R Z7329 u16 16),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4240,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,Z5278,Z1576,Z1576⟩,⟨(R u45 Z2337 45),Z6488,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z194,Z3434,(R Z7445 u92 92),Z194⟩,⟨(R Z1040 u92 92),(R (R Z4762 u14 14) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1780,Z5713,Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R Z6800 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3683,(R Z7650 u92 92),(R Z378 u16 16)⟩,⟨Z1221,Z4940,Z1221,Z1221⟩,⟨(R Z1993 u104 104),Z6012,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2763,Z6941,Z2763,Z2763⟩⟩,⟨⟨Z581,Z3885,Z581,Z581⟩,⟨Z1371,(R (R Z5137 u14 14) u78 78),Z1371,Z1371⟩,⟨(R u43 Z2225 43),(R Z6278 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z7108 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R u124 Z3295 124) 128),(R (R Z7355 u16 16) u92 92),Z87⟩,⟨(R Z959 u23 23),Z4488,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1608,Z5378,Z1608,Z1608⟩,⟨Z2435,(R Z6630 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u22 Z263 22),Z3503,Z7483,(R u22 Z263 22)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z4797,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1850,Z5769,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z6833 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z404 u104 104),Z3735,Z7728,(R Z404 u104 104)⟩,⟨Z1281,Z5036,Z1281,Z1281⟩,⟨Z2050,(R Z6062 u92 92),Z2050,Z2050⟩,⟨(R Z2810 u23 23),Z6968,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z616 u92 92),Z4060,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1411 u92 92),(R (R Z5155 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,Z6332,Z2242,Z2242⟩,⟨(R u124 Z2987 124),Z7189,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z141,Z3318,(R (R Z7383 u16 16) u104 104),Z141⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨(R u30 Z1636 30),Z5602,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3575,(R Z7568 u92 92),(R Z321 u23 23)⟩,⟨(R u87 Z1179 87),Z4867,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1887,Z5801,Z1887,Z1887⟩,⟨(R u124 Z2665 124),Z6886,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z484 u14 14),Z3800,(R Z7820 u104 104),(R Z484 u14 14)⟩,⟨Z1309,(R (R Z5075 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2066,Z6120,Z2066,Z2066⟩,⟨Z2840,(R Z6999 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4146 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R (R Z5173 u14 14) u78 78),Z1466,Z1466⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6404,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3044 107),(R Z7253 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3150 109),(R (R Z7314 u16 16) u104 104),(R u65 Z26 65)⟩,⟨(R Z824 u78 78),(R (R Z4186 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1523 30),Z5247,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2323 109),Z6464,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z182,Z3385,Z7419,Z182⟩,⟨Z1019,(R (R Z4733 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6779,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3637,(R Z7620 u104 104),Z353⟩,⟨(R u87 Z1199 87),(R (R Z4910 u14 14) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1967,Z5981,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3861,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5123 u14 14) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2203,(R Z6244 u16 16),Z2203,Z2203⟩,⟨Z2873,(R Z7064 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3235 u64 64),(R Z7335 u16 16),(R u1 Z44 1)⟩,⟨Z907,Z4268,Z907,Z907⟩,⟨Z1584,Z5343,Z1584,Z1584⟩,⟨(R u109 Z2360 109),(R (R Z6546 u92 92) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,(R Z7451 u92 92),(R u1 Z206 1)⟩,⟨(R u87 Z1082 87),(R (R Z4767 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z1789 43),Z5737,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z6806,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3690,Z7668,Z382⟩,⟨(R u87 Z1234 87),Z4983,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2012,Z6032,Z2012,Z2012⟩,⟨Z2774,Z6946,Z2774,Z2774⟩⟩,⟨⟨(R Z590 u16 16),Z3966,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1386,(R (R Z5141 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u107 Z2229 107),(R Z6286 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2968 u60 60),(R Z7152 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3300 128),(R (R Z7359 u16 16) u92 92),(R u1 Z100 1)⟩,⟨(R u87 Z968 87),Z4516,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1612 87),Z5385,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6660 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3517,(R Z7502 u92 92),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1108 22),Z4839,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1858,Z5774,Z1858,Z1858⟩,⟨Z2626,Z6856,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R (R Z7755 u92 92) u104 104),(R u65 Z434 65)⟩,⟨Z1287,Z5052,Z1287,Z1287⟩,⟨Z2054,Z6074,Z2054,Z2054⟩,⟨(R u87 Z2817 87),Z6975,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4088,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1416,(R (R Z5159 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z6350,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2991,Z7198,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z160,Z3322,(R Z7388 u16 16),Z160⟩,⟨Z997,Z4600,Z997,Z997⟩,⟨(R u128 Z1661 128),Z5618,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2510 113),(R Z6732 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3583,Z7573,Z328⟩,⟨(R u87 Z1183 87),Z4872,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1892 45),Z5819,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z6897,Z2670,Z2670⟩⟩,⟨⟨Z495,Z3820,(R Z7834 u104 104),Z495⟩,⟨(R u30 Z1313 30),(R (R Z5079 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2072,(R Z6148 u104 104),Z2072,Z2072⟩,⟨Z2846,Z7017,Z2846,Z2846⟩⟩,⟨⟨Z755,(R (R Z4154 u14 14) u78 78),Z755,Z755⟩,⟨Z1477,(R (R Z5178 u14 14) u78 78),Z1477,Z1477⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7288,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41802 ok41802)
