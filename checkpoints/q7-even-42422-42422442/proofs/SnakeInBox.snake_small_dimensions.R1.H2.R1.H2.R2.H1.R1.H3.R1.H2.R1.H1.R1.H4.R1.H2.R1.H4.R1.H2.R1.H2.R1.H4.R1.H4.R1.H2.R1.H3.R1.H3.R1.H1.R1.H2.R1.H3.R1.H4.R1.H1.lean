import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s32092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 8781695117560772362300) (lf 57349)) (node (lf 31338833174537) (lf 9150539902853831098384) (lf 31338833174537) (lf 31338833174537)) (node (lf 17181450430) (lf 9372062998708729348180) (lf 17181450430) (lf 17181450430)) (node (lf 9003074085041038983332) (lf 114354578456588) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971407) (lf 131951999451166) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 950367284521107492) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 9002776801278559600660) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731948680) (lf 13087719478) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025196665124454420) (lf 13691224140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855378520966094717072) (lf 1062965524495695952) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731837136) (lf 7674692301558441803812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2080563215) (lf 1144030866671910996) (lf 2080563215) (lf 2080563215)) (node (lf 12819259547) (lf 918826691282436136) (lf 12819259547) (lf 12819259547)) (node (lf 1007691) (lf 8560136001704948105224) (lf 1007691) (lf 1007691)) (node (lf 1153058410315284696) (lf 8707908131370195288106) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1335443) (lf 3293473) (lf 9003074071839315427408) (lf 1335443)) (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 1062965519663857672) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 1153029265336860684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 4362461201) (lf 100067235512366) (lf 4362461201) (lf 4362461201)) (node (lf 1062970472298815690) (lf 950367284655325222) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110620845065368920025317422) (lf 8707718968091217477652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516071190675) (lf 1335420) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319459988) (lf 17046683772) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704738771093) (lf 738665108095467528) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434528969722038816768052) (lf 9445777891021384646692) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 532497) (lf 92368640737296) (lf 532497) (lf 532497)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 1071934784021839884) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 9002857882564526833714) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 882795696851320965) (lf 3424567) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7315218469) (lf 6715425574329711493144) (lf 7315218469) (lf 7315218469)) (node (lf 44535120453701) (lf 129756532932620) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388457) (lf 6936714440123032567822) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 131953475846196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 116010422566962) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 9002758795676143108132) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893331) (lf 918841538044854318) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558581) (lf 9150503881753393463326) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777863) (lf 7674584199774221926408) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 9445579733737291612198) (lf 8121147447) (lf 8121147447))) (node (node (lf 8412526037914533249156) (lf 8855148803294062952464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691372703) (lf 9372062981116543303732) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 855774093314916364) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 855787287454646328) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154468879) (lf 9150539907251877609496) (lf 3154468879) (lf 3154468879)) (node (lf 128107668971721) (lf 950362885400789012) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 9003074035555431710734) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 878294296514854936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834789) (lf 116561118134336) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 950367286131720252) (lf 7583965257) (lf 7583965257)) (node (lf 7584194641) (lf 7674647265562168016932) (lf 7584194641) (lf 7584194641))) (node (node (lf 84628054252196339615170568) (lf 107215269625920) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023593) (lf 7600878305864728363048) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 7674611221371986198536) (lf 5973385241) (lf 5973385241)) (node (lf 70926621024313) (lf 7231970447087142141994) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 127005875364007) (lf 810727106085814288) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592313) (lf 9371900858127027437632) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 882798990016725004) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 1099005860212703288) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 9445795918614033694780) (lf 1106053)) (node (lf 2751766537) (lf 1116971880747565072) (lf 2751766537) (lf 2751766537)) (node (lf 1630403) (lf 1144046255204171888) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 140746078748684) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780147877691534) (lf 95668786282536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 1062965521542905892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302051020) (lf 7231925398996240449556) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 13959831688) (lf 13087801408) (lf 13959831688) (lf 13959831688)) (node (lf 134702859460787) (lf 136353267253326) (lf 134702859460787) (lf 134702859460787)) (node (lf 696403) (lf 1153049062116687976) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 9002857874867945439268) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014032031887) (lf 1144050657881211000) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845791403) (lf 8855392010868080934952) (lf 16845791403) (lf 16845791403)) (node (lf 1810635) (lf 9445579717244617195528) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 9445795908718429044778) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3260711) (lf 9003074085033454960744) (lf 872488965)) (node (lf 127554691580040) (lf 139648178307096) (lf 127554691580040) (lf 127554691580040)) (node (lf 8412670170696942895236) (lf 116009482878988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 1153035862406725644) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5167521805) (lf 3424633) (lf 5167521805) (lf 5167521805)) (node (lf 335889) (lf 113261375242286) (lf 335889) (lf 335889)) (node (lf 61028331806791) (lf 1062972118746890278) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735783) (lf 8781695095570539806740) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 878307491057238046) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508531) (lf 9371702681051725103134) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 936823494652559368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 9003083054849314373668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 69823350956087) (lf 9372062977818008420398) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 81367618715660) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 8707746006181656166450) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3277119) (lf 2617368583) (lf 2617368583)) (node (lf 499749) (lf 7600869289869380583448) (lf 499749) (lf 499749)) (node (lf 57729259970569) (lf 950349690858405902) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 6936741461720796839950) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617462112403) (lf 105565330604086) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 1062972119552196658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 6936741473815424745508) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671546515) (lf 107214464319540) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 1116979577328959518) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 9445795906519405789222) (lf 16712130791) (lf 16712130791))) (node (node (lf 88858040197222780681601030) (lf 7084306408210998558736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117023) (lf 9372062982216054931510) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 1062939679260966924) (lf 1876131) (lf 1876131)) (node (lf 8658083965) (lf 1098981670956531768) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 1116976278794076184) (lf 7449468967) (lf 7449468967)) (node (lf 8560226109437932765320) (lf 1062972117538930708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 738671706507608084) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 900827138058944536) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412517) (lf 139650862661696) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 1071972722408276028) (lf 114912858317001) (lf 114912858317001)) (node (lf 111225898279995991999184976) (lf 9002812838871671652388) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 972861642219094152) (lf 1117002671837872200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94300641436780481776877592) (lf 7527136365566029725736) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 8120901705) (lf 7674647250169005228040) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 8781496949281563050026) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8486322024707362447522) (lf 9371765723749927010320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362575929) (lf 1116998269026631744) (lf 4362575929) (lf 4362575929)) (node (lf 7047258149) (lf 1071950177184858124) (lf 7047258149) (lf 7047258149)) (node (lf 141304358969537) (lf 1153055653616320568) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 9002947964452679057476) (lf 1597573)) (node (lf 57727112224777) (lf 92369177608216) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 950352988990685192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1062952873400696844) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793297612932) (lf 3228009) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664227982) (lf 109962437656616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 1153037514090479652) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574827) (lf 9002812830075578630164) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 13691805772) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728659) (lf 1099008065611399276) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 7674728330355460833316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552427150) (lf 6420151563962208682000) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004373065121946) (lf 1080956277868068904) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826971) (lf 8781587002582412951560) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 846774590507515954) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 9445831973799331790956) (lf 2483134469)) (node (lf 15771984011) (lf 6715371531134182948888) (lf 15771984011) (lf 15771984011)) (node (lf 13893181639) (lf 122606955347980) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205353373736) (lf 1071986461069115404) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 925713) (lf 11677958190) (lf 925713) (lf 925713)) (node (lf 12322920481182758551566) (lf 116009885696042) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203907735727) (lf 6272640672762163413028) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954846693886673028) (lf 107212987924510) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 810734802667208734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 7674485120582419595272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117027414004498644) (lf 846767993437749286) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 9150404814656219037748) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 1062930883167813644) (lf 1827023) (lf 1827023)) (node (lf 14093889002893577404478) (lf 8707908135768241799218) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 892989) (lf 9150404799263056248856) (lf 892989) (lf 892989)) (node (lf 99135754527527676485877768) (lf 950363984509779982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 1152999578522812430) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911367) (lf 878288798419763216) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 116011227922488) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 8707628904894762926116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 7084333443002902364200) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 7674593206973476683784) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 8560090984400371990570) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811120685952352403462) (lf 9371702673355143708688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 9150485886046581620800) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 846767993437601804) (lf 1892515) (lf 1892515)) (node (lf 8658083953) (lf 1098982770468175928) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 92918464454791) (lf 3359063) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841409253391) (lf 95668115193886) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 1004396186398179364) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 9002749779680795328532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524332597) (lf 131954818023496) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858284177) (lf 1153044112770859068) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363561) (lf 882795691481956388) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118757524668552) (lf 1080976073842098252) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819341467) (lf 864783495753891880) (lf 12819341467) (lf 12819341467)) (node (lf 14564368537) (lf 846751500763332616) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554793) (lf 9002866885365735079978) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1384489) (lf 864770301614358544) (lf 1384489) (lf 1384489)) (node (lf 532537) (lf 8855355999663247949896) (lf 532537) (lf 532537)) (node (lf 15638241477) (lf 846774590507466764) (lf 15638241477) (lf 15638241477)) (node (lf 141304291852480) (lf 8560172059089269456956) (lf 141304291852480) (lf 141304291852480))))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 8707908152260916215888) (lf 1597575)) (node (lf 57728185999369) (lf 105563317338136) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 1004406080123928584) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 936853181466918924) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 925743) (lf 136350717116456) (lf 925743) (lf 925743)) (node (lf 130306960629957) (lf 116009617260582) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 1062930883168108564) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46730922074117) (lf 16107462768) (lf 46730922074117) (lf 46730922074117)) (node (lf 846776247694688404) (lf 16107143280) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762089264516544363790356) (lf 1153055659186454644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 9002947946860493013028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 532511) (lf 9150269686876188377104) (lf 532511) (lf 532511)) (node (lf 4362575925) (lf 7084369475098456277038) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 747675606019325964) (lf 2056395) (lf 2056395)) (node (lf 70926889558077) (lf 1062947375842525234) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 352269) (lf 756688308603781144) (lf 352269) (lf 352269)) (node (lf 13893165191) (lf 116011093688332) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 1153055653616320524) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11216124835161132302352) (lf 109963242962996) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 114912858267791) (lf 950373881993625642) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 7674593222366639472676) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954862087250813060) (lf 819750794189783086) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989974220161174) (lf 8855301933377975222302) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974919) (lf 6125057697579801018376) (lf 974919) (lf 974919)) (node (lf 1103514964915290292) (lf 1098969576328593446) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 125906229469349) (lf 139647641436176) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 9150666023434607001652) (lf 12953575599) (lf 12953575599)) (node (lf 1585337443753328720) (lf 765702099425329164) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 9445881521099734106334) (lf 8781713126461723738162) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 7315365901) (lf 9371810764144247308312) (lf 7315365901) (lf 7315365901)) (node (lf 128107132035269) (lf 950349691261059092) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 8707709957593427836942) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600770206283894702214) (lf 1116999919636250640) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286643) (lf 139650191573046) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583965263) (lf 129757338239032) (lf 7583965263) (lf 7583965263)) (node (lf 8657969263) (lf 801730897383931940) (lf 8657969263) (lf 8657969263))) (node (node (lf 1677893641) (lf 900825489529700416) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023605) (lf 7084360464600666636328) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777753) (lf 765686707202113544) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 846770192461004842) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 9150368766067990708240) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833759) (lf 918839885421969472) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 801734195516096524) (lf 1990851) (lf 1990851)) (node (lf 70926889590849) (lf 1062963868517138488) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110512261111943) (lf 3490139) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 109961766567966) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772278987) (lf 122606552809508) (lf 15772278987) (lf 15772278987)) (node (lf 7584194637) (lf 6936741465019331723284) (lf 7584194637) (lf 7584194637))) (node (node (lf 139273) (lf 13087653934) (lf 139273) (lf 139273)) (node (lf 33538661720085) (lf 113263388508236) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1062965523287736382) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347153) (lf 1071946878650089508) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269907) (lf 1080980471888609364) (lf 1269907) (lf 1269907)) (node (lf 16845873331) (lf 8855337967672552390696) (lf 16845873331) (lf 16845873331)) (node (lf 1117012018828214424) (lf 1098953083654176776) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 136905641238745) (lf 9445615764733333897258) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112241189) (lf 900799098633388048) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953567420) (lf 9150666036628746534988) (lf 12953567420) (lf 12953567420)) (node (lf 15906676901) (lf 1062947375842476044) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 8707800054874742849596) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 9445777904215524180028) (lf 90119)) (node (lf 57728185999399) (lf 9150666003643397701648) (lf 57728185999399) (lf 57728185999399)) (node (lf 17181450428) (lf 1144030862041382996) (lf 17181450428) (lf 17181450428)) (node (lf 1892455) (lf 127550328602636) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105872015) (lf 136350046027806) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 950373881590972452) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 9445498659048394145812) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114358941237384) (lf 12885426211) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025198314593222676) (lf 139651667968076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080978823360118928) (lf 1071972723750453328) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011731804368) (lf 8560136017098110894116) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 4228112407) (lf 1117024662070427760) (lf 4228112407) (lf 4228112407)) (node (lf 12819194011) (lf 7822347321140702724136) (lf 12819194011) (lf 12819194011)) (node (lf 12765696388744587329562) (lf 8707709954294892953608) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 1121531563521933528) (lf 9003056036550084984874) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597587) (lf 3162407) (lf 9445795929609149972560) (lf 1597587)) (node (lf 92919873962120) (lf 131951596797976) (lf 92919873962120) (lf 92919873962120)) (node (lf 125908377182341) (lf 116008006303756) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642281) (lf 1044949469739221004) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 7583834159) (lf 105564793733166) (lf 7583834159) (lf 7583834159)) (node (lf 1062970472097464516) (lf 1044951123167608870) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 8707745989688981749780) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 1597564) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 6420223629252828135454) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 801715503818178568) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 8781713118765142343716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1297071879068254224) (lf 95667175669776) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 12886450356) (lf 1080959576402952238) (lf 12886450356) (lf 12886450356)) (node (lf 761941) (lf 738671705165299724) (lf 761941) (lf 761941)) (node (lf 114852675792889672658288700) (lf 8707718984583891894322) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 4093992973) (lf 7084360455804573614104) (lf 4093992973) (lf 4093992973)) (node (lf 57729796874311) (lf 134154579509260) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 8707601871202370748430) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 11289920812058490978322) (lf 136351522422836) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092566125297862) (lf 950362887414054962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 9445480653445977653284) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 1080971124630487086) (lf 10671562903) (lf 10671562903)) (node (lf 31339772813353) (lf 9371864810638310735902) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023641) (lf 8560027915313891016712) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 8707908129171172032550) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026919682161262724) (lf 9150296708473952649232) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140200686117047) (lf 1144013269855338548) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 882795691481792524) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 882808885621522488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468971) (lf 954846692208443416) (lf 7449468971) (lf 7449468971)) (node (lf 128107132035209) (lf 1004410478975811604) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 6125057704176870785044) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 878297595049787416) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 131954281152576) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436416017) (lf 1044951124644003900) (lf 5436416017) (lf 5436416017)) (node (lf 8657969257) (lf 8560090981101837107236) (lf 8657969257) (lf 8657969257))) (node (node (lf 84122774184073) (lf 1144021520621748288) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023577) (lf 9150404808059149271080) (lf 66524816023577) (lf 66524816023577)) (node (lf 729161) (lf 8560054936911655288840) (lf 729161) (lf 729161)) (node (lf 66527500640313) (lf 7674692304856976687146) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 127005338427527) (lf 7084369458605781860368) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592313) (lf 9150666030031676768320) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 936842186350477324) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 1071986461069115448) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 9445804925813288452156) (lf 1138821)) (node (lf 7046766629) (lf 9372062961325334003728) (lf 7046766629) (lf 7046766629)) (node (lf 1663171) (lf 1144050653250683000) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 882808885621522444) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 3309923) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664260774) (lf 98967321215016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947084) (lf 1062972118612672548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233612) (lf 7674647256766074994708) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 13825441870) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 1153049062921994344) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 9445579732637779984420) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 139651063988348) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855787295240175770) (lf 9150539916047970631720) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056413) (lf 7674701293364533772296) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 9003083058147849257002) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 9445795942803289505896) (lf 2483101701)) (node (lf 127554691563656) (lf 6715326495137909162008) (lf 127554691563656) (lf 127554691563656)) (node (lf 8412670172895966150788) (lf 122606552645644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820840) (lf 1062977062656868364) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 925737) (lf 116559910174766) (lf 925737) (lf 925737)) (node (lf 61028331806735) (lf 1098994318696153126) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 8781713109969049321492) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136316053) (lf 918841536971112478) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 6641611579735509680158) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 1062924286097981448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205941) (lf 9445831934216913190948) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 69823350956079) (lf 1144009971320455214) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 846758097832804364) (lf 8389369933) (lf 8389369933)) (node (lf 70927023726655) (lf 8560226096787239862322) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 9597689991) (lf 3309887) (lf 9597689991) (lf 9597689991)) (node (lf 303117) (lf 9150395792063801491480) (lf 303117) (lf 303117)) (node (lf 57729796874249) (lf 950350790370050062) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 8707628892800135020558) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092016033906830) (lf 1098994319501459506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 7010528450110397169700) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 9372062969021915398174) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 747672308692598792) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 801734195918815274) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120685952419553314) (lf 7527028265980833103888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 1144014369366966326) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1071946878649925644) (lf 1925351) (lf 1925351)) (node (lf 70927023841345) (lf 1153024867290284088) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243471) (lf 9372062965723380514840) (lf 4228243471) (lf 4228243471)) (node (lf 8560262138234951729288) (lf 950350791846445092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 6936714443421567451156) (lf 16040943787) (lf 16040943787))) (node (node (lf 139279) (lf 918841536568459288) (lf 139279) (lf 139279)) (node (lf 64324987412501) (lf 112163608428616) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595533) (lf 1098994320172548156) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 9445534696641506197540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118757524684948) (lf 109964250021960) (lf 118757524684948) (lf 118757524684948)) (node (lf 94300641436780481642561560) (lf 7822284270745919422504) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901657) (lf 8560090965708674318344) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 9002857878166480322602) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8486285992611741450374) (lf 7527136352371890192400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575929) (lf 9372062987713613070400) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 1098971775351734284) (lf 7852564549) (lf 7852564549)) (node (lf 141304358904001) (lf 8707718990081450033212) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 9003074065242245660740) (lf 1138823)) (node (lf 3825541129) (lf 95667712540696) (lf 3825541129) (lf 3825541129)) (node (lf 97926681115943859833552900) (lf 1004400582565707784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1071960072789655564) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793767399558) (lf 3309929) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 385065) (lf 112161460944936) (lf 385065) (lf 385065)) (node (lf 121510062301381) (lf 1153044111160246308) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 9445534687845413175316) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 14228095060) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 1099008066416705644) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 6641512492847125954576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126003272882405530) (lf 1116985074887098408) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1728715) (lf 9002947931467330224136) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 855781789896474674) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 9445831974898843418734) (lf 4630618117)) (node (lf 1053937981793255562) (lf 7084306412609045069848) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15503794375) (lf 116010422517772) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 1099008059235991564) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362412049) (lf 139649654702126) (lf 4362412049) (lf 4362412049)) (node (lf 12322920481182758518798) (lf 950362886877184042) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507191861423) (lf 6567788577942053109796) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087250813074) (lf 819747502097350696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642841255) (lf 7527091324072197799966) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 6272559592575707807752) (lf 729171) (lf 729171)) (node (lf 1117027414004498612) (lf 936839987327336486) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1351717) (lf 131951059927056) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 819754096549871668) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 1098959680723648524) (lf 2089183) (lf 2089183)) (node (lf 14093889002893308969022) (lf 8781695112063214223410) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 892941) (lf 819738703387082776) (lf 892941) (lf 892941)) (node (lf 128106595147973) (lf 1004417075643023374) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 7231970431693979353102) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955783) (lf 878294295977984016) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308953267) (lf 131953610063926) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434573) (lf 127557509644344) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211053) (lf 8781415881189735350308) (lf 7584211053) (lf 7584211053))) (node (node (lf 6715326495144419672198) (lf 1116992774085738550) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136281) (lf 7600842277067709333544) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 8560036922513145774088) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 8707664936990316838954) (lf 17114783927) (lf 17114783927))) (node (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325167) (lf 900825486912454720) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1044926379994693644) (lf 1990891) (lf 1990891)) (node (lf 8658083905) (lf 1044942872669356088) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770711055) (lf 98966650126366) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 950357388916310052) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 9445471637450629873684) (lf 1941613) (lf 1941613))) (node (node (lf 139277) (lf 11275624488) (lf 139277) (lf 139277)) (node (lf 31339638464533) (lf 136352864600136) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 950367286265937982) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 936838887815708708) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671579283) (lf 1117004870861127756) (lf 10671579283) (lf 10671579283)) (node (lf 16845889725) (lf 9371810772940340330536) (lf 16845889725) (lf 16845889725)) (node (lf 16711885001) (lf 936823494652919816) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300009) (lf 7674728333653995716650) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2751782949) (lf 9371810759746200797200) (lf 2751782949) (lf 2751782949)) (node (lf 8657575993) (lf 8855365006862502707272) (lf 8657575993) (lf 8657575993)) (node (lf 15638241445) (lf 882803388063301644) (lf 15638241445) (lf 15638241445)) (node (lf 141304291786944) (lf 8707746011679214305340) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1204363) (lf 3227925) (lf 8781695128555888640080) (lf 1204363)) (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 950373879711924232) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 1062953972912341004) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 4362461225) (lf 11275305000) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 122606687027238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 1098959680723943444) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801155093) (lf 16107724912) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574692) (lf 139654083887216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400632852) (lf 1153055659991761012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 9445669804630327558180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 4362280977) (lf 684626316519211024) (lf 4362280977) (lf 4362280977)) (node (lf 68723839311925) (lf 9150404811357684154414) (lf 68723839311925) (lf 68723839311925)) (node (lf 1663131) (lf 846754799297871884) (lf 1663131) (lf 1663131)) (node (lf 70926889492541) (lf 1098976173398360114) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 892971) (lf 6641611576436974796824) (lf 892971) (lf 892971)) (node (lf 15503777927) (lf 122608163454988) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 8707529813608332689422) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 1044951123436044330) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 8560036937906308562980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 9150449838557864919070) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12618104419557378146326) (lf 6567779555349635563528) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1117027413064843444) (lf 1153012772662345766) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 810740302977712260) (lf 6198817656675055681552) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953575583) (lf 1080962874937835572) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 801730896981164044) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 9003074055346641010738) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8855355973274968883224) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 950350790772703252) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052578913616040) (lf 8781496933888400261134) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842263877932630150) (lf 107212048400400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 109964048269376) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 134154579509304) (lf 5436448841) (lf 5436448841)) (node (lf 7584211025) (lf 6936777502612443775012) (lf 7584211025) (lf 7584211025))) (node (node (lf 3825410069) (lf 927847087293972544) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 9150395800859894513704) (lf 31339638497305) (lf 31339638497305)) (node (lf 729173) (lf 6936741458422261956616) (lf 729173) (lf 729173)) (node (lf 70926621122665) (lf 1062942977796014122) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 127005875314855) (lf 783705508321542160) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 9371864829330008408128) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990819) (lf 93462246801420) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 1098992666072973368) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971431) (lf 112160789856286) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893197963) (lf 950362886474530852) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7231889370199221420052) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957257) (lf 12080930868) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299813) (lf 116561923440716) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178546321) (lf 1098994320306765886) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314385) (lf 1098968476816965668) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 1117009268907638868) (lf 1269899) (lf 1269899)) (node (lf 12684976283) (lf 9371846801737359360040) (lf 12684976283) (lf 12684976283)) (node (lf 761931) (lf 1152996279987929096) (lf 761931) (lf 761931)) (node (lf 141303956185305) (lf 8560226092389193351210) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825541159) (lf 8855355968876922372112) (lf 3825541159) (lf 3825541159)) (node (lf 140750441922748) (lf 1144026463994871884) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 1098976173398310924) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 8781587031169715273788) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 8781713131959281877052) (lf 155655)) (node (lf 57727112241161) (lf 1080943083728535568) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 1117024657305698416) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 129749620293644) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458746023) (lf 10604216350) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 1044951123033391140) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 801722101290909716) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13959831694) (lf 12886237248) (lf 13959831694) (lf 13959831694)) (node (lf 103915996995749) (lf 116562057658446) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080978823360086160) (lf 1062977069569114216) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011597586640) (lf 8707709969688055742500) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 4228112399) (lf 131954482577520) (lf 4228112399) (lf 4228112399)) (node (lf 16845889707) (lf 8855364989270316662824) (lf 16845889707) (lf 16845889707)) (node (lf 1827037) (lf 8781496930589865377800) (lf 1827037) (lf 1827037)) (node (lf 1153058410315186392) (lf 8781713122063677227050) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 9445804936808404729936) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 136349643374616) (lf 127554691580068) (lf 127554691580068)) (node (lf 7822338331541218279556) (lf 116008409006092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 1062963868517138444) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 7583686673) (lf 109962840309806) (lf 7583686673) (lf 7583686673)) (node (lf 1062970472298815684) (lf 1044957720237375526) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192090831) (lf 9002947938064399990804) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 17046986878) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930803) (lf 6715371534432717832222) (lf 34638441930803) (lf 34638441930803)) (node (lf 134705007206549) (lf 74770548883464) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320629) (lf 9003074047650059616292) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9372026949020989390894) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 765693303332175884) (lf 761933) (lf 761933)) (node (lf 114852675792889672121417788) (lf 7674728338052042227762) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 1006706695) (lf 1006706695)) (node (lf 7315365931) (lf 7379508360984463310872) (lf 7315365931) (lf 7315365931)) (node (lf 57729796874309) (lf 140751649374220) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 6936723447322287325198) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920813158002606098) (lf 12080611380) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191291231262545068174) (lf 950363986925699122) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017710) (lf 6567806592340562624548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893319) (lf 954870335466537012) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 9150539910550412492830) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 8707601867903835865096) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 8781713119864653971494) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368103) (lf 9371657637358869921808) (lf 1368103) (lf 1368103)) (node (lf 106115691307167) (lf 9150449851752004452406) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990885) (lf 936838887815544844) (lf 1990885) (lf 1990885)) (node (lf 70927023841401) (lf 1044938474622779448) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 1080947481775046680) (lf 4228243495) (lf 4228243495)) (node (lf 8560262142083443769540) (lf 1044957719029415956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 6272631656766815633428) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 878301993096364056) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299827) (lf 136352327729216) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965201) (lf 1062965523153518652) (lf 7583965201) (lf 7583965201)) (node (lf 7584161873) (lf 8707664933691781955620) (lf 7584161873) (lf 7584161873))) (node (node (lf 119307280490633) (lf 918844288233209928) (lf 119307280490633) (lf 119307280490633)) (node (lf 94298575369917379513745432) (lf 9371765736944066543656) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 991321) (lf 8707628889501600137224) (lf 991321) (lf 991321)) (node (lf 113643749955258445950943320) (lf 8560136020396645777450) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 127005875298439) (lf 7527091316375616405520) (lf 127005875298439) (lf 127005875298439)) (node (lf 532543) (lf 1080969472007602240) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1044928579017981964) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 1099008059235991608) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 9003074061943710777406) (lf 1204357)) (node (lf 31338833158153) (lf 1143993478646038544) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 1004384089891045384) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 936852081955274764) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071952929991475342) (lf 100066832859176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082885) (lf 1071972720797663268) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957302001868) (lf 8560090972305744085012) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3422724115) (lf 13423370312) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 139651802185806) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728707) (lf 1071986467847127148) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 8707718976887310499876) (lf 16846332147) (lf 16846332147))) (node (node (lf 999903581552459926) (lf 83572547584016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126004373065187498) (lf 9371900844932887904296) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810587) (lf 7674728314962298044424) (lf 1810587) (lf 1810587)) (node (lf 17114816755) (lf 9445804915917683802154) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 9445831971600308535400) (lf 4630585349)) (node (lf 11745452171) (lf 7084261376612771282968) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 116009617113100) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1099005860212703244) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 532497) (lf 131953073193006) (lf 532497) (lf 532497)) (node (lf 12322920481182758551622) (lf 1153037514224697382) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192058031) (lf 9003074038853966594068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283269) (lf 1116999920575774750) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 7822230222052832739358) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 1098953083653816328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641074869) (lf 6936741474914936373286) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368227) (lf 112159850332176) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 7084369478396991160372) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 882786895388639244) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893577470062) (lf 8707800049377184710706) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 892965) (lf 810731504132325400) (lf 892965) (lf 892965)) (node (lf 99135754527527676485877828) (lf 116008006647822) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 8560090969007209201678) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911371) (lf 10939924496) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 112162400469046) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 116011093688376) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 7674611236765148987428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 900827140072210486) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 1144001175227432990) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 6936723444023752441864) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 7231925411090868355114) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811084653856798556166) (lf 9150341744470226436112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 7527172407557188288576) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1098968476816801804) (lf 1990887) (lf 1990887)) (node (lf 8658083961) (lf 1062953972912341048) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7449600047) (lf 1143997876692549656) (lf 7449600047) (lf 7449600047)) (node (lf 8560262142083443769480) (lf 1004393987374891044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 7674584206371291693076) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957263) (lf 1080971123154092056) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 113263120072776) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 1099000917242314812) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363565) (lf 846766893926121508) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972861642219094152) (lf 1144024269602144328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819341491) (lf 8855301938875533361192) (lf 12819341491) (lf 12819341491)) (node (lf 14564368585) (lf 8707664918298619166728) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955257345633878072) (lf 9445579735936314867754) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8486322021408760414342) (lf 8855301925681393827856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532541) (lf 1144019866925105216) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 1153014971685486604) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250817) (lf 9445588753031174275132) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 9445795923012080205892) (lf 1204359)) (node (lf 7046897705) (lf 98966247473176) (lf 7046897705) (lf 7046897705)) (node (lf 117111747322053) (lf 116007603994632) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 1098981670956531724) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399556) (lf 3342697) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 532527) (lf 116559507521576) (lf 532527) (lf 532527)) (node (lf 130306155323589) (lf 950352991003951142) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 846758097833099284) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 139652204838996) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1153051261139943532) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 9002893903664964468772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 253977) (lf 6715299469142098378768) (lf 253977) (lf 253977)) (node (lf 1126004372394033306) (lf 9372062974519473537064) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056403) (lf 9003074032256896827400) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 936846584397103154) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 352293) (lf 7822176175558769311768) (lf 352293) (lf 352293)) (node (lf 13490512007) (lf 14160429068) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 1153051255569743884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583834153) (lf 100067638165556) (lf 7583834153) (lf 7583834153)) (node (lf 114912858300559) (lf 1004406082405629994) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 747687701855387684) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230218758660702340) (lf 900827139132686376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 7379562407478526738462) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729159) (lf 7674512142180183867400) (lf 729159) (lf 729159)) (node (lf 1117027414004367540) (lf 1044926379994841126) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3557105701) (lf 136349106503696) (lf 3557105701) (lf 3557105701)) (node (lf 11732417495893667069982) (lf 9150449850652492824628) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826975) (lf 1153002877057400844) (lf 1826975) (lf 1826975)) (node (lf 141304358887615) (lf 9003056040948131495986) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 4093943821) (lf 9150449835259330035736) (lf 4093943821) (lf 4093943821)) (node (lf 128107132035271) (lf 1062965520066510862) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 7674692289463813898254) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198828687) (lf 878307490117713936) (lf 113811198828687) (lf 113811198828687)) (node (lf 8929043885775664726162) (lf 136351656640566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 127558314950712) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 9002776810074652622884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 100066497888310) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 8855220874082240544808) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 9445480638052814864392) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 9002812842170206535722) (lf 16577781943) (lf 16577781943))) (node (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325151) (lf 9371846814931498893376) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1062940778772611084) (lf 1925315) (lf 1925315)) (node (lf 70926889590897) (lf 1062957271447273528) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1004400584444756004) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 6567806583544469602324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957261) (lf 13087604776) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864357) (lf 13422788680) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 1004417078864248894) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 1044925280483213348) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671579275) (lf 112163273277516) (lf 10671579275) (lf 10671579275)) (node (lf 12685041835) (lf 7527172394363048755240) (lf 12685041835) (lf 12685041835)) (node (lf 14564270233) (lf 1044909887320424456) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283625) (lf 8560172049193664806954) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338833174565) (lf 7527172381168909221904) (lf 31338833174565) (lf 31338833174565)) (node (lf 1056833) (lf 1144024264971616328) (lf 1056833) (lf 1056833)) (node (lf 16443613413) (lf 936846584397053964) (lf 16443613413) (lf 16443613413)) (node (lf 1157564758855909568) (lf 9445615774628938547260) (lf 1157564758855909568) (lf 1157564758855909568))))) (node (node (node (node (lf 1335435) (lf 3277077) (lf 9003056057440805912656) (lf 1335435)) (node (lf 128104447402149) (lf 112160387203096) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 1004417075240370184) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 936856480001851404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 3154452497) (lf 139649252048936) (lf 3154452497) (lf 3154452497)) (node (lf 990906280989769924) (lf 950362886608748582) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 1153002877057695764) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840614172431630340) (lf 16644333688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319574676) (lf 16644014200) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007239381) (lf 639585914816921608) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528305913909) (lf 8707908128071660404772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 204817) (lf 9371630615761105649680) (lf 204817) (lf 204817)) (node (lf 8389140541) (lf 8855301942174068244526) (lf 8389140541) (lf 8389140541)) (node (lf 2056347) (lf 936826793187459084) (lf 2056347) (lf 2056347)) (node (lf 68727329366077) (lf 1153019369732112434) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 4093992997) (lf 8855220865286147522584) (lf 4093992997) (lf 4093992997)) (node (lf 8486430125394151096454) (lf 116011630624780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 6272631653468280750094) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289650596080848748562) (lf 113261777895476) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 131405532717255) (lf 1062965521945559082) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 8707610890496253411364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691192343) (lf 864786796906020910) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220062870) (lf 9371846796239801221150) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777875) (lf 6936714436824497684488) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 8560136018197622521894) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682362613922) (lf 6715326490739862650896) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 17114341567) (lf 9372026952319524274228) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 90163711868940) (lf 942183) (lf 942183)) (node (lf 9445881521099197104318) (lf 9445795913116475555890) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 9150503878454858579992) (lf 3154468903) (lf 3154468903)) (node (lf 128107668906181) (lf 950352989795991572) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 9445579720543152078862) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574581174410) (lf 10939990040) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 31339638579221) (lf 112163071557696) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965261) (lf 140752454680632) (lf 7583965261) (lf 7583965261)) (node (lf 7584194665) (lf 7010564478907416199204) (lf 7584194665) (lf 7584194665))) (node (node (lf 31337759285257) (lf 1080971125838446656) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119913) (lf 7084369471799921393704) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385289) (lf 7010528434717234380808) (lf 5973385289) (lf 5973385289)) (node (lf 70926621122617) (lf 1098971775351849002) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 127004935774343) (lf 9371729694952907980816) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 9150512907644345892928) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 846770192460890124) (lf 1597603) (lf 1597603)) (node (lf 70926889525313) (lf 1062977062656868408) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015105904783) (lf 113260301500446) (lf 105015105904783) (lf 105015105904783)) (node (lf 15772246155) (lf 1004406082002976804) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 8560054943508725055508) (lf 8389501005) (lf 8389501005))) (node (node (lf 663569) (lf 13087703092) (lf 663569) (lf 663569)) (node (lf 64325524299797) (lf 131955086458956) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118984) (lf 1153037515835310142) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011731837160) (lf 1153011673150717988) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 116561319788628) (lf 1302559) (lf 1302559)) (node (lf 16845873323) (lf 7600977385056530694184) (lf 16845873323) (lf 16845873323)) (node (lf 1007709) (lf 7231970428395444469768) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360920) (lf 8707800044979138199594) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2751782921) (lf 9150503874056812068880) (lf 2751782921) (lf 2751782921)) (node (lf 140750441922748) (lf 1080980467123880020) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 1153019369732063244) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 9445669817824467091516) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 9003074060844199149628) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 9372026932528314974224) (lf 3825541157) (lf 3825541157)) (node (lf 1614019) (lf 9372063014101892137072) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 134148203675660) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1044957720103157796) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 6936777493816350752788) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114358941237384) (lf 12885450816) (lf 114358941237384) (lf 114358941237384)) (node (lf 103915996995733) (lf 131955220676686) (lf 103915996995733) (lf 103915996995733)) (node (lf 1080978823225868432) (lf 1099005866588143720) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1990771) (lf 8781496945983028166692) (lf 1990771) (lf 1990771))) (node (node (lf 87421577519247) (lf 136352529088632) (lf 87421577519247) (lf 87421577519247)) (node (lf 12013887643) (lf 9371873823335123632168) (lf 12013887643) (lf 12013887643)) (node (lf 1810643) (lf 9002857859474782650376) (lf 1810643) (lf 1810643)) (node (lf 1153058410180968664) (lf 9003074050948594499626) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8781713156148537688168) (lf 1089541)) (node (lf 1044928033423917192) (lf 10201563160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412634141899923931268) (lf 122605478772748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 1098992666072973324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 909820593553129611) (lf 3408249) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 532521) (lf 112161863598126) (lf 532521) (lf 532521)) (node (lf 1695823) (lf 1062965521677123622) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 8707908119275567382548) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 7600815249972386922526) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 846751500762972168) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 9445795905419894161444) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 1116988373421981742) (lf 35738356211759) (lf 35738356211759)) (node (lf 1024093) (lf 801722100888010764) (lf 1024093) (lf 1024093)) (node (lf 114852675792886373586534460) (lf 8560172053591711318066) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 2617319431) (lf 2617319431)) (node (lf 7315218445) (lf 7527082313574408159256) (lf 7315218445) (lf 7315218445)) (node (lf 44535120437257) (lf 140752454680588) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 8707610878401625505806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297806) (lf 1062965522482430002) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 765702100364902436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282175639) (lf 1116999922052169780) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136309) (lf 954849990743326750) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728711) (lf 9445471630853560107016) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 9003074048749571244070) (lf 17114800375) (lf 17114800375))) (node (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117039) (lf 1116992771468492854) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876163) (lf 1044925280483049484) (lf 1876163) (lf 1876163)) (node (lf 70927023841393) (lf 1062952873400696888) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154436111) (lf 9372026936926361485336) (lf 3154436111) (lf 3154436111)) (node (lf 7969930299079227113608) (lf 1062965520469164052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 6567779561946705330196) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140973581) (lf 878307490654584856) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 12885917760) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901283135817486237712) (lf 1062972120223285308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8657969233) (lf 8781451909986754379812) (lf 8657969233) (lf 8657969233))) (node (node (lf 84122707067016) (lf 927851487487967304) (lf 84122707067016) (lf 84122707067016)) (node (lf 94300641436780481776877608) (lf 7379562412976084877352) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 729113) (lf 7231925392399170682888) (lf 729113) (lf 729113)) (node (lf 113643749955258445950943288) (lf 8707709972986590625834) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6715398561535624495238) (lf 9150404794865009737744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8657575999) (lf 9372026958916594040896) (lf 8657575999) (lf 8657575999)) (node (lf 7047258181) (lf 1062942977795899404) (lf 7047258181) (lf 7047258181)) (node (lf 141304358969585) (lf 1153051255569743928) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 9003083069142965534782) (lf 1335429)) (node (lf 57728185999397) (lf 86871619387416) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 950349690455752712) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1044938474622779404) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454313395251101828) (lf 3211625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260750) (lf 105564391079976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323595) (lf 1098994318561935396) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 8707664924895688933396) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 13691543628) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 131955623329876) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 1071986468652433516) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 9002866882067200196644) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459918) (lf 5829855753602429288464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004373065187482) (lf 9150666016837537234984) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056415) (lf 8707800026287440527368) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 9445831937515448074282) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 9445804952201567518828) (lf 1409392645)) (node (lf 15772016811) (lf 711652312329994264) (lf 15772016811) (lf 15772016811)) (node (lf 5302198343) (lf 116009885581324) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487591464) (lf 1153049056546455564) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43433863553039) (lf 3187075) (lf 43433863553039) (lf 43433863553039)) (node (lf 925761) (lf 136351119769646) (lf 925761) (lf 925761)) (node (lf 12322785372643846045710) (lf 950357389318963242) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735759) (lf 9445795896623801139220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810731505810817156) (lf 89620801880094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 9150395795362336374814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 6936615357632695353352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 8707664934791293583398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 7527091336166825705524) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832795852) (lf 1044916484389896204) (lf 14832795852) (lf 14832795852)) (node (lf 14093889002893577470014) (lf 9002947954557074407474) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 499725) (lf 7084369463003828371480) (lf 499725) (lf 499725)) (node (lf 99135164195684672269221896) (lf 950362884998135822) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 8707664921597154050062) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124955787) (lf 13087408144) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602810945683) (lf 113261912113206) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523156041) (lf 122608163455032) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 8560054952304818077732) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 918841538581725238) (lf 12282224791) (lf 12282224791)) (node (lf 31339772715033) (lf 6715398561528040243240) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 7010510420318724866056) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 7674647268860702900266) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120682653817520134) (lf 756683910557270032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 7822320312737077985344) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1153011673150554124) (lf 1892547) (lf 1892547)) (node (lf 70927023808577) (lf 1071961172301299768) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449468943) (lf 92369580261406) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443753096) (lf 950352990869733412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 8707601874500905631764) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 10940039198) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286613) (lf 116561655005256) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 1153037515701092412) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 855774093315080228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118757524684936) (lf 927853686511222860) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819341483) (lf 9150449844055423057960) (lf 12819341483) (lf 12819341483)) (node (lf 16711885013) (lf 8781451894593591590920) (lf 16711885013) (lf 16711885013)) (node (lf 141303956300021) (lf 8707718980185845383210) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8486322024707295297670) (lf 9150449830861283524624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575997) (lf 7600977402648716738632) (lf 8657575997) (lf 8657575997)) (node (lf 16443580645) (lf 97860293378060) (lf 16443580645) (lf 16443580645)) (node (lf 141304291852528) (lf 7674728343549600366652) (lf 141304291852528) (lf 141304291852528))))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 9445831951809099235396) (lf 1335431)) (node (lf 7046766601) (lf 100065759117336) (lf 7046766601) (lf 7046766601)) (node (lf 125907840344261) (lf 950362884595482632) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 1153024867290284044) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 385041) (lf 131952670539816) (lf 385041) (lf 385041)) (node (lf 130306960662733) (lf 950357389050527782) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574767) (lf 936830091722686484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 136355548954736) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1153051261945249900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867109) (lf 8560226089090658467876) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 253969) (lf 7084234350616960499728) (lf 253969) (lf 253969)) (node (lf 1548349) (lf 1144006672785571880) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 9445795890026731372552) (lf 1728667) (lf 1728667)) (node (lf 70926889558125) (lf 1044932977064607794) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 11074084997) (lf 11074084997)) (node (lf 499755) (lf 9150341748868272947224) (lf 499755) (lf 499755)) (node (lf 15503843527) (lf 14965735436) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 1153052355081388044) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81605370723245044590043146) (lf 3416479) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7583834129) (lf 105565196386356) (lf 7583834129) (lf 7583834129)) (node (lf 131405666967751) (lf 950367284923760682) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485231) (lf 6936723459416915230756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 819750800632234030) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161190) (lf 7822284265248361283614) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974937) (lf 8707529810309797806088) (lf 974937) (lf 974937)) (node (lf 9150688575524852891828) (lf 1062940778772758566) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517145063557) (lf 9664692240) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 918833288352202804) (lf 12953575607) (lf 12953575607)) (node (lf 1056849) (lf 747687700647411724) (lf 1056849) (lf 1056849)) (node (lf 140204578824383) (lf 9445777898717966041138) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 7315169293) (lf 864774699660869656) (lf 7315169293) (lf 7315169293)) (node (lf 128106595147913) (lf 1153037512614084622) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 8560136005003482988558) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6420178585566483398790) (lf 918841536031588368) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 12214829110) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 129756532932664) (lf 5436465225) (lf 5436465225)) (node (lf 7584211049) (lf 9445498667844487168036) (lf 7584211049) (lf 7584211049))) (node (node (lf 1677910037) (lf 1144014371850010678) (lf 1677910037) (lf 1677910037)) (node (lf 35737953542169) (lf 9371729708147047514152) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 6567806576947399835656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9372063017957968363702) (lf 9445534699940041080874) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005338443943) (lf 7527055287578597376016) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551833775) (lf 8855355995265201438784) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925283) (lf 1071947978161569804) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 1044949469739221048) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 110511187370119) (lf 3490135) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105904807) (lf 105563719991326) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980235) (lf 116009483042852) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 765693304271880212) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 11678277678) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864341) (lf 139651399532616) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 1044951124778221630) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057856721) (lf 1062939679261130788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 1144026468625399884) (lf 1302683) (lf 1302683)) (node (lf 12685041819) (lf 7822320299542938452008) (lf 12685041819) (lf 12685041819)) (node (lf 16711884953) (lf 1062924286098341896) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283609) (lf 8707746001783609655338) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 22542605918217) (lf 8855337954478412857360) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744829) (lf 8855365009061525962828) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676933) (lf 1044932977064558604) (lf 15906676933) (lf 15906676933)) (node (lf 141303889133760) (lf 8560226102284798001212) (lf 141303889133760) (lf 141303889133760))))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 8781713142954398154832) (lf 1597579)) (node (lf 128104447402121) (lf 113259898847256) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 1044951121154342920) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1062957271447273484) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 7583686697) (lf 98967723868206) (lf 7583686697) (lf 7583686697)) (node (lf 1062963875027697860) (lf 950363986120392742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110621361578709332567834670) (lf 8707709960891962720276) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10182981059645083369476) (lf 16644595832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098977826827436180) (lf 139654620758136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771141) (lf 666607512983797768) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 9003056033251550101540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 532505) (lf 86871082516496) (lf 532505) (lf 532505)) (node (lf 8389107765) (lf 864786794288775214) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1062927584632881164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419804) (lf 8707709977384637136946) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 2885984269) (lf 9150368770466037219352) (lf 2885984269) (lf 2885984269)) (node (lf 1646665) (lf 127557509644300) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 6567779558648170446862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158069854242) (lf 116560312827956) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 131405532717199) (lf 1098994318964588586) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407143362735) (lf 8781397866791225835556) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 3691241495) (lf 900827139535339566) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 8855355976573503766558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 7231862342004387381256) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 8707709970787567370278) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026913085091496068) (lf 7379409277394614468624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372719) (lf 1116991671956865076) (lf 106115691372719) (lf 106115691372719)) (node (lf 106994141370981130044981282) (lf 846766893925957644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881518900173848766) (lf 9445831941913494585394) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 918817895189413912) (lf 4228243499) (lf 4228243499)) (node (lf 128106595131529) (lf 116008409301012) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8781713106670514438158) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574581174406) (lf 13087473688) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325255864371) (lf 113262583201856) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448785) (lf 950363987596787772) (lf 5436448785) (lf 5436448785)) (node (lf 8657969261) (lf 7231925407792333471780) (lf 8657969261) (lf 8657969261))) (node (node (lf 3825410057) (lf 1116999922857476160) (lf 3825410057) (lf 3825410057)) (node (lf 66524279119897) (lf 7379517376979811090472) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901717) (lf 7231889363602151653384) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 1153014971685601322) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100617059360903) (lf 9150395787665754980368) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356260921) (lf 954868682440998976) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 855777391849848844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 1071984262045827128) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458746027) (lf 116558836432926) (lf 131404458746027) (lf 131404458746027)) (node (lf 8634004080183119200394) (lf 950363985986175012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873101) (lf 8707628896098669903892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059465) (lf 12215148598) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 136353133035596) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 1062965523690389572) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1085498367919587536) (lf 7231970443788607258660) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080595983) (lf 1144030864524427348) (lf 2080595983) (lf 2080595983)) (node (lf 12819259563) (lf 8855355982071061905448) (lf 12819259563) (lf 12819259563)) (node (lf 1007699) (lf 7674692286165279014920) (lf 1007699) (lf 1007699)) (node (lf 1153058410315284712) (lf 9445669807928862441514) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7046766631) (lf 9150512881256066826256) (lf 7046766631) (lf 7046766631)) (node (lf 140750441922748) (lf 1117009264142909524) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 103358120001548) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 8707908141265799938108) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p32092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44463a687510bbd443e4638865913e2192886c71b0ed1442e0a190f6a21316d41ea90388a5b04ac29651078c421daa882c3b321a9440e2b184e10b714406287859e899313cc26450ff8a72114287ec74b0f0143ee2f981bca1ef16d487b449f8a12156c2dc8519099a103424f50f98a9a155487bc3bb207143d60659042908322ac420481f9156207a879c7490e8a177a878c6af098543be3c7878d0bbd43b6287878d0e2143ae2d9879107aa1f02874c50b0b5a14b2873c50b0a5914a620a8528a1cb17b434248858a1614a204ac8871109024e0498009012942ae31f90aa9837182c2f68c1aa1c71adc35e85dea1c31c9439585dea1bf0b1c1c550dd87920ff286dc2c7071d436635186a90bbd435e2bb816aa1ab1a5c3d850d38b6a0f040a7818ca1a315dc85450cf82ea02ec0c54843909e210a858c5730c921e12435d0b110d543363328232a19742f4864c87d218f230445f50c58e96053c861c2c7067143063a183a90f5d42fe0bb85b520720e3c0a4814f05a942f63a183b10f5d0cfe0f0833ea1771d0c1d490a0a17322dc45a486d90da1e8c45588b8a15b15dc85650b7915621b285ac3cd029e40e2850c78b0f9642843d790b3916a42c645b88c2a15f1e443a385b30fd20ef43dd50ad828605aa855c7470b6618cc2ef878f0d461ee2854c14702d5429e28587290cce177a852c885110e22b2851c1470ea60ce2850c7cb213f1e2c3d1509d828640e284dc17b08fa167a84cc7470e5a425e2b78780a12b16b420a852aa12701a4411c823115e200230dc61b0c32155a848c66b0d89423e3c8908d8ea61eea3c3c1ad0c361e1a845c11f1a82092c69450898bf6149c39d50878bda194a842c5ed0d0d419e08f8d4120ce35841ba82491afd41de3089076a10717d434550818ae6155a83ec57702d9416e30b866b20b607ba83bc05503dd41d62fd8732a0e3035c836c0530aad418e30586c49b2315cc32787829b1f06141da485990f621626c6c43308d9362e5398d73832a28526a8c60d0bbd34d621a80249a6315b42ab4c1d807a149c09b4c1b8dd619523c3c05b03d91dfe3bf85430f0d224641888a31121222632f8684906b05ec0bc8024901b22c440647f991822292390c3c30d891c1e13c80550466172c0f742c382f20e3a15ec5f90d09047e83a811f1afe093c69441d18dae18aa08fc81b1a6a047c0178d28823f1c8408f8d2882e341c415c411f903634d46c781f1111206ac11c8d610cca05c46c9831320ee1a2c8368233090235a412d836f035204346c581d1023e039c698828104f236446a88609065a418a08fc81b1a6a0c4c444811e83a306a412d8003013234c414082791b223544304832d057a074208fc10d035202ac08f880b0a261fe439c88350e0e0b0a40dc1ab00760c440e14171847235840d586651112306c60e907d03860c146b48d73082636343458499092205c208fc11f0156206c451880ea0ff1264248859e88271014209507d84723584444803f20da36346b4851503521c2408682c3106a1fe440c811e9b1f22240d590571b1a101483a81bf037a009c01d8d291a6a08e4129824f1ac2363c6bf906d0cca0c4c6b48d931ae6104e34585eb0a2a104a390cd8f04a634a2209c4810e42104a450c8af1069215e2cc84a090a31dec3b985568857101c215481d80b6155a3fec60b0ca51c8608687090352214442b87f90ffa20d440e88a105821c841a9811ca0f701540f55079915e208a413c1ab007e17fc0e047fb8ff6209a83bc1ab0016070c83acd290bf2094c6c74889911235a46b982d703560b7416f8d351b2600ec2fe81c29abb102402b84c10c2a10f2444c2d70356222469a803b038617e46c7823b04a235746b050738cc2198c2cf5071904622bc41741e58bbe00940f285df004a1d54837c1510679222683388891ac141b6694824f1ab941ae0d585fd0e1e070c00682d4a0d31dd43995067847234a2832c009001607ac2e5823290731ff441c506383960af682e82bca0c3101c01f85ff084d417e203803f0bfe10a282ec825106f22c441b40058352080c193800488df15c40b7400588de0014160505b802608ca82cc545067912962528589093d21564518854a0af06ac01f85ff037d22264448d729abb0dd46bf488985de0b746bf83751ad11a363fd88890b7d1a2604f866b0465069e34485c30d19037e0d3804904e2073206ec0dd0026037a500c9df14021c7c5044d4f808e181c0e64d499a9e35241328d5c9a9f097412f8d4ea0ab08a411185f30ca1414e052859e90bf185c32f86cc8cb7227c42f46598cb6170432c50418b62410222ec27b20a5114e22e84530aad414e33586c6a0a319b4119504f8dca1b847ee504d8f2a1e4c2ef466982ea0092237c607039d11a6237854108d1199e33486670b3d412e2ba816ca09315d40b7463190fe18be45b886a8b7718c42dd862ea08f11ec2655045825605b2821c5b1086211cc27484c4a08310c4264503f8f221ef2365c5b30ea61e443e0828107211b2636585cb0d9140f62bb816e90cf19bc2cf417186f60df42cf416782e215140b3438d90a622c4433438b871a16741c5503b850e07ba81cc17703192ed62a88543011211aa5d8c56b06a61da252aca5517622f141a28bb494ab2954528834114952ec61ab834b176140de2eb85c30076070a81ac11305a9) (ReplayFast.packedGroup 6 0x481e2bb9177240148162cd84a0a40710bc8c752018aee47fe3258784a3fb020c11551a58b46156c26d840f234947ee0628024a3f3192c3bf40d1885217dc25040cd819a0344012484f80aa213a8fbc62722a144a63139128a3eb1f9c3a38784a363111430f8449236147ce0418166a3e31d1c3dc51afa35e045c02f8166a3df020c0b751ed85a61c4289ec5412279467e3a1919ea3d719142ef51af90ba21ec8d751e98bfe10aa8f3c55502dd47964328882a3c7050c0b751e18862140a8efd0c710c61e2c34a87ad0a7212ca8eec65f0d0d476e0278224a3b30f640c651d7a26a146a8ead16b0f3d474e82d822aa3a315540c651cf8b52046c38f851aa39b166425151cb83b61d5430e51c98ea60f643e051c7809602328e2c3d52381470e00a812ea3831e443dd51bf8aa21e128dec039094946ee23a85dea35316043d646a5845a0e4223cc4790d4a130a43bc73f0f1614ec43b88c5117222b48d451b98f161cfc3d648738a1211b4234842d081a21cc3178516a36f006c09744bf8cce12fc23f514f86a6453a8dac431098946ce23b849ca363047c11551af8e32188489451ad8bea1a128d5c4750b3d353e043810882a305446a751a98f5a1d943cf868f0c3e19cc37f46318c62145a8d3c18f0aaa16743e04d7782b235da8cbc5a30e3a465a8d2c5190c5e21fc2dc51a3829200928d0c73f233f1e2c3d7517582ee062a6b4d17508d535066b482db1a81467623984c28e7710bc25947358e76171439a519b88e212ba8ccc5a30fae1c648cbc5b90c62146a8cac1490229441e3f09106a0df0764837444d889a1d928c9c6750dd1464601f85ff0385113629c844ca31f11c4256518d858e0cd28bac5510f05459623984c4a2c31a5c1d787b2a2bb074c19a5153891e167a878c64f08d142ae3c59104a14f1d2c3c1509588621192832c7130f3d416e01a80390a5501460288556a08b107c442503b807614ba6a7c14b0049104e16f8412916f1c8c85348b18ae245d2457c57722c922ae2d3915c915315d48b048a38e86425244dc7e72155226627790f0899316c42644707835e1c1a44bc1af20b522561028d4e911706bc83248878ae241120e4c1a50391213e0d6903a858b06a416242c183520b0215fc1a9057d07360d281cc839706940e54411880a104228dc5090a35145e2848516907b213c41e4583910e160a43bc88710ed2016451880490a722c4429453b915614ea43dc8ab115120ee455883a90c322dc430484d909a226a43cc84d1129216e426885a904321ec410481790f6205a403c87b100d212644c8848908f22644234875915e225a408c8af102116fe44585be8b0721e42c1453b90ea14ea43bc8770a7521ce439853a839f06940e750698bde41a2294c56d0b5a14a25d8c741176141ee2bb9152a0ef06b483b506b835a41ea833c30d20d5117630b845ca0a306bc828503f8b6640fa823c5b1208d070e0d581c2838306ac0e04429880e10a2388c50f0e2104562888114837b06ac0de41bf835606fa0ddc1ab037507b60d681ec83df06b40f741eb835a07aa0f4c1ad03d1079e0d681e68a63142c298452b8a1614aa297c50b0a5d11fe205847e884b101c2124427880e109a262c5b1098910f6204843c846706bc11944c78b62131a261c5b10985132e2d884ca8f8316cc3e047b98b661ee23dec5b30f79350608f8d409ad3419c6b442d583620b5281ac1b12069462e0a3903c832316d40c8418b8b6a062a0c6c5b503191eee2d987ba8f7f16cc3df5133879a44ca876c74d21d946260a08168832716d40c951878866155a8c2c40f089d460e26e8675204512262388488a303031c8bfc17707a2063e2da818ea2fb444c3b4517b89ee119a8bcc5a70f161cfc8ae4331827a0cc28bbc55502d545d60b5816f02464462867c5b5219d45ce2068466a2e3115c2ab516f810a45b60a19048a2d721bc45d51698be619528b3c14702d945963a387810f0a1c94855516381760304012516189f602140b4915f8aa611b28aec5650fae1b2c3d1515b914e1d92893c12b224d452e26b914aa1f706ac87d5159822e05aa8abc4ed09352176455885c91831dac45288bf918222fc3d75155a14a1daa8a9c74b0f0945461a8914f8e821daa8a6d11902dd42362da83d9211914662848518a29710bc228514983560c6a8a0c7470f011ffe18d91410639001e003887b0ffd44e61e79138a28f17b42ef5145810a450e27d8106a11f16cc8475141807606fa878c43121e144fe233913d8aa605a2437c88710dd218e4608862a19b06bc8665095875e071a294c50b0a51227e2859094913b227c44e513b8a8a15543c05139858e428a344c7530d1243aa84ec3d50b66427289bc5b5213940e62da9038916b050c2da818b02de05ac05d81212231071e0e383308a5b142c29646cb8ed20cde19b88b48d131e441e7817722660e443658688a26b446c3b44125825a049401251338b6a053c0bb8192a263154c2a88338a25f11cc2cf512d8d621fda19bc8b7114d0cd619a8555066d44ae3f583fca25343fc3b25127828e44962b8816aa247162c2c6838ea243142438c851aa11f0f3c847511f879e430a88ec0852091446e31788a6a23301ec0378024a16b16d485a51178e7e428288ac78b217920fe460883e8d6f1adc88847f98ff220fa889d0c7114921c646088710a75)) (q (ReplayFast.packedGroup 6 0x38213ac04904ea4d6a9afc7c917c94d7630585b10b66197c37586c2a6b718240e653598d9e47729abc6f30d914d563c287810c664382418c80510614d4e43c882ca6a329bc0ca8a10a69f185c835500f80aa03827c5cc8719aa082c63c4f718aee1e12643c207042a321a136cefb04163f8212fc25f201e098c7b8425f84be09b47c5534d8ae615dc048534b813e09e411952338cbe185c37784bb2465109e8308427007208aa9a4c45b20c13a16140823285f3216c40442e385c63a1417c8ed885c70b8c1708e68a5570f1495553478d3a1ec29a2c42f09ae12ba7cac70f05a92fde7458e971de60b9c7ca4bf397e62fc426b8bf69d174d1474582f31dc14d1616d82dd1cd94d0e9a182f305ba3b929a1cef705ce3e625f7c4dd09b213845f74bf389a2136c5f951838fb6460a355c6ab086e130a9a0c5ad08e613ac340841f093546863e291a0a67f117c2f88039085135a62b98d68a67b158c26b85b8a677044404e8024a673158c99bc5a70b714cd626c869526661eb429b85390b7247942565333918e23244328095095a14d42dc53318ae201ec0948168a65f158c2708138a65b19143c14fd9807217c422f84269faf3f6436e8fd6a6571994994c5f90d0d2d6e48d8621121928de5ad8343068a28da5adca4b069e2d6a993c35d068e0d7c5184fb79f6e2a0a0fbc1f71dea3aec1008d4283ef07dc0fa820d1aa507de6ba81f71e694c96578862315214c8e54b862115214c8610581ff042e34e2766cecd1e06092c7074ecd849e09246e34ec99d923c0411f8e0c9d93090c11e8dc4848f3d8c6f182551d99090699082471bba09046df4247848e3b22990ce111e0a08fc7b3531fa63e090c12a8ed0a63f379c11e8dc8a63b002c00d8130a637002400a8130a6331bac8435317806e4c562fc81bea62737fc3b08e16a62309ec0f4530f8bfa06f2986cf0104963832764c2571d914c2e1298f6ea61308e46f753079daa08ec79253059b9a094c79253039b9e094c7935281a5021daa980c08125ff01d40124fb7832a2892762cec5047608d47724fb5803604da762cf53049a3b12748cfb51d223ba417b8e669d230bd41798e909f6b3e6c74282ff1db13e5e7cb8f9d1f7e1d7c7db4f97a5fe3ed43ae8f96a5ff1d843ad8f9aa5fb08e411a8dbaa5f737641258ec4a5f317e40de484f8c2e213a5e0cbbf0f922f0297bc5a50b714bd62d284dd0b714bce2d284db0b714bc63898528a5df00ec29852ed807600fc29552eb8b9e17543634bb78cee19e45db52e98c6e1ab438152e78b0212b2972c70f25c717d439952dd910a4b7487352e18b5a14c296fd0e7110a044c96ec03d025d4b6e2c5858d0721444e3e2878b0ed2444c3d6489f8ada227a86ec7eb21b9458e9619163029b4b0c0c8818f029a19a296cd1110f7d4b5e05e80c300494b5603e807100494b4e87786b78f761adc3de520d8f3e02a490652d1877605dc1c752cf82ee063a966c5450aa611aa965c4f708d14b2621c80c509894b1e1268ecaa58b065c4c652a1810e4a82961c17302920632535c7c914d54b06172832ea57f13ec08452bd804a46560b99194a577052487b52b98ed20cdc3d352b78c5a01a495ac80711254ace27d8d4ea1f31e4487c87baa56305cc2cf52af8976140a956c4710961468e0a691a2a557031c0c752a98e821cfc56c52a7878a031c0c852a581aa063a951ce3904963caa950c64d09f611a294fc7410e7e2f2a94dd29b046a092c1248ddca5374a6c6dc824f1d914a7611a824d04923d9a94dc239046e36fa94cc235049637aa94bc10f02a54a5601d92938bfa070a948c03d08554a3e3d991130ed54a363d98461a19216e222ac46108aa155a307c60f0c1a155a945c5a30a3504e609c85b8a51317e40e14d1b8b46475a68bcd170f3a346a8b5d16b213d278638e89e094c7298c0ca8b46a50f1c6c8bec78b22fa1eba942c0950b714a0e3b49281a14a16e24ccc999032a270a465c00b0465210e42188caa4ff157c38c85a923ad49f6044927b828e412293cc6b10f7d22fe1db83a1058e448a09cc8bf10f904ce09c800d026549de8f284b2a4eb1c643b452738ae6192423252718c2207ba937c4f9020549b616982c70e7149ae005808ca4d30efc1fd5267813e0092383c09f0e0d499606a84caa4870edc1d09242a4c719ac13d8232a4c3199415e52438e96490c1638783066a0c7418d803b0be608740df525f8816167a92ec5fd0e61496e1de92598d6240fa92bc40d093949563f690b0a4a71abc2615251878e1b043df524f8c1643ba926c5550325492e0e9906f066a0b4401251418f761efc8a087850f1e1e34924c60b0bde177a923d0ef0f71491604f8232a48715142a183b72185490639f8768a47f074c112523d8bea48ee32f85dea473074c11451418fd245022dfc5bf10b2104291bc7530d7648aa91ac2c70f220e3a919c2870d8d48c63c5873f0f3e1d9436887aca45f193c3c2522d845e0e42915c3c321de1eea914c6bb0d6a177a913c5f7084d033e0ba80cf0315489621e8556a237145c88d8764a44704fc88a87430a762312910c5cd0e65487e23b84a2a43b1c34399521b828a023a90cc3470ed1485e3c887c0a42b154423652138862130a908c14702dd483e86788b0889b16b4874852b0e261034226520d8b02122a905c08902cd482603a814520f9) (ReplayFast.packedGroup 6 0x764012544d877a40fa8edd1db0455512e2b285a50e3a18c29f4c15b27d15126219861ca88f1fac84750598a8641628edd1db0119511638c8630a2570f0c8954995937a06544ca5443877a47029fcc4ef27f151063f583bd07f550fe1e487eea3c311ac8f08468a87b1e2c09c543b8bee4a4290cc741243118c626d840f0c6216e2a1cc5fd0e6550de26384cb0862141aa1ac5b30f22414c1c8520da17221842d5867d241950ce26d8138a86306ac18c49f789b627daa17c71d0a3550b62a1854526d950ae1cd94298e361e8aa13c69925595096004800b01ad508e38d86750f4150861e5918ca83f1d94a0ec3370f3d506e31b864121dd50667ad875f1f0d505e204850d0aad4c9626d84d115d94c8e9928627264550560cc88f0a31315c40919188a8270664477537383324dcaa08c2cb2819503e29e854b02d14c1e983824d046a3e1a7bbc25304723ddaa06c1410229502e29e854b02d545de2a19176a813051402e54079b6209346d15405836206b419d530b84724c2aa01c3f107da3f2aa00c3f107ca0fb47e053ff88da119c2f8842aa25b0f4c864912d242d4ff648a891700494fee48088ff00491db63678621264901b609591f280d701ac000806c8ecf1d9c29b876ca7f31acc909510f8f66443c9565335828e47ba497c92f126200928efc3d1207146d606584f12369263e0cc81a1131d345e0d68d16a09f1f4499a4fd7a09e3f5a889c73f2225465e3e391dea20f158c8834bf38aca465a457c7e7115d2fbe5f78bf2a2c31d0c8b041498292062a87cc3d521f148d61e79234a1571f1c855514f8ad6453a9f7c5b327dd4c862d19320a3d717ec8f551998f16466298cc60b26314c4630b9310a3b3053c8ec51cf8ac2473a44cc5b31131225e13d8896a52b0c5c94a53f7859a43b2973c69525ce1ec29fac73f0f5d4e7e16381b9036e4e7a3a6c7510e9a43bc86c87bc9a63142c69851358e3244d428b44ad89ae10bc25644bf8b3e028425f511f8ea6447a365c73f0d96427a9f9c14302de433c88c53f188e24d124afd3f10fbe1f5c4af53f192c21f8c4c353ef8a1a10242bb87470aad3f0e7e38dff090e3f0a9f0c4070812173c2e3856d27c14fb63f68402929325249f682f105f63bda9f6cfc7200e0bd478253e79f8e0b7c8034f25a7ce25d433c898492933f9479282ed200d25169f689450e3225229f6c71d0e3625f29f5c0830ca921b638f886ca50b4a1445d53e98ab616a438c87d710db21b428d53e78cfa19dc4b853e5918642e43cf53e3a172427a9bed37d23414f862328467010e194a9efc40f0cfa387a9eec3a508014f2627b93c8a7b7101c2ec85c70ae214ac442812b0e65406e0b18556a0334064369901a9ce33a4474d82db1ce14f6636284caa7af13ec9e453d587720fe2764d2cd2091091e7648246a7a7065c46753d1832a237a9e7c64b04514f361c1859ea79708d41268f5aa777046c74d4e538ea64eea4b7ce5304c23d824b3c96f09a2136c4b3496f92de135c4b253c9880e1024042857508cd4f1e27993c0a78b4f143f187d313114f164af87cd12c54f0e702823b1bb54f06205840924a549ce203840924e54ee69dc85dea77f15bc29553bd8aee1434204874b2777051c2ab53b98fb6248a9dbc14f06794e861e190a2a73f0cd40ec81db106a41341c75389817e11ec26253758fce47c2990c55b0b7147562d491d50a3507de99081f6a6db074c1e5833ca3d7149c21451998f964302864c3d323811e9e31d91ea8f431e842be87a69d0b15948cc4d0b813e19ac7424c798b7243243d84997877243323cbc79718f91ab60cb89968d4f1ab435385de972f125483047978f2e31e49cf8c79172e26a40cb93748f2f31e42a7853f0f2e4e840df47978a9a14fc2fc85fd0be64db43c0879716e24e2468553a180764e829dac00900160382962c19525892e5e2a7853f23dd2d965b28b96a767301444ac7c9180d06960d28894a75f013c0454ccf8b9608ca63ccccf18f20fc461b4c7987ba0fc49d883f50496337463c8313275d4ec61298cd8a75f15342d9853f0fe21fcc37a8782a75b18440f44c7d98fa30ec1248c2a98fb092c1278c7c9a17337410a8d0aa757192c3f953a98be608849d3536d8a9a16cc29f936ca74f00dc0df5397843e4e5a43ac87511194e963e98c08983330641048c7ca74706544784cd58c2e07b2652c19514f5326e6528c9b03fe3352652c1fb042a32929d0c16b273f4dd49cec19514314e6e30881ec999f0fb41f88ccea733013c025828c98db4e64636820719354e660fd81f318f14e5e3089395809e07b29c9c19514454e461db83f8a71f289c9c6c19515094e262d993890fc64e2e3e98c0aa71316cc5f687cd17d14e1e30b81e8a70b01540f35383859a1c425d2c7c917494e06186838ea6e3284c0ca8a70a1b716442c790da97431f245d04d178c224dc2689c04f03d533b602781e68f3718440f547978f3633b4678879719cd1e6e68b879b0f32344a5b2c7c90f9a2e4a594c0e5008a019a592cb2516520eb45b24b2587660ebc5924b958f922e529bfc8f5223226829bec3a507f14dee3ba8730a6f310fc27e53778ac62f3a9bac5b514ed4dce0d0899ea6e307ac00c85dea6df011c9ad536d8f061fc29b5c61703d54da619581caa6cf011c0e75365809603829b1c6d70c0a18b29b0c0550506))) (q (q (ReplayFast.packedGroup 6 0x157c38c85a90a1222a489c8ae90e7e1d9488d88a5115a431c04a91a10b72060ca7648a989f220fe31394f1151d133e82084f9273a06642268085099e511456444cf8aea157c38c85a9226911360cc939d15c21d64820919d099e15c40cc8ae30aca169c41f888110f621744548ac90e822b6c31084e1220e11341a3812b156d467627b92ca915315c48939335156e2a3c38d94b8907f16e488184cd25962b6a267c759208213e496593410b5a4f6c2858199120a2b242b285a70e822b6c41f8ab70e360d1c90c9283114a135c8638adf099e16c423986af0f22167ca28919d02f605e402b85532662009241fcac90e82169c2b2806d11522a3c45288ad06a220fc8638095038e133c99e8aa315be032ca6652cb913e04a40958529259654042f7949ea683051c9988571266a449c82084f90eb216b49ed850b0332241455b8a8f0b4e1c6ca808adb0ece22b404a933d15be1aae2d8847326821aac826859f2a074b2441a55018ae216b444f8415010a048c2338d3508ee538a453d4b9114e42e4a1144cf95924454574444f885e133c2275445828e4472820c19915ba065482095032a020664570944515c6021426e8e85022e059aa81d04103324e74a818add0b4e1594570944515921c6427d80850aea44d609f874110e644d43268351151d540e9ce904103322b740a38199223a51162d3856515c2511456d550183322862a7fc3d3207d53f61459155851e451602a81eca08345540cc87590aca169c9ce8add156e1c6c82087f715c613742dc887d10fe220486390b910f648c490c8ae9211e2b22820c71b0ae2242448285a70aca4514564874124320d1c94188a509b613448638adb15be4454042904115d1451648489050b4e15940a3933129fa22b404a85b9099a136c2688adb15be45140428431271203148c48024a9fb15c499a8a8f0e361d9c95f8adaa2ab53f40ca819914322b7457185650b4e01b489384dd151e2b242dc86230e820d448aa41c7827e0eb40e354fd832a066450c8add120a24242b285a70ae2449c4548ac9114a22b48638095222a16e457484db09a22b6c56f80852083462482054fb8bee17d444254f98e364862454c06d224e04ac5478ac922a215a430f88a915b553de931838aa9eb17dc342541f8f161cfca0f516589da45929cec199273944fe2e58684a26b15d42d3856524fe44d49418117081a133489f54ef8a121c6c2d3856529dd53ce462887b0ec953c60418108a4af025443785b90a2e133492b476786ba1d9aa77c741068e04fc90c9283226a2294a76c44110e12f3e26d8bce90d746844359120a9d716a443654e987861002a73c67304a64f0aa72c39f083952a62d494a8a9c713dc20a849ca9c30e941cb83f8a0db015c83643fd8fde0ff293ac55f24e947de03d81668ad315a48fb54df89f20422a08c17928210346068849ca9bb0204a6dc12702cd536627c84a4a9af1c9c38854b5a96a21faa6ac6e90ebe1e82a69c55302dd107633b87a08083107482d92ed0081534614d8a96a99f08cc1ca5203899e480aa58d0e3296142860e9875307ae0cf21f5c3eb214144862d491208ecf189c3b352cb882a02149654b7fa99e2fc43138b7ea99f188c3108b74a99b11cca2854cb8ae24cd220fc7350b32162c90e841f0bea126a941c565250512de25b8556a9931b04a5850758a5641d487354c789f61c12820c4fb0d5e410421880bf018a119c20e802494830d341ac83631481466e268919aa98b1bb490b54c38d5e5302a5cc35d297153063a983cf242d52fe3a092b8a7ff10c427893fea97b44640b354bb8112412a88dc55f22351fee3fd880ea973188c3b3447f8cde11fa92cc3d324b152de67582511a2134d62048d34a96b42e43d04bad86be0d4c5d654b38e7e4432a10c1d32841200e4068802a9631d4c1eb87c0a4f31d4c1eb9278a95f074c11154ad8ea61ee2a55c64d0dfd52a608d886c8ed31d041a68768a94f17b432841a5834a011c84954a58e321e8aa51c7510f81001e003882a887710ec30e54a189e24102a13c4d30162509aa28c6af28a1527e2ed8732a443042425d81009d2b170491042e385c63bb47c882e71d2952762e385d90e65526e9668168a93307bc21b861709951d5e2e785d90eae505aa4bc5c70b9e194283bc22320ee08aa9ecc5cf0812175420593d89fa73f7470184871fa5475e2af91d6a92b09dc11254938096035aa48c3c724f14afe04292bea3d300fc8f4548f8dde1ee2a46c35f06a62ecaa45c03b0381522601d9288a90f17b41155485876e0b52a41cef72903092c702547f9fca1b747f04d77a8da35daa3ec40307f20ef43f7547b88060fe41e187eea8f3044c1c751218abe4482a3bc113067151d62fb86630d0551ce2fc81c0a89f150c2a28338886b15142a1833b280a513a03cc43500f211aaa38c5c30ba61cca9f2c78b27c951be2e185d30e6151b60ad815f1a6d3f8e7ee86d71fc54d0e9a18e991cde0b6c747546b8ea61efa9f2d3e5234151a629f859ea8cf074c14454658e1e50e26bbcd771d31518e74e81591af551860da945f86ba3beaa2ec47109a21a74a2dd3330f65516626892f6a4b71fac92d51fb817e47eaa2bc7eb0801515633e839f0f41514e2fe81c0a50f1cfc943545189e6131a197c3530e8221ec4208bb1065e1c4c15d831c9a6316c42188d30a89f) (ReplayFast.packedGroup 6 0x56264d2931f832e29ca536c7d70f9a29b2973c7cd0fae2832122c0130016022a120c241263e09641228db8823b043408e42c18e120b02952c00b037d16f619385bca48f16740c947cb8f96549290dc6af2222491a8f0c3c525493a7686388630d2a12c40c292e69a6b0514060818a808302142ba85ad082a227c27b804108ce048c8d98d349d2705ac90d8166945b28b417982e71f3928b674e82db1d25263eac491e10a0d1ab64c786ad145956366c484491fe9562e219846a861f0c3c81a55898ae6141a603c5ef0ee21cca5f5cbeb0fca1f4c6034be78fc61f345f348a78faa229aac3c5a30b4a2bea5c7cb8f0fc21f5c5c84b8f971e1f6c5c955858fae1f345904b4b96961f245a45583835606b41114831906201aa940c5652501229e38d88a6ab031f5c3f08b18aaff08ac112804f03dd4d9e1ea8177238240fc2aa8d0b032516f683c88a126ce16f416042f98bce112403582f9082155f61e49456a14b55f40c647658aca188488190a50ec955f60b7816b009600d499d557b806e55e62f981c0aac747cc041881b0445550e288850b026d2f0e3e687d71785341e6848cd30eba341aa45c5af0b3d4e7e8f98083103608aa9b4c31729154936022802901ca01a27e4d5632a853e8625f924c8a5b15c429641d9876e3e84163838b066a0c6418d81db03b2049439787270462177a7d0c3b7273d3e6e0fd936885c30b847748fa105da3e6a170c2e11e120b6c7e442e185b20b8477d55779f8e0c9c7cf55758e964db2ab9c0c7226512c643190c7096145061e187530fd215bc8a055718986131c21c80d6aadf004c0f5556d8aee1e02ab5c739277e1ccaab4c04904ce0732ab3c04f04360242ab2cef503fe3ad2734ce6905d63beaab1c24d0492092c7085543aac60944aa155639b92093c78255618c364892520c3dd1482295284ac4e92129557e3a187d302715576088812eaab7142c2878738aab3050c8ba41c78e820d440e344b1896612c429c91a8aaaf17b432b54ed8d6653b2aaac1430321554e3c887b8a7e7112420848b5916a05cc9f955198e8e1f9c90054b18cde08ca922c6652489497692e831c9297252c5f0c1470e9650125efd0ef29612f565ea87d30fbe300a5eacbdf0f922f825e9cbd30f921f7c5ea4be9aa321f7c5f4529780a64a5a822c7290ade4112945c55b251554060bc9500a21b156c88651ed8e9e47b2a3ac49128e905260b98148a4970f2c92552318f8a48c224fc5a3093d104e0198412a73f06ac9cf537f91e64dfa997c7d1265d346e2af8d1aa4571d4c91550bf899e42faaa8d4f5093952463a387e92921553e38184950df95536186954b8e1e1ce28dfc541237d5526aa487d30fca281aaa4c9f30fa227b29c5c6fb0dea12925fac639086611925e9cbd30fa62fd25f4d38b17d1551e1e99216aa8b17f439c553daa7a4cf2aa1c2531b7d55063a48784aa7f1c7ca72486d8b4e156c436553da7c621faa9dc023002204d2a9cc5f32a6f00ec0e1553583ae08a2a99c6390f0954c63328684aa5f0db419e552d8bea1ce2a95c7930f2a1e9c82687490f0554a620584070945549e3cf82f10f4954963c587a49b3b03bc6ce55238a22143c16a55218d8253b2973c7b30a724b9aa8fc7e7211d54763c587b0aa3708b40534be397d21f6c5f14beb97d61f445f1535fa6be2fb43ed8be6a6bf1f449af4a578f92295aa8ccbeb0f922fa25deca030fb62822533ca6717861f6c5de4a678fa21f245dd48a39146299c3ed8a6c91471f443e48a64869f0d3c4514895aa321f6c44a5519980a1f44605551789da040aa8ac56f21d1544e96b8102aa23006400f840901ae1312a17c7ed07f52eb62b2942e94872eb45218347149d543e2a9833ca93715d4a4d550d87664682a85c477014d497e286925eaa13169c3d2525da4ba0c62a83c6210dd1541625184a508e61412a47c6f9291d427e2d3909eaa030b44a0654ef8d5e1fdaa18c1b1286153b606594cd89da11cc26352198e3a4862a17c5a3285d44362d1851686b30d64886512f8b6244baa61c4210a55527e0eb82248d730a2414781e10d72177aa2ec62d08225146429888ea8230f4c35b51018bbe413488053418ea60f0c3df525388e613ac92952cb89e6494a93dc17b0b3d47ae2708bf2a3cf4b5c08051af807a119a8cec5a528b945ce8f285b88d4b20d43528024a2a3188c8a851358d2a2b7a19fc3cb067d1d363a687baa23710842984bcd89c213745e6442b8bee10aa820c113007604da6c3c05f0451230601e91ea91530abc14a8a3c86c70d341b18a16909b150c8f3482d909a20b2452c73f118121ce01d81ba907f0484a0840418aea04a4020465b85a204da289c1fd26dd133e0d881af0715132606586b30991113632d8882830706645739041273a11342af85a90332060c57184cf15b613848818e85235e2202267c55f0e3216a427b80850aea49ec564813f0e8221cc30f911d2236154c8b94183a0824e7422687190a2606643ac84cf15b620fc39a8ab729de2b240c18627151e020c8f981171d0a0e8c225839f1b0d060e27c855f0e3216a445491350eca229445690c7012a4cf40c18adf2342530c57448a98e7a1cfc5748791079e423c3e086af0de22b7c26b901c907f13e438c85a911522b2409f8741107e44d62af85090eca446c45288ad10e2025422085b89153)) (q (ReplayFast.packedGroup 6 0x44011801f0032248c734892727f623e41d487430f1646a4aaf92eb921a159c9e488de92c71d1cb2f92eb21d525864b087d30fbe262a4b0c9610f92258ab2fc7470fce4712b2ec2d50729596e0a192a6acb3260438c898a92f325e438c8984ab4f25d4ad3898aacaf1c6449a565583422362b29c19f11bd23860638b2e80c3018447048d18332068446856519eda08ec804564f8b5a4f6a8adc50d081215c4729492d833224b249ac7a32172456a031c3d9211a053c923406180c6018449a4e918ab618c2734c4d709b22434b20891a85cf0b9c74882df05d239a29fac4d727e94a769e988f09d970f1c1fd4241a53a09026efcddf1d9608e46e055bb85c25934add8f90ac9b0b841788f90ac971fb490056498022008c00f801927f5591e2d38922ac8b44ec86b48bd8e3e42ea41ec83d1179590e0d089b0a7df050c9f7564189f649caa0bc56f0e96505ab1fc72d1ce1588e2b8852aa4bf16d40bb925e9ce315c4b1142e79d2239c416e82e71df555ee110957aac7b1d2c2da814f282d452e2b1914aac7701fc0844ddf849608d46ef4e2d8cca4d2a5f6cbe90fc62fb2701ce2d0eb61d7477a824b1c0538b671687611df6092c7034e2d9e3e092c7164bed8fae2fb2b1cc5f50bbd58de01d83110375457e824857522bd55362fe954cac6b00ec0df563381d634ba943cdbd046a376a8a4c7c5250d4496095912497531c7c9454ba7974e1f343eb8baa974f2ea43e48ba68fff45243ff517d8f8a45f2b18c08324e158be01b8090a4e3088c938822aac5b050caf55277a67a10bc93b562b8ace04e2b14c6952b69589e3258704ab430ebc8ce51ff8e9647fa344d13302ee53043c886891a1656841d156258e9e0b4c19c526d8fda49b235fc6bf116d588e095852eac4356b416895b29a371c743a083471a3553de1d083bd298248d4163918d02f653daaedc12b2bb5587e0a191deac3b03548bf54bf8abe1c64a5f5561a5da4a4a40ec81d2ac14ac628892b090cf219c1ca561b87721002187c70f061d56a60a3816f2b52344ab0cc14502dd585e3a486330f095856189930e9e671d243a2923c9d733ae479981f31de53ae610381fb1d7148f6382923d0e050d3e09e834eac270eec20043918b6a0eec0bb859f072202941195353805a4d4a915c3c328d61aa491556118f8643e2a74c7c329d1583e2b78784ac1b1c0c27c868aac17082c79a5609877a515a927c7472b36493c3dd5607850a4e1ab02c1e9270a079c2e780090299580e2779212a8a317b4375868484e301142248069256a16ea06fc2710092037c0598817105518a62f384450daa1044a288628aae355c406e56018ae222122dec10d0b79073e0238607040a073aaffc5ad23b1489e01c9226abfb121407889f4abf7174c39c55f9a8e21a2aafbc9b501522bfaafac9a50e3626daaf9d4510b7557c62e9868a8a3f206c18995ef0e7255ac28f92ecabdf0c4c94955ed931a02a450e55eb810640f2af4d0570a5d4db60a3936ca45f15cc3a5922eabcf1f0c20052ef8fda10028ecc03f25dd47268ec859d239157968d18556abc71d4c19e55a3810604029fad5a326414d163e6856509ae578c9a2886310ca21f446385b90afa4fd2af1c5650e7e16042bd8138a2fb1c6439f917ca3534cf434e887d10c6431c8d484acabc31d1c8e055df818e458c82d8100abbb1d1c8e255db8e5a5452aecc3d10321575e32795c8916b15dc45a55d5810205b2ae9c03702cd57461298d82ab9f1f4c1d5919cab9b15cc3c255a78b4a1344ad355cb8282435aa71c59b0b1a538aae4c57308d94da62fe9368ab8f06c40d68334a7e72a7454483b3075e29bc85a8a8ca6a7179c9f9528f82ee1e441ea83909ee707349a9862a9ac33dcc2248d608f9f0eac34e87cf0e7e4a3aa51c1e9270e528aae2c3db01aa1f042cc859d0996154c0c951178b521c6488b53aba12e4eac3c155c38f92282a4f9c7c913e557063e489b8ab7f1d2c2bb907b0f0217bcaa5546f811241228ebc1410242435a5f1cbe30fae1f845f251d58e3a0d7c8eb4b49845608a40db81d50d492d1e28185290a092d1616d8fba928f2d144a34b31836206bc1ca4b2f8286062a596cb45165d251e5968b30928b25144a34b45968e2d2438f8b44968f1c6c38e8b46965b1c645964e538b66394a862c14500a128062e0913e93c351bc8d6460f9402183c4d8494792f6251c38f89868c1f1c644f0460d879a4312229c60d0c1e114c214856f0cb1420632a86530e9642022aec55d23a956f60ba818aab770bec76c55b985ca0b827c8cf9105be0bd476d4f919dda0ba47c855b7876e40d2260c4c101b91a8613486a0ab6b218c863918f0a721eb23b2c7d10e7e1d92ad9c74b067156c60a38338ab5f0e849c855ada1a2462c01a8136a4db1d2c1db8147067215dc87e907b0bde49b2ad5c5c10c221ce43c155a9877e100286ac78b21a9569e34e847126664d1aaaad08d0b3a47628d5d1ab0bbd42968529554a1871d2c86155a580b607aa9bac89b0f1a4dd2ad1c4b110f901de0a28077209156861638394ab3f1a042ef45bf8bda1dfa202c4050b7d56761dc8232ab371d1c3df559984f218448354beb8be210a25f3cbeb0fc22f9aacbc6112b2b1e1c0f680590aad1b9e36c86e70dbe407aac9c7e325015646ac88199032e26a2ac8d37314ed563e009800b011d) (ReplayFast.packedGroup 6 0x13dcb1d52ad828e578a748c5a51d21497e32f9450a3731f148dc5257806e559a603c70b180d40ce2059032a46f4f64058447f814a11fa90cc0a5296141162d69044a3db4f0405851d1a78e02c28cec27920d6172c9a548778f8a21da8c7c55b24ad0cbe09e832e83cb571c0f247d9a46e4d021acc7d906b145ce0bd9434a2271f149f250d58fb250aa3eac7d52845427e2af9218a06754440584faf8f92427a19fc755067d3d16188803b025d3cd63a486111ee13aee2e085cd0e9218ecb0787389cbf078419e4e478f2647b26ebc287269d199e1bb86669b6706744db4da7944606744d94da1942a06744d24d998b5a530a6bac1fb1aa73bdc1298dbc9a973e641968fcc96772cec6a582150426354a6a5cb3b1a96085c79a4b3b83f607f40ff8d74966f2cdc0f981fb2ac92cde59b82072c152cde75a82151d75262e2da859f0a9606324bbc5c32bf525d66d182531cdd25c60d7800b003e027c0a6496b9f5e3a9416e8fda92cf1d0c99749659b5236cc16f8da692c71d2c3f74961833a28424a7c94f1e8a09bc723494f84d2099c72f494384a6250c13482671b41250e6eb826f1b3125064e887c9139d24fe56287c9158d24ee59b87191675244e9ce8a77033e283a476c3bb01924b3a3eec7dd07564352475c6c12b8923562bb91e28c6304dc0128145116114e60c1819911a912ce1d080110baa176400f85c7076e22fc16393db07161cc418d81bf284208ca257c3a128f90a461de840082771f5c3e6898a816323ac49184af122216ac4898471096604ec2b287d709a2516443f886121724f4c9e8876701624f5c792848b049e1e82058c7d7122216ac9e8876727a61594a2c887d218e218c28684090b9e006448685390c62480c05680b1030a245c34788f9234215c41dc89270522394cad181ec8ecf101c389871b0e3223f47388916895f12cc9e888eb1246169c09d87d709661d6448980110046007c00c964f27fa1c6447693c9121a135c99e8e8510fa21fc440811710c642e443d84af016223e41dc83f923e60e8447a876711f912be486842f095e16043d182510f3d23b69e984b291d724240cc84b291d3060cac848d38e32444a259c8f10966442c469452b910a0c5c29548e586160c3429848e3825e14c2469c3bb02761d6487b854511a60eec85a813b2cc617643ac85c70e62004401182d52a76070c17388fc91a7598c45ec4070022008c097949d0a5d1ece1d0875787760fe2259c8f10966242229cc90d27e22442259c539096616d409d87592ca6050c2b890b50ead14e609d88bd0eb212cc3f88909027617643ac85c70e62248c48b853902761c643d9819f11f2587c46f48bd8966249a3d9c9130baa173c12d869d0d9a40ca2d0c69d07561eca259c1770a7204ec3ac84070812007c00c83d50f22497c2d09109031e15142aa80ad238a43ac89687f70d1e1bcc06d86f10dda1194a6c813b0aca12cc4b3917290e30f540bb91d1225914ee29d90ea8967244c4b392ad096610bc4b2453982761d643e18539278a15fe8e2853b8aaa442229cc13b0f9a1f5cb08898a89630ee4b3141c18756445a030c06111a506062d4839b117904ee48f88e7030204ec493918112c504ee48f81c111ce0604475891302761f0c3d4961312c104ee26885a508e212c449d874328b61d0c258853909a2169434a813b0ace04f42dc813910fa15fc438842f2302239209dc4b10a7223a42b1842f09a216942dc813910fa22042bf886327e214ec056813b2ab206441e888e291d324fcb0f88ed2c8223a249fc8e312864f5c49f493b8a7242d48c0893a89630e9429c84d10b4a4604967913711c602b42b385b910fa218c25893f10d2a2396975893e8a7313442d2869d0f5a1e2c29b919d23520e941d792cf015a12c443e896b28b215cc2b3963d226e239229bc4d10b4a14dc29c85b923ca463a475c91312e242d48c0894f12c625044bb869d075e1d0c4ba95a70f66231c4648865012a16e429a8567096623ac056955892eb1f244ba4971922613644b3964112e1569e2be85a72b4d06060e08911123e0604b34891b124e244c8278922830323c4489891f0382239cb2089672b6a0604b32966b8fda59261db840083034ccc4939641121a24442b1842f2cc259ac43e886327e20604b2490c70e8642f42bf8870ace3058c080566b8ac64bdc99c8974ab6b23c4b3285d50b9e42bc9bf86cc91cf239c94e53338e8e1f9caa947ad8b4a11c499995b50f5a21f429b85b891cf05f44679671033a0684b3588e6ace3442c467819d11bd413e2d284710f16413a0e0c91f2ce207044675671832e06740d0966f91be59ae478910b121158ae9dc891aa7f71d1c3f390c8a6ff1fb4b0d49318d2a1d0c3d641c1926258ac9fd9665277a16140a3857701c6101c0088023003e171c1db9211266a430cad6937f038222147c5877508014fee9e8962aa5d759044a14e69a39e23f2498d66b1262244c0088023003e0064b23962b1cd2249c9fd83b10e86248c3c581390ac64baab15d62b11e159b62d693beacd758acb34d0af2ccf59944784931ac565984857966512621f7c494566583322422b15c9132302258cb15966192461f24493562ba16a4604b30962aacc70e841fc562bac8e0044011801f003224244918e69124e4fec47c910b0e861e2c1d7962b11bd598685a91812c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x15243c18239026a001c2cb85470a96199441b861d1c5a086c0b6836f24c21a2c0c9926f01e626623ddcd110ebe335a08ec20b047204d416b87bb182a0dd418993a904a614f42a5816d108e142c6338c2119fe331c6888cd7005e14540ae811d146a206410e85bd194d307e1348c2e982b1eec530c24f18951eee2f98239026a164c2c38665106e1eec31b86f720ae127434547bb8472104e93081348417082c0fd825319ae082c0fe81f303f607c463b93171829082e10581f1047204d462d87bb0366093c1299057193a29846538ca106ea19942fc8c97082632623ddc20b18d6081c64c420b847204d43dd820b0c224f4c1b3c1af0a1e14341b34b8b890212142438c8319121bdc332908484171eec1058caf1909082e103820b19a51eee0f88239026a1eec41b824f17163174027827703da307c625c25319c9307e2a4854b17370dd419c4b8b847204d43dd88371716094c6104b8b847204d43dd8837042624e61298cd6908f164c285858723d2417c22c84a0906f06bc287850d0cca17e42ef47bb8c221eec109821719a51eee30887bb183e085460a47bb83e2180e2e093a686cf19948a3426b83fe50aa003c26b000e092c63b426b847204d40d7866b106e001c16b8c5f19a609ac668824f199a0dd41898d0b1976330466d8c4d1932043419681ff28564174160426b847204d4003836f0393093c6664007847204d433581af0a92152c65981b3049e094c6858837039209fc119836f06fe004c04b8c6119ca313c6718cc3171600bc10a81a9021a327419d8267009250ac1938939000d072665985970b2a07241899380839308e409a81af0cd632cc41b8d0b04a6093c16b85490a7a09ac3dd878303f6180c0e48366906f143c286860b0be6177a0e4c603035e211c5cd8ce518aa319c68883750392331c412810d106e0b025cdc1af24762e6c3af8cbd1a0d2e6e0d7923b197a3422423ccfb19f21d7c91d8cf686cf15242a581c5067a0b5c4238367055e0f8456986ed19f1180e193832b19be0dd466243678a92152c0e2833d03f60b5c287850d16c60d9c0dc88450bbe41e430182652ad23142423c1fb18ae33f41f0832b03920d9c42388288f7715242a58239026a32cc127825304d6071419e853d0f860fcc3c087bb19d6337c1fd875d06562f123ddc5950a921f0c3dd853d0f020e845f4426b9a1606cc0d7850f0a1a15242a5853d197e0dd46568cbb06721f0c5308c97193e329c3c0875d064a48ec2fc8ca30dc62b4c625826b0d4e2e6a65fc31d193a0b1c44b4cad86ea32ec6568ca7197b1bb49304cbb8a92152c65d426584ca3e6a659c239026a19ac0d785490a96342c65b8375063e32cc65dc89706de0ce2659ccb3044a2cdc12593d3197631241338c6a997731ac287850d0a92152c18485f518e60cec8d686a7064e2d3a65bc24b049e31ea659c50f0a1a4922658c65f235900c6018802f18b132be10a8c76992b0c341828cea83a3181410a875f03a131be30b828503dd2e2e339865f1715317610d8d12985f07ec1938609039530460fd832703952e2e287850d035a185c0f585df03720c7c2fa8c8894c33274655831318d509ce287850b0bde4dea09ac27318de04d49d4827318de32cc09a8caf197e32546088cb71976142c2a4853d19621e0c10a875f185e32f41888c5d0a2a26c45c5808302b62982617c27318de30bc2fc949c997b09cc6378135197300dc0e14caf8a1e142c2fe83130e7132560798c2e9823142c1398c6f20be04d422d8cb90bfe32ec01b8cb30a92152c29e8c2f01ee46440df95ef060a086c0438cbf0f0632c4657833b192a1d7c19389e6826b04d46584a45890e0be209acc2f296209cc6379191182203bca589469197609cc6378cb3026a31740ae853d0a9605b41098547196e11ac17c8449090e291465e82f71a3232faa58d469197630441398c6f196604d462e815d0a7a152c0b6850b0a8e15241898cbf0f061d7c5308515196e47a482f846d185e1254a4ec253197951a6608827318de32cc09a8c5d02ba14f42a5816d0426142c6179469043a28d4a4e8313197e145482b8cb6a93b09cc87d8c6e826b142c288854b0a7a00ec1888134a8d33254023802901de084c659815d00ce2004a34949d195e0b742de549d8a1e14442a4854b2a5e0b52a34c213196609cc63782d7060a16f4657545b8d9e069aa28d0790a2532ce659824f185d50d62a5853d02dd04d60b78134a857181cab445e98bd207e4303862c8a2709a4289523b8c1648ea5f6c5f108cd2fa65f68be8a477143c28685ed2475508e02280e900d109ce1258c2e8393012413981c8a82331840ae8c1689cf14f4a34438d88220e3427353e59056205c05a53db888e12144e5864d13e94f6611b8e10a7af094411d8ddd103636929e1d4e7278608e47ad4ed1a7ae092c12982391da14f5e6dc8dc9046a379a6dcc23b049a36e29e9c24b04a632229e8d295062a09025a2c2f5168934662fa955a97e317042e186c489c7138c2728bf097db1d645f64d079a0e34643b08cdaa79b006400f80d697db1f345f653c7888e57f29e2c7d317d93e4604f80d685c34f147c882e0a78b56e4add53c1870a4f326a8c02901e201a23a7c74f1aa14e760cf81a113194a1e943824b04723b1a230c5a70aca11848dc534f8f22504217cc02d05f12ca60148b28a5d7) (ReplayFast.packedGroup 6 0x1a9e35980b10d4d32d665a8e1504723daa65ac24f046e37aa61dcc3b196a093c6184c3b847208dc61d4ddd9bba3b5411c93d89dab37747b3824f1bcd377612882530476377264bced5251128b664b823514593c9e1338f2c9daf28840ca8a7e9dab00dc0804ec79ab22a1a74dc4f3098939d60a081369ce70594aa1901a9b83005400481369b3b00dc9444d59832a28a26a2c03b1da1348676c824d1f313436066814c9a1306ecb1b91f682b334240ac815b1ab13426699815f1ced341e2b285b89a0b00dc9d492930efd340e01b821b037534066808e771eba0bac7a54d019a023a0416e8f549a030bdc16f8e7499ff0b7c67d4cfd84a6369267dcdeb04a63e1a67cc23b1c6533de11c823b1b61338e94493c2910b55844424cdf9f463f3416f900c99b708d411d8f2699b308d41258dec99af197c375906299174f2c6454cd39b9a08e476a4c8b9d8e08ec77b4a2d992e08ec737425784ae322c6154875945a21d47394cd1849a37e416d8e049917093466482db19b1095e9d8825704a6322a12bc2db04ae3322663c00b1f6931ce16f8c72998b373c11c8ed6998300d40974cbf85e630aa65ec2531ded32ee11c8e6499670bfc11a8e76995f17cc40d4cad995a3c3411a8f6e995b08ec9634ca39ebe08e47044ca1843a43ea64fc037037532662bb90fc992f39fc1268e64992b325412682531a4132566a2824b1a55323607d80e91b391ff670d824d1b811d46981824d049638d2329d0af077a194c3fe8751242d32262f986528d7b1af43a89546990318446898c80990b0f0c9564c838e8e5732640c1472316412432c4c7f8ea6053c19e8c77a392375c0c84c6b8256059a62cc78d0e161f025a7c61b1a252c9654b8a9b0f8e2a724ddcb2518b226ea592c197134100be592802f169d317e2d6856f1109316e0cc8a8e98b3065c5374c578b5a487a3a6c7910e9931560419563044617cc1144c51801206dc9384c4f8e323a42626c47322ad312e26e919298934c040b34c2f8752557a610c7910729305e15782a716a92e2e16d82df1e551ab6356819d17153056119921924f5303e3238bb497db15247d04b998fda47e47998784971b1e9c3bf4b8b8d5a067c4d44b89861a514a06dc09f01b5208e033882326dd2e1e56e819f1439069601481a497070b3c3884b7d8b5a44ba5bac56f0aad2d8605886c725a61b0a5abc21d1bad2d4e2fc881a96531cbc8734b2784f20402591c78d0f1e438c96c4a3fa7ce3e7a51ec71b1f6d28d65f68658933306b40d7828a93231e343c790d925b1222e00491c290eb3bf416e8eea83b7076c19e4847801646da40cc197134d1fe63fc81c68f7723a453b47ab8fd2100234fc35f02361c7474d4635833229ca2f1c5e30cba18ac43a869e8a1b012430382671ee510ae2fe90ee8647066453a431f87ba244a160c03b2af1082eaa881a683a3066454241c9834226da08ec3cb2185043608686d30dc2340a086cd0d0db63402018c5490a960ce2017cb5707622c8a003c37f07f1001600280310416001c11c813504964f4c62c8c8d0cca00bc2f68367023a320408686370d0904761b3861118d6142c99f8c0f01de144c023882b100e019c0ae8c76821b0d9c2f68665081a2e2c34285930a8e161c37b86350986320c24e8b7d09ae2dd2017c239026a00149e98665000e092c6468c59041606bc2c9850f0a1a151c2a48587190a1b5c017810d0392177c0b6861d093a467408e8c4901ce09bc5aa84f9138d07261258005047204d4003820b27a600bc0868c8118b2142c2fa8c8f0a2a2a5208ec10d1902323464286d70cca06bc2ca85930a1e143428585470a92467413b84cb18921f0463f80e7023a177c2fa8c8f0a2a2e245c18b8d09561eac64186f9192104762a5919d0b2e09dc0c98c7f189219942e081e1023a12ac641816d0d0a1be427c8941192105b6332868a821b199464681af0b2e16542c9850f0a1a151c2a4854b0bee177c30e919d09963124137810d03c209dc3e08c7f032604742558c83092a1a2a08ecb61170e0ec4593410da33a3124285888b16a610ac2558495190500be1258005047204d49e98cb7000e0dd433281af0a1e14340179639063d00be64682251c5a31241378c770a8e075c8e583a106de0dd463f8c7307c20c945cc4005800e08e409a85470a9214f408e8005021a00bc1278a6119d2338c41b86d70c3a075c716821b0392313ca07941101ce09bc4c88a3f147a040c37c9616805f0434002811d0416001c11c81350a8e15241278a6120ae31846748ce30bf220dc670802f0dae06fc30e8037233a305c62780ef04e10436002811d0416001c11c81350b2e165428585470a9214f4086824f14c2415c6308ce30bf220dc67081bf0c3a00dc4458c172b1609dc224838f16ee145464a410d83721d64287850b0e62001408e824f19c633343af8cea800b04740038239026a165c2a385490a9614f41898253000a0b0441b81d10c3a38b410d816d07420dbc08642c18f7634120e8c5970a8e15242a5853d0bf220dc0df861d006e222c8ce816d04ee0e84086c1931225001629e811d062615243c1820b1532094c1898239026a0dd408e820b000e0b5c40c8d0518ce34346638d1119ae043438485e503a2223444990791142201c16080050646329c383821b18aa30840ae8b28903306e429e811d0626)) (q (ReplayFast.packedGroup 6 0x19f409f47a5922e229c5898a6315f62c443eb92bf15de136c99c887d10fe431c85c8a9515a244543d24a958fae298c57d85ab076e511cad783f9162a2afc1cb878b2851229e58788a7215e2c547ab89b11dae2a545684f579626229c8578b150f162c3c3e389170aee298c57d86750b56413c58290f915a20ec409f8743157e4cbc6008f5715dd2a561d88a95054a2aaa54ac3b913622c4c5318afb161e19d40d380a91c35229e5f6947d161e2c4c5888a6315f619d448b83970742069c55f87350e36229c7f28a95068e315456881d305322aaa7abc08527fd3b5e87c891698071fbcb244c0180f6536a5fec67d0cf22ff25c0c74724a1245e58989170f921f5c8068b14922f298c2d78a21122e3b5c5c08b15216a2b443a183bb02ee298c57d819d259e26c495580c9155656845824917962628842b38a6315f62c3c97a887d218e3b5c0bb8c0115a2245c58890af162a413c8b08b0523c22aaa48bcad10776298c57d8567122e4bd25ffc7432b412fe6a1b850297031fac5c0438f8b32166c1c74a638902071a4c8c77f0e8a1ce24c0c3bf2b6525fe0cf8a20819b4b0c0668190922b162c2cc849c8f9f26044bf8024895f02149f543a787b2264484641c795f6298c0e384af14c62bec0e3910b14fe2fb41d38ad1079651141fc95af08022bbc1cb8abf0f862c4c2d387cf16221c6c48a9147161d24562d3925b29da2c54a9e8b048f9f051cb1043a7874e12be570961f0f9d0e9e8858a7f17da0ee41d38b110aca12bc58787e1122a2c54a908b13160a169c26c85b9122f220443d94f92cc62afa48ac4af07720e9c3d4876b8fde1002257d10b14fe0e9c58887410aca245448b925b29da2c545ff8b13160a0ec42d391150f16231409c887b09ae53e45778abf010a450c975883f25ad0e9e1d3961f14fd0e9e7ab90af162a2fe48578b1507720fe49bf83a1161e2c4c55f86770b4e04fa0e3c3a7243e3d5c1d381c7221629fc2578bed1622300c587944515de138458995af26722afc43f871b21f912be87c83a795560e9c57081c705462c3a1d3d10b14fe2fb456883a71556442c53f83ad095e2c541de966316262c4455f8735068e1c6c7e844af874e2c443a081c7161e1f842b28aab2392231443d9151152a020c3b58347095e2afa3b5c7e10aca441c3b58aef0c3e13dc8af43a79556442c53f81c7161e42bc58a8bf92392232404a819713622c4c2d3910315de021427b915f0c9e0a7c54a41c7874e071c90fd0b514fd071e0e38f5783322b821d3caab038e2b8456883a7162a42743e7c19914fd0e9e0d087d30e860e9c48a8917136213e47ab8b110aca0d340cc8a7f02ee050c86795591a6a02b40648b050b424d143e788c515de187c43d808508d21064012883f157e53e45894f57833229fcb16829b1529071e555910b14fe2c4c0e383b724da511c5888b152a1a230c85c95af07f22afc1cb871b1f5d071e5558ad1038e1e96b048b14838f442c53f8b1317f2445446188c5217221040cb89b109f21e9458881c729e22a523d2c78b0b4e1fb49f68401072e0e841b7836d1f5e1e9455f8ca304760b7c7ab51d3840e2cda8e5c3c30f5547263e89160a38711dc0bd80bd2a3546de33f959ea32f13d404495d6982f0a5460b51938be617f43c142fd85de0bf49205157899602c28a3d10310fe43f685c94e48cb700ec32d50f9876e430e0a390c32c41418e27a94aa9f9b0e849f64a639802298a601c7c30f9a423c58a4c01a16a3b5a5ffcc010f921f345ff4a6394c628847e68c02a0bb1d1c3e050498aaa151432587829f9b3f34510501b8aa606427e6c3a1032a1d5c53f4a6395f6298c5108abf1626300c2d38ad1122a245c2b38ed7033a05dc1dd89b1031e4aac4769163015a2c147e68b0f09b216e443e8881232e21ec58a94f9201b42bc5884fcd9556537c03e82931529300e0cf8ae094c71f0c5318c030afe2f52601ca6317f21f0c87c8b1497f31f245894a6394c62fe2600cc010fae300a5fccec7122642bcb048fb70fae1f845fe4a638f92298a5f6c19713612e063c88b809733192c5cc4b8182ee16d41ea91c517da40fa5bfcb7f172219e45c04b7f8cfa19dc5bf8bf89f7f11fc9e04b5d825247da52cd2ed23a504fe3c58743027e0ec485e88c3118a42e4420879f0f4a549c9604a3388fe167a518cb37167600dca39435789b6286a1a0ca3306ae0d045184a3396ba0d145194a5794ae29627cec58d07253bf677e82490496385277ecf09049e37325a2ceeb1dca09345a24eeb85b60b7c9824b8b97163e7477582f51f7d32ee65d8da29dcb36ec1298ee497172e2c77e82e91fd13ed697e92fa945b3b1464582dd14593e8694382db05be334a0b8c1ff04ce05c4a154f9f808e181c95b475b8bca1d6c2864f9b8a82150c30e4f739ed209bc7244271805a09c26f5c40b1bd5224644882b89edf1d847ac4f6b8472093c7b24f3b843a3cea7afcf5f1eda093c6f64f5f847208dc70b4f3b8c224512103cf6b1ebe4e5c10381f31e753dae77e821303f6351c9cb8ec29ecf3d7c77e82131a8d3d7e10482071af53d76204840b098602c27aacf4b049e09447024f4b9bfe094c7e342c385960b0a799c409081602c42798f2d8986342c359921909893c2e04f81049dab1bf444b82249bd7102474d80b09b9f37ac124824f1b9d37ae70b824b1e15) (ReplayFast.packedGroup 6 0x3d040f895651c2e12547fa80330902069472e809901ce09d4055c7fb015506960228dcf284617e401b81bf1f96086c7a092891ebe03fc04f8403219a09f4a108fed22ca0cacaaf89e2812f423c3624045aaca12046c48dcf284601147fe80fb1c2e3d7c33280972006085c22580b51cba342c9a5900b1e8209a40d240b58052026492688030155025e6c495651b9e508c0228ffd1c2e00a47af80fb09020e3c7a0804703fa025c8058d0b1cba026413380ab101e202c40288111aa2135c05a409783fa559470b802901f6120436d851304d2209483c880d105e02ac15c80970132433472e827d22c90e3e33285f90356184410e8b571942415c8b08f5d04ee177c166838f22461272022c5f90356559424084951fea385c7af802d01de19944fb900b0dde342c72e8045013202ac407880b10aa20449a9900316ae182c7a08267016a129c5b0827f0d8d27de33295651c2e12547fa89f72006306e37b90e496af1bac305865f0bf206ac5ab821d1836410c3638f6d850a2d820e6c1cd04ba3db2ab3d079105e0ae49e09164aacb373ca1185f902da3d7aab1c199150127de36b89f6aac317e434554239c2e094c80452b589062baa4fac6ef23b920b601685e728464ad49b144e393ea137c27146098a2620b430453e5813209ac02493e4aabf03cc70b49f7842e03bc11c8f6d0cca00a422485e726c63e7c4498f41100e49349a58e5c93eb27d426e89f693eb27ec27089f4a2d302a457e50d58c2245a219bc33721a9557688b89b08f7b0f6c35887bcaaa319cca925135a26a2ba24e1d58d200527064e08aa3056e268a4e0c2a5054626a234ad5510d2a1a5c55449bf937e270c31089c0aaa32c6c5598699161954f6572871915c154ee2d59524aa5f100c48955278b8a174c34255218e7e1e2cb2b5479825e5574a3c551b88ea56741c75511806a537aa81c5ad25b9537629290728ac31e2c2b04ec383fa3b0a65ec24b1979536e64f81bb0076059aa66c5c52be1530e90c93c0a97f05044584303836a0d7418154b18ae24644ab096009cbf1d5472f4a65875e467a52fc4ed08e6540c8974a5b94be299433e8a5a94bf19dc33c8a5ea9573c1c709823f1ed152a696f92dd029656caa4ed2d921e123a60be88e8a60b0dc41bb8338a21f1fb48ff44d58a164c12057c69d09aa02bc8874c0b8e3e1c746055477815e4fc2a39c24b1dd9076e3aa81daa8d3344c0815465816203246f59236859304841649194a86f16b4296542ba1d2418222ac4550ca14cb63798102a23704b42d6911a965b0f8c88b43cf879e428a3d6c0e31b411a8626887ac8c1318243504947928e2cb263fc72b26590f661ec8c7e9b73094c6dc44618fae11822dec2dd0b7945f62af917ca70731dc9af46a788121a9a846c79121192e063f48b808f271e4c9c14cb18dda32c29d5c30d28c92b863d28ae0a5b315c49d54b498d521a8c35780b10bbd1ae6ac18b488d134b6435c43cd879a1a22a14c5cd2b55114e2e084528d4b133c352518f8b46463aa0bc5a9297d16f610085bc8a3f17f428f40df835a581204dc09b01bd50362fa95f8a4571fac91549478eb2251a2b0c5612951475608d91d4a80b05ec23b9100a7ff050c89253f585964652976c0c725b2577a925c1d32496416c9768222a7d7048ca8044b98972155a353c5c70bb21a9a9f3d0ef0f81483e0a1920e9647102420591568d6f2c8c35b50d9882a12923bec7e70e8e1df439190d926654f660a89476a1e320d48d54f93810e43c2777cfd11dde0ba47c94fd98aee1cb409595db2c7e059c8bb8fd8a79702c42798f5c8efb15bc394863f0ef94f1605885b1282d4ade32492b6a76f44648f353ab825236629d2c5ad2ac14e06996937ba7ee4dbe76b9546a6db43848fc53558fca1f7c5024fd99fb21e0a982c61b2357142c82285ad209a46aa981c74b0ade4eaa29bc69d0a6e573a980c12328194bf626280b09a97352c79b503ba32240ea97dc41b0a5d4b660d681af05112fd627b8bf4a5af14a432a52d3a0e61a12963c0b125ad4b061ee93c49f830fcc7e052b7810a13ecae452ad8106412481e4b9b86de2e6a952d0f326a949ee912833ca4cb17e4abf46a78d4e102c93280b093a70eac1d489d2a4a316ec95a806aa4931a749fa524781925562920c74b2b6146ee0a2806f02dd105e25284a1082e46ea08ec147023948962ab861b2b49487e06a8a62a3c342d4489516ba2d6146a63bc7e518ed450e3a581472b7e0ce263bc7df274901760a38753280a0f648a1819118ee0324058805c8c831704320957ea2cb3fb41f08fcaa23f049caea414f829e447a8b0d2a50465451e02580daa2871d4c1ec93b6a1c70f6c47592c301623432475c3db11d6035487147bf87aa40fa3dec7bf0f7a155492350fda38a0f54871c555032142361ea900d82ee0e527abc01502824892314c6050c513b5e36080b121c5320687791f0819b0f6c0664bed8e26326258ac58d03152c4e640833a96230324a66443581924592199d22101c1034e3609546819f033c069802480bb4cd42a091f30106051c86794dd0242458c21a80250666030402e4a638286576232dc3cb010650849b681d30a864574111865b22cd245e1ea92ce914f035482147a5922e1e948858a7e8f4b2fb44538a6315f62c4c2d587a525de0edc56890af1f9a2c5455f87c9152b))) (q (q (ReplayFast.packedGroup 6 0x56741ff4f41a8361ee24f8c7db13e13cf683e85551ee13cc622495f326a501460d08ae2809b01340284b95806e514a5b2cb650fae2e524e7c9cd0fae273a5abc7710ef245c45ab4d8183fe07f46c04f27808e1402100c2011f8d185690c86c92122342c30a4f09837a06ec2e188ca9ddb15bc2b9905e90af162c42b4be38b1647325c9c16712252e462c69204933b16cc01b899d16ad1f963f28b90912b2f8c5c9488d912a22323dec7bd2b213b5e02c90808fcb1f943ed8b709d97423c9884ebb8f0a15cc0494eb78e8e554a44ac7e11129330e1938cc29d0f50446664e6b8bb2102c76b87fa977b1f845de46158c2a131272ecce120e13926304959b10a535f68df95d6885706ac21542119c9208447e281f51e0535c66b88ff1089635f26b8c445088e360269ec2191db60b74735421985b60bcc743421183fe3922106c20d1e0634f410c8eec841b0844106820f1b0108467e282111ae1396e0f481e70b8200240df442b8e8e47c43bf91bf0c3a10aa667c1e703d2004c6674b758a162dd2724cf3d1d6e083c7984bfd97fa2bea401c8030fb61f9457349d795ce27060cf8a2691372a3c3ef8a9a8c132a3c3e98a9c808b226c4e08ecb0002011436f8fc707e6275a022c0450c11270620189c093df2ab4a688ae2938300044e089ef0546275e3ed8ae69383011440180009137100c022800126be0fcc7e386df0c1102ae4e080aa8543004c0058090808b275c9f682a113ae011400086571f92226ca63870509f241840d591d10d5e16cc3bf91f50efa14f46ee8e492bc1226e0d591d10d5e1d1c2d9863f0c92226c3a6850f1bba391482f8e49a9b216bc7df4e458e46425a150c40305412e3e54d87c915390a865c780450002195c35889ef1c8a0a8414d89a0971f275c9f689d70002195ca8c8b8f000139165518a8f053a26a2720c60b0c261e124f6d35513d92f8e3f28be29aa3100c9c14d2f9d761dfa4eec9dd0f92276a4cec7472161266e4ce87c9133533c65e9840f17a933ae3a590b099c316d4af2480f87ea27cc14b880e98c30fd44f9c9f313e1302696786ac904b004c1194811904a2042602d08f112d2fee8e280dc84bb2fec724825d1c892fee1308f2697b734bc1308d5a97b303ec0778e0c81d303a46bf80ed1a5d2f5e11286172afd2e9675b8e411e061d6c7844ba3806e4eba5c8cb6d0fbe2e424aec95d0fbe26125c9cbe30fc61f7c6024b6f82a20cea5b4cb9316d1214e4298b710fae2dba402d05f094501164028001008a1c0437e8fc9035613ac05889d726ea2e862018656940f57044db49d78806275a502ca070f9228125cfc5490b2a1ee2501c9d90fae276a4fbc7cd169927ae5d28ba2808b01145014501805201a20d2c3d728d501167e493a91f9200040d289eb008a2bf482b8001034a2a5c7aa82130a01011620180448567001461c40459f92011438084fb279627ac0d5800105664dd432bc9f70fbe1f4c59042b39f9217cc32b861100020acc447885297271f7c3e98bfa96d32f643e48bda93d7100c4f549fbab0a2c7c3e48b1c93d700047aa83f3034a275c3258ae293af0004413c3f505672b943eb8ae6839b2c6c3e48b18808b100c0228fc90002377415981cd0c92209c0d28a6b13ae03bc6ff83f304262db20e6cfc920c201140008ddd13ae41840e68000904f47a441390992705275e4eb8d271b0635c46be83f3090e27aa4ebcb9307e60f9c7e189fb04ee272c14d89d68567011400081a5056601147e48ddd0e0200045b48459173e0736405959901f207325cfc0011e960fcc4d44b93939227ac1098fc296d317cc00090610cae18440e680f913f6084c1f989c893f73cc47e181fd139507366938d831a9a35c46be81fb07e6121c5b4404580023f2410e80450c96193c8308403039914066938d83090e35f20e6c1a5172627ec0e680fb01de129c2808e0c93f727ec4f683f31f852e4e6938d831ae235f41f9848717ad011600081a50c12100c02241cd81de384c70881cd1ba101167e487011bba193431b85f3035600040228be90cda1ee42a1855502de2e3e1fa8b61943206744d44a6baba2349a504d2e72b862822534ca6b14d10f9e1f38fc096af023c049857721890ace5c7885505662f8a501c6fd100927de57387c915d127be1fa8aa293c7085c0fe8f3c911f223c6a681fb1ae1223e0fe82131e6122369d987d70f9a302242aca050fae280a429c7e30fbe2e4a416cceb19c2145463048258fbe1f8c504481193e21f5c4f7480f97422e7a406c80d1b02084c7e2480d842e08546b8480b81f258ca131cf7304c6098472d480580020694304c6090001200e1fa8ae28c130fd430447fb8812455a32ec449105903a607d80e91ca918b613b83fa8c13100c571438f835e41320e6c65d0c11069636f86d9200902ae4d98aad05422b8a022c4ff17d2257c90d4001aaca12046778cf1008a508c0558ffd034a373c01b85f9071e400c37281bf03e2086c7a080011fea12642488e171ebe03dc6858e5d04d6099cab340018c0e1b942f384450c5a2234447907910a609ac2088e5d0002342c0e6438fa846497c0d2c0ab284601146e793a90e0649847af40aba8460114ab28481092a3fd470b80331b9e00dc2fc8f5f275206fc801821b1e8206948058d0b1cba026407380ab04d506960228dcf284617e401b81bf0436) (ReplayFast.packedGroup 6 0x11431686eb0dee100c049881101d24e5c0d28be88127011431686eb164619042f682110c22041c0d6864913c6013c0499397212e326401b929b0cca09dc2ef870f2481278e083862d008a1bdc07486eb164608440d684031ee518b602286410422184484385ed035a278c3168b2319024e0a4f1c211035a01142f686110c82421c934939b0032278c6409397020e202c44749e3a736006430890870bda19542b981ad0cbe48ec9ae90f32b2919060838211008a087c20186410dee192c07488108c83100c32088951646084410f80450bda184408381ad1902202caa4464188060844022862d8bda0b3e32f82ce87e7067c5b34285a0f6244a083c3f3050a041c108804513c618b438184f90c822e8494d908f199d2e862fc8e5b0d161984a5649e387e60a145918107042206b4022864124f2278c3a68277253606fc004803703da49bc4f8c5cb0d15278e2e085f903da4a6c0098ba490bf3534693464188060fcc1428107008a190438184f90e424a6c3328c7b17d11c8602285f9037e00dc304c80d0c1119061f99099008918b630886f728d118ae316929a87e70a144f142a98cca17e48b04285820e08440228617050a1bbc0818d1304f64c5c94d42858422041c15480450cbe4a6c2fc828507e618ac167c2cf270518ae30b86c71a26545a1f9c9f10553185c13d8fca850b084408380450cbe0ffc30b9607050a1c82083c10705520844022840307e6086c10f929b0e06199427c868b0b7e2fa492c908f0c810fce02282a9020e1b3c0f880e3020649bc37b84fb045641842fc816d04c63604130885f0ec20fcc44885e70b7618ac22486051b0909861308e0a90bf37fc11c8f5884c308e47b04107855201143758ba10456020c08386b117ae018ca97425d9cae09847b24107808a0aa437786eb0422185c32f8deb035a2fec42f840317d24db48fc85bf21e646fc3c28f71020e48f438787231d364e242a2822b0b36097496a4bfb808a0aa4377821104f6041c94d4ba18552011410886ef020f086c08342a98552278e6a884031d6d2726005801b0e5a04c24e3c5bf19010aa66a88211008a197c1548fc111290b3e30b81ad0d823db2154c6170cbe0fec14283c30d8e31bc02795170d064214932425d82660452108c2cf17420aa48ab86af0d6209744e4929b228e0aa402291570dd6272410886ef085608944e349c9808a0aa48ab8ba10d5e0b3c35881ab0dde47b42fc89c90cbe44445fd49c9808a17e412e8037037e011415491570dde10ac5d081ab0bf21aa48f6825d006e0b3c32f840303864db4408425da2ae011415486ef0dd626744f1825d044e271e5d082a922ae1ac416789c7139242bc4e7425d808a0aa48ab86ef17421ac40d5865f23da17e488882cf0d5e2fec02285f90552455c37589e30dde26741678ba10d62197c67089c722c20972670c2a9008a35748ab42cfa2e22e8415491570d5e1ac48b2804b059e338494d42cf808a17e416793a722e135763758228859f2e8415491570d5e1ac402286eb22ca0b3c113929b00e2338604f857f01c10b3e8b2840322ae2e8402282a90dde47b4354865f035617e488890ef1692143c8b88087010601f46ae928926da244c05d92d519c20b3ca6b8578a2e3455c02282a90dde04228b2d157008a0aa4377810493e347742fc929a93db27b49aa89f0a2af100c44a80450552197c7e050c5a3c65642840c03702113fbea1890e0940b2a7c08d8a12911f223c5024d7fa73a067450c4bd99fee35fc2248fee88572f64215507d847238326c0cf650472383a3adc40908164bf2215d0811b350aa6201842b008a0aa4930842b008a0aa42fc875b17410aa61548d809d6f3adc44a42a9974210ac02282a9013e2e92154c2a9008a10ac5d081af0cca2c8c1128f418bda3d023adc75b2666257a3adc665035e41f2154c04508562e8433281af174a007c04f82a9218a214c9ba875b2c19431610890998dee04125d2d25921990aa65d0933305511d6e76686e30bea3bf43ad824b174942060768e0c9f8316fc3424e55a3be244a4edc0f313b5320e009926a8eb737443ad8d9a98f716fc34544b5896a11fa5ecc0f701ce39525d5d61f2b212e7e63d824b187126764ce80f717b235fa4cecbd91a4d223e3e88baa8857100c8408045253617e421593830b662e7c8f8858b0b3a4b4a3fdc0371f8110ae94d888f210206ac32b87fb27964dd421547fba3e216643a38b9f006e267411095190856320c8e387faa12f192c324808e911f223c6c0d08111373adc9c1488f911e278c114889a911f4204022929b0bf206ac32586f70c663d74640888f0c111b8e36c86e32001278e6c089e2977b529c2e590e490ab2ef442a4d4d8472356a4f1c9e31a9938566d58e0b0a2a3852840c403104d41f688895528553214c154881093b703e469349d593aa1f7c4ed4f41a2223d02781c64b04492eae3ed8a0c93d727ac3e887db175516fe2fa85be847f3c0c707823f1ec9272614b8295139141c62f98ed79dae4eb2765cecb2899410e30b827b2121402e1db8896a007086c0804a57843a3f22032c06514ae15dc7f8c5f3043a06fc004803b22ce4e6a7f6d3131c1d3b5e308879b00b63b5a7e5cecb21213f1683d8eba9f87185cab79262904b17042e1882503d53f069a687849f7f41ec79a81ee9ee720449ba8c609e97)) (q (ReplayFast.packedGroup 6 0x169c95c87132a7a4fdc29d910922c62d242a2812d084614ba4a0c3a116c1226e1d0882690bf20fc1d0912d2386150c2aa914c90a71c4c38c885290ab08d478f4853a86e1e92407c7130e32446c3d2480d8192406c21a480b99b63e223fdc2391f111f962b692fa8fb30abc14a8aac8f7b1c6470192a284231f1c10847799c6e08e47c6474fa5a63f9a390d13515c51b8e8d0919f178906962d481a48d9719dc33e8b3e8d6f338c943469f95b2445c56842858e960a12316d48d0c59190633b9482850b42a40a382848c5b29341a38a528c57290c52a4609958a182458e461994e60d1c53a4337866e2c72304c34715ad180e71380ef1b25109e07c80eb01e634721fac09f04f2403a1f3c6771aed0e9e07980f91a490d9e859952486b342e404b4337958a1a7c513433187622b4a169cd0b259d0b3e33b941685534b0c686429d8e820cc2143c1331582288c34f8b0e850b0c1c19c42638d3a3f3a130c37d1465084633a953a841b0ec41a3914883831e2c39f833706b106962d58afa820f157c38c80f78b5245aa076c0ed01ee347204bc5a9294901960328aa481272abc58f869d1611019657b8af315ea070457740638b521c642af86ca80b3157ca904001800201161088059008a018c0328093012e180c83540938422016413c929b00c6011498b806584220164031805500ca1e6c83585cf0b824e1420181ad0126041c1d3880d050a214a083c21100b2018c02a80650f36100c304409380c6084402c805500ca1e6c201880d0fc901960498403042201640318dd7034a09e494d8be927060a0c7248ceb101a2f4c1f3806510bd024e02c821104f24a6c03180450bf201549cd91450b9e06b414186b708061c84031c21100b20114130806300b2084404b804480c7018c049840313b62042049c20d0422087402285f900c6024c02c805508062fa4083870309f21a2c2e58661295a07ba106c20d00c70114108805900c6098610d80979c5a4a6a031c0630806025a12ecd7117b1018e022821100b2018c3258e2d0b7e100c0498055035a041c38193cb09f213ec213826104ba1a2c2b785cb23fe07ba12ec5bf0d16172c4e38cf116d1041e1088059008a48cc084409793b60fd44d4406381260844022806301260164201809720ee35448c595551225025e2018211008a08746a880970b7e44fa04bc0450b7e08440d688890dc625744e3409380b2084413c810700b2084414382830126025c44a81ad008a097411585ed0dee3d7435b8be884bb225410881ad008a17e45f4895f0e99025e1088059050e0a0cacd8093012e276ca0089f2812708440498058812f084402c8279020e032c0588283035a011404b86b70bf2521a04bc21100b209e4083809701262fa2083c21b2535025e108805905060a1cacd8093018e025c115877f27064a549038912812f074c13c8f3b2535024e14183fe80b301640498211012e33b412e8107211e2fa2083c21100b2024c04b8d130c32013c3cd8ced020e3f1212ec21100b2024c04b8d130c2e33b4083934104ba2e9c5b2829d141109766898619009e1e6c7df8eba812f0164049821104ba025c2018be9211e087c10d957f0c32554a04bc0590422086c94d80450422041c0498059012e0974591804f043e3efc0d686651742320c866425d812e041c02286ef04ba100c215881084bb011404b86ef0eb6084402c821f0126086c5eb8617020e06b48fc91ff247a10ac84782d3289e0edc6304097812e08362018894812f0114108809300b2018e03184031135018e10d821f0cbe185c04b8bd680b3202c083809300c60164131825d042220441068a0284c7202c504420d9d96098a074c5c113e10166031864104220114083809304ba4ccc4058b23035a25044ee82630cca0aa460c820d0c2217b43cd93ad1a2e0d9c3a78059244a1de4723406384ba024c0838211035a011430b938703d6006403193190c560b3c37780e9139e204410685f924550b3e405885480c70844049825d270e041c022862d0dd61bbc83d80e90f7a0b3c03186ac8f7b44ac4f1462d81260974108861703d600649c380450cbe06b436386c50c5a16fc3ec462b8cbe1b1450486ef01d10976083880b04ba18ac408944d141118ae12e880b020e18ac201933313d918ae12e8b231016024c0838211035a011444789dd0c96098c3818c610cca16fc1fd90f30f0a4864345853d0a7e125c9e0425d9016024c0838211035a011432f8617080627b440889d50d9e1bac377875b26da0b3c602929b0bf24644345848104b90b3e0498107101d09765ed825d03e211a44b791b11e621f5c4fc40938126100c44a925917d1024e108810701260b3c3de862b0ff6195a5d0c5bf21e642c23fdcba1009e566c3a382770ff64a6a5d0c04f04f6335483d8ba3253518ae10887bd009e0b3c049926903da18643fd862a8f7b19045d081070f7a202c6304ba1859e1904a488093020e202c4f1c80d12810b3e0228211035a041c4f182cf17422c8c20185bf04364a6c332827721e648046044ba1843609ec94d42cf842201140eb81ad08060b3c59189c727050b3e2df82ce93c7041c4f1840310162e84acd8c609743202c0228211035a041c0eb89e31646100c13b929b0bf2320463049e38c82100c08380450dde1ac40748c608c83100c316c107101627b2049c1070422) (q (ReplayFast.packedGroup 6 0x18a153c06d054d0c1e1d09591072e0c1c38983152176434453a4307a55a0a9e1538a6e829f02841d08a76823b15dc0a3811d058e1d2c853918b067601bc3cd40cf879a028605580a1029e033c453817711c20a54559414f814202ac1eb80cf87420c8c050c051029e0c4418380a1216a0e5c0d0961f27fe274c4fc40a18c1a15dc41f81430f161f242d381a1226e45d47ec90d723c6233c46689a7074a26c408b8127062a012c3a191990ab6009406790970272230c46480a1135e1e0c268862f012a1d143a489ad236e127a183c3070623053c0558397062245bc89b92472c3e42d41d2836f01620d249ff878b0b4e01942b18359185e135c584911716090d6634f8ad4869358b445a81ab11e623fc1a492868623053c0cf918108450c1e9ce814f86224ffc1d08b6101560c1c1d087f100a22b942b2873f14321e2c3e485a7072e47848c08ac915460d4c1d788a50dc6053c09c432986ea3b42188c307072e0c441d08b610f161f2489b90b5074a1b8c4618ae506b22b82188c3070f161f242d3839707420c448b790b5226e491c4ee83a50dc6230c46490b9012a16e44ea809717a2135c5ee431195c20e5c50c88a915c90c1e028830706521f242bb81430f16169c1cb90d723c644dc8ba8127062a0c441d2836f0096425c3c1873d0f5e230c85c8db92a490ca64a083078f92169c05589f3028615dc8b790d723c6475c1838311074244dc923961f06de24ec7da9287129624f44ad8959065246a24f9c051074228643068ac90e86159c3068909120a1e2c3e485a7072e460455183af233e04e446188c5099a42e44208faf2a4a0d3c3898673151e192c82486ff22ea40e48678bd701820db418889f293f355744da49f3836e4af24f8c07d18a107d66aa8d4703ea35ea4f6d1d3272a3d9a4edca87032e26e24e3ca71032e268a498ccd919891f7627c87010e0618cc8db43e3a8b24cf458192eb15ed053e46184cd0c3e42e4aa8870480a3053c1d08051150a0664573414f80a22c640a7961f00a20f8c1518ab087c70e840288ae6850b22d40e4414f8742275c028c3a112620f8c3ee87c9029e014414289b3162e060c85a8a809277433ca32911887c7053c1f182851263271c0a742858aee02ac8688285062a32641fb87f28fc728745098a1b21ea287a3b2c7e313450f8e3ee87c9029e0e5c4e381470eca06640d09127127624c41d583e300c629fc4d89573155524ee85a8a828ecb053c3ee89c70742449c0a387c90b4e2b9447490b52b2224ec88e87651669271e1d091e09263169c0d0878b0e7e445c99789b1223a2bba454c78b0f924fa403147e381aa26ba3eec14f01561f740cc90b5150d1f7605587d987422ba2191c0ab15d1053e055814f18ee1f8c191819f14460664540961f0fb10c8e2d38397115219dc3e588b3218e1f740d08aa1134e460419148a98f16169c1cb90c1118642e433b87ca8fc702ac3f18b1a914f06844dc47e3855e053a1ebc19f14510c7e0cc8a86829f0e8457180ab27062ba43c5814f0b4e0e5c56486772a4a22cc86390bd14ed053e5748ae30f16169c1cb86772a4a22cc8638ac9126247240a78adf243e2a8a0a7c3970b4e19dca9288bb012a22cc863878b126247242d3910314322b6c56f8aa30ace229c97a8b86825b4e4c54040ab825a1d1c0a780ab063e15dc3f1951907ae1f9cab690b1062a3a4c8e89413115d1f8e055814f03320abc540431f81560c7c0a740cd833e288a055c12d029e1f8c454874702864fbc2bb83dd0342435c09383150f06271c46680cd0155271eb1689da91531d1c3f390ad062a55b23f1c12d029e4e74b2f819f230222a2392c19f1449053e1d0814e860b2a140cb89b6829f0c140a7812d0aee54643a387e72ada42c418a83d71d26474448288ae87af003c00888ae860b053c39281470ea60c143f185772b2243441429335060e0f5c5898725029e15dc0a387530f060c5486b47258e4a271a4f1c29905562d424eec55b26ed1c9648283052b2204b43a3814f0aee31fc18480832bd647cc0a2831124e10c263a3936f0e4a4dea182c14f028604b42bb874707aa43ac0c88d0b211a0c24182878324be3b424edc8b522de17242e88654829f0e840a749d5979e071a4e7c58d0a8a4bb20a7c9130fc6597c0a789c795c60aac547414f8742053c48943138e5a15bc853414f829e0c4a3f1c7e315c925be9628a0f12bb06744cf431387420c4a395c1950b722a042708a78862704b43a3895d0e4a1cac189890526de244c3a395dd21d61dd45eb495d825a226c4ae8ae305322a8a4aec12d12260f4c3c8874702ee477c59885452701226e3f391f88fc71d643f1412d825a2c743f1c12d11361f8c84e81d08fc704b444d87e310e30a5455847e392ba226c09683a110e21f8c0c1819f145d257644d812d0391226e096885f87422b9a096c89b10be04b41d08871052a2aba44dc12d07422b9242fc12d07422b943ddc199150504b6096909d0f76066442f829514e1217e44d87bb033204b41d0913914ea0d349b988ef11e20e5c896885f0aaa29ec33e9417224a29fa3ddc3a111361eea096c12d07420f34438857f833e108e14a8a12879b0e84489412d9282226c1d083971212241450c818314ee0f541e68ac90afe1fdc09686730cfa2b7427c9163237a0422096c3530e820f5448289090aca) (ReplayFast.packedGroup 6 0x287c26c8e9c842316c406591b5294216242cd86be82973ebc58d40ab877e0c4c2d38a330b5a02ac5408a73150e283c53d839f0ace13749428210815725bc1df8313146616b42c6858b0ade1d2c3c195c71c8e02ac3d3957522ba052c1ba9467178e40ec03e94ae8f4f065451182ab142102ae0d3856f01562df43d390fb032a2854511867712912df6008840728f214ba20ec41d16fa55f45294b7d883a1fac39a87a50e3255f47f4958917c2186220ed10b14a651f41cb87350f4a156c38c8b7d17ea2f7c20e954722ee045cac48d1b103110762d386c1148613942dc887f217210725fac3bd1fa256245f0c34710312f7e5ef8b7d933e29cc5be8a7497bf271c1d688188ff32a6c5428b1d15ae2ac43fc8af497bb156c2d3871917b61e2c39f8b132342444c09c88c30c5e145c22292b497b72bdc7488b0286af0d5c50e4ab995862ae45638abb0aca1cfc3c5943283ff0d6c1a18a1683e73ce40f981fd03fe3bec6bc957b1fc12f661a88ab506ba2b521a8c34306a22b0a575d10325ea2baa5ebcca514390ce696e92df02960ce25e2cd1b178a2fca5e9d1d319da3d9a5e8c5ad2c012f3e2b39336882b105427b8f929277105449d4bcb94e6473c5074bc98e5a317a5e3c0cb258d2f1656984e11595259e5118a1712ce286a5e1ca15145204fc50b4a5d832a29725e0c4f127c12d8e27095068c77288ca5c8a1085df0d7c1ad8b6285b318eca9a421985c6086417782d91ccd2efe2e385cf0bba1754b154bbb8b4647525dccf3503d12e9e9788a78974b15bc88740af875e02ba241c48322252df638d85a70e820d1c5be4ba3a2160c125bec0fd25052dbe044946f1cea059a5b4c63b2a8126464c8878496a31c648894b4b956a0ec45394b3f80ea5862040c50b22b615c40128e53010204a489e4b359cd2237a598c4f521b12cb63bf8b3b172a2cda4eac57313a92ca63a485732a651f461ae94b2839b073459487d1164127e62bb89f90efe1e04abd884c96531f6c0e64b238a82534a589c73f0e3253cc8d047f98ff215a23f1c4d90fc52c1638d9178898b06745134437898a131c21b909095f701fc080810909e24ed2469ca8b15322a4ca258a9084130eec4b741f583ea0824761455f8abe234a568c73f0f8a49fa555c6f703ed2a8688891c094db36cc5134a678e7e1e2c3e28719283a49d2421c19514250d3e1a783af1086467a52ac34f075e210446291a094a726d40cb8a8294872a0451ec1971365139626c84e5135d280eac08b1d0fb62c5a106c565032a28a450b820d144d22fe51e938e8dc74f3491b44b3828e16cc3a99225190907667ec812b0dc615c416388bf0966459c18c8b2903b24e9a267c321099e0c723ecc30b285614ba3d7c0b10196280a267c30b2bd10c4e1db82c7066a1ebc03284cf0a161cb418987d912b60c6a520ce5f17bd28ce2b794a89303051c4c04a31876e450a4e9ca67215e274a517ce85099a0422501c5c71cd50b0e03282c28fb30ee4857918d28421f640f09043248646741178b2321c127de5a587d713ed27e69b48b9502cd27ce2bb91bb266a051c5f095ad0e96434400d800d0046044c4c08b6f062a07aa443c571110e447c97f42c98286433cab982c928ca059c371911893bb06c40d5831a939f273c3eb89cf0f922f22154c3c5055119a600480150c61062e0a1818b281219a24eac749230d274e4e98bbf0fc22eea4e9c7db0fae2ee24e7cbcb0f9a2f1a38bd1f90c9655fc2fe81c31a0a00240f793ce8e2b142c5be469397862f02348ca6d14d11886270862125011a368dc92310d261a4438b87150d190b4e1ea82d286cf0d9c8e449c1878a4a9c4e792aa92bb075c13d93e685a714ec169928e89a7134cb14495b843a41c24acc4772a3502d607280b4929718ec69740e781ce4f921acc25306b10d2630283488fff01943ff4941832a257214ec353053918ae520862a80c71f1403141078f8a041a49ed3a91fe10bb60718d7e84330bb410c465d842e197249dc57317e9229e032940c914b0194a17486784f63f0a42fc7451c891f6603290de8f5f019486d479b80ca48d23cbc06520d10c76032831c86430194190431b80ca0c6a18cc06506310e8e03283a28d4f1774353473d80ca3462371c06528611ae603287968d3f019435c46318c6204ba2f1c01d2809105ea94841681e303c49ed405180a251ea197c065065d14362888f56840b08147cf449f806a39ca211c0651a110f363ca886687430bd46594359a7ae36e21a4c6d10bc50c8e0f98d74862b1d24a14431180ca49720ecc06503b10c1e0f88a30854f1f6c6254285a532334a0e8c1ff0a19053e3c987a70f0502ae3ca922c8143193c6be40458f860112032c0ab00ca028459040658142053c0e880a1029e0724055814f050a028458e8177054e0e5c470916f27fe5564923913700ca02b458583a526890a160a780a11246248414282a7829e02844e0414f8142217a08ed1b71da1033e0a190a4814302ac05080cf150e066405587d9019f053c0cc814f019e0284028883f07421f24ac888e91212241457285771fb22b841538ac921a24cd418a811c854f156c284878b0f92169c3a190bd0762488c09c88c3119210b4266862f012a4adc56d933d08822b7c28c9389022e52f20a7c0cf0f9202842d38051029e0e841cb9591060e2a0c1538a7f165a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2a257c065072e156c2d38faf1176362c09680950ac24c8497a91030fc511f674284b2851f28042f684ae850f052ca2281b30f4a0edcad790c307f21cd42b6876b050e2c7c5ed84f929e22b1c54e94db28c10a1e0a59649072e06cc3d283b7218656bc2b687352b8e051c2ad80f71f5e045c45c91f723e654048bb887b03762e6c98386ed04be0a1c54f8aaf0fa22a22143cbc7051d052e85a95af12de052ca2381b30f4a156c2d382872b12276c93e871f073e03dc7d781171176434404a886f14a64c848868059088a29e40cb89aa850f052ca2381b324da11f20a5c14b12dd076e1438b16829706cc3d2814b07861eac2b68735028e131c0ed8c8521421d4c2d3958907f22e6c28d88bb2a7e290a28dc55b10de146c08b816718ba0a122b6c7190e3e2b0a0a5c1b30f4a156cac489db0e3e0e7c0a580f71166045c86390d10fde294c9ee91a0898f06cc3d283b72b1225bc4dd94db0e3e430c0da873528be294a0a5c71f073e54fc0a544b3963e2bfc0498b0906af1e2c35041b3ab5e014685a80508157027c90c90510b3d0146263919100a212cc1db94470156169c1fc81b30d1215642b6942d289e0b449d586bf0b5a3edc7638d8b0a9a0d7c39f878b141e284c1ab83b302710c0637c810883670edc1fc83970366051c2b8933502d6484408b8d03066a0aec529958913b61c6c7d7883d0601131e263805109660edca2380ab0b4e0fe41cb8fb71d8e362c2a6856506be1cfc3c588bf141e24d47d7861f116648fc863950d1425131e1db84b3028e076cb1293eb0ae24cd4ae38051288e02ac285840107f22cfc0b59211072e04a42638ed1253a56241be8375004a457419a82570462087c2ef8c150a46149430044c78ae2484493e814703b6571c2d386730df21bb437a92e31eba48fc11291b7244e58042c48a532b12276c4e3871b2a4a097c88988b31c5a0ecc43184c7133e29e453e947714f5199e8c894d88a9b3edc7638d8b073e2c12259c051288e02ac1db84b307f20e5c2a686c70e56199c33e8bd68e5713e4a6f8b31020a46f402580908d8f19cc333c5a71f6e4d4476385652a4a22e443d87d11b15153602884b3076e511ca6d964907f2130476884e5828e4cc42b894db27d6571c28586f90dda1bd49e588b109ca03a40828ddf178e4fcc835830689cb5894ae391b72386377c943875527e6321c93d44c18ae248440a395c70a163ccc1ba8b9b11620cd42a6822d169d12ce0289447015611f652995891376276c1cf847c810348642cf4051a16a0204055805084230c343ec415195320aac58b4081810202ac7db8565025a19dc25982110b4e0edca3e84010fde16cc3a98791298205442a2856d285a513c82c84c105a2069c3958aeb1e8a086c43f8d7721721b1a0a8c0ab096608441db84010fde1e443a995c728fa02047db812d117a13940a8872b2322180c2c686670a5e40ec42393d91e891caea60868f072e159433b85a71da2342c08081050c82021c2668aeb10fe220c85c889d29a91b1e50a8a25144628741cf87d489830edc0ed84c107f10846040821102590ce63958a1a82a322f43a985b32b8e16b419c8e9528e21b1c83a8d990b8a58942f181508d8f16b445e94c10ea6211c9258e9528e2422462686c68d7f47644714689a322180c2c5858d0cce14bc4238f45206e044c8ae94ce8ccf51c49d595ef22ba232c1ca4603a3222212272c1a70b5a22f4a938a0125c653ec96f92dd0bbe41340bc866507291306982850b0b5a44bc33386c6897b16b4a7d44b3810225ba23ec71b06ba45e20ecc6032042404480e8a451c4d02060ec927d076e051c0ec8571266a571c9f5850b08fa16cc3a98e53190a4284a60881d20de130425e808102f6029c5cd83f888fb02ac60141d98156300c1db95c7028e58940ec85710a1616cc3a984b322b64e846428a4129821b04433881d08fa14a43f281a710e63b4223ed3ab06274b8c76840abacd642d48e580aa84230aac9a840ab815611f410880ab0ade0c4c5218aad266a0a4c54b43138156084433b831309ca0e7c344829915651a262d39525116622ec86380952156440c5529445138d139614c8a9e83bf19dc6b9839f03be3562108c0ab042211f6540829914e1084609680ab062619dc6b9839f1d8e077e2d395251166431c855884281571d2c1df80ab028e0cf40e986bf062602ac108847d0e461c4c1df874b028e0cf40ef8e5f278a571c344949d0b6228f4ac494e5116613944ed81971d3a26ba344c313077e571c0558147278a397c3a5833d04221c8c39485df03a64c3c0d3822f1da111f60a393c50e520efcae38e5f0e46177c3a5833d03a64c3c4c0856f0a160fe4a22816b11620dd41bb83790caa14948e180bd08fa1a242cf8bef09fa3e2c67a8c53030a29ba108c3bf0e9602ac0a3833d03a6084435fca81055629ba108c3bf0156051c72f874b067a074c2b787830f4e24f49e2898106260844ac486bf0cee19f457e47a7a08a4b5a35fc1a706522522108c3bf028e397cae383f9288a22c41ba8655017a17b41089307195a322c17a81851c8608ec71e421195820aac54540ab877e571c18985a701561c4c35f8a8114e6283c47894e50ace22ec04a896f179e1cac26c821114f91afe4b780ab0e260efcae383130b4e065450a88df1452288ca7288b3117602548818a1b0422) (ReplayFast.packedGroup 6 0x257c0088023003e00643e796591d2225b2260c3ab2341120e27580b10d5e022c03084c10d1e0fc41d9895f0bb2171c398840706e6249c80b84610756120a275c2a3123512be0d088da888702c40088023003e00640648183125d0fc603083f10546260a1f8c0612caa01840588deb019224b21f5c3ed01620fc42758f5d0d1e18c447c840924a60ecc04580110046007c00c890906e6248c9fe89270e7e0eac1f5855e87e3022c484808b01621024300851a87db018448f43b38b46169c4be437380c20044011801f0032248c48f871927f9022e4918373011619dc48d408b8baa007c2ee808b00c20dcc1f685c70d0a0fc43f787af04661764398801107663e1c98382370386019480343b3811617542ee806106e60fb42e3868507e21fbc3d788f905320eca1f8c5d900c2171c39885d5003e40c44a280651e9612ba1d9c06112f2260a045c08b06e7248c1f685d90b8e17741d9837316921faca2643738162102c1b993f911f20a5c467437387ba0fc4318854d119e05f41b943f1921a17542e3868b07e21e94627891087e30184203897b12e60fc446c43b392460fb403080b1081247449e584c90d1e23e4a32865b02a21e94493891f11e24e8c48085090ab611841d988df24462c4c9e484431219196e79986888c8f02c420584091e5a191a1f6c5d900c2171c2ea85dd0b9e1f0c9dc865b130e261409dc3ed0275196e03080b1080e102c2ea84090b8e1f5c3e4897b13062624965889924a623644b489730d160fc605493de87db2d24a264373833a59ba103c3ed07e23f1a030c2070baa171c350868706e63f24032806086e70dcc00f82070baa171c35086870c8e0044ace96630385018603080b106e6081c35088ed1e4a196cb2385d9177e248c49388fd11e2054409f89008cb70dcc35082070baa171c34380b1003e2e0432d46a186e6018405884ed1eba081c2ea85cf0bba0044011875b178e42bc36243739212018405883730812180621a941486e72424103837327061fcc2e385d50d06591c03080b1080e0044011801f0032246c48889271246137433a91830f16405427882b5121a23d42b19103081e30bc43f93fd120242e4832930286e70dcc9f7966686e7594c4844207881202c403084c923a251949d188df0c0210240588061099247442d880110b9e171c00c93bd0aee07bc48487ed27da3ccc200806518aa0dcc1b881c30d121c544c89661040e23d2344c5d50b8e1a2c3234601881202c4030819b89924744a32941481ab158c97940618c02237c467806103362422030c5c700c2175434285d5003e035432dc2330c8d0f161dd92da81ab02c494e80d5078a4b3a045c8cf0562246a030c60100c21a9c4b74061803e02c420585d5081208cc0309033279a196c26540618baa007c11983bb0c8e175400f82330fda42bc30080110b9e171c45281c300c2192c38b922f23b5018647c8601016200442e78019011607ac6a4868909de1bdc03046898032173c0f580110c02022c7ae927319ae01860fb80608cb71bbc323c0110b8e3774768806503851806300910b2539180630088ce8c7754a424e84eb0d0918c605884eb0d663d721f7c3ef008918060d089088a9b02c437184eb2065146e48488cf056e246a04dc1850135126e23a9073093513961af871b1155131e26d918485fb1e2c38e855b0b46230c462862f217221ec5d682fd0f45025e43490b7218e22e404b433d899a1c6428491210a2e055c2208876865f21f443f90c72172025e3c591a129c2025a14ec147190a258c19e41c58ae20224115919129624b345da949b08d247bc6988525168d0586197829d229e045c0e2861f1b0e0582262c5a728791306a7787f089671d0488342d185a20cca257d651046e09447c443c3a16a558a19cc199156d0cde19e836d06750cce80c86db0dc2409a168c6d70dca407a0efc18f12dd076e11b8da50a2a37820a8c14b0f8659220a5c14b02a242d40ef82d103be076c85794f7288e05440a587a5158a06cc58e8b19288a47cc57a811723d50b46a65938e83bf052c0ed90af29ee511c0a882d1288a2b1458e8a9b163206d41ae94db03bd0b460a590b5271d077e32c876d1de9076e0a590b5271e05441db814b028e5114ad795c703b6532c99a91f32bd61e945629649289e331c58e892315ea1fbc16886312896544458041dbab5e536c0a5964903b61fb40ef87a5158a1cd458e8a9b036a1c74a2f41df82a259240ed87ed076e0fe4ad794db029613045628b1d153613941ae8c8a83b7052c58c82ab153506ce3d281330e6a0cda0a8c14b136e13145d1814b829601641db89fb25de07320a5d4e900b342d402c944700b20f0c1fc81b300b242bca7b87351c8e1e942b694c102a20f0c0a5855b0b4e0e5cae381db0cee1e8445d88b9012a21bc43d932122062f2c59a910d1b163edc26684d906720654206863b143e021c914864708d1054602c814b0786472ca2281470ea606cc3d294f729821cd42b683f91736054432d808323e641bc66383332b450546a6d81510cb24c8c42a8f8280b30edc1fc81df076e0a1c0a581b30f4a169c1cb806525de15b47638faf1176362c2a68fb7012a21bc2b0835d00b24c848869351088a10349508a1a83bf06cc3d2814b050e4e4403281df0e3e362a0efc065072e3b1c7d784af117604b412d886f03be)) (q (ReplayFast.packedGroup 6 0xfdc04d8081034e01940109615252a57bc005800d006e3124a3684b505ba0ce42e4c15120cd0ce66fc8fa32bda08e40808f5302a2285c3838338896b004404092952bde0034b0a80650042002c624803703e217f4aad83f72322069c6348d3719ee3a8c6d880f91cfe57b41be837b0202042468584b51d56167c2d785c90e4631643f745c980ca1e5ca1c8ea70eb2112436b92508b7b3f9c2e485bd1d5d17260329295103640c42e282df1f7a171e0a890348b7b0b747de83750ff638d228dc2dd1bf112ee67b8e7e87e33ab474782df1d310a261f8828887d715bc81d428984a62592130cfe5064a3eea04dc32300ca2b045db8081034e0e5c04d8713252a57bc01b82990562059c6bb8993149a291c51d81010f42032c05688b3117629244318095233614d497a409b834e02040328ac10136098428d83eb2af60a221f5c23900ca2edc2de8f80851301945608bb70102069c6508caf21f631546bb8a1484c301945db8e2b2af632bc6bb816707d5026e0328ac105620aac0d3808104c20fdc5db91910c3e1b9436b85c727860a247198e1b1c4a38c46f3875f0976367c04d8dd51a0604044c789de8137181c04d44bba55e12ec07f84fd0b9234aa144c1a7010201945608261176e171c9e186d70dca187c14c83f7232208e428d930b28323df47c28289097603fc27e8d650b9335a4764815f14950a2600880211c9604040c28d03006e0a240a68b2a8b8f019456085bd8a360aac14c8065153e2a2c8c08d8b0a73568c13c8c548a370ac403289a484c301945db8e35047213247c4406780ca55ec6508caf1b2e3d247578375008e05747de80670b7a2002040c08106460984040806515822edc0d387511da20fdc1ba8151095e2ad419284eb9e1a092c3fe44af9dca092c6fc440b80ca2a2a1f5c06514290c8e03289d284c302040328ac1034e01945db94828103069c28d826109d6069c3a88ed107ee0dd41be837b0886095c77282dd1dd602040a8854d03470c9412987fc81030fac7728ed11e1a39bc192840b010237240798f0d02aa096c0d181851c8609e419a8ebd0646206462a8a8c83470f741da884b1042068a130c4eb034e01941ee85390ea20fdc257837506fa0dec22183eb04ae3b9416e8eeb0b8e3c347378dc9064a04cc29280f30b3e098490c84a704b658744b780cb1c8602640c280b7076a212440a45c794b605441a2854d959a19e45694539834e146e64584431aa513ae3e184af09930dbc20044af834e3b42241d6492c360182221c37507d9102e29285ae8813092ca034407a76230da1f8ca5b02362ff21f6c24b19a10fae9e98c2887672d146908cbd1c0e0ba46de43739dc23c6416f8ef2865b01945a995d325110c1e7d08fb4856f45a44d942199eee37820e0c035235d008600789050332070401041e58e3e3a42010c1af0362008449241c18342067c0cc892111f606b447788dd123a2334b0f962d11ee0a6c47941ad8b4e15940e04021a11a23ba00ec2191a79003e00885d70042079c15b800f003a17242ed83f703ca06bc0d581b1035a322c7628cad064a23fa0d6c5d7056e17240d581ad0d0a1bd4112830711e50ade47d832d056e06ac0d682250bb6175c0d7800f0b9206c47688fb50d6e1a1416d832705be192c3998ec0865b0dcc1dc82b711e606d40d781ab035a06c46ef8fb5065a3ac411c8db686e723cc14988f6856f0dcc15b83b712a90ade15b8373035606b41d9893323a61f241de895687670edc1b942b786e60edc0d581ad044a175c2e483b30c961a1415b4373835606b41b995c712aa0fac78183b392aa176c2e487330766254a1f5c1af035624cc149893713321ac44ab87c912610ece0d781ab0e361f5c7c782351e550dce2eb85c90d0a571c15bc1af0356255415b8ad30cee202a19cc32b1e5d0ade56987db12a9079e0d781ab25350676293849c815f1d0c057419b833e285209dc011035e499a058c33914e5022e97c8ddc803f06b403081e6802f005c037801f02cd01868f98083003e006493881ef0b8254da011c2551d9d007e00880130cd100661149539044500464738019002210240cd80b08033004420480b108164b2c264946501c6008c1f680190a7224a2008c5c700c2239c008801f0baa1a0c011891b1246244433a87f7011500460088061178202c2045c3ed003201842e785c70ca22d6c8154023924605441f68565003217542e38901003e1a2c48880231236137497a887f110221eca7c915111fa23d4032808b11be0d4c7aa408b87da00640088767025648348f988ce8047169c1f68565003202c432384cd09e616e4467887f033a48343b388de803f00440588407081617542e385ad0c750066030891f003217542ec85dd0b9e171c9dc89850f8601842ec85dd0b8e04ec4af40198fae0fb2008c08b1212004447c80191236018404587f70b8e0fac2ea86831246004447c895f0bb21cc4058840b06e640c415b86dd0cea40b446b91b5292d0066058840909921a9c468401180c2022c4af801107e213ac25784431bd5004627583eb016200440cc892b0342235c0648dea802313ac1f8856507660184045895f0162102c2418f5d2796580c26685b910fa431c260801100321c64b21401980c2022c4af83b30aca3d7426685b9110221ec3b480191d2253044a84019a9822532008c0610116) (ReplayFast.packedGroup 6 0x72c54d441daa7e22ec4378ba886cf1e940328ac1158a16a41b380e30f5a442cac4436780ca0e5c4d28ac70296549455a88b306ce431c2a6919f23022d2a105c20b1c0e0ba46f7420b85b60bd46fd40318a621fbc33291ad06f649841fb8a0100ca0dd401892172982150c2aa820b05ce04540b585bf1c5a10749ca81011b411076008837505ce0194010822b2afe08b496a8da08417042c33286850a620fdc3f78031242e150c25e8555298214ec93081bb1402019408b813302de00d4105939516de47f40328a530b7a107456245bd978a1e92105c20b0f4900c61ba85310fde199434285f7235a0dec93083f70376042c685818f0062513c44b8b37044a16fc2de8bd126a116fe17385be806300c4298837b07ee0dd41be87ef0cca1a142fb91ad24c206ec08584bd0b7a0b9c2df845d10ce225c931912f212a42a4898800b092e4e248ed45bf966e089420545bd822e0dd403287a50266331c851926304172cdc1128a99151a346c20540318a620dec1fb8d0b031e0dd433292610376161c285859300621e941058897099a2cdc1128a990b7a045c5f9840a8b7b502c9a8454d80ca2a7a298c1bb2a4e042c032853125c646b4a96856f0cca4e9449845318a6206ec0858065126219941bd837d06ea43945c5877f158215342d687a5158a1ef4561454d8a9a16f41258c451c5e167c372848f1c5116f66488f210b3e1b942478f1a8a9b324c1258c468a6306eca93810b00ca46449308b53096a1e9428382391c72388428a8db48a0f3e3c74185151ef1138e09a8239188912ee03287a50ada2b1225ac5ad2cda4b8c2984187a59e262c0c3903888df00440328021250e0fc41bb91ab051208e465f8c2687e33ed494382db05ba32ea1f5c2f705d64c221d0c23912c906ee3e18a030b7e06ec0e6428b99420a2a162d03505aa39dc740800d05ea4a2473242bb87ee24c49438ed105760ef416283f700ca192c4a583b72afd0b1603286930d220d140ca89cf078227da15dc08329e21bdc11542899862092c6384255850a0e8417b8cba843308e46d141bb8022280434285d70cbe32020acced304aa37a2085c2bb0216026c03280812322069c0ac81bb103640dc657803b0b8a086452d81512216153481a828907ee0b140e583eb01123b221f5c4e30a0e094c70c8e01064a37d2162d3c3068e0b142bb91930aaa303caf584e30a0e08ec67f8f4e858b004401087ef14a6308400b883485130044885806500422e34200836f07720ef4030888d14a60d1c65142198216026c10c834529ce06ec04081551e8a043c0328847206e042cace90390511086608581510a9906ee10c87a502b20aec085809b00ca02048c881a702a215341628a5b2216059c04491f309c6141c0dd837512d61c7c18242c582360d1416242198576042c0328081232214bc10c854521ee0a260ca86cb27190866297857114b506ee11d8cfb0432145467e41598102019408594db14b6019404094db037600240de85c1193e21cc87d82bb0216026c8c881a702b20dd40a882890a9a07b41f587e5068a2cec5bf8fd315250d6611d83b505ba0d621dac2531bb10b161298da882b3539c0ac815b19ed0aee0088081252a57bc005961500ca00840068c49006e042c04d81a714b605442a683450576518c1fb93c3058a1fa4a1c8c591a164b3c0808940858b0044085808100ca4a54af7803700165854010800d1892296c04d81510a9a0d1415d9463034e4f0c1fb81950fde1dd41148707259e1b2c9c742bb810201942fe87c306720732085c0110102069c032802102161f0c15d96150bfa4a54af7800b001a00dc62482c50673004401083bd2bc251c455042c59aee228a15dc2bb0136069c162836d04c90b16af3810a8577004408587c301020194010881b2c6e40dc2e28b8d111a0ef4af341d983b24f0a15bd3c3038a0b7425d426587e209947cc82eb1fc909961f882f705ba3eea0ecc1c505be12d20e2cdf904723d4a085c09b0102069c03285bd07ee07641308fe504ca58dc81b8caf007607c47ee93c31c0a0dd47cc87090216072c15b8fd70a0e07145b741cbab464d2c62a410b9f324f0c01d9037025e211c08592bb046625bc12d85d51a963cdc1628607107220a40e5426584c23f9403291911faa3a6428a87a50a5e15142b8856f207222fa130c01100ca0084b0a92952bde4f0c702800b001a00dc1ba80f3189235dc4c6810102a2285c3838d4a83b30fdc04d8065010246440d3833904ca0aec16e82df19be09841f890132c6e40dc65781f11c6603cc11c8cfb076a05542378d0326963b246ca95a3278e141c0ec446f866a31544d343b59c6608e467d9029007640dc15d826107ba04bc42392bb046625bc12d915d0baa2b4c1148f470dca181c6089021105203fc4248d8f1cc1099619c83f7013602040d3806507ba173cb1b9037195e00ec237812f108e044c95d810f1f76337c7d88df912de1d7c11c8fb71ea656cc119825b0baa08a479786070656099456988290dca21247d683b501fe061472745d59a062c9a237c0811036171401d8caf00ca40dcb1b83f72216175481a8113028e0a7409b8d0308dd175604d81a719be3ec46fc80f304723d4c2ea8d0b26963ee462a86d7056d1756ad18e4f030a267a2e7c5cf05ee0fc41ba84ba8b9f3eec1ba84b59f0e08e471943398022))) (q (q (ReplayFast.packedGroup 6 0x7b4147831525362a64205928700ca01441dfc34715190c56008809f297e04ea08ec0110ae206947e687ed27da585c977885f29b60dbc08e41ed803e2a6a0d2c1ed003e4afc3d281a525de598ca2b8b6511a506961d281ed003e442cb0483b7062a019454d8a9314de2e3c54e8a8d1516069454a431583da1e9495f801f08064fb43e18a9917ba2a6a14ec36f06da28b2147c57129b6300409584cf0e5e06fa0f6c011003e23cc95f8a9b1526483c548815114de136c2b18a8d2c122e3c54e83b10e86131205ec2991511007e0f8801f017a536c60081bf0bf217cc0f68f55042a07ec6e982531e850a363da8bf083db02f40f8801f07f207b41db8e5a83db007c9ea40bd803e3f2400f80bd03e228040f6828d166e07a4689918b28f50a360d38a01051e17b432a84f7021107b605e81a71402007c1fc840303e20efc1e387ef0aee46ec0f68b3721ca0a3c2f6925f0caa175c332816f051a4bac237401f803e0fdc0f88423017a59241dc83bd039a2f4a0e5c277104902069d087ee803f00440f8842303963e2c59b80bd080201940108081002e07cc2bb829d0f0e07b400f8749062a470c96c8b7502824eda14ec0110aee019401081472c4a1d2c87c930509a907ce3f781510f22528c35e81ec839702f420081f1084602040e587ef0cb2194c2ba911d09ee02142a98a34839707c421180bd0102100401787c30fd21dd40e5951504da06d414e41cb88021dd43f481f1084607cc03280bd010200bc00b939b18da072c2858c5f0f4e4b6409184531da204ecb3841cba21610043e180bd03e2108c3d2826d036a0aac0e58b190e3e3c3a14eced106ea2d146a9426d80ca2b04562867706cd07ce20081f1084602f40408065288a0a7432c86110eea1e9c4f940bd82a202f4b3181f100ca100c1f5883f180206fc2f984b11cb62cec042806f221617e42e285fd20ae39c43f587c3083a1e9403281f11bba53641bf813b0622041408b84cd09e611f43fc40bdac1209b4008853103e6442c010841d03e24afc29d84f929be0414037807b0ada007c8a283b9017a4edc74a8ddf02820a14458854c8adb3b442b685cd1d2a2cdc37a893104321a4a2b6ced103e215b229dc53103e63b4495f841d03e203a429d93950adb555c59b453b83e2040408491450a7514c60f894da83e707cc13644bd96962b1a136c1f129b614c20f9c0112216008420e81f106de0dd4a6d96090802005c0f9826d166e1bec0828109013e12eea5f911884db004420e910b06de0dd40f894db2c12005c0f985710a16008425e8ccf04f207b47c5822d0c36050488c810083e71cd45ec81f30976153477741f383e209b49cd81f28a9b1e944a384bb181615b41d88ad68a7707c497c8aaa8a63100c1f583f8897b07c400b939a88df05045e3441d8fda07c47e689f90aee46ecb0b81ed166e19244f6846f087a13cc20e446f8fda10041de81f10aee585c7e689f913da24fc0f887ed1f9a27e42bb91bb2c2e07b49f681b5166e31b41b6836f08de3acc75a82df05ba084c7608e631a72301c24f446f83f64a1a20ec5b71d710fae1fb929b1f92199437c8f0b2b390d562a9854522f50d0e1cf839915cd0d061a0834306aa0d6c52743a1950a19f453d4369a73a2d821b2c5f52a950cc601783a2858b40d45c542bf98b629ba145d03f0e8e1fda12fd3830fe62e2a0ddc1bb18e6323a0ddc2db05ea332a0c3c0650e7a5374a96402f80ca549c298802f21ca1e5c332818703762d4c0a882188377061c01790e50cca14c4a93879707ee042c0a8925f00ca08648c89289065a0a2c25a800d0f4a0b540188d0104be28141d04187805e439433286630cc2497c29883f703762804a93810b0ce6054415f82c5030e14ec2d68366857f1e5c1fb806516a640d41ca8177057d0b162989527005e1e5c0dd810b0ce60b143f7951506cd0b16298802f21ca0fdc92f866100ca1f048bb8d8a857f0fdc1ee8065250e377c7da8285064a1c2415f88a1108a0b140aa8d8a858b0d941b481f10eb2421a0d9c2391855052e2bb8782806334041f583a0805f00c429883f70376549c08580650ce600bc3f787910296464494485f916a60cb425a800d0d0a197c33194c105aa0e542c6849d099a1e94032839703664c842b694b482970194298802f0fde1e442d9952725c600c41fb81bb02164a1c6ef82850296086455a83251f6a0ddca91903520fe12d425d402f802200c429883f703762804a93810b00ca008433987e9058a0d9c2d690450d0a413432f8663030e004403285ad0ade180c6ef92870042052c55a8331005e0c941158a592afe3ed49cc90f1206a153c0b58d8a858b004429887e900620fdc0dd8a012a4e042c03280210ce60b148c892890bf22d4c196800d209a12d4a9687a50296168c16a83951a020e840bb811b271e2f0c50742c582a2004429883f70062377c3f48a012a4e042c0328021043217d48d68cb12a5a413433185ad083a061c198802e84334a1c142830705ee0bd481a82190589107600882252afe075403280210b5a41142b78a59209a20d41ca903508dd00bea7e802e866307c459b915503d1072e58d8a8102960cc2018c53107ee06ec08580650ce6498433291ad0d0a00c43f4904506ea1e941b382e7022e04cc88590c303962a0458d8ad31632168c09f41cb8f4a0aac158841d136e) (ReplayFast.packedGroup 6 0xc941a843ed8496386a1a8c0651569068e6a98ee505ba068c78683251569068e0d18bb30cfa2eba177c66b00c1037e007806502163b441b78409095205441ba92ef01be0fb46a99327146e0bbc52840df801e05441ba836f00ca2ad455d8a8b1b162b141a8918101be19f46a544a98976042c26486fb09520dd41b780650042003c084807d043e053419a84b11f6d12f60828d0b0dfd12ee085822b06de12a40078065004201f40a68fb702a212c69c78ec71b16025e036809689531fb432596491da91026032800f0fd6513492d86a30466211c204897485b30b6408184ed0d850aa6163831c8023004415444838022221a0c5c011031511f6008895c88ef00444e040cf8022033a237c0110fb9114e0088f40888300445d044238022397220ec0111fdd0e3e008838e8817004452f43eb80224a921f1c0110bc50f1e008924a877f00443be43678022483a1aac01123550cf60088b98865f00448db4323802243ca18ac01118910bf6008874c859f004496a428f8022493a143c01123f50a0e008869e84db00448d14231802222d2106c011269d07ce00886a483db00448a041a58022544a0b0c0112201056e008941a82af004499d414f802220d20a6c01122c50506008814c827b0044457413980224382092c0112231047600881248233004445b41118022444204dc01121dd018e008904c80c300442ef402580220092020c0410032026c1dd8011001e01840a8806300421f3439f880d22c604445628a2716162eec87b9181259e1e942a28ab1015a16b4210905b075e4d141aa8af48223003c030815100c6044450a871b068e0e7c8bc411180c21e2c961800f02a2018c39f835307f20e5c45488ab21ee1e9438985452a05018e39f8a1715ae018c55a409b8f660106008800f003201843e685650082054404b8a150e7e285c51388dd141e1e2c2d383b1098a133404d8713101e1c643d2850b0b5a14a450d896709ae1aac50f409b8f9a003c0a88a17141e445446190b90762169c88982511f5d025e1068a0e8083026c0078d8b003202f42d3800f00c21f3439f8759032a04441a980410fde04b433b862114ce29e43d2852929c6142c2d6872f19ba1d3a020c01900c202f40ca8111001e1f3436780970f4a01049a8811910f62ec42b48ba68233019403088c526f901062b287cd2cc60e948d08041118904460a88a74817b003c9c7409b80c2003c9c7806d8e7e018e3c5806c80c32c840078a29032a01843d98a8680c300440a887d70b4e15940108a8715b22b1ca7c83bb11da22b48b18b0d012a0f8a00ccb031602018c030873f0f1601b40ca8abb15fa29ec04b87a5002205443e2856b13822b34553813d14aa0ebc53280191525025e38c85090b4e1f142b580e3065e025c5e7928b221a0cf4266811902b6055c43b855f14ce12a433d838c80db0e7c2724063801e2872030c6cf0eb21fbc367810b080501660af8fc680a316a45a8401980322312020c13d0033210440f887b06a60582007c00f29e2003c0208083109a005cb259609003201443498ac502a2596c27d84f90b4e12f455c405189620106007805107f20e9402087c3002e5824041884d2c9647cc08b958322160edc030806d0f4a020c2d1855b00b22c745908ab1253e042426684f3251a1a7458540598ab6168c2848a2f155e2a0c56a8b1f244629943c58743118604e43178519081a11049508af280a3003c041958300ca05440304041801e020cac18403080201941db8060803f2bc458b8b1b160e168c95491a8802f004400c800f0106560c8f98017207a42bc0a0801f27aa0c8c136812923cd007e008800f010640f40a08577167e462c426958323e601844f8927100ca06e441a802506164a54a95814f04620e4a00bc00f0106560ca3e80650906003ca3e8065002e315401780190136020c426958323e60fdc3f792170082018444b91c3003d01061fb800f00ca005c0178083109a560c8f9814729962e6c663801e8033054400882d7001e020cac1806100322134b25801723e6045c9ea83b9072e10043e1804102121be437d93c31da24e7c01d85c523ce20d481a814123120e548f787a50f121564a7586088083003c29c93d480330b5c0078017010647ccac18019021600bc1dc91c3080214e400fc01f0282044408995eb18421fba00fc0111a8a009200cc00f010647cc16b801907f20a0cad1400f8022014400f8059017a04742b8800f164a033c031804115222a5c54d8a9d14de158c270878b050e4cdc8658a8c823b1e9405e805900a2007c54b8a9b164a2a7433b85a9050e442c5468a6f027e0d9c1fc40bd8772014400f80bd152d01661de805100b2018e08583f880b30a443f487c30b66014400f947d077a1e441cb8065084600bc010801703e6321402c87a515322a342058a9715360d1c16740598022142c96c85ad106a3b442cf831508ee12ec0804051ac12007c0288a9d0f4a07b408e81a5074a0fe4977839716ca2a6402c8063077e2a2a0d2c11d29b607b400f8051153a1e2c3d281a515321fb49f692ef072e0db45458b8f10da045c43a41a58f4a1f148d082fd1515047600f8051153a07b43d285a9034a13e4b318fcd074a2d9454c88530aca444c04b86730a2e1034252405180a2003e0d881ab001e04ac18c4051803e04745b281a529be01bc27c810525b2)) (q (ReplayFast.packedGroup 6 0x1c6c1af835d0c5a1d7c51c8335043e3b8a072c6011dd259341fb8b8b0eba3edc1e483c114d20d144e740db801e05940678a5280871804072804306e634ec07d82132c9a0c1c77281031c5a342c7598ee704d2011c9ad836f0db641e476e882f07c20ae2021c2ff0c0203941b98d3b01f6084c77482e70376593410583071dca0dec02180db1dbe50ec291833c81b71214078822b1395010e1bd80290d9e03ec24083a307ba0df483f8edf0bd6111c20885d510b2216c253883310120ae4280924d04b6010c06d8e3e85ff1804b2683311dc903963008d3b065638fc10580e50c0e0bfc69d8ee50426069c37c86f704561dfc7cb89cc85ff59340dd8601060e3b941bd837d05fd181e19581008bb3003c1d1432b8c0234ec10983072c9a2d147168eb304460dbc76e833506562a32105c20b0bb11806125820a861f3e5418795ca8bc7178c36d86e1205d178e81186d32049177e2ef86d30dba3aa47d982dd1fbd177e7f185df05ba3a9c36b8eaa8bbf3ec436b8fb88bbb112492845dba98a0bf22eccdbb05be37322ebd34d214d1756242838c8b9f0444aa945bfa9821fc22decbff15bd0d5e5748ae715ba0d5c56f45b78fce0bf2229c6eb0dea114a25bc5b1096d0bfe24b915285eb1c3cab542f385e639b478c82f71de50bce1798ea505ea3a5a179c2f305fe3f6a2d1c6b10a9916860808bf88aff587c2bcd18106d1153608895468a6315044d444cf89ba136457c434f8e4614a219ed0730bee1a2a091c12300490a2e145921681630194058853102ee15341dd910b031e36840638a9f067a55f414c8ac0867b02c4298854d00ca442c6d081770776063c0638a9f01922af450a856721ee151485a8ab5158a0084563893f0e860ebc5ff834f098a010454584cd09b22b0c19e8ac0816301940be80b100ca133cac4456da322128a2a6c54100ca2ada2a0c3dd074514e61ea9137033514c60328a72899f003c6c5449b835617f43ba8139197208a221bc3cd182910d6335823287cf17e444442d18dbe3aaa0b9c24f1889034616880d1230205cc05392610d92007c0e68695205e19dc14c8ab085a3029c068918102e61b2400f81cd0d2a1de2068d181014e03420b9c0a705a2007c8c083e681a313b40648473086a4b2421b814902e603442a98b1487cf003c0d582990776284c0a683f9007600dc01783e715610cce27084d915d90b4605387f2859f0b4436e833282eb0c8c5ba417382ea542a053c4f9014e041208ec6ff0e02192c3f840a7818e02ec0b990cd014e19fc2fc85ad0b1613e40d5849b29e2042401b93a904360b3c0e184cf00ca32d4298811d0dda47e42018210823b1c0c08e83230a2e2e0c2a0861d00c114c603290dd113614c224dc1730bf213e49d38108832709b48844173814e16b427c94d920ae353c82f411da5761fc2053c0a7023a003498a81730a22032406384f9035616d482b81bf093617042f986ff0e0a064c0a6411d89f206ac06080bb21020092053c0bb018213e40d580a7023a009401f84a4823b029c27c811d0dfe17cc29c800d038514e606080bb014e06dc03281ab004a05cc06385b50a2202ac6ee411d814e047405386668723067c50d41938f6a1b3208ec0651a163772053c0c9018e02ec06080ad0356029c08e856f0aee192c2b98193036e3f3401284cf11361dfc3e1857f15c22b6c5518adf24922ba20c9c4f90325047627c811d03274204944411d89f253c427c8d4f014e06ac0db80bb018200942bc811d27e9029e06380bb219a19fc2fc80c109f206ac05381930b26124428494df006e4ea41678083038601942678cb50a2e0e4486e853193ae54f4392871912fd0e4603280c707220842267c3172a9a4652108c7f117d23d7a0c9c5b5256203460d582110049029e27c8d4f09f2133c0d580a704da02ec08240a78bf213e4267859d0b3216542c585b501a202ec05393c10325133e2cc858b042300fc24e40d18b32162c0d581c3004a03440d5811d042246521e1c04519dd0c862f384450c0a5172131c5e708920812118ca7b03322b7200fc01f02a22b4c1188ac106422a048858a23068a2c6c1dd8da7230223b45568b070d920ebc1314321803e005e0be80168463007c1188017150108c63d9801e819b15bc39684cf063a0c843278210803f2b8c0d089b312320664540801f161e0d9c066401f83420f0c118819915022c6c4d987d3033e288cb0f9247155a45bc00f4231834226cc2988919033e288c11895628a63067c511853903322a0485a81a103322a0458b8ac116361f4c4d9891915a6587c5568531118a21ec84f854c8a7306844d9819f0332288c540962d0a7115ae1dd814c802f005c09645698a76005e00b8a3c8abf14bc25444eb8ffa094c275453b8a762b8c8858a808a7714ec58d909d150115361b38b0e8a771ea41ee8a81028606844d987f52bd614e6b0f89ee8a631d0c2d09247160d1466ade80248a2f0c8c3c145098a56180a272c2511c5513567db8623025912ee3088c8889633f1c3af8ffe89531e941a8c351049e094470f8e330a2a36c20edccb503b6385411c8e790a2a3d820edc24f03b5110e4dd800f26a1102694a85fd274e059a1f6c96113410d4670a82531d3e3fcc28a900683470114804408b9e12022a06fced101be05441ba836f00ca068c221824d00ca068c25783ed2902) (q (ReplayFast.packedGroup 6 0x3cc07e8e2682bb4564435411f84923c4a08dc2491a7d03be1248f10816b09447124067808e424c2894027829e0e4a004d2950bfa0194af780370012556c08f83152a8a1c3405a80271a6e303417a83c0804f4a54b0a8065232200240f683152a9a551405a815d0ba6046c0f895ef006e009c00580b10bfa06ac0b291ad04c20adc077836f04663a848ae832515a607143ba828f00ce0b441ae888f1a160b6408541c58452498c2ef4165816a019418a95450ba655340f687590012046cb0a81f12bde00dc8c880b1252a1b3c325822902ca1204a668261056e3a8c75380ef269609c471d416583da585432586cf016a1d6400481f100ca464494a81651d463cc4753416583da585432586cf016a019418a95450e1a047c2fe955b0eb207c48c8929502ca3cc46318dad04720bd473d4165816a019418a95450e1a047c2fe955b252a0bbc63282f482bb1d640f88e8f1d120594a6686cf0c9612047988e8c816b019418a95450e1a174caa6811f0bfa556c0f68009023658540f895ef004e4644058929505ba0ce40ae80b5235a09840e28fa9199203bc1bd836f0b3e16bc24082f907463ec43d58775039a019a05ad2952c2a01948c8800903da0c54aa695450162046c16e833902ba1d640f886cf0c9602d4a6682611f623ea407785dc816b5854af78037023607b432582290d9e01948c88009062a5534aa280b105ba0ce438685d3023e1d640f8800b0bfa12041e6823907920dec931934b06b202d419586f909ce264219cc339062b07b40329191252a59b41d1810b03da01948c89295277e0cac1d1856f0012046caf7803700165854058864b0452443c3f69067062a0ada19cc11f00ca17f4aad80092bde00dcaa695451ada304c691870d0472355c17ac37b0656167a08fc1ed0eb2046cb0a81f12bde00dc013800b00ca464405892950bfa162417a851f06720594a66864b0902123c114811f05ba02d46a08d6b1ace348c31482391ade498c6ab40b585ba05743678481079a08e407783c91c5a0f847d38fab1c9a111c05a43e19e6249442258fa4879b37dc7988df287933d447988f4c823f5854af7803703da4a5403291910672059432582290b12147ca66848f09021b3c3ac81f10016047c381926305de0f047988e7b047236b21e0cd330472347a177ce7d047236ba08fc1ed00ca464419c929505de0592076c0ed191a047a19cc5890a3e174c2e685fd252a01948c882f503da002408d95ef006e002cb0a80b1056e0dbc90c915d0672126c3ba92630e0e0d6416e8ea31d4e34dc755865d1c750d667d88d6d1f523ee432e8e4e8673486405881ab07820d6416e83391f790d667578339ac360d72168ceaf0db20b4218ac21d24c63cf437e85df15a60d1451141ed8012046c03296152bde4a549d5873528e20e8c18a88a725b236640f683b7289d07b605881ed068e0d7c50b43158746003400580b103560adc119959d22ba098419c81ed25b22d74afb42618a3636c20f6c3cd016100261d180090bfa046c05885c906b1002608d95ef006e585494a85fd03560dd418a836f001208a43ba864b051e07341304009862a57bc00583750ce60024032961501624a540d5821d24c6177c1e482330b96174c0f79545074607b45d2801e87934a5405895ef00160dd433992632c2a08742ef83150bfa06ac117854d0746007c3f686fc862b57bc005806528e208cc1ba961502360dbc8ae800d252a06ac1e480b1062a0f3656a834514490f260588339868e0d7c18a8a1684c302c41298dfd05ba36d210fcded047638d20efc0411f6d046e10f811b00ca4f0c1ba834f080e0e8c13083f703be174ca3883cd2a8a1fb42d6810a84c3087c1d184c92785077e1d18065043e4f0caf7800b2c2a00dc0ef8229180e56741ba823322ba101c1a78339001a002494a85fd08020e9c13087751d2a1cd41e484770212054c37d8454879325bc87b85451b3226b433e8a6c83bf0e8c10f93c32bde002cace8339023600dc9a5810103bd0f063379219022243221aecbe92706192c11492630df90d3e49c8c34867357bc01b8335a52a059a10fc32d043d0cae94a806523220594af7803700120cacb0a40ed991a03b210fd29500ca46440b295ef006e0024b0a832b043d05960328165034e549cb36952c8657019417f832b0b5a125c39a83a30c964f3c3818401076e31ba195c065114e0e8ca6680e9279e54b49bf8ba503dd0bfe17f82ef114d0bfe03285ad0e6a0bbe3f683a2843f046cb0a95ef006e01948c892950bfa147c17a85d30e1a5334a9383a329be087c1fb938b04520e549a581de843f019408d9295074657bc01b851f2a4e5334a6f870d0b9a17f48c882f52c2a0ce4105839507720edc65183a70e2e2822105c4c90745046eaf78037001a002c03291912c2a4a542c6859b0b3a082c1bd851f0e165334a93849d291e1be427c8065232206ac05883a719460c544cd8a09277e26c408d8da9047239da105c37b278506ee30582ee82cb0194a3891ac81f724ec1a794e306a903c63a5814a8087010c1d1964c81cb342c082404380861804b2683071dca0dbc97783308087010c3008ee901ca003cb2682e701b60fdc5c5875d0776294a06dc165001e0b5c01080cf01b61c6c18240e58c02010c17380351dd20b5c01080e501e23edc0a092c3009604ec7da40f185ae) (ReplayFast.packedGroup 6 0x4d4185803b064214440dc8079010e086c09d832714c20f1441b4339800a00ec28585110a9617cc0df946f026100161788339061a01942cb859507260d3c1788005067217f419085470a9214f41598251188220dc9d493a708ca086c1e2c9f50c390d3e17880050642151c29e846b08ce0d3c15983c507c3094462043c58dee4caa1a7c5950b2e0bc419c830d00ca0e4a19cc2f1078a0ce41a743c58a162b84159800507d230d2159c06505650ce60028338873330e43ce8c42869f00146214339984a145461e42f18a7a0bc41cc803725264a2419c80b10abe0f1a19cc34f0672094c61282f718850e6629e854708d60bc419083c50a7a151c23585f305e20c84287850b0a9643ec1b8864d0c9e04d4825873726560d441f08ae107322afa1f0c50b105a3a1c51042b593de0ad414f8aa2878b15242a590fb19421934327904b02160f141a783370c550f1608581ab0b2a152491d932b0fee1ee45f384e286730d3c63382f71a210c861f0832109ea164c2a385870a7a128c94492f9006e11ac32783c5005e0ce21f0c32109ea164c2c3806509460f161b88412872b503c6728e8719d21b4c511438d912a1fdc68a825119dd0dce1b88134864f15242a5833b188630f461a8c33185a30fc61185eb064e1d7c0e882b113cd0dc611c823718710ce693088950fee138a190c5470a7a119c9d4846485e300ecaa1404380862e7a019c0330df21bd43768239049e061c7b283211ed10a261f082f105ee36aa0d9c289046a06ca17dd2f9001247e2174cb1d15ae0d4c51342e58472093c7b042cb9bca08dc70741a9835208dc70786d71c2506a66f486d71bc9010e1248c28806300c41279472806337fc1248dbc8033069c01894cd0cca1a2c36785f90bee0b2c3f586ed0fda1be42fa85e10bda010c77e8ecd00320d640d4837f063506a60d380310cca1a2c36785f90bee0b2c3f586ed0df217d42f085ed00860fe200cc5e105ae00641c4837f217e22fc00783948033006417d82e9049637c200cc0191db6093c6dd401983520b943848f071e023bfc6df860501fa11140198485080a0e3400c8628808702c41ba860106e603f402183391df6373478f8f151e5208540198321890a0c82021ced918ea010a19cc1a905be1c246de8ef11dea3be40198485088a181431485d5080a006638d80190d362832165c031099200c4332868b0bea17e41ff8dcf1dfa0eec0228799017b02f418242bb876e5254abf42878492370a0c3d07d1ec503a68af8089274d00c60c3929b299a03a40c381a7035617e43458063006256bc15d93ed07f20eec143800f060a294c165816718d64a543d283018e3232d2165c5f9037e06ac03a8089244e009c833830b03b639c43d24287830e53340d385f9057606fc1fc83bb074a1a2c01882d706721be43e193ed2b5e51040d580e900c625bc9598109020a145c83080710b4a009c83382cb0616076c14387a5264a14bc2ac85b910fa431c7db8ec723424e3a15dc1a7030e53342fc868b006206ac0748063006e00ec0b38301061a4b4420186f905750c0601d803702ce061c0d384030b121be41e282bb821225ba018c359206e4a249f6800d287232d41fc94850061061e18080b100ca069c2c5819d0576100407494cd076e0ee41b6837104320fc484192e3030e1c5c5dc8c6d0885162e18080b100ca069ca6683bb216a100410c87ed25c50aee94380b1033a25bc20083b7077207fc15d8442860301940d39289065a00dc2c5896f0212325c18084f308020ee49da458b80ca4a2400685f9299a1a2c33083bb02ee42d4b2e415982b252aa2c4d29b23b200fc01d856d83b61e92121c075004d08f60b7896e82b30564121823d1b9514e61de838a8a6f27644f38a0b13fe2ffc4fe45238eaa543c30e451f86da100222ac5cb0b8211520efc1df12dd146e09596228a2f003c00c8a5d1681144e94d819d9da202c401787ed033a144c00788bf0509144e0ce8ed1005e1fb40588285072b0c1438d8a52833b3b4401787ed0df20fdc05880650bea4b9439a82ff114e48741ca859b033a0fc2280c48109cf003c0ef44d587622062262c4d526a1033e2b880ce891f150c2a88b3f1f22132a244d219079a15b222ac56f062909b681c897104d910760a587ee882f56241cf8304882315a4101c677060907e61018ef703f23cda107c5691b4d080e101820f1d7a1b4475f40819302020211fc5f92c69008e11f8023048608f46e344078cca55821f0cddb046e37fa1e4c3e1049e0f221f0cf5f1fda08e47b78f6487930f2411b8dda879308dc6f287611bd9008e0118de486b30f2498f835887bf1d7c52943cda19a002c94443c9878e0d64071910b1b410f1e0cd8ab686b3066c1ac8ab686bb13442444359934a003c05887571b150ce6058840286571f4c29b419b8c6a066c0bb90b5156a14e4563874306722b0419588e1248e34d454f8abd2b9e2aec05382932c622a2a19cc19b2c3e0a8c54f432b83422692190c6d506410c56177851685f31f845b142f58f921312164c6e70bc5098e016826280bb017416440e784ce039a0ddc1af03750bbe4ee802085b306c4387806085a350b41e3428385860a0a15bc06508390a3e58e8361153509c62c58f9c820f21ac08383df15a109860d785cb0ba6199420b41eda0ae4c5425241c5994e32ac3ce8c9c82cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb407a83f700ca008405882f3027e2c440a68b09144a054497584d7068a2b2a09fc3a30fd61fb4280801880230e8c3f587ed0df203d400c80df01620bc409f82f301fa02c44c68011068a05444f4413f8162019439a92e5113e3a2c8ed80fd027e0d6c4c642f187461fac3f686f901ea00641fb80b100ca0bc439a92e51b323a2ca2780fd131a00441a289e885e30e8c3f587ed0df203d400c80b105ce0dd414282f705e200e497042f181620b9c1ba83b5050903d600c80b100ca0cb40049289006e0424aff83a707f6350417880f503750e9e1d383d885ef0bdc1e083fb81f2057c4c643eb8b6212e21f0c3d715922a8c2de8ae887af067c1eb8a13143e2ffc50b433da0fe0cf21ecc735131a183c9dd89b083cb2d3459e81e516850f1e058806521a20c3c9a1423b84763402175d591226e0da216fc4a5097e1bfa0e7c0472126073a094c0990165048e094812285a31bd493042b582221f0206fc0df074509ce08483a70375093610e84ba81e303c41ba82ea81bf0b7c06f8375065232bc07840df87ee0f1c3ba82b505be09cc3cb85cd0e1a037a111c3f7201a067206fc0650e6a301c00480b11da2095c16e85250a420e3406f84eb016209347728d53064a325407c822281bf0e34116837b00ca008401a804d04da009408793010aae25bc22b80df081610f2111ced1045a0dec275806500423254109815f07b2110c16882230e0e11f408089bd09aa27a21ecd10b21a6285a1e3c2df01620f1465782eb84ca094c175896485bf1bd401742b5816217cc2f685ef05be0ad485a851306ea0eca15ac2df078e19142f985ed0c7e0f6415f8329056a0f2c920891287b30f643f943c78fee0b7c37885be85bf17cc2f782df0bda01942e29035078b0ecc05842df8be617b405885ef06520b9a10fc751043e094c1279009001240c405882391f120dd47de82df1fcd087e10f8e3504a2385c05880091c720dd46fe82df1c110f0e1a183c685bb09349a18d531dca094c16e9406849b092c1268e0505b612ba1dac0b10f4a1c7c38e8b1c86db16b430141d9a786076411d8cff07690bae1758dfb05ba381a175c2f705d637ba078c009016203c41e18cf704760db471943c3801203c40588cfb1b4a0db617b93c281e302c411c825305ae3e1c1e18e7f2a6e17149e182df1ea640d4089836d195e00ec16b8f45026e03c42b883a301b648421e1c2f71eb50e665119393033e2ce21cac5f5022246b41e985da8727028c8294235834226d209ac135046a08e4614438d86de0dd41bd843686e315dc5b4434f8cca4a6a19dc1ab035e090219ccb7316b22dc45b58b670f161c7c2ae432784364e5218bd61700c101b60d0806c862313e406f42f19a4a347c17b8d2c85d3007418c835885c726a40548adc858f2c741ce8ae4858b0b14547422f835e08bc2a642c583422682130c57707d5071618d8358838300444e241bb802226e209fc01113a1007600e82e2821b55ec3c24043996e010a036c19907ba0da44cf961f052a268a008c011216a04fc00881510d59004609f898d021a04fc29889a7016201941cb8195133e26dc0bb83bb0f1601b42b089b5136215bc87b92bb031e154c008812f007a06eca848faf0cfa1c4c62f89ac8377169c0868195133e22cc45d90c7012a29945e78765099a4cf40e089aa802314c408689a7032a02c44cf83bb02ee063c1cb89b70ac226c403689b50ade019401081bb116622ec863809514ca2f3c4d18765002213446cc89ac837726dc3c58397021a54247d7867d0e2654544d6417386ea067209fc541016201941cb810d0f5226a48858151136e267c4d3878b0b4e42f409f88c30cee19f485c801f135a3ebc38995f50e3e26d44d887ed0b5a545442f94b1058904363d48a0680f3142c28894350261001603c9057000901e6002807900ca464203cc1bb000a142c8f485930b0e043403c822908b6128203cc10d00f2193c326838c821b01e40dd80050bfe06ac28785470a9214f41b982e924c220dc30e86ed1c822d241e18be902e501e60dd850b000a47a40d5850f0a8e15248c8806500f20dcc08682e924c20cbc92a861d06221bb41bf83fa821b00148c88065056601e600281bb007e142c2888079064e08a203cc0052322019417885490a9606ec185833b252a043432682e9296e071403c86770f3a330c5694079800a4644032807883770434285800523d2151c29e821d043611b424a919100ca0acc530929507323102086c10d00ca0b1a086c10d04c20014285933f0bfe143c94a905705d219341b981bb072a094403c42618a8e14f418b846d021a001428591e90bfe06ac2c9850f0a92161c398878520ae086c1b9826109420184658861c862f04341638317000a142c8f4849505650b1e8c88004856729841f082b2821b0434163833885d3001482b83730c7a20da163c005058e4642086c3392a460c2c002850b05d24cfc22c850f0bfe152482b8d910c9a18f41788373106e0dfc0dd9217072a04341fe83e917c90ba619c9523061600142a4854b0a7a1e0c82b94bb05d20bc219cc321000a464418e9057007e142c8f485110a8e14f424a8371026a20dc31e846d064f022409842f1999a093c61a407994c23102002c00505e2019403c823f064329841f08c3880f3152429e82f1000a0c5c19c87830a8e1194235806506e2) (ReplayFast.packedGroup 6 0x1a0494d80e902ce21346358127047e4a5482f8229122a079c00c8711065e077401340f581fa001c00c801101ea049c09589e1063649842fc81bf057a32d4330813f025e05cc5de916d029a214c05e41739ed60b2a0a6c00f22da294a097c00701fa003c10780f50256278418d926107ce004430f812e827f00440f38242825f06a411c86d7049e3da207ac01103ce001c18c8167006e49842fc81bf057a01d407a40fd8022079c00387ed140203f418c831d21ae059c15b803724c2051407a40fd8fda004407e9295069e46b207ec1270aee1fb400881e7000e0c6c93085f9037e0af459f80f58cc2009a078c011000e015e1dd838a8067075401940418fd60102029c0710202015402b805310a208a206fd2610df204240828037013e4a244cb966281b71fb43f5848109ce294a067c7eb090201044b7408d86164102019d3990451003637a86ed08760cba003c033011a001c00c84990022003415e92610cc230ec1b983810679003606d808d0032033c006830b000e415c01986f50dda125424c81b1065e037c874852d1f36086c084820881bf023482b830b20be482c9598208800f023400c800d01be0c2c06780110f4a001c0ed40df8b5a239206dc2cd001900ce00883f8801b023400c80cf00224644a4492f903e20034a938359000e004465a828900660b92006c019011a033c94495ff001a52248c8801105aa15b4944803725f20b4491c83cc819f4a54387830d2a8a464425a4097932e0fe2046c01107f20eec0038512810300447668efd001e0fe401883bb07bd005e9c590e480230e8c046802f01020ca41d1801102fa02040ce808d07ee037c017817d016213ac00b80bd030a190433b84af05b63c7472186d71a163c8a040c08d01ea0e8c004806523220234017810b002205f41fb80df016240dc067800f17a2036c0ec8097002e02f43d2841104661c7c66f808128fe3eec192881881b7019482040cf805e042c9c980cf02263d12067c065232254dc2e285c1206e002405881d9019e0db409940cf82fa02c405e867719be06142a1853f06f6120403280210162025c4b7813306aa08cc27388bf2a8e342c7304097908e2f44663408d87460234004806523221fb43f5801102fa037c3e18097019e2d4c00780b1017a22fc7db84e70cfa51547198fe5202640a445d8763090a025499b40cf811a0024008817d019e03c204bc01107461fac04b40d984760992046c01102fa03644b7808d074600440be819d01be0c4425e40d980220e8c3f580d8811b0e8c00887eb011a03660078097832e06ea046c3a300321204008817d0fda1fac0ef401187460fdc06f80b100ca004404680972586442c87b90b5025e330409985450a96154c01e822b08d603643f587ed01b61be413981ff264e2a6206dc3a3011a025c008806507ee442c961813321ee152c097803d01be15142a98cc108d6036411592cf216a05dc2da80b11da20ca41d9837d0e0e149416f81f706220fb206cc5b5021600bc5f185ad1da2541423b838c812f02341d18011022e037c0588065072e06741be80db0266142c04b85b30fd21fac085802f0b5a0e3405e88bf1f6e03f406c8677117220ec1818443044a48fc44b8fe306be0d1c515409780220e8c03280db026602340ce83750f86025c085802f0fde007c1e2896f0e2602c405e85a729ca22ec15580950886440c20a8a78812f0e8c0a880db01621fb49c78fb7012e3b1a06dc3a3001e036c09f87ed02a202f40588065072e276c529878b0e7e1c6c30c88aa827f0e8c06d800f03820ac400f40db8746003c046819d06ea02c43f487eb079e14ec01780bd14a619041a382b1137902361d1801107ee0194a9b85c501b6171c04640dba586442c7a2408d80220e8cb1b803b16a60024032919101be02c40ec837d06f6036c04687e90fd604fc0078bd10a762a145b789470cee40a415889be827f036c032801102660db42ac800916a602c40ec837d06f602348c884a5099a1f0c9c7933710fe42e406cc3a30fd61fa405887c3117e539407e408d802200ec5a983a3001201948c881170f8604fc62f852917a2315c38a87ef111653640e0808d01b2109a09fc0b1072e1e94542855b29d61e2c54340db81be0e8c004801116a602c40ec963707ee042c3f587ed02a204fc37f8d0b112e041411481c102ca036c45f413f8746042c3f587ed002258dc01d80b100ca0e5c3e184cd027e05349c788bf072e169c5438faf117602542dc85651f6d053608b8021029a1e944a38a8516de156c07b81e4829b048c2b88b3e827f00245a980b103b20194423822d001e070414b89c68023004407a40fd874615a409640f5874600bc07a4011802203d605880f106520b72078c0b1001203c2008c3a30fda1fac058806500321be424080f5002204fc17f841f0e7a4b945fb80fd029a139c0e0414d874616d40dd822323020e3209fc3a30fd61fb437c80f501620b9c1ba9286819f0e8c3f587ed0df203d405882e7019e04fc4b740cf8746442c0b9401187461fac3f686f901ea0fdc0588011001e033c17980fd22160702067c065004202c439a92e5019e3a2c07e81c080230e8c3f587ed0df203d400c848107ee0194010801100820bc439a92e5031a0534273418d803202c46cc83f10a8a0dec0c68fb685e30e8c3f580190902004402087ed0df2)) (q (ReplayFast.packedGroup 6 0xee4029805b006e00441fc83a501be001c020871325264a541dd8385077a0e0c1db80810566025c06786150fda294c05e85a70f86276c8d09113118609449f140cf80220fe41dd80df070a0ef41c183b7012e1bcc10782990562268a04bc0df086a006c0098d0b0cd64864007810502a64d5c37985b109da1b142cf80f50c2612da040c0df00220fe4029805b008200dc949929507060eec1869219000e0cec040809f0096524c9b2802501fe04542a984c281030044029805b2752086c00383dd012e094c1288e0f1ba2366c36e8080812f025c079824f00a23cfc7ff81711cb1025e6cf8dd51c6238ac07586d702e10206075817080f3250c4a740418022001c06f805307f2016c7aa921927520eec1c283bd07060edc03c87ed017a020437f84cd012e0104007808914a6033c82f87a50952045c74240cf801e00dc285859f0b5a4d242b88e710a5e0d6407483470cfa2064599404180a6016c9d48079000e037c90c801107f20eec1c283bd07060edc04086ff0fda086c020409780a6016c9d48079000e037c90c801107f20eec1c283bd07060edc04086ff0a7e161404b850921ce180c9a480db0256033a04bd3a90dfe1fb410d8097008325bc9b88fb701fe01044a740978b6216140078089100a13fa040c0bd0fda014c02d803700220fe41d280df000e342c379810512de294c04480810a7e16142a784a120c214243d2871902ba05944dc408192de02f47aa80810a1615c42cf85ad20c214bc73880e9082e0d6433e842b068e2792040c7a520be1c6425294b7291501e600883f9077a037c1bf805300b600dc9d480790cd610d414686c50c26006c0e1831d0fde052c22a813080f301e4029805b275200441fc83bd003e001c16780df077648644b780890a0a123c20e407980220fe400783bd003e0eec078405b8022016a029c01100a6016e0038fc880a700441fc805b012e04241dd807900a61beca3e40538022016c04b83f901be04041dd809f2b3a170c03c827d00a62bec32781be80f308a459d844280a7014c830809702121fb427e801107f204041db83bb001e001c3b9877b0eea157c01d8079252e0faa029c01107f2037c04b8101013e56742e585c307760dfc13e8d0b0212001c0978f55001e016c1ee84f709f213b409680e1276a06fc0e181f120aa0b5c040875900a60dac9c788450cee41e46548cc9183e343a04bc0dd084e0044003812f131a016c591833b02ce00ec07e85f32a6e04840c58c6b022e025c1fc83a5060a0ef43d289b9027e21ac2b487ed136904be7aa815f025e29aa06ec0df012e486407e85f300220fe4003833b013e342c1dd83bd284a55c406e8f9103861bec2d8843901021fbc3b9877b084504fe14c89a2825f057c128824f1a5503f602d801107f208a459d83bb1375016e00883f901be03f408080df00220fe41dd837f12de059c94a805b0be6328410e87fe80b700441fc80df025e09dc1dd896f286a530c2c680fd084e016c2d689b101fa0e940b3884d165e045c94a83050296294c43583bd137104be29f85b50a9e08f2040c0790565016e06f801107f203f408080072016016c16786ff041d016e06f801107f203f42138101000e3d5413b921920161f0c2d087eb0fda04bc1dd813f2b3a172c0f7805b099613fc29b8077010104fe009800b03de52642e084ff0a6e070c04081671d9231ac948412f80224e4207ec3b70e0d03d628e85ae81e30a649b840e9a52a070c1ac85c5073e56dc51f40df8022001c6ee4041808219f405e40578dc21b747fb40519ffe1b5c80240179f8e08547ff400780a2005c00883f900ae265c98e83bb000e25bc06f82e880af03a4008929b07f2014400b80190902001c02b80f10fd61fb405384e681e319cc003805700224a6c2fc87a500321f0c342866301e21fa4068938f0b5203d438982711d8e463c3c588bb0f3d03d6008929b00321fa4068938f0bf21a1433087a503ce001c65a871f1b160c7498d803b004d03c6a1f8fb680af004402b896e81d30044003805700a2005c4b787590f4a0064240801100824e3c4f08300812f00449ea4081931a0d4c4ca405180a200642d680170022020433280970d0a28048d690e529f6411477e8ecd0a8a43dc45f84c51b160aecb31409781020144930408180a20064008929b0bf20204944836d2bfe15bca38868481030064008929b0bf230ec02885ad0a16005c0f380f112de02040848105006e012c0a792d281030064008929b002e03c42d684950a5615bc00880190902001c29c81de80a3005c00881e70032120400387eb0fda1be4028805703bd014600c85ad0902256424e842103be0eec1364017802e00642d6801100a252c494d809701d1005e008805101ea4a6c3328017235a1fb439a40178032004402880f52536199407e8499002e02042bb878307f245dc663899681fb004402880f5253603f404bc0a3012d03f602880e901eb4a24a4495d281d3004400c80072536010c63e89590b3e0e141fc405181fa598c1d2800f0ce603d43f580e9077602f4529812f0f4a01444ed412f932e028c00c850b0b5a449428d83850a9e41fa074c01901ea1a0437686f90dea00440f38007253603a40978037274e01d410d813f0b5a04ac29691250e4e45dc2a9861d065d04fe008929b0df2079c003801920be2454013412f8032) (ReplayFast.packedGroup 6 0x8ac10a8b7b06722ddc0c08b5e811f002406c9295253619948d680cd1b9e1bd47668031042a023a06cc009252a4a6c33291ad019a373c37a86f90bea1a2c0218c7d03ce149c292891508d230541ca80cf01f61fc2047c009252a4a6c33291ad019a373c37a808f019e08ac16240cf80124a5494d959102ee079c01a826d06d20f449228b2e811f002494a929b0cca46b40668dcf0dda17d40218c7d03ce023c01a8085263a04c40998233021e08bc3f889d50271023e0049295253619948d686ed0dea1be42fa868b18fa079c9378469011e38b4922803d09221264061815728920582066c009252a4a6c33285f5235a01143e181e706860d6401880cd219a033c5f482c70b9e1d8492f8ecc819f09844e440cd80121f0c0f3820d0cad02f6124824f1b8902e62e880250246043c089833f068100360f1800c816f305c4f18b9d05262db2058c00907de500a025c7ed2b221cb438987ed0f86012c05b80b10172068457340b9873a2b7457084df2642483443f40b7809600243f680b700da0b8c4d48add0cfa137c70886f91c19012e3f6804b016f0724573404b80961cb43f687e70e261f0c1b4814321ae045c0368ae915c2156c07b404b8fda1ddc05b817706d22cbc8f1883f0286435c025812702764f4205bc0b715ce597c574878b0b4e24141a183590c1a2b2432b86730d021bd433f832301721c4c3cf88b3218e467c1d282ea8173052c1b440b7834202c64d4839d136d019600482e103890046008877e80c300241f7403b807a2faa008c009002218fc3258ddd1f9206fc87d803b06fe0c72008c00907f20042017c1bf21f600ec15440118c7e192c00c81bf21f6004401d831c803300247e44011801218fc17785b70c66192c0df90fb20ae00ec35c80cd002a0e241598351070e0b34030866f0b3e006437d80108033415c25285ae802b00246ee401197aa087a004c0cf003200249c18019005e02c2004c3a3003200bc03280150746002400c810b0172004405b9443215e150c1b683b48033006400a80b10012019497c801123f2036a05bccfb047233e2058c015001202e405883a3016e0364008851e816f0e8c00880150012206c2e28065017202c40ec95b708010066b0483a2802b006400a80b900ca02f418980b91da20e8c05e80b90162019410c83b7016e0e8a05ec3a30b8a006400a80bd01be036e4fd80ce817b033c00882911119006605c92871da2033c0588065074600bc00c867f0d02037c07580db026602f4348835b16c9036e05c92871da202c41f880db04a903ae1d180b91da200bc00c86810cfe06cc09a8011016203ac1f8837906ee036c83f828523f24b841da40eb874602e4768802f00321a0406f867f250e033c0588065026602f4348834502a2273a074d20301af479406a40cf8746035c00c80ce81bf01940108011077a0bf206bc0cf01720044032893101ae00248c894892bfe1e94017850705f608e41da8e3881bb43f442787be81b7019497280bd2a95035e0329289019f004410f40b981720e8a05ec0650042004442f856f062d02e61b780b780221002052c5791225023e2a19214810317d4a9840778452075c11581b900c60a0a029c79300c1006e685932c802b00442bb8053002a1d2c83d8147066e0e8c30895a8802b0204032830f0bb215dc00880152c2e023c02980650746029451881e901024c3c03b88d50036059c00880651b82331c4dd80d703ea109c50340a5811e0194040805307464c3c03b857700220054b0b80210e461ca403180a502ce142c29280b11da2095c1c640a5865e006204bc3cb248101de03b808f802a4dfc5d540778022014c0328081172a02c403b90d702865644200836f07e101de2bb8011002a585c0298d1300ca01dc3248b2d1376442c1d1407780ca00d4aa181630aee004400a961700a6344c0408b95011e012c8ba807716ae2cb44dd407798da26ea00dc0110e8e42bc8e29590802b005400d90af0aee014c426816f0a9e462c0088f71286a565c0328081261e235400881cd03ea26ea00dc577218a00561d190af00a6042c017910b00ca02045ca801f012e006c00a80771b823074292950480370194040810b00a600bc00d803522162e542bb80210022023c594812312ee28c49ca80a5094a17ec22f8990814b007c017810b08c613a436180b108860c140da867703f23c7200dc01b198e307462b40978102080c1e34081874602c4032805300221dfc87d808109920c1a040c0112ada1d1489d8c9900ca40d486b405b95d22b241d88a7680a7004402996450746016c0298009002202c4198829d0801016e0298011240d014e029874500ca1d2c81a874700220dc402d80810ee20e8c008806508020ee4682957e8103020c00880b123f21dfc00f822104be2e2c20083b9111e0a944f5405b909a014e02980111ee219142bb8065167e462c1d1953708020ee4938405380224804198857700ca04341058ed080831a0417e400780220fe400880071f92014c02093a70bfa170c64f90572752016c06f959d0396027c05182452b1e2cbc73880050102025c64d89ba812f170cace80a5278102060088fc920ae26ec2d784a509ea0aac2b4405b80220fe40208011000e0cec06f8fc900a600dc2b58443274e170c007959d013e0a8408284fb055604b2001c0b7000602e2020c01107f2))) (q (q (ReplayFast.packedGroup 6 0x1ae0048d9a80d300246ad406780123ff202cc0091b1101461278253000d013e027800900a2094c706405184b202d2027c007049e3892023c0090641011600482531c1d00ee0048246805f002494d402d80124a3a015c0091b9d006e11b8f7e801f063cac840078012068c0038009040e006c00789a88037002400d40299a16005200dc0f31c21005e0048044801f002400b8031001200ac00780291cb200ec802826f0036081c5ce402b801200ac01d8a5700a100ae004800f0052396401d900504de006c0158fff00a201a45aa402b801200ac00bcf3f005a002400b8fc880570024007801b19ca339c30881eb1dae256c00985c304660902007c0091f9200240078f3f005a005e004803b002e01449d4802a802f00240148e590076401413a9079105e09bc07182070571003e004801b1bba09dc7f58017005e011c0278b7921aa3ffc02c8d8324ae003c1f28b6c80b3002422490571fe5013e0149002808f002400b802f1bba09dc027821d008d013e0048029007652846ee8e59200a006c5c284ab1ff213dc027847f0b4100be004803b200a006c6728ce70db20144804824d043a17cc86a85730eea1dcc0179596802f002401d9005003607c400b86db00a23fe486a846300b1005e00481f10036019c86a801680cf00246ee8277009e01660538d82809f002419d8029003600dc042814107f20e62023c009087e00ec0288fff00523964802826f0036038c04381d31b063f1c5698047069a0d4c41882b8808f49442dd834b112100ee004801900763cfc00d8ddd0c2e09ec22e8c5d244100ee0048047007603346c140498bde0b62023c0091bba00247ff800900523964135882b102e099c024801b01c6384404c80e70166129c0c28feb04fe1b243da81a28077017c015c101005300246ee8d0b001200ac07f8d831c2200a46ee8fc90036038c6728ce7200a013c02880471e7e016401d404784f2256a01dc1fd008e09a4411402b8012019c04880071ff20cec00d802b0db61b948028fff0c1617c40358655066602fc06280c9017a47cc091803a80d7002403540678012019c035cff9009e1b947ff86db200a0244003801b0fee00243278dd71f8e081c79f81fb151d019e0048ff9009e02440038207094a2f32027c0910036001c015cae30332067c29d8a228037013c033810300ce013c015801b1bae025c37f40678012019c7f9804f1b06006c07184fb0156068c7ff86f30892179c802821726c6224c403800707e601aa053c2131f8d019e0048066812f00246ee95990205013e004802b009e006c04b84fb0156068c7e48007006e58bc05c8409200e175c05384b115c9025e00480970dfe03369d48fc8812f0024015804f00364dac13d8ddc80d308547e3402b801200ac7f980678036415c7e4402b80123cfc03380091ffe00ac6c180691cb203fc25e8ddc80d300242f386cf01c60124133826b02e2074441583dd102e011470881830251019e0048fc900123cfc01593a91b0500b60fd8fc68057002410080090036025c0158067087e00b47f990611f9100b600486cf01c6098c2238fff01563fe2015c009005a00ac7f990571e09019e004804700361b3c0718069101221e40338fff04c617a410281cf1fe63c142f2803f200e2e24abb40678012038c0d180090de2019c802401b80320024066801b1ffd033600480cd1b06377470881f1012e038c326821d20c23cfc7f980ab1ff2040c2238d0b1e4e4014a2888008157002437d81a2803700240668d831bba025c30f8229019e396408184fb0346418400d80aa819f342c38386ff216a13cc1fa40cd8012377436780e30436088479f8fff014e05c472c8d0b01fe1bfa055cff30cba4012053c009040d025e0048fc9012e415ca6c40978012029c0d184f919ca339c6ee94d91722006c937803f0bfe1bfc8318beb0b5a02ac11780970239029e05380cd010602f2066c03709f207b205ec097122502e601b8327043617040df4097800e024600481a2811f0024169404da4c6185c1f14035801202f4986400d801a00c60038009080500360049295253619942fa868b235a010c63e81e7019a373c37c86f5011e10fc4608915006a14842928091182a12741ca859b0fe21dbc391872d06aa00c406c8359293e003482d80b8806b0024047843f11824a5494d8665235a03346e786ed0dea1be42fa868b18fa025c119822f0fe21dbc3bb80d9006a033c02694ed026654b409b85cd0a19036600480311d9a08ac12e821507d22a3a04bc009252a4a6c33285f50d1646b40668dcf0df21bd4047843f118200c4766809f198e0134115825d042a49bc547804b073a0a3a048c5270a4a46ca047c009252a4a6c33291ad019a373c37686f50df217d4345804318fa079c04788c1122a02442928c15093a46cc117859b0fe21dbc391872d06aa00c41ac949f001a048c1a081e10796148a048c009011e4a5494d8665235a03346e786f51d9a00c404b804d04560854548404d80124a540668dcf011e4a6c33291ad0dda1bd437c85f5008631f40f38035019e01349228104809b08b411787f10ede1ddc09c804d293e009441f8090812f002494a80cd1b9e00c40478af5253619948d686f51d9a1bb42fa868b18fa045c339835902661cd4999952d198e0d946e0876f0b9a08cc04b80d9019e127ca76843c81b3) (ReplayFast.packedGroup 6 0x192c77681370646062c376872d0272417c2198d8d04361872006c031007e415c8c880110cfe03f400680050b3a16442cb858d0216028c0bb8c1502f2053c1c1813f00ea003c03b864d20bd0046018800d000a2e4400c84f909ea46442ff803f085200443f88be9043d00460188fd906d1003607e800d20ae006407e800d20ae00142fb867f002200ba007c14509050036018800d0cfe1a8c83180050b3a166c33880a30b22165c2c68177278205e43e085550032464482f84831225003600686810bfe0062006c00500220054006803f005d0036002859d0222003c3dc8b4905fa0e04876801108a6003402381150125003e002800f002316742c885970b1a168c60a400f822200142ce8015005e125422986ed007e1f040078229011e01ac09f810500aa02740ab9361227a494a007c08f00d6020c09f40058062037c00884950bee19fc00786f501fa010c00280d923223bb40c5872d0272417c0c380871b19010e008804300ca00ba007c011001e012c002c0312322001435c907e8097010c007c0110bee1254007808b006203f4017802b0e0602940cd8be8801f00c400884990bee125406f81ab001e012caa7864b0c6e056c1c7810a809700c40d5858f0336012c82f804d01ca042a026c1ab1dda47e4b0b8118809700c404381031a160284085400f802212642fb849501be003c82f80310c9a06ac2c7867f08821c0c0cd810b009a08a40448158801f46440088499092a037c01881ab0b1e1654025872d0e4e0cbc049863725d2045492294c3001d012e018852d06d1004601880192322012c27a905f01be13e424980050d7212342cf818d035617fc008821f031e1bf44fd819b8f6e0bf20c7c03102b62fa20c6c5ff23221bec00a866d031a3bb40c3418d806203663c887f08097036406f804b2c4e012c00c80df0062005410f87050e02342c408822101d9012e01895910062012c04787f0809700c400c85ff2322037c3258eed0096062c3c184750aa212842d6905f232e0da206fd05701be125400c40dfa0ae0634021c0df0032010c83f408b805e215c37a80a50115063682b802f00ca215a0c5c64b0629061e0258314800b142c002905e8227005c089418580622ba20c1c03115b90216042805c83030e74003416588d201720a8c0310fee03dc10f92610055024e0498b0902a206840cc819f136a2a0c9238a24812705440cc8092829b135c93b409382ca053454184a7011e024a0a6ca83030205340a8418182ca0544557805d011e135c2b18b1f25820eac0c084ad0b0215ec63c418190c6219443e88c7267a15f49a3414d829a08d20b9c47302e3484c02e416580622b9405387ba82c7044c37c800882bb11348a540bd802a4ca401740b7806202da02ec0bd00ba2bcc0cc819f00da29e450d80a7028657ac55280618536043202ec06102fa017457a4061806201844748a78820f00c43fb800080bb29e41c8909d02ba2b2c57b81ad033601b4893805d15de045c083415da13a2bdc485834d075245f4036836715dd05360cf8199144a45bc541410d821a053414a8a88829b00c405382be827b1d1c3da86b50d760532099c13d003904360188a8e80431bd437b802081e3112406640bd80622b6a032c38900ca04a2052c031014a195c01540a58062006434081af0f1a2d243f3846f26ce5642045c0310f222fa43f8802a80b300c4052404980620bb2010c0bd00b2111c033401d804203c43f3874706b24ccc9fd86a90d4647d43c0864b0dd601241df810d0266022c00e410d80320b04086816682b300c41b440f1acbe15dc09f40d98032005408493a90979033e01883c2814f00c42bf4081806223a2022c03102a6029c94a85fd008a4e9c04080f70fe600b45c9408182a6033c040821e819f00c405385fd008a06f43fb87f3016e03f418440a7805e020400c404580624a540ac830d036e05740228015235a1fdc3f9878f008d01ae0189590808f00c407e802d004e48244894045806205740ac86b902c601143fb87f324c21dbc02394c301e210d490b4045806205640ae830d0b1a1fdc3f992610eea03643cd87b5008a093c03582511c621b5c715406b80622c641ce8ae2808b00c43f987a90fee1d6493081f1000e011412980a7069209bc134806b0e0e033a0b1c03102ba05642fe80fd0fee0c243f9415d8bfa054c07b9531043d056694a919102b205742d68603296212242a28161806239520aed295232205640189293001617f40a992610e7225dc39a821f0b9a1d14119849b0fe609ecaa34159802a549c25a952c82a700c4401415180622b920a6c1392ad905060188ae2827f00c448940118e5a0042032c00d00c904de3bf87850e9204e209ac4091ce10026004825c80af002402b413180120dca097c00902b104b600481728257002419d412980120ba2021c009008504860048186823b002461d40238012008a08ac0090791009e0048026822700244e1410b80120842045c009011503f600481e68003002400040fb8012267207bc0091ebd03d60048f5481e700240f9401d80120072078c00922e503ae004940281cf0024a0040df801231f206dc0091d9903660049122819f00246e840cd8012383a062c0091c1502f60048ff4816b00247b040b380123fea055c0092001029e0048e128133002477f409780123fda048c0091a4d)) (q (ReplayFast.packedGroup 6 0x4c5c06d8035013211140d4808502c1005601d80cf0036008c0d184a510ae006400a828104fe415c07882c30199008e025803b073a01dc0678089003628040398057093217dc444953100c6008c0178131067a06dc019814e80e700d493080ee80af012c01d839d003e015c1f380c280af245401d80cf003602a406d802f0132111403f8073016a041201dc01f0036015c01d83e7006a1b9406d40cd80e201f407940a3819a093c05140a580b2020c98b4053a62e020c09f403f8e0a4c5c068401b807e497c02585ed0ce6187c04f81ab27520274083801b0d0a15340028053030a024c2d3856502da1c4c0528e7100b1006e01f804b013e4ea408381ab24be17b42e9867f0cca007c01080c3003600f4032877326dd030e2708173026d027e2f680e12a6200ba01fc12b10ae129400c80152752464401f80ed013e030c13e82c30049008e00f85f720ae54c4011402b843e0f9c0154165806a026422280da827354c407b407f80fe04e40b2416f810e03c20a4c5f70be2068a09dc0110d3201d2097c177005d00a601080288157004434b8184807700ec37286db0155033626b8074818b04ec00f40138026052204fc015013e03b2059c165019a031204bc081001d00ee04b86d70165008e09780230daa00ea034c06902dd06c60a2806f207906be8eb8025024e01ec0b341ad818e45fa0d4c5450aa601720d3c085231506961cd835882f305e400f41a3859e1bfc00f4141822204a40a0418b804254740254189818e062c1ed91a68243007c0908188803b007400f415782ae05920cec157003d066e738963f0e2644a40494149817605220b4c069010a05a20c8c08500d2478a0c7c0832079062e1ed818a831b0214078418b818e06420c4c13b02220172084c181019603c2071c0e30a0501b6084806c820b04140364133826601b2094c12900d901fe03f806c82af055c0364087810e01b2039c07300d90216042806c830f13e4036418189da01b20bcc4f300d903fe07f806c80fb01f403640cb819601b2063c0c700d901c6038806c8183030403640c3818601b2064c0c900d902ee05d806c80df01bc036407b80f601b205fc0bf00d905b63e2941e82c71e5484d415f8b4a0d7206ed08f01b9054e21f842480bb119402e414188ce017209dc4ef00b904e620c805c826713dc02e412989e2017203fc07f00b90486324805c810f021c02e411f8836017208ec63900b9046e321805c80e701cc02e41138ae60172083c39d0011040e367806481f7114402f8b2281f302040494083810601b207ac5532211015e02b800681db03b4078c10300d903be090824f046e378a070c6f501a102d692280b502750346010802a819b3584222844b1abd03167bd8f75088e358a054c46900ba002406280a9023e111c1248d42818b11a402e8009018a033422580ee819b046c00440c5888a112484540998132093c1434099818a092c04c40b584fa0b0a054c2491e2d019e26f818280a3014427280cc8037006c03340a39c3a34a471184690251020601080808097012c0cc8a85033e289cb0f8871009502760678008812300840158407043d008601080a280d7038c03540698aea0172010c0a10042054c050813312421f7c03b4053835617cc31981390646014a022c3db20b900c60028914805300c40454021811e04fa000c03d0001005e235805c801300240038163004200a402e8069002e087c02282530df603c406240458012005c10f801f007a00240038677011e2a140cc804a805302a408480a909f6007c00480070cf202a427b816301ea057c50e916f022900860048007002a02a4010806909f6116400f816d1a160402010c0090032418482f85ad000a464405480450a5a04fc04780d0801300240178069013a2e5c04e805d001202440968021089200a204ec069015213ec04e409180d202a437b8091013b13dc0d3409180d21bdc004802f0bf204c408e80a901fa069c92f90e52a4e2ef424b84ed0cc241cc000803d0ee61dec82e8101013a0624836936f01c101a608480a88053024411c80688043031411c80b4801300240008021008a03e401e81070e8e023c0a5813e8043069c004c0f90152002401484fb0226017400b802b20c20082014c1031a161c0a004c0f901521be40048005005103e605481090cca306a054c06d01f203ec0488163055a0ac4054800703060504089c4950dee1be427a811300b905b636986dd0155058e12980908053040c01485f702d90406080816282ef2c9c13c8163884e01b20adc143029105665388199002100860108162801311a4004805c82af13ec02e41498292146209bc4d900e904a6224805c822310c402e406d80da0442092c67703010466140802e803f007c0479563028100a601486fe806300c41f0405b8062016a08ac0310461044601889a8821700c41ab40e580620a2a06fc031021503660188720814b00c4a9e40a38062209a050c0310cad022e0188b86811300c435c40778062241203ac03115bd019601887f680ab00c4564404d80622862025c03115cd011e0188906808700c4481403d80621fca008c0311545003e0188a76801b07dc113810c800b00c4002858d0b2e16442ce80fd0022125433f800d005e028c0bb8387182a05e4ac8813f024a069401e8128801b004433f85f7092a03f48c89057001a) (q (ReplayFast.packedGroup 6 0x4566409f80022a9a01bc001006e003204cc0010229025e0068001099d0256259800c806700cc00640918002042a047c00128b60032046c2f90019022e000958681131a34006408389a6003203fc001121d01f68e4800c80f70a9c0064079a09e0032039d427001900be017800c80e3460c006406f801a00049ac406da2060032033d1050019019633b800c80c319d4006405b8002287202cc4dd0019015e0008af880a31ba4006404f800216ba024c625001901063e3800c807f040c006402d8d320032015c001030500a614f800c80470a8c006401f854a003200ec02300190066000800d28b60492006c001005600a40c281830042006400f8075001a01540578011005a0074053800e804f1e2c025401f803201240008021005a009c06280290306035443e90c70056061400f803f002100d685a800e803f487c00f402d800200a40338018804f00040158029030a00840168011004e01d434e810a804f00b400c806b004e000401480210306035443e90c7002200ac0c2804b14ca00c685a8054804f0004013801900d6050c0148183005a0044015818500420444018803525ee21f4863803f801a012c5328054806b044401485b100ee15942ad809315c2010408f8174801b003400c402d802a0062015c08f003d00a60d08018804f012400c401f80d600660008019003e009c0148021005600b4049804b0332169c53d813f0aca017c042808301aa136c086888106c2189c42e90ff2b2500ae05880188053007c00c83d501cd009e0288018803f000400f81150002007c04595590002007c0138af91606243c00c80ad005202ec06380c1154e0eac34e818b118e232443280950116050c015812302d2135c39d402b80020084ac3933d032100a6000801f0229009e000801f004e032408a402782f2041200fc01f02f204140148019063e0064014801f019605e40108199027e056401380d510fa431c00c8035012600ac0418060806b0064260804a803f00a400f8019033229f2014c1ad216a007c01480c9161a006455483ab00422b3c01a819d00da02141eb40358e86136c2b182f5009500a6000810502f244cc8ba81430051007e00c801f033e04fc053804e803f008400f80ad00c60674013c08500d9007e26884710b4a008400f80d510fe2184013848b007e556401a403f8332006201ac001074100ae00c918b0096466453a40278042007c06a888110ba21ec43f90b9085e158c26885a5003203f4080805f010601ec037844f098e04340ad840d090e06640258a8714fe1f2c0cd81a4803f06740c6401d800205f40c184710b4a008402a818500b61d0c025878b222a0bd446388c90a6614d4432858302fe466a00cc0350002008400c801f00aa060c0bc819d00ea158c06a806310fa220405690c710f6012c1ac94f9012600740c2911514ca003c8bf8010803300040c1801f009619f40108057006a05e40ce802b004e01d406a8063003221fc05688610202057c9a480b9081e01e4570801100b2020c09a40358002060c0368105006a00fc26d80c9010a04fa031c0d727e1015e0008021012203da00fd0b5003e014e04b8092803f00040258021030642d400f81850cfa04fc8c5808521a2035408b887f234a42e4570953b224e033a01fc001007d0146083804a809f284c1958a288083044c090403f8306134403a403d86c601341a98054806b00040778035080e013a004c015001100ee367937880731b3c07140378d9e02f2019c6cf016d007ea8f801e806311e400f402f8d9e51d2016c7e7003d00ae37c801e804f1bcc00f40238d9e00f2006d0b500d500060068001002b029c035400d8002002614b82ad00210016010807502ba4ce2000c0050266061c00f8001021a1894004802701b500060118001000a00840c3800d002a0542006c0010046062409f80830002008c0048005030e0034016806529fd0036097800c802b03f400a8101018e0464016813e802b020c03e90e3027d00060028187000200140c3803d0042060400a802b004200ba00ac021002900be1278e36804700140c38022805b1d1c0048083066a052a013c12d24c20142012c1b1035d005607580d8801300140c3801f0036187c0028181030e04cc26680092752007c010804b0cee041c99c8883113a1ba434780d907a60392004c09f00310016004802d000a073400f803d002a0b240a48138802b0014016803d039a00aa004c4a5005a00140e6803b00a600f407b4005805a03f401d8015006200fc00284a5005e00240b280371b3a4c5c03881050176491401280df27ea2f240468026805f00142528021002a4e2c07080f72752015a016c0fd005a00c400284a50d0219fc03180410dda0ad2016c03301fa00b4082806d017600e40c9402d894a00ec0168053005d018e1ea8032805b1294930802d006700fc01940538cca498487294f502c900fe01d8015000a00fc252938b02ca014c004c0f1248a002201fc021027e034407b821f007e015e92280f0807f020c9d4803e807700540198005094a00ec0179245020900ee0198005094a19fc3408021002a00ec07b938b00fe055c04381ec807749140b7916080670054011c01f00370abc14c80108013002411b80b2802b012c00d8015000a008c0ab8009020e04240514023802a0014252801b0046021c05281648047) (ReplayFast.packedGroup 5 0x36000c0078001000a065402680f9028e065c0c78032800742d40024001800a00d402580090042000c0be8005000201d40cb8013030a0014a6485990d82032c054800b099500060048021094e01ac0038063000202b40824007834e04fa002c009000a004c0c285b300420164003800d0096000c3a3801500224c845e78ae1009a050c5ba40158012003400981850042012c001874700ea03a43479547014d0046004806100ea21fc430815f081a220c44e8013030a008400181130022017400b803901fe245a008c0090026061403b861f023a046c03d809b0d1e0114053400d8026061400288eb0019001e002801301ea0612002c06b000e001403a8111001700242d2802100da220442e856300b210b42a9800f027e0204049818f021a012407d40058aa6003c253813f0102024c0c7810d001201640258b2300be02140248004800f003c029813f00d6012c00485a50042015400a8011075a0064036887d10c601cc03a800b000e0d62005c009002606143c885b300ee3f640128ae1009e002c0bd80bf08f6411c20780a50b3e04f46794019802606143c885b300ee0214a1a809d1fb20094027839302c600da00ac009002606143a3879107a6551c069868f00ea03a40428167207a043c0a280f3024e0272009c04b0012007c00c961f001e1e2c02085ab00c21ea400e800300b201e403a801500264ce443e887f218e42e485e879f17da015200cc0190099007e3d4801100760024025878b0f52028400c804d003a0244001801f0026035443e90c700ce1ec400780c90045004e042801280470ebc8998054803300640aa813e8033002401080590ace4bdc43e90c700320044013961d010601d200cc07d0061004e0048113025205040178070801300ac037809900fe067c02d81430012008c06080130ae2048c0b540138132008c063809f0192015c0168097033e016c00980ad0146050c01081c701164c840a68881010a21ec00c80290126063c08640238132067caac805a80330d3404a8068802742d404c40098016050c00940038126020400c809300a2008c01f8009008e010c00885ab00b2341c440887b10fe42e443e90c70aca031c87e8a632266061401e807901123944409800280a3003c01f80ea8047024c02c803f0b5601846838883113a007c02880650046003a032c68f04b61efc011803a80a300a4086805108c2023430f8023030a021c00780dd0451001e0478065073e001a054c12902e101be0d0802a805f17dc017806f02e1006e00c804a801b006c00640a78276003201dc0ab001900060068001007500e600680010071029600081528147)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32092 : (runProg 6 (evenMask 217) (s32092,get4 s32092 0) p32092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h48 h70 h78 h88 h92 h93 h112 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7788,(R u1 Z3 1)⟩,⟨Z997,Z4891,Z997,Z997⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z5861,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2574,(R (R Z6995 u70 70) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z181,Z3760,Z181,Z181⟩,⟨Z1190,(R (R Z5069 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1943,Z6322,Z1943,Z1943⟩,⟨Z2772,Z7225,Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z4144 u14 14) u78 78),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1332,(R (R (R Z5170 u14 14) u78 78) u126 126),Z1332,Z1332⟩,⟨Z2098,Z6658,Z2098,Z2098⟩,⟨(R Z2890 u88 88),Z7455,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z729 16),Z4692,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1504 93),(R Z5395 u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2309 45),Z6851,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3101 u92 92),Z7623,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3473,Z7838,(R u65 Z31 65)⟩,⟨Z1031,(R (R Z4915 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1775,Z6014,Z1775,Z1775⟩,⟨Z2645,(R Z7021 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1209 24),(R (R Z5103 u14 14) u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1993 u70 70),Z6374,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2810,Z7268,Z2810,Z2810⟩⟩,⟨⟨Z488,(R (R (R Z4182 u14 14) u78 78) u126 126),Z488,Z488⟩,⟨(R Z1359 u92 92),(R (R (R Z5192 u14 14) u78 78) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2197,(R Z6716 u70 70),Z2197,Z2197⟩,⟨Z2970,Z7482,Z2970,Z2970⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (R Z4752 u14 14) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R u93 Z1546 93),Z5550,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2329,(R Z6898 u70 70),Z2329,Z2329⟩,⟨Z3180,Z7703,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3575,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u22 Z1102 22),Z4979,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1838,(R Z6086 u70 70),Z1838,Z1838⟩,⟨Z2667,Z7073,Z2667,Z2667⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1278,(R (R Z5123 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2041,(R Z6494 u92 92),Z2041,Z2041⟩,⟨Z2833,Z7409,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z542 107),Z4392,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1414,Z5289,Z1414,Z1414⟩,⟨(R u107 Z2228 107),Z6787,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3009 43),Z7538,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z933,Z4780,Z933,Z933⟩,⟨Z1604,Z5651,Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z6938 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R Z7733 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,Z3672,Z158,Z158⟩,⟨(R u24 Z1151 24),Z5044,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1880,Z6198,Z1880,Z1880⟩,⟨(R u113 Z2712 113),Z7168,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z4060,Z352,Z352⟩,⟨Z1312,(R (R Z5151 u14 14) u78 78),Z1312,Z1312⟩,⟨(R u48 Z2066 48),Z6574,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R u24 Z2856 24),Z7438,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z589,(R Z4584 u126 126),Z589,Z589⟩,⟨Z1431,Z5356,Z1431,Z1431⟩,⟨(R u43 Z2246 43),Z6812,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3070,Z7598,Z3070,Z3070⟩⟩,⟨⟨Z980,(R Z4836 u126 126),Z980,Z980⟩,⟨(R u24 Z1630 24),Z5778,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2522,(R Z6964 u70 70),Z2522,Z2522⟩,⟨(R u48 Z3281 48),(R Z7761 u92 92),(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7793,(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),(R Z4901 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5871 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7000 u70 70) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z3769,Z187,Z187⟩,⟨(R Z1195 u88 88),(R (R Z5074 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1964,Z6334,Z1964,Z1964⟩,⟨(R (R Z2784 u86 86) u126 126),Z7241,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z4152 u14 14) u78 78),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1340,(R (R Z5175 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6686,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z7459,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z764,Z4728,Z764,Z764⟩,⟨(R u93 Z1510 93),Z5404,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2315 109),Z6855,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7629,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7844,(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4920 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1781,(R Z6042 u70 70),Z1781,Z1781⟩,⟨Z2649,(R Z7026 u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u22 Z263 22),Z3860,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R Z5108 u14 14) u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2002,Z6388,Z2002,Z2002⟩,⟨Z2818,Z7284,Z2818,Z2818⟩⟩,⟨⟨Z500,Z4216,Z500,Z500⟩,⟨Z1364,Z5207,Z1364,Z1364⟩,⟨Z2202,(R Z6725 u70 70),Z2202,Z2202⟩,⟨Z2986,Z7486,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4758 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,Z5585,Z1579,Z1579⟩,⟨(R u45 Z2335 45),(R (R Z6907 u70 70) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7714,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3610,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u22 Z1106 22) 24),Z4984,(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1853,Z6110,Z1853,Z1853⟩,⟨Z2671,Z7098,Z2671,Z2671⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨Z1283,(R (R Z5128 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2047,Z6520,Z2047,Z2047⟩,⟨Z2837,Z7414,Z2837,Z2837⟩⟩,⟨⟨(R u107 Z551 107),(R Z4464 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,(R Z5310 u126 126),Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z6793,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),Z7563,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z957,Z4789,Z957,Z957⟩,⟨Z1608,Z5706,Z1608,Z1608⟩,⟨(R u113 Z2510 113),(R Z6942 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u48 Z3267 48),(R Z7739 u92 92),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,⟨(R u24 Z1155 24),(R Z5054 u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1886,Z6220,Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7192 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4088,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1316,(R (R Z5156 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2076,Z6590,Z2076,Z2076⟩,⟨Z2861,Z7442,Z2861,Z2861⟩⟩,⟨⟨(R Z613 u80 80),Z4612,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1436,Z5374,Z1436,Z1436⟩,⟨(R u43 Z2250 43),Z6833,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3075,Z7602,Z3075,Z3075⟩⟩,⟨⟨Z984,Z4848,Z984,Z984⟩,⟨(R u24 Z1636 24),(R Z5786 u126 126),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2526 49),(R Z6968 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3297,(R Z7768 u92 92),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7821,(R u65 Z23 65)⟩,⟨Z1005,(R (R Z4905 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1754,Z5978,Z1754,Z1754⟩,⟨(R u113 Z2605 113),(R Z7005 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z191,Z3795,Z191,Z191⟩,⟨(R Z1199 u88 88),(R (R Z5079 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z6346,Z1975,Z1975⟩,⟨Z2789,Z7246,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4160 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R (R Z5180 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6694,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7468,Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),Z4737,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1516 93),(R Z5413 u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2321 109),Z6871,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7688 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,Z7851,(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),Z4940,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u107 Z1815 107),(R Z6052 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2654,(R Z7031 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (R (R Z5113 u14 14) u78 78) u126 126),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R Z2020 u47 47),(R Z6410 u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2822,Z7398,Z2822,Z2822⟩⟩,⟨⟨(R Z507 u78 78),(R Z4248 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R Z5245 u126 126),Z1385,Z1385⟩,⟨Z2206,Z6742,Z2206,Z2206⟩,⟨(R Z2993 u126 126),(R Z7522 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4762 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z5595,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6913 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3235 u47 47),Z7723,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1110 22) 24),Z4999,(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1862,Z6138,Z1862,Z1862⟩,⟨Z2675,(R Z7136 u92 92),Z2675,Z2675⟩⟩,⟨⟨Z343,Z3984,Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u48 Z2051 48),(R Z6538 u92 92),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2841,Z7419,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z558 107),Z4492,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1422,Z5330,Z1422,Z1422⟩,⟨(R u107 Z2238 107),Z6800,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z7583,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z962,Z4798,Z962,Z962⟩,⟨(R u93 Z1612 93),Z5758,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2514 113),(R Z6950 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u48 Z3272 48),(R Z7746 u92 92),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨Z173,Z3716,Z173,Z173⟩,⟨Z1160,(R (R Z5059 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u45 Z1892 45),Z6300,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,Z7200,Z2731,Z2731⟩⟩,⟨⟨Z366,(R (R Z4124 u14 14) u78 78),Z366,Z366⟩,⟨Z1320,(R (R Z5161 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2082,Z6600,Z2082,Z2082⟩,⟨Z2871,(R Z7446 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4636,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1495 93),(R Z5380 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2272 107),(R Z6839 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3080,Z7610,Z3080,Z3080⟩⟩,⟨⟨Z989,(R Z4866 u126 126),Z989,Z989⟩,⟨(R u24 (R u16 Z1642 16) 24),Z5792,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u113 Z2551 113),(R Z6983 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3313 u112 112) u126 126),Z7777,(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,Z7833,(R u65 Z27 65)⟩,⟨Z1009,(R (R Z4911 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R Z7010 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R Z5085 u14 14) u78 78),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1986,(R Z6362 u92 92),Z1986,Z1986⟩,⟨Z2797,(R Z7253 u92 92),Z2797,Z2797⟩⟩,⟨⟨Z474,(R (R Z4174 u14 14) u78 78),Z474,Z474⟩,⟨(R Z1354 u92 92),(R (R (R Z5188 u14 14) u78 78) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2177,Z6710,Z2177,Z2177⟩,⟨Z2958,Z7477,Z2958,Z2958⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4748,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R u22 Z1530 22),Z5522,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2325 109),(R Z6887 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3171,(R Z7693 u92 92),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z4950 u126 126),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u107 Z1828 107),(R Z6066 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,(R Z7036 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z325,Z3876,Z325,Z325⟩,⟨(R u24 Z1226 24),(R (R Z5118 u14 14) u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2029,Z6426,Z2029,Z2029⟩,⟨Z2829,Z7405,Z2829,Z2829⟩⟩,⟨⟨(R Z511 u78 78),Z4375,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1409 u92 92),Z5273,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2222 43),Z6779,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2997 u126 126),(R Z7529 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z924,(R (R Z4767 u14 14) u78 78),Z924,Z924⟩,⟨(R u93 Z1600 93),Z5647,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u48 (R Z2456 u47 47) 48),(R Z6933 u70 70),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3258,Z7727,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1115 22),Z5020,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1875,Z6174,Z1875,Z1875⟩,⟨Z2679,Z7141,Z2679,Z2679⟩⟩,⟨⟨Z348,Z4040,Z348,Z348⟩,⟨Z1308,(R (R Z5137 u14 14) u78 78),Z1308,Z1308⟩,⟨(R u48 Z2057 48),(R Z6556 u92 92),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u24 Z2849 24),(R Z7434 u92 92),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u16 Z576 16),Z4554,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1426,Z5342,Z1426,Z1426⟩,⟨Z2242,(R Z6808 u92 92),Z2242,Z2242⟩,⟨Z3052,(R Z7588 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z970,Z4823,Z970,Z970⟩,⟨Z1617,(R Z5766 u126 126),Z1617,Z1617⟩,⟨(R u113 Z2518 113),(R Z6960 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3277,(R Z7755 u92 92),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z177,Z3739,Z177,Z177⟩,⟨Z1186,(R (R Z5064 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u109 Z1930 109),(R Z6312 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u22 Z2750 22),Z7218,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z4136 u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1324,(R (R Z5165 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2091,Z6614,Z2091,Z2091⟩,⟨Z2880,(R Z7450 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4680,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5386,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2294 u112 112),(R Z6846 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3092,Z7617,Z3092,Z3092⟩⟩,⟨⟨Z993,(R Z4874 u126 126),Z993,Z993⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5832,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2555 113),(R Z6988 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,Z7783,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7790,(R u1 Z8 1)⟩,⟨Z998,Z4898,Z998,Z998⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5862 u126 126),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2575,(R (R Z6996 u70 70) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z184,Z3761,Z184,Z184⟩,⟨Z1191,(R (R Z5070 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1955,Z6326,Z1955,Z1955⟩,⟨(R Z2781 u126 126),Z7226,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4149 u14 14) u78 78),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1333,(R (R Z5171 u14 14) u78 78),Z1333,Z1333⟩,⟨(R Z2099 u112 112),Z6662,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2891 u88 88),Z7456,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z730 16),Z4712,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1506 93),Z5397,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6852,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z3102 u92 92),Z7625,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7839,(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4917 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1777,(R Z6030 u70 70),Z1777,Z1777⟩,⟨Z2646,(R Z7022 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1210 24),(R (R Z5105 u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1994 u70 70),Z6382,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2815,Z7274,Z2815,Z2815⟩⟩,⟨⟨Z489,(R (R (R Z4184 u14 14) u78 78) u126 126),Z489,Z489⟩,⟨Z1360,Z5194,Z1360,Z1360⟩,⟨Z2199,(R Z6720 u70 70),Z2199,Z2199⟩,⟨Z2975,Z7483,Z2975,Z2975⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4754 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z5582 u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z6902 u70 70),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3181,Z7708,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u22 Z1103 22),Z4981,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1843,(R Z6094 u70 70),Z1843,Z1843⟩,⟨Z2668,Z7078,Z2668,Z2668⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨(R Z1279 u29 29),(R (R Z5124 u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2043,Z6498,Z2043,Z2043⟩,⟨Z2834,Z7410,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z545 107),Z4408,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1415,Z5291,Z1415,Z1415⟩,⟨(R u107 Z2229 107),Z6788,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z7557,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z934 u86 86),Z4781,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1605,(R Z5652 u126 126),Z1605,Z1605⟩,⟨(R u113 Z2507 113),(R Z6939 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3264,(R Z7734 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨(R u24 Z1152 24),(R Z5045 u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1882,Z6208,Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z7188,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,⟨Z1313,(R (R Z5153 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u48 Z2067 48),Z6582,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R u24 Z2858 24),Z7439,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z593,Z4588,Z593,Z593⟩,⟨Z1432,Z5360,Z1432,Z1432⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6813,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3072,Z7599,Z3072,Z3072⟩⟩,⟨⟨Z981,Z4839,Z981,Z981⟩,⟨(R u16 Z1631 16),Z5783,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2523 49),(R Z6965 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u48 Z3283 48),(R Z7763 u92 92),(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7795,(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),Z4902,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5872 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7002 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z188,Z3773,Z188,Z188⟩,⟨(R Z1196 u88 88),(R (R Z5075 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,Z6336,Z1967,Z1967⟩,⟨(R (R Z2785 u86 86) u126 126),Z7242,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z406,(R (R Z4154 u14 14) u78 78),Z406,Z406⟩,⟨Z1341,(R (R (R Z5176 u14 14) u78 78) u126 126),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6688,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z7460,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4732 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1513 93),Z5405,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2316 109),Z6857,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),Z7630,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7845,(R u1 Z38 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4925,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1782,(R Z6044 u70 70),Z1782,Z1782⟩,⟨Z2650,(R Z7027 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R Z269 u14 14),Z3861,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R Z5109 u14 14) u78 78),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2006,Z6394,Z2006,Z2006⟩,⟨Z2819,Z7287,Z2819,Z2819⟩⟩,⟨⟨Z501,Z4224,Z501,Z501⟩,⟨Z1365,Z5222,Z1365,Z1365⟩,⟨Z2203,(R Z6727 u70 70),Z2203,Z2203⟩,⟨Z2987,Z7488,Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4759 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1581,(R Z5586 u126 126),Z1581,Z1581⟩,⟨(R u45 Z2337 45),(R Z6908 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3220,Z7718,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3611,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u22 Z1107 22) 24),Z4988,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1856,Z6114,Z1856,Z1856⟩,⟨Z2672,Z7103,Z2672,Z2672⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨(R u93 Z1286 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z6526,Z2048,Z2048⟩,⟨Z2838,Z7415,Z2838,Z2838⟩⟩,⟨⟨(R u107 Z554 107),Z4474,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,Z5311,Z1419,Z1419⟩,⟨(R u107 Z2234 107),(R Z6796 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),(R Z7578 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z958,Z4791,Z958,Z958⟩,⟨(R u93 Z1609 93),(R Z5707 u126 126),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2511 113),(R Z6943 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3268,(R Z7740 u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z166,Z3708,Z166,Z166⟩,⟨(R u24 Z1156 24),Z5055,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1887,Z6294,Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7193,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4092,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1317,(R (R Z5157 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2078,Z6594,Z2078,Z2078⟩,⟨Z2867,Z7443,Z2867,Z2867⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4616 u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1439,Z5376,Z1439,Z1439⟩,⟨(R u43 Z2252 43),Z6834,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3077,Z7603,Z3077,Z3077⟩⟩,⟨⟨Z985,Z4860,Z985,Z985⟩,⟨(R u16 Z1637 16),Z5787,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2530 49),(R Z6969 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3299,Z7772,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z7828,(R u65 Z24 65)⟩,⟨(R u24 Z1006 24),(R (R Z4907 u14 14) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1756,Z5988,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z7006 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z192,Z3799,Z192,Z192⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (R Z5080 u14 14) u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1980,Z6348,Z1980,Z1980⟩,⟨Z2792,Z7247,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4164 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,(R (R (R Z5181 u14 14) u78 78) u126 126),Z1351,Z1351⟩,⟨Z2155,Z6696,Z2155,Z2155⟩,⟨Z2946,Z7469,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4738,Z776,Z776⟩,⟨(R u93 Z1517 93),(R Z5415 u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2322 109),Z6872,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7689 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,Z7852,(R u1 Z42 1)⟩,⟨(R Z1091 u86 86),Z4942,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u107 Z1818 107),(R Z6058 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2659,(R Z7032 u70 70),Z2659,Z2659⟩⟩,⟨⟨Z321,Z3873,Z321,Z321⟩,⟨(R u24 Z1218 24),(R (R Z5114 u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2021 u47 47),Z6414,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2823,Z7400,Z2823,Z2823⟩⟩,⟨⟨(R Z508 u78 78),Z4266,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1397,Z5250,Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z6751,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2994 u126 126),(R Z7525 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z883,(R (R Z4764 u14 14) u78 78),Z883,Z883⟩,⟨Z1592,(R Z5596 u126 126),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6915 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3236 u47 47),Z7724,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u22 Z1111 22) 24),(R Z5000 u126 126),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1866,Z6148,Z1866,Z1866⟩,⟨Z2676,Z7138,Z2676,Z2676⟩⟩,⟨⟨Z344,Z3988,Z344,Z344⟩,⟨(R u93 Z1293 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2052,(R Z6550 u92 92),Z2052,Z2052⟩,⟨(R u24 Z2844 24),Z7420,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z559,Z4502,Z559,Z559⟩,⟨Z1423,Z5333,Z1423,Z1423⟩,⟨(R u107 Z2239 107),Z6801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),Z7584,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z967,Z4814,Z967,Z967⟩,⟨(R u93 Z1613 93),(R Z5759 u126 126),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2515 113),(R Z6954 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u48 Z3274 48),(R Z7749 u92 92),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨Z174,Z3718,Z174,Z174⟩,⟨Z1165,(R (R Z5060 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z1918 109),Z6306,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z7201,Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z4126 u14 14) u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1321,(R (R Z5162 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2085,Z6602,Z2085,Z2085⟩,⟨Z2874,(R Z7447 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z657 109),Z4640,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1496 93),Z5381,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2276 107),(R Z6842 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3083,Z7612,Z3083,Z3083⟩⟩,⟨⟨(R u24 Z990 24),Z4867,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 Z1643 24),Z5798,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u113 Z2552 113),(R Z6985 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7778,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3415,Z7834,(R u65 Z28 65)⟩,⟨Z1018,(R (R Z4912 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1771,Z6006,Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R Z7012 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1206 24),(R (R (R Z5086 u14 14) u78 78) u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1990,(R Z6364 u92 92),Z1990,Z1990⟩,⟨Z2801,(R Z7255 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z475,(R (R Z4176 u14 14) u78 78),Z475,Z475⟩,⟨(R Z1355 u92 92),(R (R Z5189 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2178,Z6712,Z2178,Z2178⟩,⟨Z2959,Z7478,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z794 16),(R Z4749 u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1532,Z5529,Z1532,Z1532⟩,⟨(R u109 Z2326 109),(R Z6892 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3173,(R Z7695 u92 92),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u22 Z1099 22) 24),Z4966,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u107 Z1830 107),(R Z6068 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2663,Z7049,Z2663,Z2663⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1254,(R (R Z5119 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨Z2830,Z7406,Z2830,Z2830⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨(R Z1410 u92 92),Z5274,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6782,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2998 u126 126),(R Z7530 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z930 u86 86),Z4768,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u93 Z1601 93),(R Z5648 u126 126),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2490 49),(R Z6935 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z7728,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5032,Z1148,Z1148⟩,⟨Z1876,Z6178,Z1876,Z1876⟩,⟨Z2680,Z7142,Z2680,Z2680⟩⟩,⟨⟨Z349,(R Z4044 u126 126),Z349,Z349⟩,⟨Z1309,(R (R Z5148 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u48 Z2060 48),(R Z6562 u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u24 Z2850 24),Z7435,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 Z577 16),Z4562,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1427,Z5349,Z1427,Z1427⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6809,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3063,(R Z7593 u92 92),Z3063,Z3063⟩⟩,⟨⟨Z971,(R Z4824 u126 126),Z971,Z971⟩,⟨Z1618,Z5767,Z1618,Z1618⟩,⟨(R u113 Z2519 113),(R (R Z6961 u70 70) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u48 Z3278 48),(R Z7757 u92 92),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1187,(R (R Z5065 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u109 Z1931 109),Z6314,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u22 Z2752 22),Z7220,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4138 u14 14) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1325,(R (R Z5166 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2094,Z6622,Z2094,Z2094⟩,⟨Z2883,(R Z7451 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4684,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1500 93),Z5389,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2299 45),(R Z6847 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3095,Z7618,Z3095,Z3095⟩⟩,⟨⟨(R u24 Z994 24),Z4879,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5837 u126 126),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2556 113),(R Z6990 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7791,(R u1 Z9 1)⟩,⟨Z999,(R Z4899 u126 126),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5869 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6997 u70 70) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,⟨Z1192,(R (R (R Z5071 u14 14) u78 78) u126 126),Z1192,Z1192⟩,⟨Z1956,Z6330,Z1956,Z1956⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7238 u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z4150 u14 14) u78 78),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1338,(R (R Z5172 u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2100 u112 112),Z6674,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2892 u88 88),Z7457,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4716 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1507 93),Z5399,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2313 109),Z6853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3103 u92 92),Z7627,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7841,(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4918 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1779,(R Z6034 u70 70),Z1779,Z1779⟩,⟨Z2647,(R Z7023 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1211 24),(R (R Z5106 u14 14) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z1995 u70 70),Z6384,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2816,Z7281,Z2816,Z2816⟩⟩,⟨⟨Z495,(R (R Z4186 u14 14) u78 78),Z495,Z495⟩,⟨Z1361,Z5196,Z1361,Z1361⟩,⟨Z2200,(R (R Z6721 u70 70) u92 92),Z2200,Z2200⟩,⟨Z2976,Z7484,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4755 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5583,Z1572,Z1572⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z6904 u70 70),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3182,Z7712,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1104 22),Z4982,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1849,(R Z6098 u70 70),Z1849,Z1849⟩,⟨Z2669,Z7086,Z2669,Z2669⟩⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,⟨(R Z1280 u29 29),(R (R (R Z5125 u14 14) u78 78) u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2044,Z6502,Z2044,Z2044⟩,⟨Z2835,Z7412,Z2835,Z2835⟩⟩,⟨⟨(R u107 Z547 107),Z4448,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1416,Z5300,Z1416,Z1416⟩,⟨(R u107 Z2230 107),Z6789,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),Z7561,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z936,Z4783,Z936,Z936⟩,⟨Z1606,Z5669,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6940 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3265,(R Z7736 u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨(R u24 Z1153 24),(R Z5052 u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1884,Z6216,Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z7189,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,Z4076,Z354,Z354⟩,⟨Z1314,(R (R Z5154 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u48 Z2069 48),Z6586,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R u24 Z2859 24),Z7440,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z606,Z4592,Z606,Z606⟩,⟨Z1434,Z5362,Z1434,Z1434⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6814,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3073,Z7600,Z3073,Z3073⟩⟩,⟨⟨Z982,Z4841,Z982,Z982⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5784 u126 126),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u49 Z2524 49),(R Z6966 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u48 Z3284 48),(R Z7764 u92 92),(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7813,(R u65 Z21 65)⟩,⟨Z1003,(R Z4903 u126 126),Z1003,Z1003⟩,⟨Z1731,Z5964,Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z7003 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z3793,Z189,Z189⟩,⟨(R Z1197 u88 88),(R (R Z5076 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,Z6338,Z1970,Z1970⟩,⟨(R (R Z2786 u86 86) u126 126),Z7243,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4156 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R (R Z5177 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6690,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z7464,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4733 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1514 93),Z5407,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3143 109),Z7631,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7848,(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z4927,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1784,(R Z6046 u70 70),Z1784,Z1784⟩,⟨Z2651,(R Z7029 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R Z5111 u14 14) u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨(R Z2017 u47 47),Z6398,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2820,Z7288,Z2820,Z2820⟩⟩,⟨⟨Z505,Z4244,Z505,Z505⟩,⟨Z1371,Z5241,Z1371,Z1371⟩,⟨Z2204,(R Z6729 u70 70),Z2204,Z2204⟩,⟨Z2988,Z7492,Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4760 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,Z5588,Z1589,Z1589⟩,⟨(R u109 Z2360 109),(R Z6910 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3232 u47 47),Z7719,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z4989 u126 126),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1858,(R Z6130 u92 92),Z1858,Z1858⟩,⟨Z2673,Z7123,Z2673,Z2673⟩⟩,⟨⟨Z340,(R (R Z3978 u14 14) u78 78),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z5130 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,(R Z6534 u92 92),Z2049,Z2049⟩,⟨Z2839,Z7417,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z556 107),Z4480,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1420,(R Z5312 u126 126),Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z6797,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z7581,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z959,Z4796,Z959,Z959⟩,⟨(R u93 Z1610 93),Z5753,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2512 113),(R Z6944 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u48 Z3270 48),(R Z7744 u92 92),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨Z167,Z3710,Z167,Z167⟩,⟨(R u24 Z1157 24),(R Z5056 u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R u113 Z2725 113),Z7196,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4108,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1318,(R (R Z5158 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2079,Z6596,Z2079,Z2079⟩,⟨Z2868,(R Z7444 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R Z615 u92 92),Z4620,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1493 93),Z5378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2270 107),Z6835,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3078,Z7604,Z3078,Z3078⟩⟩,⟨⟨Z986,Z4864,Z986,Z986⟩,⟨(R u24 (R u16 Z1639 16) 24),(R Z5788 u126 126),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2549 113),(R Z6970 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3308,Z7775,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,Z7829,(R u65 Z25 65)⟩,⟨(R u24 Z1007 24),(R (R Z4908 u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1768,(R Z5990 u92 92),Z1768,Z1768⟩,⟨(R u113 Z2613 113),(R Z7007 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z193,Z3800,Z193,Z193⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (R Z5082 u14 14) u78 78),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1981,Z6350,Z1981,Z1981⟩,⟨Z2795,(R Z7248 u92 92),Z2795,Z2795⟩⟩,⟨⟨Z455,(R (R Z4166 u14 14) u78 78),Z455,Z455⟩,⟨Z1352,(R (R Z5182 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2175,Z6698,Z2175,Z2175⟩,⟨Z2947,Z7472,Z2947,Z2947⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4739,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u93 Z1518 93),Z5416,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2323 109),Z6879,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7691 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),Z4946,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u107 Z1819 107),(R (R Z6062 u70 70) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2660,(R Z7033 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z323,Z3874,Z323,Z323⟩,⟨(R u24 Z1219 24),(R (R Z5115 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2026,Z6416,Z2026,Z2026⟩,⟨Z2827,(R Z7401 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z509,Z4280,Z509,Z509⟩,⟨(R Z1407 u92 92),Z5268,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2212 43),Z6758,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2995 u126 126),(R Z7526 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4765 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1593 u29 29),Z5614,(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6916 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3246,Z7725,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1112 22),Z5018,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1869,Z6154,Z1869,Z1869⟩,⟨Z2677,Z7139,Z2677,Z2677⟩⟩,⟨⟨Z346,Z4012,Z346,Z346⟩,⟨Z1304,(R (R Z5135 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2053,(R Z6552 u92 92),Z2053,Z2053⟩,⟨Z2846,Z7421,Z2846,Z2846⟩⟩,⟨⟨Z565,(R Z4506 u126 126),Z565,Z565⟩,⟨Z1424,Z5336,Z1424,Z1424⟩,⟨(R u107 Z2240 107),Z6805,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),Z7586,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z968,Z4816,Z968,Z968⟩,⟨(R u93 Z1614 93),Z5760,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2516 113),(R Z6955 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3275,(R Z7750 u92 92),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z1167,(R (R Z5061 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z1924 109),Z6308,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,Z7216,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4128 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1322,(R (R (R Z5163 u14 14) u78 78) u126 126),Z1322,Z1322⟩,⟨Z2087,Z6608,Z2087,Z2087⟩,⟨Z2877,(R Z7448 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z659 109),(R Z4644 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1497 93),Z5382,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2277 107),(R Z6843 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3089,Z7613,Z3089,Z3089⟩⟩,⟨⟨Z991,Z4868,Z991,Z991⟩,⟨(R u24 (R u16 Z1645 16) 24),(R Z5816 u126 126),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u113 Z2553 113),(R Z6986 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3315 u112 112),Z7781,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3417,Z7835,(R u65 Z29 65)⟩,⟨Z1019,(R (R Z4913 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1772,Z6008,Z1772,Z1772⟩,⟨Z2626,(R Z7016 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z3829,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 Z1207 24),(R (R Z5087 u14 14) u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1991 u70 70),Z6366,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,(R Z7256 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z483,(R (R Z4178 u14 14) u78 78),Z483,Z483⟩,⟨(R Z1356 u92 92),(R (R (R Z5190 u14 14) u78 78) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2193,(R Z6713 u70 70),Z2193,Z2193⟩,⟨Z2962,Z7479,Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4750,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u22 Z1534 22),Z5547,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2327 109),(R Z6895 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3176,(R Z7696 u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1100 22),Z4975,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(R Z6074 u70 70),Z1833,Z1833⟩,⟨Z2664,Z7069,Z2664,Z2664⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨(R Z1275 u29 29),(R (R Z5120 u14 14) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2034,Z6434,Z2034,Z2034⟩,⟨Z2831,Z7407,Z2831,Z2831⟩⟩,⟨⟨(R u43 Z522 43),Z4382,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1411 u92 92),Z5284,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2226 107),Z6784,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z7534,Z2999,Z2999⟩⟩,⟨⟨(R Z931 u86 86),Z4772,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u93 Z1602 93),Z5649,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2496 49),(R (R Z6936 u70 70) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3261,Z7729,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,⟨(R u24 Z1149 24),Z5033,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1877,Z6182,Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z7144,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z350,(R (R Z4050 u14 14) u78 78),Z350,Z350⟩,⟨Z1310,(R (R Z5149 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u48 Z2063 48),(R Z6568 u92 92),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u24 Z2853 24),Z7436,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z579,Z4576,Z579,Z579⟩,⟨Z1428,Z5353,Z1428,Z1428⟩,⟨(R u43 Z2244 43),Z6810,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3065,(R Z7595 u92 92),Z3065,Z3065⟩⟩,⟨⟨Z972,Z4825,Z972,Z972⟩,⟨Z1625,Z5771,Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R Z6962 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3279,(R Z7759 u92 92),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z179,Z3758,Z179,Z179⟩,⟨Z1188,(R (R Z5066 u14 14) u78 78),Z1188,Z1188⟩,⟨(R u109 Z1936 109),Z6316,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u22 Z2754 22),Z7222,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R Z4140 u14 14) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1326,(R (R Z5168 u14 14) u78 78),Z1326,Z1326⟩,⟨(R Z2096 u112 112),Z6626,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2888 u88 88),(R Z7452 u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z724,(R Z4688 u126 126),Z724,Z724⟩,⟨(R u93 Z1501 93),Z5390,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2300 45),Z6849,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3099,Z7619,Z3099,Z3099⟩⟩,⟨⟨(R u24 Z995 24),Z4880,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5858 u126 126),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2557 113),(R Z6991 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,Z7786,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7792,(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),Z4900,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5870,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6999 u70 70) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,⟨Z1193,(R (R Z5072 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1962,Z6332,Z1962,Z1962⟩,⟨(R Z2783 u86 86),Z7239,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4151 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1339,(R (R Z5174 u14 14) u78 78),Z1339,Z1339⟩,⟨(R Z2101 u112 112),Z6682,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2893,Z7458,Z2893,Z2893⟩⟩,⟨⟨Z761,(R Z4724 u126 126),Z761,Z761⟩,⟨(R u93 Z1509 93),Z5402,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2314 109),Z6854,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3104 u92 92),Z7628,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7843,Z35⟩,⟨(R Z1038 u88 88),(R (R (R Z4919 u14 14) u78 78) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1780,(R Z6036 u70 70),Z1780,Z1780⟩,⟨Z2648,(R Z7025 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R Z244 u70 70),Z3859,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R Z5107 u14 14) u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1996,Z6386,Z1996,Z1996⟩,⟨Z2817,Z7283,Z2817,Z2817⟩⟩,⟨⟨Z499,(R (R Z4188 u14 14) u78 78),Z499,Z499⟩,⟨Z1362,Z5201,Z1362,Z1362⟩,⟨Z2201,(R Z6722 u70 70),Z2201,Z2201⟩,⟨Z2982,Z7485,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4756 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R Z5584 u126 126),Z1577,Z1577⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z6906 u70 70),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3184,Z7713,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1105 22),Z4983,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1850,(R Z6100 u70 70),Z1850,Z1850⟩,⟨Z2670,Z7091,Z2670,Z2670⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R u93 Z1281 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z6518,Z2046,Z2046⟩,⟨Z2836,(R Z7413 u92 92),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z548 107),Z4460,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1417,(R Z5301 u126 126),Z1417,Z1417⟩,⟨(R u107 Z2232 107),Z6792,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),Z7562,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z941,Z4785,Z941,Z941⟩,⟨Z1607,(R Z5705 u126 126),Z1607,Z1607⟩,⟨(R u113 Z2509 113),(R Z6941 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3266,(R Z7737 u92 92),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z162,Z3690,Z162,Z162⟩,⟨(R u24 Z1154 24),Z5053,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1885,Z6218,Z1885,Z1885⟩,⟨(R u113 Z2718 113),Z7191,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4084,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1315,(R (R (R Z5155 u14 14) u78 78) u126 126),Z1315,Z1315⟩,⟨Z2072,Z6588,Z2072,Z2072⟩,⟨(R u24 Z2860 24),Z7441,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4596,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1435,Z5373,Z1435,Z1435⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6832,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3074,Z7601,Z3074,Z3074⟩⟩,⟨⟨Z983,Z4846,Z983,Z983⟩,⟨(R u24 Z1634 24),Z5785,(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u49 Z2525 49),(R Z6967 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3295,(R Z7765 u92 92),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7815,(R u65 Z22 65)⟩,⟨Z1004,(R (R Z4904 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1742,Z5970,Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z7004 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z190,Z3794,Z190,Z190⟩,⟨(R Z1198 u88 88),(R (R Z5078 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1972,Z6342,Z1972,Z1972⟩,⟨Z2787,Z7244,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4158 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5179 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6692,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z7466,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4734,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1515 93),Z5412,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2320 109),Z6870,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),Z7632,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7850,(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R Z4935 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u43 Z1789 43),(R Z6050 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2653,(R Z7030 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z310,Z3866,Z310,Z310⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R Z5112 u14 14) u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R Z2018 u47 47),Z6406,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2821,Z7289,Z2821,Z2821⟩⟩,⟨⟨(R Z506 u78 78),(R Z4246 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,Z5244,Z1383,Z1383⟩,⟨Z2205,Z6739,Z2205,Z2205⟩,⟨Z2992,Z7518,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4761 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,Z5590,Z1590,Z1590⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6912 u70 70),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨(R Z3234 u47 47),Z7721,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u22 Z1109 22) 24),Z4992,(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1859,Z6134,Z1859,Z1859⟩,⟨Z2674,Z7124,Z2674,Z2674⟩⟩,⟨⟨Z341,(R (R Z3980 u14 14) u78 78),Z341,Z341⟩,⟨Z1290,(R (R Z5131 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2050,(R Z6536 u92 92),Z2050,Z2050⟩,⟨Z2840,Z7418,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z557 107),Z4484,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1421,Z5328,Z1421,Z1421⟩,⟨(R u107 Z2237 107),Z6798,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),Z7582,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z960,(R Z4797 u126 126),Z960,Z960⟩,⟨(R u93 Z1611 93),Z5755,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2513 113),(R Z6945 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3271,(R Z7745 u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z172,Z3713,Z172,Z172⟩,⟨(R u24 Z1158 24),(R (R Z5057 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1889,Z6298,Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7198,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4122 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1319,(R (R Z5159 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2081,Z6598,Z2081,Z2081⟩,⟨Z2869,(R Z7445 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4624,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),Z5379,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2271 107),Z6836,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3079,Z7608,Z3079,Z3079⟩⟩,⟨⟨Z988,Z4865,Z988,Z988⟩,⟨(R u16 Z1641 16),Z5789,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2550 113),(R (R Z6982 u70 70) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3311 u112 112) u126 126),Z7776,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,Z7832,(R u65 Z26 65)⟩,⟨(R u24 Z1008 24),(R (R Z4909 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1769,Z5994,Z1769,Z1769⟩,⟨(R u113 Z2614 113),(R Z7008 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (R Z5084 u14 14) u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1983,Z6358,Z1983,Z1983⟩,⟨Z2796,(R Z7251 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z459,(R (R Z4168 u14 14) u78 78),Z459,Z459⟩,⟨Z1353,(R (R Z5187 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2176,Z6700,Z2176,Z2176⟩,⟨Z2957,Z7474,Z2957,Z2957⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4741,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1519,(R Z5417 u126 126),Z1519,Z1519⟩,⟨(R u109 Z2324 109),Z6880,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3169,(R Z7692 u92 92),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),Z4949,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u107 Z1827 107),(R (R Z6064 u70 70) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2661,(R Z7035 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z324,Z3875,Z324,Z324⟩,⟨(R u24 Z1221 24),(R (R Z5117 u14 14) u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2028,Z6422,Z2028,Z2028⟩,⟨Z2828,Z7402,Z2828,Z2828⟩⟩,⟨⟨(R Z510 u78 78),Z4374,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1408 u92 92),Z5271,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2213 43),Z6760,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2996,(R Z7527 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z923,(R (R (R Z4766 u14 14) u78 78) u126 126),Z923,Z923⟩,⟨(R u93 Z1599 93),(R Z5630 u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6932 u70 70),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3252,Z7726,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1114 22),(R Z5019 u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1873,Z6166,Z1873,Z1873⟩,⟨Z2678,Z7140,Z2678,Z2678⟩⟩,⟨⟨Z347,Z4020,Z347,Z347⟩,⟨Z1307,(R (R (R Z5136 u14 14) u78 78) u126 126),Z1307,Z1307⟩,⟨(R u48 Z2054 48),(R Z6554 u92 92),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u24 Z2847 24),Z7422,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 Z566 16),Z4510,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1425,Z5339,Z1425,Z1425⟩,⟨(R u107 Z2241 107),Z6807,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3047,Z7587,Z3047,Z3047⟩⟩,⟨⟨Z969,Z4818,Z969,Z969⟩,⟨Z1616,Z5764,Z1616,Z1616⟩,⟨(R u113 Z2517 113),(R Z6956 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u48 Z3276 48),(R Z7754 u92 92),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨Z176,Z3722,Z176,Z176⟩,⟨Z1185,(R (R Z5063 u14 14) u78 78),Z1185,Z1185⟩,⟨(R u109 Z1925 109),(R Z6310 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u22 Z2749 22),(R Z7217 u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4134 u14 14) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1323,(R (R Z5164 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2088,Z6610,Z2088,Z2088⟩,⟨Z2878,(R Z7449 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4648,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5384,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2278 107),(R Z6844 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3090,Z7614,Z3090,Z3090⟩⟩,⟨⟨Z992,Z4872,Z992,Z992⟩,⟨Z1655,Z5819,Z1655,Z1655⟩,⟨(R u113 Z2554 113),(R Z6987 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7782,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,Z7837,(R u65 Z30 65)⟩,⟨Z1025,(R (R Z4914 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1774,Z6010,Z1774,Z1774⟩,⟨Z2628,(R Z7018 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1208 24),(R (R Z5102 u14 14) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z1992 u70 70),Z6370,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2809,Z7261,Z2809,Z2809⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4180 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1357 u92 92),(R (R Z5191 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2195,(R Z6714 u70 70),Z2195,Z2195⟩,⟨Z2965,Z7481,Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R Z4751 u14 14) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R u22 Z1537 22),(R Z5549 u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2328 109),(R Z6897 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,Z7701,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1101 22),Z4976,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,(R Z6082 u70 70),Z1837,Z1837⟩,⟨Z2665,Z7071,Z2665,Z2665⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨(R Z1276 u29 29),(R (R Z5121 u14 14) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨Z2832,Z7408,Z2832,Z2832⟩⟩,⟨⟨(R u43 Z531 43),Z4388,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,Z5288,Z1412,Z1412⟩,⟨(R u107 Z2227 107),Z6786,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),Z7535,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z932 u86 86),Z4775,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1603,(R Z5650 u126 126),Z1603,Z1603⟩,⟨(R u49 Z2505 49),(R Z6937 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3262,Z7732,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨(R u24 Z1150 24),(R Z5034 u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1879,(R Z6194 u92 92),Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z7167,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z351,(R (R Z4052 u14 14) u78 78),Z351,Z351⟩,⟨Z1311,(R (R Z5150 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u48 Z2064 48),Z6570,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u24 Z2855 24),Z7437,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u16 Z582 16),Z4580,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1429,Z5354,Z1429,Z1429⟩,⟨(R u43 Z2245 43),Z6811,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,(R Z7596 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z979,Z4835,Z979,Z979⟩,⟨Z1626,(R Z5777 u126 126),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R Z6963 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u48 Z3280 48),(R Z7760 u92 92),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z1189,(R (R Z5067 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1939,Z6318,Z1939,Z1939⟩,⟨Z2763,Z7223,Z2763,Z2763⟩⟩,⟨⟨Z386,(R (R Z4142 u14 14) u78 78),Z386,Z386⟩,⟨Z1327,(R (R Z5169 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2097 u112 112),Z6638,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2889 u88 88),Z7454,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z726 16),Z4690,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u93 Z1503 93),Z5393,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2307 45),Z6850,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3100 u92 92),Z7622,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u24 Z996 24),Z4886,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5860 u126 126),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z6992 u70 70) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,Z7787,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32092 ok32092)
