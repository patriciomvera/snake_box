import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 8707908135768241799218) (lf 57349)) (node (lf 31339370061833) (lf 7822230218754297856024) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 9298113886230101524552) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 738678309348737038) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486540) (lf 9371756724247253647390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 1004393987374891044) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 8781695095570539806740) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 810731505810817156) (lf 113259898847256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1540191) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028069) (lf 1062977066146562152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 105014031999119) (lf 131954281152576) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 138555109113976) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 846758103201513484) (lf 876645) (lf 876645)) (node (lf 68727732084845) (lf 9002803834970951778346) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 1044949469739221048) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 8265042148516679974936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 9372081032898448162936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 10738630676) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 7822347315643144585246) (lf 132504104607917) (lf 132504104607917)) (node (lf 679955) (lf 14966620196) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 1098968479770247204) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671546515) (lf 138549069316126) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 9371765739143089799212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 15571083368) (lf 16711884953) (lf 16711884953)) (node (lf 2023543) (lf 93469494558756) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 138553498501216) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691372703) (lf 9150485879449511854132) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 10738565132) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 8707800044979138199594) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 15839232108) (lf 13221666949)) (node (lf 26941055131661) (lf 9372080980121890029592) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315529741) (lf 1004396184787566604) (lf 7315529741) (lf 7315529741)) (node (lf 1941613) (lf 9002776801278559600660) (lf 1941613) (lf 1941613))) (node (node (lf 1216014781350232070) (lf 3195253) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12282388627) (lf 9150359772062875484200) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 1044957720908464176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 1062942981286101034) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88520954929289) (lf 109962706092076) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638497305) (lf 138550545711156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 765699906710355976) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 1044925280483213348) (lf 2039929) (lf 2039929))) (node (node (lf 1026919682362613892) (lf 8855148807692109463576) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115691323553) (lf 7822284278442500816950) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 8707628891700623392780) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 11811618864) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 129757942218856) (lf 11208417415)) (node (lf 103915460059277) (lf 100066161770526) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 950367283447365652) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399415980) (lf 855765297222058004) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1677893651) (lf 3441021) (lf 1677893651) (lf 1677893651)) (node (lf 11363716797751741530132) (lf 7084369471799921393704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023641) (lf 127558314950712) (lf 2023641) (lf 2023641)) (node (lf 68727597867061) (lf 12617777208) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302683) (lf 105565196386356) (lf 1302683) (lf 1302683)) (node (lf 16845873331) (lf 139650862661696) (lf 16845873331) (lf 16845873331)) (node (lf 1843423) (lf 96766150443016) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 792724797640802342) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663461) (lf 7822194189957278826520) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357748953220) (lf 7600959383852160712768) (lf 125357748953220) (lf 125357748953220)) (node (lf 15503777959) (lf 1044912086343680012) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 130853695766576) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 8781713126461723738162) (lf 155655)) (node (lf 97318121824421) (lf 9297969744653746339864) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 9298113889528636407886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 96766553096206) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 8264961087021922041886) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 116009483042852) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 139648178307096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 98967589650476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 950373883738456132) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205941) (lf 16375873652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191210140077751713934) (lf 113263120072776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472885) (lf 7822239241346715402292) (lf 139101174472885) (lf 139101174472885)) (node (lf 942187) (lf 738678309214519308) (lf 942187) (lf 942187)) (node (lf 208915598835820) (lf 8707664936990316838954) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 1071984262045827128) (lf 4630618117)) (node (lf 1400875) (lf 9298086838244058185752) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 950350789967396872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 738671706507608084) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 131953275011240) (lf 9298113863140357341214) (lf 131953275011240) (lf 131953275011240)) (node (lf 1744981) (lf 122608164323366) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 801732003874881574) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159239) (lf 100066832859176) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813353) (lf 8855446056262632734764) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007699) (lf 15839518828) (lf 1007699) (lf 1007699)) (node (lf 8523800691) (lf 8560081973902582349860) (lf 8523800691) (lf 8523800691))) (node (node (lf 10773348927599102173188) (lf 139654083887216) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 17114325175) (lf 8855392017465150701620) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 738667308461096972) (lf 7315693605) (lf 7315693605)) (node (lf 140204578889919) (lf 129753781469226) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 127556503011396) (lf 1006706695)) (node (lf 59926403964941) (lf 7084306415907579953182) (lf 59926403964941) (lf 59926403964941)) (node (lf 1495254455284219916) (lf 1062972117002059788) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 8389501029) (lf 846773496901402644) (lf 8389501029) (lf 8389501029))) (node (node (lf 113259295359110) (lf 3375481) (lf 113259295359110) (lf 113259295359110)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 950363986925699122) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 96767761121328) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307817394313) (lf 1474612) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524816023593) (lf 123157516910646) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056395) (lf 1062937482117349384) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 1062952877159186468) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1324114369164148775) (lf 92369177608216) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 106115624304800) (lf 9371810780636921724982) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 792710503989641228) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 12617908272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 134156257230956) (lf 40134926082057)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 1071972719723921428) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574823) (lf 1098959680723943444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5704458261) (lf 3383707) (lf 5704458261) (lf 5704458261)) (node (lf 99517816152213) (lf 9371765736944066543656) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728663) (lf 679992) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 129753110380600) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 19059130388) (lf 131953475846196) (lf 19059130388) (lf 19059130388)) (node (lf 12819194011) (lf 139651399532616) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 9127264264) (lf 1843297) (lf 1843297)) (node (lf 8523833459) (lf 103365233541158) (lf 8523833459) (lf 8523833459))) (node (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027736546106405347334) (lf 8855365002464456196160) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642313) (lf 1062952875548573708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 1044932977064607794) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 134152364916786) (lf 1204357)) (node (lf 128104984289447) (lf 7822239225953552613400) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 9372026969911710318676) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 765699907515662356) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 1369129474381414440) (lf 7822284265248361283614) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132506252353737) (lf 950373881590972452) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 792723705108496420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691192343) (lf 98966650126366) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322675) (lf 131952938975276) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368585) (lf 1098994320709419076) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 91270471270436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 801728703997820940) (lf 1990885) (lf 1990885)) (node (lf 139104664395965) (lf 1062942977796014122) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 1099008059235991608) (lf 9463472261)) (node (lf 1342130966025822218) (lf 9371900836136794882072) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 15772278987) (lf 122604673761288) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 9002749779680795328532) (lf 16846266603) (lf 16846266603))) (node (node (lf 9463480452) (lf 3342697) (lf 9463480452) (lf 9463480452)) (node (lf 1378131176279400466) (lf 9371954882630858309662) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 12544308436063486623764) (lf 1098994318696153126) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057856721) (lf 1098969579281874982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48932092846089) (lf 123156577386536) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 9372062976718496792620) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765696389844098957338) (lf 16376389748) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 17114800375) (lf 801730897383931940) (lf 17114800375) (lf 17114800375))) (node (node (lf 125905692598437) (lf 6198817661073102192664) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9002749775282748817420) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 8707664940288851722288) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 8707908152260916215888) (lf 4765048839)) (node (lf 59926403915789) (lf 9371702681051725103134) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 950363984509779982) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 9002803822876323872788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 139649252048936) (lf 29140480991253) (lf 29140480991253)) (node (lf 778263) (lf 1062972119552196658) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 11812470832) (lf 16846315699) (lf 16846315699))) (node (node (lf 972861642219094152) (lf 1687630) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94300641405253634983526424) (lf 139650191573046) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 107763145932836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875314855) (lf 7379454317788934766616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 9298113876334496874550) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 9002803818478277361676) (lf 16040927463) (lf 16040927463)) (node (lf 3162383) (lf 8781587024572645507120) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170950) (lf 3490125) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304007577741) (lf 139648580960286) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 122606553661476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 12617678868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 9150449844055423057960) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023623) (lf 116011631607876) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 107764757299268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (node (lf 1126004373065187498) (lf 138552693194836) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709890896033) (lf 127552476479496) (lf 123709890896033) (lf 123709890896033)) (node (lf 16980599019) (lf 107763280150566) (lf 16980599019) (lf 16980599019))) (node (node (lf 57728185999399) (lf 131951596797976) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 8855446067257749012544) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820872) (lf 107761535320076) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490077) (lf 12617924658) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 80273610948740) (lf 3162411) (lf 12751192120) (lf 80273610948740)) (node (lf 128104447385737) (lf 9371765728147973521432) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 9298276029010826690656) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 103364831641620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 3490145) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154984) (lf 8265042151815214858270) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 131956429430990) (lf 1062965521542905892) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695729) (lf 882795697656070180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 113260301500446) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 8855247897879028072492) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 14966980688) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618382004) (lf 846770199440212004) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 123158188531870) (lf 136353669906516) (lf 123158188531870) (lf 123158188531870)) (node (lf 69823216672799) (lf 9150449850652492824628) (lf 69823216672799) (lf 69823216672799)) (node (lf 133056612319460) (lf 936836692819181580) (lf 133056612319460) (lf 133056612319460)) (node (lf 1139548160517701820) (lf 1062952877561839658) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 12752224318) (lf 10000375941)) (node (lf 15771984011) (lf 9150666008041444212760) (lf 15771984011) (lf 15771984011)) (node (lf 7315529803) (lf 1044951121154342920) (lf 7315529803) (lf 7315529803)) (node (lf 16040943819) (lf 6567806583544469602324) (lf 16040943819) (lf 16040943819))) (node (node (lf 11543879812) (lf 3441009) (lf 11543879812) (lf 11543879812)) (node (lf 12282405043) (lf 9298275992726942973982) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 14966669354) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 93469226237994) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560988168) (lf 139649252048936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 116560312827956) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056413) (lf 6567707497755597504520) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 97867541135396) (lf 16577880247) (lf 16577880247))) (node (node (lf 125906229502117) (lf 7379409281792660979736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 9298239976024551850036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 6567806579146423091212) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1044931877552980016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 129756331606096) (lf 13355786375)) (node (lf 130304007577771) (lf 8264916051025648255006) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929432590) (lf 950350790772703252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 8707664924895688933396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 8264952085320225423400) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 14966816824) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 936846589766008882) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 253979) (lf 2031736) (lf 253979) (lf 253979)) (node (lf 12819341467) (lf 123158187999296) (lf 12819341467) (lf 12819341467)) (node (lf 794719) (lf 8560036922513145774088) (lf 794719) (lf 794719)) (node (lf 136905708437720) (lf 9003074047650059616292) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 126455112851590) (lf 9297915701458217795608) (lf 126455112851590) (lf 126455112851590)) (node (lf 117111478853765) (lf 9371954895824997842998) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 8707664920497642422284) (lf 16577847527) (lf 16577847527)) (node (lf 3277077) (lf 127555160834096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 8264952079822667284510) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223439) (lf 1310803) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 107762072190996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190661) (lf 98966247473176) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 8855364989270316662824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 129756533588076) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 1540256) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777367054) (lf 138550679928886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372394033306) (lf 138553498501216) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1013431976714764448) (lf 6272559594774731063308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2089211) (lf 6567833617236861780010) (lf 2089211) (lf 2089211))) (node (node (lf 57727649128485) (lf 6715425574329711493144) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 9298276011418640646208) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 9003074034455920082956) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440927) (lf 107764085456946) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 8781695112063214223410) (lf 90117)) (node (lf 57728186064937) (lf 8264952076524132401176) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 8855446071655795523656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 747685508603494414) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 756688309476966532) (lf 3539285) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 7084369466302363254814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1004396186398179364) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788374734) (lf 127553281785876) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954846693886673028) (lf 123155503644696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930803) (lf 9150593959243499175976) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 1827004) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028053) (lf 15570567272) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191075032088930599054) (lf 136352327729216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980091061) (lf 139654620758136) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 8707529812508821061644) (lf 942181) (lf 942181)) (node (lf 1711436586065756268) (lf 96768432144426) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 1098992666072973368) (lf 4630585349)) (node (lf 1044928033423917192) (lf 8855337958876459368472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 950340894362599432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 6272631656766815633428) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3260771) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607913) (lf 9298086841542593069086) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 1004399485067329574) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 11007164452) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 8855337969871575646252) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9150593986187708924056) (lf 1071986467847127148) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523817079) (lf 6567833613938326896676) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773132750418941878276) (lf 139653010145376) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 140200686117047) (lf 9371846808334429126708) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 114360618450986) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 15973449838) (lf 13221798021)) (node (lf 59926672416811) (lf 92369580261406) (lf 59926672416811) (lf 59926672416811)) (node (lf 7315431437) (lf 950367282910494732) (lf 7315431437) (lf 7315431437)) (node (lf 8389533805) (lf 93468420816916) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 3277173) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308953267) (lf 98967321215016) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 1062965522348212272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 1098971778305130538) (lf 1990771) (lf 1990771))) (node (node (lf 88520954912905) (lf 131952938975276) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119913) (lf 139650057355316) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728715) (lf 792721504474628104) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 1062939679261130788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026919682631049348) (lf 9150296712871999160344) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115557105825) (lf 8265006136212335362102) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369543845) (lf 9002776796880513089548) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 882808892869345328) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 130857453863016) (lf 13356032135)) (node (lf 130304812884139) (lf 105563719991326) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 1044951121959649300) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598572) (lf 882786895388934164) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3556941843) (lf 3506557) (lf 3556941843) (lf 3556941843)) (node (lf 11363716797751741415444) (lf 7822239234749645635624) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777815) (lf 129756532932664) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 104464342564920) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269907) (lf 109963242962996) (lf 1269907) (lf 1269907)) (node (lf 12684976283) (lf 123158724870216) (lf 12684976283) (lf 12684976283)) (node (lf 1827023) (lf 8707664918298619166728) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 8560081975002093977638) (lf 8523849851) (lf 8523849851))) (node (node (lf 31338833174565) (lf 9371720692151699734552) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404100) (lf 8265042170506912530496) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266164902) (lf 1062926485121597452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473689) (lf 134152230699056) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1161938600137375748) (lf 3326245) (lf 9003074055346641010738) (lf 1161938600137375748)) (node (lf 92919941079177) (lf 9371756720948718764056) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 8855446074954330406990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 12617629710) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812294652502150) (lf 3359067) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695672361) (lf 9150404802561591132190) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 122606552809508) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 134150351650836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087250813060) (lf 92369580261406) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104703966975552176150) (lf 100067101294636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 1044951125180874820) (lf 5973286937) (lf 5973286937)) (node (lf 136905641074869) (lf 6494001601647080685604) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 106113677910169) (lf 131954818023496) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 8264961099116549947444) (lf 139101174472877) (lf 139101174472877)) (node (lf 1594336947366314084) (lf 747685508469276684) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 139105067245757) (lf 9002812842170206535722) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 1099005860212703288) (lf 2483200005)) (node (lf 163830185680906) (lf 9371873814539030609944) (lf 163830185680906) (lf 163830185680906)) (node (lf 8560262142083443753096) (lf 1004399483054063624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255299691) (lf 846766899831537684) (lf 8255299691) (lf 8255299691))) (node (node (lf 106507) (lf 3211625) (lf 106507) (lf 106507)) (node (lf 131954281685164) (lf 9371900839435329765406) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327135043605) (lf 950363986120392742) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 91270202982438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 9371954890327439704108) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 1099009165123027054) (lf 1007691) (lf 1007691)) (node (lf 8523800679) (lf 8707655926492527198244) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773348927599370608644) (lf 138555109113976) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114325151) (lf 9150539922645040398388) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 846766899294666764) (lf 7852564549) (lf 7852564549)) (node (lf 140204310388927) (lf 134151828045866) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 129755526299716) (lf 2617319431)) (node (lf 26941055082509) (lf 7822176178857304195102) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495254454881517580) (lf 14161117196) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 8389500973) (lf 8560081965106489327636) (lf 8389500973) (lf 8389500973))) (node (node (lf 113260302033034) (lf 3408249) (lf 113260302033034) (lf 113260302033034)) (node (lf 31339638579237) (lf 123156577386536) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 950367285460631602) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 1044931881311469616) (lf 16846332147) (lf 16846332147))) (node (node (lf 720660063086346376) (lf 1490998) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023577) (lf 131953610063926) (lf 66524816023577) (lf 66524816023577)) (node (lf 1663131) (lf 1098966279136378888) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 1098981674178215972) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1324114368224616454) (lf 6641584554839210524696) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 869299194305052832) (lf 8265042165009354391606) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449927719) (lf 846773496364531724) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 107763951239216) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3375437) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 131951999451166) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 1098994317488193556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 9932570644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 7379562412976084877352) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 1728568) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 134151156957240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 19059130380) (lf 136351522422836) (lf 19059130380) (lf 19059130380)) (node (lf 16845889707) (lf 123159530176596) (lf 16845889707) (lf 16845889707)) (node (lf 1585320401457315920) (lf 12617580552) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523833451) (lf 1044926379994841126) (lf 8523833451) (lf 8523833451))) (node (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 9150539929242110165056) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 1098981672567603212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 1062947375842525234) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 134153036005432) (lf 1138823)) (node (lf 128104447402121) (lf 8264961083723387158552) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 9372081013107238862932) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 792721505279934484) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161333661736) (lf 9150449838557864919070) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 1004417077119418404) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 90170691354660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563219) (lf 100066161770526) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 136350985551916) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 14161576004) (lf 16711885013) (lf 16711885013)) (node (lf 134705544077493) (lf 6494019616045590200356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105563922088088) (lf 123159127523406) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738356211743) (lf 7822284277342989189172) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 87970325921804) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 1098971775351849002) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 15838576696) (lf 10000343173)) (node (lf 163834346430474) (lf 8855446045267516456984) (lf 163834346430474) (lf 163834346430474)) (node (lf 13893197963) (lf 116011094310920) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3162479) (lf 94567463469188) (lf 94567463469188)) (node (lf 1378164161762459699) (lf 9150666011339979096094) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 134704738771141) (lf 14161330214) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856689) (lf 11141382182) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330428896601853558792) (lf 131952670539816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 720652915320127496) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 7674647265562168016932) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517145063557) (lf 86871619387416) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356228145) (lf 9298167918430513791028) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443580645) (lf 90169349013516) (lf 16443580645) (lf 16443580645)) (node (lf 1148553160883421374) (lf 8781451916583824146480) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 8781695128555888640080) (lf 9597689991)) (node (lf 97318390292645) (lf 94568603549726) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 1062965520066510862) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 96766955749396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 7084360464600666636328) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 14161428530) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 97867272749106) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711134344) (lf 1736788) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94300641436780481776779288) (lf 109964048269376) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16980386013) (lf 90169080578056) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 8707800041680603316260) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005875298439) (lf 7822176175558769311768) (lf 127005875298439) (lf 127005875298439)) (node (lf 5704851525) (lf 9371900852629469298742) (lf 5704851525) (lf 5704851525)) (node (lf 16577798375) (lf 96766418878476) (lf 16577798375) (lf 16577798375)) (node (lf 3293455) (lf 114361021104176) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170948) (lf 3359055) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 6715425577628246376478) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 122607493185586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 104463537258516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516071190675) (lf 86871619387416) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 9298023796645367906344) (lf 134702859460757) (lf 134702859460757)) (node (lf 1630359) (lf 116012436914256) (lf 1630359) (lf 1630359)) (node (lf 112434676557187076642734132) (lf 127555966599272) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10551960965571011592206) (lf 109963377180726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004373065187482) (lf 139652204838996) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 123709622460577) (lf 134149546344456) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072827) (lf 114360350015526) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241161) (lf 136349643374616) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 9150593972437638709312) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 8707800028486463782924) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 8560172053591711318066) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1044942872669356088) (lf 1089541)) (node (lf 128104984289417) (lf 7822284261949826400280) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 9372063005305799114848) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 882793497827508244) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333661736) (lf 9150485867354883948574) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 1062972118612672548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 936838893184614436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 123155906297886) (lf 10671562903) (lf 10671562903)) (node (lf 855784546461073558) (lf 9150395803058917769260) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 1062977069569114216) (lf 15101272217) (lf 15101272217)) (node (lf 9150688575524852891828) (lf 7674611236765148987428) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1008911880453079192) (lf 138552693194836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575607) (lf 9298023803242437673012) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1044923083876270092) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 1098981674580869162) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 13154877508) (lf 11074117765)) (node (lf 128654404575370) (lf 9298239960631389061144) (lf 128654404575370) (lf 128654404575370)) (node (lf 7315480589) (lf 1044957718224109576) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 765693304271880212) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 9372062969021915398174) (lf 133602945179827) (lf 133602945179827)) (node (lf 134705007206549) (lf 1004400585250062384) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587504) (lf 103365502828586) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560971784) (lf 1409068) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 123157382692916) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 8707529810309797806088) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 103365099323428) (lf 17114783975) (lf 17114783975))) (node (node (lf 810742502202318980) (lf 7600770210677578252312) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 175926222979120) (lf 9372026952319524274228) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676933) (lf 765688906225369100) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 1062946276330897456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 130855843250256) (lf 10134610055)) (node (lf 103915460059301) (lf 9150359766565317345310) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 116008409301012) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399416036) (lf 9002812830075578630164) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 8855247895680004816936) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 116011630624824) (lf 1777875) (lf 1777875)) (node (lf 66528306159669) (lf 1062947379332612146) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080595987) (lf 2064508) (lf 2080595987) (lf 2080595987)) (node (lf 16845889725) (lf 131954281152576) (lf 16845889725) (lf 16845889725)) (node (lf 778319) (lf 91268592222216) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 129753378816036) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1035927981128999046) (lf 9371702677753190219800) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377182341) (lf 9298276005921082507318) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 9002812825677532119052) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 8781713125362212110384) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 6936768500368374268044) (lf 8855247890182446678046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 1728672) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 9002947938064399990804) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098981675319574676) (lf 8265096200508301541416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 130856045215854) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1062957274937262148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88521357615247) (lf 139650191573046) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953559221) (lf 139653010145376) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714698912) (lf 6493920523659648335884) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056435) (lf 792726996664057898) (lf 2056435) (lf 2056435))) (node (node (lf 31338833158153) (lf 7084360455804573614104) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 8265069196502723313736) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 129751768203276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473695) (lf 8560226096787239862322) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 9003056040948131495986) (lf 155653)) (node (lf 57727649128457) (lf 8855247886883911794712) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 9371954905720602493000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 765699907113009166) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 7379517371482252951582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965257) (lf 1004399484933111844) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788341966) (lf 8781713109969049321492) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954862087250813074) (lf 131951596797976) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 9298167911833444024360) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 1098994320306765886) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 1099008062188847212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 139654889193596) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 9002677717688710758412) (lf 876647) (lf 876647)) (node (lf 208915598884980) (lf 801734195918815274) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 13959299128) (lf 1409392645)) (node (lf 1044931881915957384) (lf 9298059816646293913624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560226109437932765320) (lf 950349690455752712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 6493992585651732906004) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 105564995944616) (lf 8855392005370522796062) (lf 105564995944616) (lf 105564995944616)) (node (lf 1990867) (lf 122606687027238) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 765703206855852070) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 1376296) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 9150485875051465343020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1099008065611399276) (lf 778315) (lf 778315)) (node (lf 8121147495) (lf 792723698129174564) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773348927599370633253) (lf 136355548954736) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 140200686117023) (lf 7822347327737772490804) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852630117) (lf 6493992581253686394892) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 127554758180906) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 16376103028) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 6641584558137745408030) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495254455284219972) (lf 950373879980359692) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 68727060930605) (lf 6567833605142233874452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955783) (lf 3309941) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308920467) (lf 100066832859176) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 1071979318672736304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 11409817642) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307817394325) (lf 136350985551916) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279119897) (lf 105565330604086) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056403) (lf 87970057486344) (lf 2056403) (lf 2056403)) (node (lf 66527500640313) (lf 1098968476816965668) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1368103) (lf 9297870665461944008728) (lf 1368103) (lf 1368103)) (node (lf 869299194305052832) (lf 9150449851752004452406) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 93467883945996) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1062952877964492848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 134155988795496) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 109961766567966) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 1062965520469164052) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399366828) (lf 936830091722686484) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1677893637) (lf 3539325) (lf 1677893637) (lf 1677893637)) (node (lf 103915996995749) (lf 8264961092519480180776) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728711) (lf 129757338239032) (lf 1728711) (lf 1728711)) (node (lf 66528306044981) (lf 114359947362360) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269899) (lf 113261777895476) (lf 1269899) (lf 1269899)) (node (lf 16845873323) (lf 131954818023496) (lf 16845873323) (lf 16845873323)) (node (lf 2089183) (lf 9002812823478508863496) (lf 2089183) (lf 2089183)) (node (lf 8389615731) (lf 96768163708966) (lf 8389615731) (lf 8389615731))) (node (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554259588) (lf 8855337980866691924032) (lf 125358554259588) (lf 125358554259588)) (node (lf 1908841) (lf 9395699724) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 882803388063350834) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 129754318340146) (lf 1106053)) (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 8855446078252865290324) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 738678309751390228) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812294652502148) (lf 3391835) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446957) (lf 9297978755151535980574) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595529) (lf 116011094540324) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 747687708834709540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 94568603549726) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 105564659515436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 1062965523690389572) (lf 8120901657) (lf 8120901657)) (node (lf 139104664461525) (lf 747687701855387684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123705863954585) (lf 136352864600136) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 9150404814656219037748) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892581) (lf 765699906978791436) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 97867943788586) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 15570108472) (lf 4630683653)) (node (lf 163834346438699) (lf 8855392002071987912728) (lf 163834346438699) (lf 163834346438699)) (node (lf 647243) (lf 950357387037261832) (lf 647243) (lf 647243)) (node (lf 7449960491) (lf 7674584206371291693076) (lf 7449960491) (lf 7449960491))) (node (node (lf 368653) (lf 3228009) (lf 368653) (lf 368653)) (node (lf 131954281685160) (lf 9150593953745941037086) (lf 131954281685160) (lf 131954281685160)) (node (lf 12544308436063486623812) (lf 950367284655325222) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507192074417) (lf 1044926383753330726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 9150666019036560490540) (lf 66524279136309) (lf 66524279136309)) (node (lf 614427) (lf 15973638254) (lf 614427) (lf 614427)) (node (lf 8523800631) (lf 9002803831672416895012) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833759) (lf 9298113875234985246772) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564517) (lf 7674584201973245181964) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678942) (lf 801737494453698608) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 130855037943876) (lf 4764803079)) (node (lf 59926672416805) (lf 8264898036627138740254) (lf 59926672416805) (lf 59926672416805)) (node (lf 1495254455284170764) (lf 14966423564) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 139104396091627) (lf 8707655917696434176020) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113260302033030) (lf 3424633) (lf 113260302033030) (lf 113260302033030)) (node (lf 31339638579221) (lf 131952670539816) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 950373882530496562) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 1062946279820984368) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969714099905612644488) (lf 1572928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279021593) (lf 136351656640566) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056347) (lf 10738532360) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 12617809956) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10847144912192706764806) (lf 6715371531134182948888) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115624206496) (lf 9371846809433940754486) (lf 106115624206496) (lf 106115624206496)) (node (lf 7986798631) (lf 7231916387398939181068) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 8560226095687728234544) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152082650513412) (lf 3391821) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 136350046027806) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 14161182740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 1062952876085444628) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3556941829) (lf 3441023) (lf 3556941829) (lf 3556941829)) (node (lf 134702322573461) (lf 8265006128515753967656) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 1826872) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 1310776) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 156132396138508) (lf 138550545711156) (lf 156132396138508) (lf 156132396138508)) (node (lf 12013887643) (lf 131955623329876) (lf 12013887643) (lf 12013887643)) (node (lf 193520556818520) (lf 107761266884616) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114833147) (lf 11140530214) (lf 17114833147) (lf 17114833147))) (node (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 9298113881832055013440) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 12617613324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 1098976173398360114) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1540152) (lf 1204359)) (node (lf 97318121808009) (lf 9150404799263056248856) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 9298240000213807661152) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 801728704534691860) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3440993) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660481064) (lf 9298023791147809767454) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 123159329751240) (lf 1044951123033391140) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856716849) (lf 103365100175396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563207) (lf 105563719991326) (lf 2080563207) (lf 2080563207)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 1062965524495695952) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040563618513108) (lf 6567806592340562624548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 123156108132504) (lf 131955220676686) (lf 123156108132504) (lf 123156108132504)) (node (lf 69823350956087) (lf 8265006135112823734324) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 103364831576076) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703804) (lf 11408965674) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 15972810808) (lf 11074084997)) (node (lf 11611234443) (lf 9298167903037351002136) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 122608164077576) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 91269397528596) (lf 15906726059) (lf 15906726059))) (node (node (lf 11543879818) (lf 3285391) (lf 11543879818) (lf 11543879818)) (node (lf 11289920813158069854226) (lf 9298239963929923944478) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704738771093) (lf 1062972119015325738) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057660081) (lf 792727003643379754) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573011789929414664) (lf 136350717116456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 105565196386356) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 720654014831771656) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 8707664933691781955620) (lf 16712130743) (lf 16712130743))) (node (node (lf 125906229469349) (lf 6641539518842936737816) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028280) (lf 9371954894725486215220) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 91268860657676) (lf 15638241477) (lf 15638241477)) (node (lf 9408965512754617893054) (lf 9002812845468741419056) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 127557308317776) (lf 10134560903)) (node (lf 103915728511147) (lf 6641602572536254922782) (lf 103915728511147) (lf 103915728511147)) (node (lf 100948774286038799349235726) (lf 14161133582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 801722101290909716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 7379508369780556333096) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 14966734898) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 103366039699506) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711117960) (lf 1835104) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819341491) (lf 113262583201856) (lf 12819341491) (lf 12819341491)) (node (lf 16980353237) (lf 6494001586253917896712) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933528) (lf 114360215797796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 100066833784966) (lf 8855193843688383250456) (lf 100066833784966) (lf 100066833784966)) (node (lf 11953940565910847266820) (lf 9150593966940080570422) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257863) (lf 801717703244398604) (lf 15638257863) (lf 15638257863)) (node (lf 3391763) (lf 8707908134668730171440) (lf 3391763) (lf 3391763)))) (node (node (node (lf 92919001325703) (lf 3440975) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 7379508364282998194206) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 14966587448) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 8707745989688981749780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235091) (lf 92369177608216) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 9371810772940340330536) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 127557510332520) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 129754989854828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399830) (lf 123157516910646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004373065121946) (lf 131956428636256) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1013431976714764496) (lf 720657313635139596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114816755) (lf 127554489745446) (lf 17114816755) (lf 17114816755))) (node (node (lf 31339370061861) (lf 138548666662936) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035941177416278150) (lf 9150666030031676768320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807456308923179341512744) (lf 114358605185036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 8707746006181656166450) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 872488965) (lf 3244331) (lf 1098986069003108408) (lf 872488965)) (node (lf 792726454291169416) (lf 9150449835259330035736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311039013001) (lf 9372081019704308629600) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 1062937482922655764) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766697) (lf 9298059819944828796958) (lf 106114751766697) (lf 106114751766697)) (node (lf 131956429430984) (lf 1071972720797663268) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129454063665) (lf 1044925284241702948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 131951999451166) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161190) (lf 9297969755648862617644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 1099005866588143720) (lf 16711885001) (lf 16711885001)) (node (lf 9298262528114529304756) (lf 8707628904894762926116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123158188531864) (lf 131956428636256) (lf 123158188531864) (lf 123158188531864)) (node (lf 12953575583) (lf 7822320306140008218676) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 1062937482385784844) (lf 7315726437) (lf 7315726437)) (node (lf 1139544861982818492) (lf 12617859114) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13960183888) (lf 13221601413)) (node (lf 1417261) (lf 9372026936926361485336) (lf 1417261) (lf 1417261)) (node (lf 7315529797) (lf 1062965519663857672) (lf 7315529797) (lf 7315529797)) (node (lf 15772246187) (lf 846770198366470164) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 12148170899) (lf 9372080983420424912926) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 122607358115888) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 882798996190953514) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954929301) (lf 98967589650476) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953542169) (lf 131953475846196) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 738678308946083848) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 855774093315080228) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026919682631073957) (lf 7822131139562495524888) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115691421873) (lf 9372062981116543303732) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 846770197829599244) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 1071953475719856176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 134154378182736) (lf 11208351879)) (node (lf 95119232770189) (lf 9371720695450234617886) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 116011094409236) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167084) (lf 97866467393556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 9150395800859894513704) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 116012436029496) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 1098976176351641650) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579283) (lf 2080894) (lf 10671579283) (lf 10671579283)) (node (lf 12685041835) (lf 136352327729216) (lf 12685041835) (lf 12685041835)) (node (lf 1040479) (lf 792708304966385672) (lf 1040479) (lf 1040479)) (node (lf 136905708339416) (lf 130852890460196) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 126456052375686) (lf 94568200896536) (lf 126456052375686) (lf 126456052375686)) (node (lf 125358554284229) (lf 9372062982216054931510) (lf 125358554284229) (lf 125358554284229)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 9003074054247129382960) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 9150395795362336374814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 1826976) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 114359142055956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 9150539916047970631720) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 1540179) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 13154648132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88521357582479) (lf 109964048269376) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953559213) (lf 138554572243056) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 6567707499954620760076) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056427) (lf 846773498377797674) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999397) (lf 7379508360984463310872) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 8855365006862502707272) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 134149814779916) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 9002947954557074407474) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 127555295051826) (lf 90119)) (node (lf 57728185999369) (lf 9150395792063801491480) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527523827993837576) (lf 8855392031758801862734) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608430249) (lf 792721504877281294) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812293645844612) (lf 3408215) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 7822239229252087496734) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 950357388916310052) (lf 7584096337) (lf 7584096337)) (node (lf 1144045712696983758) (lf 9003074038853966594068) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7822230218758660702340) (lf 138548666662936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 9371954888128416448552) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288921) (lf 14161526846) (lf 6510288921) (lf 6510288921)) (node (lf 136905641205973) (lf 15839002732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8191210140627843104910) (lf 139650862661696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138605) (lf 7084369478396991160372) (lf 106115557138605) (lf 106115557138605)) (node (lf 942183) (lf 81373255860236) (lf 942183) (lf 942183)) (node (lf 208915598884972) (lf 8560090984400371990570) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 1062977062656868408) (lf 2483134469)) (node (lf 1044931881915941000) (lf 9371846792941266337816) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262138234951729288) (lf 1004392885984198664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 6567779561946705330196) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564863656) (lf 9150539910550412492830) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728659) (lf 116011094556710) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 792724804620124198) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282224791) (lf 98967321215016) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 9371900847131911159852) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 15839420524) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 846773497975144484) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348923201055662084) (lf 138554572243056) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12819292319) (lf 8265096207105371308084) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 6567779557548658819084) (lf 7315693637) (lf 7315693637)) (node (lf 14093884494345342271550) (lf 9003074050948594499626) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1105927) (lf 3277113) (lf 114362363281476) (lf 1105927)) (node (lf 59926403964965) (lf 6715371534432717832222) (lf 59926403964965) (lf 59926403964965)) (node (lf 1495239061718728716) (lf 1062965519932293132) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7584194605) (lf 792714902036152340) (lf 7584194605) (lf 7584194605))) (node (node (lf 86871016292486) (lf 3252619) (lf 86871016292486) (lf 86871016292486)) (node (lf 1089971177462849682) (lf 105564391079976) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9003002017000365523092) (lf 116011094655026) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332403) (lf 801737501433020464) (lf 8255332403) (lf 8255332403))) (node (node (lf 119307280490633) (lf 139649520484396) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 116560447045686) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 1044923083607834632) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 11006312484) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1324087979945549830) (lf 9371657641756916432920) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 106115624304816) (lf 9298023804341949300790) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449944167) (lf 6567833600744187363340) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 1098981674983522352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3424585) (lf 130857722298476) (lf 1122313)) (node (lf 103915728511141) (lf 116558836432926) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532717199) (lf 1062972117538930708) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 1062930883168108564) (lf 1957999) (lf 1957999))) (node (node (lf 3556974613) (lf 3359103) (lf 3556974613) (lf 3556974613)) (node (lf 134702859460787) (lf 9150404808059149271080) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023635) (lf 134154579509304) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 127554087092280) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 156132396138508) (lf 123157382692916) (lf 156132396138508) (lf 156132396138508)) (node (lf 12819259563) (lf 138551887888456) (lf 12819259563) (lf 12819259563)) (node (lf 1826975) (lf 1044909887320424456) (lf 1826975) (lf 1826975)) (node (lf 8389615723) (lf 9002812839971183280166) (lf 8389615723) (lf 8389615723))) (node (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 8265069192104676802624) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642343) (lf 882808890453426188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522841) (lf 936846584397103154) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 130853829984306) (lf 1138821)) (node (lf 97318121824393) (lf 7379517368183718068248) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 9298167936022699835476) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 747685509006147604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 9371765731446508404766) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 950367284521107492) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 765702107344224292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 1294366) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 123156845821996) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1071972722945146948) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461493) (lf 8560036937906308562980) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123708011454623) (lf 138551887888456) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671898681516) (lf 9297978767246163886132) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 792721504743063564) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 1044928579018096682) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 1071986461069115448) (lf 4630814725)) (node (lf 1342130966025822218) (lf 9298113859841822457880) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 876619) (lf 116007603994632) (lf 876619) (lf 876619)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 3309929) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 9298167906335885885470) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 1062965521677123622) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507191877809) (lf 1062940782262845478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 113260972589096) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 9372026947921477763116) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 16376291444) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 96768029491236) (lf 16712130803) (lf 16712130803))) (node (node (lf 95119098552453) (lf 139654889193596) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 9371900851529957670964) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 8560090987698906873904) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 134153572876356) (lf 2617368583)) (node (lf 59926672416781) (lf 9297915704756752678942) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 116011094360078) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 8781442893991406600212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394254614662) (lf 3449251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864371) (lf 138549740404776) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 1062965522482430002) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 1098975076840013872) (lf 16577880243) (lf 16577880243))) (node (node (lf 972865490711134356) (lf 1638472) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94300641436780481776877608) (lf 138550679928886) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956932425629850) (lf 738665109437841416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496542763149099064) (lf 104464611000356) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 100616656707719) (lf 7084306412609045069848) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115489988768) (lf 9371873831031705026614) (lf 106115489988768) (lf 106115489988768)) (node (lf 6912794663) (lf 8707655913298387664908) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8707800048277673082928) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 138549069316126) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 14966489108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 1098981673104474132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5704687637) (lf 3506559) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 8855301938875533361192) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826967) (lf 116011228954686) (lf 1826967) (lf 1826967)) (node (lf 112434528969722038816768052) (lf 104466222415934) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 19059081228) (lf 139650057355316) (lf 19059081228) (lf 19059081228)) (node (lf 855787295240175770) (lf 136353669906516) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 193520556818512) (lf 114358336749576) (lf 193520556818512) (lf 193520556818512)) (node (lf 16980599027) (lf 12617826342) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338833174537) (lf 123155503644696) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 9371900858127027437632) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 104463000387596) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473693) (lf 11945836594) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1098982770468175928) (lf 1204363)) (node (lf 128104984289445) (lf 9297978751853001097240) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 9372026976508780085344) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 87970862792724) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154988) (lf 9371810767442782191646) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 131955422773448) (lf 1044957720103157796) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695761) (lf 855774099891798052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691241495) (lf 109961766567966) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 14161674320) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513076) (lf 765702100364902436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1008911880453079192) (lf 136353267253326) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823350956063) (lf 8855301945472603127860) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 882793497290637324) (lf 1990891) (lf 1990891)) (node (lf 1139548161054572732) (lf 882808892466692138) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 16375513144) (lf 13221568645)) (node (lf 15772000427) (lf 9371954879332323426328) (lf 15772000427) (lf 15772000427)) (node (lf 128656686538890) (lf 950367282642059272) (lf 128656686538890) (lf 128656686538890)) (node (lf 16846282987) (lf 6494019607249497178132) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567463469188) (lf 3342703) (lf 94567463469188) (lf 94567463469188)) (node (lf 1378164161628233746) (lf 9372026940224896368670) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 134705007206597) (lf 14161362986) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506789224625) (lf 801734202898137130) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988180) (lf 138549740404776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136297) (lf 113261777895476) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810635) (lf 720657313366704136) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 9002812838871671652388) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 6715326495137909162008) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028272) (lf 9150666023434607001652) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 6494019602851450667020) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 97868346441776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8781713142954398154832) (lf 11208302727)) (node (lf 97318390292621) (lf 7822194193255813709854) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 950349691261059092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 7674647256766074994708) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 7822230227550390878248) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 14161510456) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 855781796473192498) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 1966192) (lf 1269787) (lf 1269787)) (node (lf 12819341483) (lf 116561118134336) (lf 12819341483) (lf 12819341483)) (node (lf 138553499295956) (lf 747672308692598792) (lf 138553499295956) (lf 138553499295956)) (node (lf 136905708437736) (lf 127554355527716) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 126456052383911) (lf 9150341748868272947224) (lf 126456052383911) (lf 126456052383911)) (node (lf 125908377215173) (lf 9298167919530025418806) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 8560090967907697573900) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 8781695110963702595632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3457359) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 7822230222052832739358) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 14161510560) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 9002893894868871446548) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136283283) (lf 1245208) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 8855337967672552390696) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002143725928598) (lf 127558315638888) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 134153036365940) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399822) (lf 136351656640566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126003272882405530) (lf 136354475212896) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8302034753247350751392) (lf 6051198665889813790732) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114816747) (lf 134151559610406) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786647049) (lf 139648178307096) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 127552744914956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408159) (lf 9002893911361545863218) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1409359877) (lf 3260715) (lf 13153894456) (lf 1409359877)) (node (lf 1044931881915957412) (lf 9371810764144247308312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 9372081028500401651824) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 1098966279941685268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3162467) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833321) (lf 9371846796239801221150) (lf 132503030833321) (lf 132503030833321)) (node (lf 696403) (lf 14161313828) (lf 696403) (lf 696403)) (node (lf 111225344864161882050265136) (lf 1062939682751217700) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282175639) (lf 136350046027806) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161174) (lf 9371756731943835041836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 15570985064) (lf 14564270233) (lf 14564270233)) (node (lf 9298276040562678857908) (lf 9002776810074652622884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 8855337974269622157364) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1098966279404814348) (lf 7852597349) (lf 7852597349)) (node (lf 2089087) (lf 107763548586026) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 15570796648) (lf 11074183301)) (node (lf 26941055131685) (lf 9298275989428408090648) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436383245) (lf 1004392886252634124) (lf 5436383245) (lf 5436383245)) (node (lf 9224444023324234301610) (lf 8707628896098669903892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215988393071165446) (lf 3178869) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 122608164405296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 1044928582776586282) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023605) (lf 136351522422836) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056415) (lf 747685508200841224) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 936838887815708708) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284316102788) (lf 8264852997332330070040) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691421857) (lf 9372080995515052818484) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 7674611223571009454092) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 1098975073886732336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 130303739125925) (lf 98966650126366) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 950363984912433172) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 103364025581588) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 9371756729744811786280) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777863) (lf 127557509644344) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 11946688562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671579275) (lf 100067638165556) (lf 10671579275) (lf 10671579275)) (node (lf 12685041819) (lf 138551351017536) (lf 12685041819) (lf 12685041819)) (node (lf 778271) (lf 8560081958509419560968) (lf 778271) (lf 778271)) (node (lf 136905574121688) (lf 134151425392676) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1384489) (lf 6715389545532692463640) (lf 1384489) (lf 1384489)) (node (lf 116561655931012) (lf 9372080996614564446262) (lf 116561655931012) (lf 116561655931012)) (node (lf 16577781927) (lf 882782497342423052) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 129754184122416) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3473749) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707655931444491223180) (lf 9297969747952281223198) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434569) (lf 950350791846445092) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374758) (lf 8707908119275567382548) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136283269) (lf 109961363914776) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319459988) (lf 9298113868637915480104) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901717) (lf 1728700) (lf 8120901717) (lf 8120901717)) (node (lf 134706483601589) (lf 13959954512) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 105014166282383) (lf 123158187999296) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123837) (lf 139654083887216) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 666609714423037964) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 8707655929791062081578) (lf 2072701) (lf 2072701))) (node (node (lf 57727112224777) (lf 7600869289869380583448) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8855392028460266979400) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8707529813608332689422) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522847) (lf 114361155321906) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p33965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de290814ea35715748d551f591d222428d5c56d112223a43fa88e7235547ce2909196a39f15748e751d58ac247528d8c501093e46c28f8d07723df0ed48f6c89923d7226c42951b38a3a18443ae487ba36621ea8f4c89123cf23a447351e58e6a049c8f1c2b9063d47862ae872d072a1e8a8efc0ef237547764489076a3b7157439683990f4547661d3812720fd46b61cb91aca37f46fc3f851d78a0e15b28eac5130aa215e28e9c7a323a3239c474884b0769473e8bf91b711ba132446f88930ad947363968395236d472e39691b6a34715848d151c987d610a28e3d0990f09471646f88dca387238443e84b0a38322048dfc89b11c61e128dec87b10cb237c432487d919e21f28ddc49f09f612c48dcc5fb20ed46de2ae876322fe1e8c8dac8dd2367237c47551b1896204dc8d7c87b11be1f7a8d6c55d0ec645fc46e88df0fee23ac8d5c17509ae1e8a8d4c7790e62469e2b2839f0f5d469643d88df0fed468e28c918ca34312c443e88cf233f1fb40b4519d8ba21eb28cdc7850ada426684c88dca3331cc42b285fd0b321ddc33887aca32f047c0a751958dea1c042cc519391361ff28c8c39102e9463e84d81688fd7237c3f5518d8aa615e28c5c8991136234a8c4c3932106461e1da91858fea460e474884aa303047c39e831ea2ff1d8c3c2517d82b2420c8bdc16922f31fd447487e8a2ef046c83f4435886a153a2bbc5610aed45d639891738e1645c62898758a2df00bc0d3516d8696143409c516b813619928b4c5e10bbe13da8b3c63b0cfd45963bc91638e7a1eba88bc5e1222d45862c9915f80ae07628aec039016d456e469915991361f928abc09b015d45563e38800a2a716fc25e871ea2a316c430d514f8b66186a8a6c5b10cbd43fe14890ff100544c618385cb2261452e2eb9112a2931e3c2dc8662a28f177433f40b98b721e5a05ac0b5001e02e28a2c51d09ed435e2ee863b21ae07728a1c4f502a145062df8716a27f18b4117513d8bae0844880513b958a0ae456150b189be138485851398ba219fa117c095045d44de2a884c2a26b1cd4899c51d0c2e1d6a898c1e3039144be050823aa25b15543cb512b9032200242fc88f10bd44a64538800a24f1e3c1c7512581b200e408051238ba61662890c4ab07a9447e40190ff0525447628884f6a237010425e8108a2331a9430e511780c6076a851c04121451d7e412869905251d5e3ab84e10ebd22b646388aca22b05940b18018a22701740ee5111903a1ef486747b78f6e002a887c05d0476164c0ee510d82c60dca885c3050565203640688d72213209414851078b7a1972882c5c7118b1a4c2f948c19182236445548c3a1e60a62416d0f70cc51f9e01f82ef03851f1e46b882c8f871f1c3f3479d8f8623123cac7950a721e7242ec06309ed21662e8861c8fb3174430d47bf90ba22d446147b981a21b1442c885d0f721efc41687d911860ad4377833901e1440e01d82730375440602e81d8a1ff236441348a791ae2032408c0430b8607023dec7bd10211f162c587c5114d43f602f84690bb60fd287dc629045943e632d90f78c6218cc2a750f5852643ce40688d7104943c62cc801903a6166400c873f02520c8a877c5c10d9a070c00882c6a1db1b3438b50eb8126090411550e9901e206e46c881aa1cf082487281bf21b316342c790d8a1cb003400781d90b2608ea871c63504750ac606882b090671efc4194843905a235c42150e1961a0a8c55f50df8086170c1f047db81e21f0e3e187da9033235c40c50dd901e20be46c882e8013002402382b50602076a86dc1f1060a10ac00482b4a1b3076486bc013047543562718322a1a7010c2e181be900b231c40250d18142199631d823a8aef154428785768cc319842c78664a19f013c0e550cd91d21fd2865c5b50c3143262dd8792819b13643fc88cf1111032e06580130199431e36682eb0e354316862848508ee2652862c98b08f62622861c96b1332413e37589aa9ae735cc1ff904ea183012c592c5c903952b0656085ed164942fe112821d0b6e186285ec619042e16c414150bb814e153a85cc6cd0b661c526b9cd690e8635ca85bc5dd0c5e1a1a85ac7230e9a42ce1dc88cd119e213a858c5610ae61eb42a4846a8c4722f443446218c46163431050af8ac2128c28784f688e3158c23850ad8136095c05750ab8c761a02854c7ab0d05429e1bb90a58efa1dec2cc415f82ba06240af8018885717240e644258856137c21250a3897a16fc1f246378c7218dc2a750a18a3e054284fc51f02a517ee44985f991be21ea2bfc5fb0afe17e20b3c167213b21f446787eca1371fac84cc8df1125111e2168446a12f159427b87a90a9d425607e815089a3135c26887a2a1271584245847187d611c2848c7790f6135563b9879a8d0b35546ae81f11abd1a0e34285930d05423e09c908d8fea23a43ee508b8a42054a844c7a306e31ff444d88ee82ab18f42a7414b82aa138c0a5436f86e215341b7415d824205740c450878b661862842c33f0769420e2af815920f1420632886590b3141fe0b08184a0fb13c42708081084d41ee28683390e9541e61c99072a0ef156427d856ca0eb41dc83a8bc506562e6283bca1d142a0c9c5035075867a0cc45c65073822e05d204ec099013a153a838c58f20df00fc0e1506d81b20b1a835c0390161) (ReplayFast.packedGroup 6 0x15f62b0857c88df158c237446b8ac611aa239c56308e51ed62b287b48f5b15943d647b18aca1ec2845c11f2115060e2b38182a0ff159c83f41858ace06120c3c567030d1ebe2b287ae8f6715943d95289874e4a2298fc76d253d49d61d19274a3d71cdc8f550e784a6439a0aec56702b948de3ac8757254a1cbc91b41898ace062298ec64320654c6e1f684f6a633147498bc6110ea94c562d987150b2a186a989c11106194a86251870d2541467639d919c880f17bc20353118c9a496a987c56307d613da79dc2db05ba3cea986c41309ed4a8e1d38127063d1f9637587e4a3af158428e84910af9470e2ac83352545466637592cca2b70564911487191c6226c43847e5893e1f92432c88111c510161f38447080a219443648998b6e1872434c11f02a11f963c280ef23851f8e39887590eba1be48cc47e18ab2475c44c88951136233c46987e125b912fe2ac91d6880f128c034850d069a456c26b84d302721f8c3f288bd113621a446984070e9e0f4436a84bea4db143493652dd8a1a0d3403485ef25b94c2e08d92488adb15642b65309866e1c9c3a5515b894614341a685ef22b61d3426a88d111a622f444d88690fca101c09983d101be13028adc50d069a01a42f7813922b61d32983c18d23b14c162b0818d22ed4c0e39187630dc20c743c253018abe043c0ba508f89121a82285c50b00d2423a97fc0df029d4bf63b8876f0b31219e4678866a5f748a409952f78ca64bda97cc7e1119e213c1da529b8e0a4a6a3f9c8570fe54b7696e8138a5ef19342cc52f58aa6495a979c2f3029d239e474855d11ce1e8a978c561231920c64638830a5df462c3a652ed8e6a1c143ac51aba356132c2649088a5d71cd43ae52e98e0a1d5a973c33722c71c9c3a644c38a2a130a1d6c567075a458a257c49f095d4b9625f83d70cbd4b8e07386e723614b862b081930af14b7e07491b0a30b157c8c252dd89ae1d3296dc7eb10994b66317925a964717ac2f78b22a407144c90152d7872648c296ac10f25214b4e197828f07714b462908758a59f1d742ea84f6a59b03bc8d052cb8e621d62964c03f02054b1e0778168a5770be495d82fa8f83002c44787c0a3030ea48c0523182b2157c91844c38e22130a962c5b10b314b0e0878136a5831c342cc51918abe1c8426b9191063d4afe15c82f8a0e7157c1cc9072a4d7159493552bd893e037c25852bb807e06fa440c89b110121ce4748872a5731dcc1c187050f2d4ade3b9838323f54ad601880aea567154c09dc561031a146c2bc41338276132c09952b18a5e05a2957c137255b489c42752038946480a955c49f09fe03bc37384b0a553156492691ed210922ee45e88baa54f138c27a8758a54b1ccc2fe8754a547044491551818572460294ac55925294a861eb84bea53f159439887aea5371e5494d8758a4071c0c901529d851e2c42927c501249d130e251855509851a167b182070d094a6e329864d24494a6644c889b10a60eea94bc48d08e14a5692c924c8617044418581f30271461e2af918691bb128c261431d8e960c7446e5293a38a2132948c0e72476481c09b50898aba422293ec50d24f94a3e931874aa3a715748e9528d8ec64a1a936c49f01d249b2945c0ff01ee0062944c567024e05840c452878dc2466a942c4f309e20c7a941c0df05f54a062aa879aa4ff1bec2cc524b8ab21d8c925527d826e456c3a5527b81de1b9c8d05165873615848b2431d91be232a18dc31b09ea0c7293cc7f11136238a93bc6e10f0942268448174a4eb1cf49295273823e14540a752538aca494a938c5390a760dca937c49f24db1b7c25851d98ace4762935c3a922c949a628686df23fd46160ba91850771499e23080caa307460c1db52658752478a931c5f91195498639191b6a3371564282919aa4bf127c1e984ac907b23a441e525d91961d2a442c8e9110a136292dc7370e76166292cd1ed0771476e29791daa4af158424885170ae9215642b885490ef22f443b525581d21b7c8d852538eda1eba896c711225949462788426a49f03a409b52238abe0e64911524d8a0a15b2925c7a323d215b2924c567075641fa261c0fd0985491e28485e90e99491615c8320a48712942a752418bae187291fc7350eb148f63b191daa46f182491b8598a43f0dfc90f523b81ce05a291cc8470b1622d445152378c9a1dc43c952358b6e06f2919c5672465488e3b1922320e548ce1ce907ea407155426147f59096214c474889b0fea22649018174a26f128c89b5231a3ae043c44e81750fff215c3ff522f9dc23bdc16c8e94a45b15343cb483f919e20fa915c50723ae04dc914c895244f233c3f052258e661cbc2cc522386e2476a8c3d18702e948863b191d0a43f1dcc3cb521d90a6226c44c856ca3a30e548e891e0a307460c473520b8aba482a90dc565074a06142a687aea3eb47d43fa52198eee1dd42cc52178072040400b80b6a3d712943ba86d28ffb1ff48f583b6a42b128c26152138b621972908c4a3097d483e44d8898a41b18bc352914ca417141c8f7856ca41305a4903c7eb0fbd45ee0ac810f22f605d2846d08d026d023609283ef09ed022e045800d011948162a98796a33318248cc51198ba216c488c5203899615b2900c6f90e1216628ffc0e92343127c8d051fd85720dba8fdc2b906e547e633886750b31)) (q (ReplayFast.packedGroup 6 0x51e6258888310760b82a3bc37f28bd51d61519473873a0f1aa38c0e9116951be36f874aa89b0444375944ca8db175c0ee546ba0ee51a644987eb27b950763b6837f073e507490f546785860ae438e54658a3248faa31c03b015d51860508018a21f0284887545f87360f1aa2ec5b10f29516e2d88756a6d30e841bd9368a8b3171c444545788c2126aa2ac7630fc9441e31a9106a8a7175c09481d8a8a303a40ac918fa31e12faa27c7eb02d1513619591b0a89714dc2ba5449a87e1e52a23c32b026d511604d823aa8874dbc448544188ea1b02a1fc6b30ead50f601b83e4a877170438a543985460f1aa1bd1f520ed50d636a921e86e30dc43d354338ba24862a18c4f503111dd63d787b325961d743bb8775285f17442d98598a85b48643d6542b8c7a029c11d542989c613841cd91e2a84f210441f919323b723b48ed542582c24ada964c2b9256e0bec17c80d72591508e01d81c2a8431c8c3a5541f8c0e183c2cc541d8f3216e492992d90f61506e2dc871aa83316e4a0bc62f0b315056873836ea8271de41b954118ec61c8c3c187470d161e82a07c34d0bd61d3aa06c6170eb9502e0b88194a81306fc00681d8a80f07dc7e0540590c2202a33dc67d0cf61662a01c5bb07c141ce0ac9072a80305640ba53ff87ea13da9fec0ef1ce11136256887f08994f9e223887f0959136693187468813219c26c8409021a4f9a9fdc71927f31bac0778e6ea7ef16cc84393f58b2a1c5a9f9c39120fd4fc646993efa41e15b2365c6cb0e2d4fb608e8086a79f155438193cea7d70cb43a553e9911e1d2a9f3c06702a54f9608f8152a7c70fac23553e191264ce63f591c526714f7e2958448a49b223c433924ca7bb05640b453dba41e15ba9ecc075023a4eba988c653262114c62168530a7af1cbc36953d58a424f2c9e9c4f5029d4f4630992e8a79f148491b53cd87ce48aa9e5c5212793184c3ae534389f6120c1e99342a78f184c3ab53c5a68e12c29e1c7431dd14f062f792e6a77f1dcc1c1879aa77b1cc43ae53bba3ea15aa9dcc7310f594ede16186d2a76b137c2798150a7671cb499e53b18c1a16629d7c52102a14eb62e183e4a1730bdc85c82fea757046c0a953a987d612629d3c3910cce1ed29d2c62f0cbd4e8e02b821ea7430f4436a9210a45348a4991539f82220ce4927539d8ba21a02947d28f09614e6e01e83e0a7334254113539789ea06129cac1d10e7e178a9c9c86f0fdd4e4630b860d07c14e3e0298084a6fb1d8c391937ca71b0eac9c3538b810a4e2600a8100a70f1de43d753858daa1d6295ec6d525794e0e1a281372703135c3a5537fa6f6109a9bec66b0f414dee278875ca6f346bc0995377a5561b9c94753758e720aec36953738a561e829b8c52f0f454dbe86691e723b7476c83948d78a1e235a9b6c6d524294dae218867308d54da60b082b925120dcc1b7877d225d4d9e3b193658e461e829b1c16103114d860198084a6bf005c080535d8b2a1c528ded1bd09594d6e39187a288cf18dc2338436a2c70ce48b1535982220ce409c53578e46492a9aac5f310c7218c4555353806e0f7a9a8c5b90cb902de04b80b6a69f14642be48cd825223329a6c5190ae94d2e3b18782a69317ec25653478bf24d16449856c90ff21bc43f5343895e17e4449856aa683048400c533f8e464cf63b187a2a67705840c15339a5621e1299bc8e10f091c7e2df83e08e331c7c2c88718a4bb140436f84b1236217e426b925ca66b447c0d34455885a1152999c5dd03b94cc62d18805034d4cbe26390df05fd4cb63b687b0a2df03a492783d322dd4cae3e08886a6531cf43d7532787f62212972c5b507c149369268746a53b010c2e181c2a49b134c201522b885a114a90ec2b9063545ee02083e0a2df46bc25750c18e6a1d6a85ec3eb084142560198037098123a609488df80b213da46cc0df0989235e2a88574919f00fc26248cd82460062185c3350615231e85e8620917b128c97248b78a421f8a45ac559245522ce2ac921c9163157c8bd47f58ab21fd23dcc2cf0f71057e2b3815e914b0a2494e48a3851224ea450c5af22dd227e2ac924c811b159c046489b83e6430242bc515212905de2af817688ab156c22a44b1893e12c2256c49f095915be2ac856e8f4715743d141738abe05ca0bcc55f02f11e962ae87a48f4315743d044598ab61162229c55b08a5115e2ad84569077215c41d47f191361fc2005c8c700151f2e46387ca90c72364431485b91b2216a401c8d9100521be45e886e89b3233c26c488f919e23323eac8df0fa9034e46f80d290db237c436483791be20da298c8e90a61212642488b6911b21244584861909221821f4c88f07d11f4e44787d28f9b223c3e64847916a211a444c8d711111ede46b87b69117235c45947d191ae1f422c5c8a30b15222644f858a910f22942c548639142162a298c88b0a611f56446853089b3222426c47bb910e13621f4c86307d1034e3ea80d280171eec0055325822e05d62af8174a647141c2b5c5590ad51e9e2ae87a6a0f71c9c83d50798abe41e2950c555254146762b2919ca643148497551778ace45da8c6c5652319431e2e090c6a1df0bac87750918aca4242369c4a50da5037625380dc8af715842bd45798ac215e22bac5610ae9131e25184c68983128c26044c589461312236c56308d9) (q (ReplayFast.packedGroup 6 0x493620c85b5006e0f8a226c4fd0899442e02e952a9f8b14242f4924c9e4f372c79382511f894326306875a9f331b148854e79806e16d420c83e09cdb18d42de825f0cbd38d612e946296df0cac5ea4b2384b2545a57dc5bb0b7e1e5256acadb0bd22b524cccfc91e9a092c6f6436d86fe0f1ca70837f24a61cec39b84e10eda3e64a2e90c929fa53a41b69081053a1e5438785bf0b8240fc1bf87950daa1db43cc85530a76494c39b8721263e49d41b9906d15f62c8c4ab85eb1332079c71980ef16dd26664cc80ef1c692c8e59e85eb167d2bee493893315f603bc7368e790886361a57dcafd15c62bec19694ae95832afc5918ac116594b66019808886db0db47cc837f283a545c96c541d8eda0dfcaad436da9c23e64a74876d24a60dfca2e858f0e6e13d493a9527225e08ec1b682a9283a062400b8553058e0f2438781b5032a0bfc0a18222a9d31db4929837f0b1e1cdc3d892750d520a84a7454fd8eda3e641bf94fd0f3202d412b9516a9fb196405a54e98f321e54387951729fa549a7ccc37f24a61db43d894e924b53c667cc8f191b7a091c6d54f1984923c627cccde91e9209147cc54e186fe1db43d894e129d318bc31d95170f3153861bf92530e761cdc3b6927524b6538484087990f2a14ec38794e8a9c31db492984e121921ec493a911306fe1cecaa390d703ae54ac107800d002a5384aadc70f2ab3545c3cb54e186fe0f2492984f509c24c7c96c94e1021214ec0a881890329555e0078017020555560068015020552be2828487295d554e352915082f705ec04f80c6aaa306d438782f8aa9f16f40df554d853a0f1a0c2c18b0309552e27d92ccaa930cdc771554786fe0f1aa40c19125e14e5e2e081bc85c71b9c1714f1984a23c6296cc37f24a613843b687b1263e4e5c3cc90c925b13cc6a4087f69bab08fc12182411e623fac2938dd4aa8b02748ae52ef9f6e3f0416782cd05963f8c72994c71e5d43262aa870d2192484241dc7eb02dd0b8e95580ef110620ec1714f599e3e3d641218f2c9fdb3cbc6d9824f1eb53cde1658ea29dc714142f592ef0ad93a5e77182cb1d2d3c5610a81ba9cab395478a8fb1047e3cd278ac243048e3c8a72dc017021139567c48f79049a3c52713ce551cb63cdc16d8e269cb70b6416b8e5a9cab3fb472a82dd1e61550eaa18da7047e371aaa1c24504823c8aaa0cdb91ef2092c78a553f8b7a06f2a9ec039021105b6056816ca2271774889553b8aaa194c3868792aa731ec43d9873b2431030e0618018aa6f00f4a9ac097016154ce04d80b0aa631254a97c6c108c21aea431c8630be954b601f8043098154ae0ee873b0bba1ed2a94c5052887510c2b64b1d8c86191c58e54c3a986224aa93c36f06e6059411d55258a1a04daa91c50f0aa215e2229c52b08a55486366951f8b721c5aa8cd2112a324852a8ec1610329546e90a921101b254660208100aa2f14e429d837486e30e641b89072aa2b45a40ee54bb82ba52ec0c4815f0a960fcc23654bb89e604942368433003148a601c803d0981221e2d882208a4f00eca5d442f812e03221f4d229249d0136293842d085e2214443804d07d15256a4a8886a34f1de48d355138bea5446446880aa86f045c0ac8399286e05d21e5c39d0795543e30a86beaa1b0e740b08372830f05840c3550b89c613cc2135509a86e4c928c5d07b231612faa83c5bf084d54162cb871aaa071cb492555018dd646eaa7fc39d030d53f61638017047553ee08788b4a9f317d4a7bc06d29eb1f3445754f38222522aa78c461093153be08888b4a9db026ca75c031016153a60ee8015058e0dcaa73c0ef1c414dde27f9376a9cb195c3cc527b89fe49eaa71d3e90ff153862a99396a837058c1635397a4a61db439b879728361e629a0c12526812e365ed86eb17194236074850102b2423290dd3970af21384271921aa93b527417053978a7614e41d29397074a1ebaa6fc0e71c4151fe320947ea9bb13843d754db8dbe3c22a6ccbbb0bd22e8aa6bc0e91c414b7e08892dea9ab056498054d3911e1d32a68c6570f29533e28b84910af95136075944c889b0f4c22654cd8e323c22846c117211a4c928e0d1c1096137466e882451f01532e82e8fff05a63d52a64c64b0f0d3df637086df174d370e6e194cb29923df2a65c23f049636f2a64c2451b95370e7938f19048236aa095c23f0496370a06ac0d50255531e01f94c58b82070a8f4c10f211a4c0220dc7a723d215aa207c41b081e13da2eac5d50ba613da510c4fb0a0213f451054c390da1122a2ec5b328b9530611f88a0a97f41147f882d31e9952f6396947ba8f615aaa5dc5bd04ee070aa5cc7230e4e25eaa5bc111026d52d61e984aea96721948bf54b18dce25b2a57c74b231615aaa56c7230e4e2862a55c50d111e489c3a684d7026d52a6007823aa94f025411554a5891e15ea132c26521c5528e14e8284a94308dc2cc549f89fe1b7c947549d90762352a4dc5170af1526637386e1145d525e40d8826a92b02ac3e05493872622cc1da5491a8d2227aa47c081023e427aa46d43d0841522e07388b4a6231ebc3d88737262247e4a44c70f0f29521e40c8230a88f039ca23548587a637c2a41c39b06f60ae493854818fd605aaa3fc6670d7551f639a91b2a8f7239c44845fb8bfa1d5a085c5fb2555041608580110209) (ReplayFast.packedGroup 6 0x4d2e36f864b269558de1cf83c6ac6b14142b68895111e489c9c153a9884e4ea421253eb8e4e4faa9a4c48307a64d242b556338b821c5ab18c46f08e60fac24e562f8c961e2256dc34d068a2b6a997d32f242950561cd82b9078e0c6ca0a82f6a65f1444997562d80ae0772a82c58f2a0958ae37384b0ac53143409c874d00ce179411248bd8a2222f2b13d0950299589614689dcac470ed48c3884d0a5e471493b5621801a003c06351858a2e122c8e450b5872e461426590b4ac3f0a3c1468abeac3b0e5c8c3852f23a5586e9ef8786a30b1c8c1cb83b9230a212c29788e6ac33190c3c45617a19a479c0bb852f26b55856286834b0e992fb65f686e10dbe2e4a5f6cb9b0dce2fb2b09cfd90d623f7a7eecdfd05a637727d3d01f2066110c6f24f81857a03727accf591f02093411f8fa69f033f741238f8081bb046406e53d389c24f4a032c11d00c93f0ea9f81bd0b821e4a724cfc31f8e12ac7245611a06e39ac255901ea37b10a421185b507c9264e0298031010d162e243847b132501ce8de840280e320cc2c5400180e2000403947498e9213243a7560f8e460e5c8db560d8e7a1cdc16345298aba479c442852926b506960fc81a4aa8f07b4aa355498e4e5522a23c111288d503e286940eaba718d4ae9560b84823f9a5fec48717f955a61c3954ca6b307f4ab44f99859e3e627a5c2db1e95458e2869162894314349ac40d38942034a8d6c15923590e261c495f087c716fc1f156098ec64782aa9c5d12aa5061608d818481ab015406a4e35813638d278ac0351e29581e28c92caa84b0e9ca1246d18d9e165c2ca86810da21ed2919c11b2465570e28795c2a903146ca40521b831e486aa63c2f5298d58162a9934ca543144495056038ee60e0c89651eb857e47aab00c333231157fe27f87e4a8d703bca3555fd8ec60e5c8d555fb8ffa05daae5c2b9036a06ccae555f98322548a919c18b246557de39d8737243247e43d8511d89464472231c4630d01119e2a780a308cd499639e9264abeb047c0408856abe70bfc17b86cd0e291f968cc852f0fc957c63828794a3831bac8e055ef91d647143c155ed8a1e15449085053827e13da828d0511f9a1a3c8294e319c4e39a41658e30abd708540df454d8a9a1e62af4d50b213d579e26b8174abcb0a8c3098224abc70a8c1e7436986d2153aaf0d5df1f2209347bd55df847e091c7dd55d78ee61e62abec73d2bad530e23c842d298655f2aeecdc91bc6090c6dd52ed8a424bb2aedc2171969576628984c0abaf047c27b55d5823647daae9c2590cbd57460d6829d044d573e077917cab9b1c1429092caaa4b0d2ca9255cb8636073c0e891152b9342941b955c7870206b417c55c5a9d2196c31887aca17b123485e55c38aa213021f1c4bd07c557060068100a76318149d851ff8a0247fa3bac5190e621dd2adfc51b231956f60ac91aaab770564aca4c27ab66309a067c5630ace003400780cea813175c10485b7281156e60ee822284cb026c1325527809e549a8aad155056d30ae02b8082984f309c615554f8076553a65ac5b7189300ec0df4c41996a31041238c48996b09141288cb4ab6f30fc6418249193532e665c8245189956d665e824f19c956ce2eb81d6ab631b1415b55af83f2092c55f4d2984a234a2ad6d129038d5646ac88c7cab5716dc10c95a9806a06faa43c213290d569e15c83aeab4b5694404559187625642ad2c7cd00d5568e3e68808992f164c32f4c3b84825572613cc27187607dc64b4c2783f2309a660c41f010d30ae6428c2b03fe3302ad0c5d703b5521e2eb805703b547ee314823099b30e046814c27840a309a65fc5dd03ad32a63169486986b32fc61a8ca919b1338602e81d4994b0e5c1cc8b449947150429f91fa991700cc0434c818bae1662618cce1190230c465e81e303f6328a640cce103be321464581e904023204ace8c269863077c0f081f503ee3294ace8c309947077c6708ca32b3a30aaacfc05703a932a60f48ca899ef525c14b4c3583be32fc66c8201040630d467b959d80ae566e2eb81d8ab330124035556b90522014ab555978d260a4aacac7632355074e0e98320ab0b012cac25593841e015c2ee81d8ab2315842b38198ab1f0c1c0e441cd80960732a89c62d046106962d186930b8e544c0d2558d8d26562e2e385f4ab13013cac255878c52200440c822cab0b172c0e555838c5a556aac0c62d2ae52c960278b24aaff1d743ac85fd240155f627d856aaaf71cb427d924aaaf31f2c41455778bea55d64468816aae70254aadd55b052155c62ee9100aad7009c0d14ce1aad6338465e81f9191555be28d8578aadb14843ae4f4b85ae3d2aab5d56b198207f4642556b83ea080c64b502b9e8a40ac0fc8fbeaad307e40ff8d5c81131474290808881ab04fc06a55678042069aab2c63504b244baab1c5c72ac55576049955caac7168ca899561804e069aaafc41721bd557631682952ab7525c1185547809e1724a93c29521e6072a7f3c09304613cfe36682c69c5b38b47328f3f05a23f9a799c0312a69395e16b82cd1e4538b67168e5705ae3cca716c2cb059a38b2a7ed4fd05ae0b3479a54fd9e860b447f54bfd88f2120c5fe54e98c5e196aa70ce211d460b5c7764e7d9cfa3d5416b9024a95f015409f92d8a8bb144c2aa87032421507633b83f108d5)))) (q (q (ReplayFast.packedGroup 6 0x24fa5e8d5230e4a02acb008b7323022d1a5d3c2b70b0606aa3edc7db10691c9639296d311de464c4758763072e47143f5855f02b205ac0ba8787099f133c21d87d497130ae417b82ab035a0ab2392c7252a4627dc1a5810f24aa2dca500c28d077521be322878890830d2c77647fd80ba031a3c1d2290161111622296c30f051fbe1ec9095245254b402247678ffa05d2392d6011dda0d2c3924765a94a19e424785370a7211ac27887ac8e4b49ac4f346e58fde1fcc43788e52c351b6e11d83788cdb11dc9e6464982b205d40b4810d25fd14ae1a589e489ab1c9c08b830927de210225bd3f12d7512ce2659380881313548c3417389ae534a076c4c122824852055c0ab081203b436d8159167657f44b740ed815658049358b3281c71e1c05ec52b088902ae20486e1067e02f433685050ada466c4488893112a14bc3b387651e1243348e2888f0f121d2c32484d70e4a05cc282856d11261faca48816b01da038c055844108863bfc77e84b3096e16fcb398d4d00924caa336c4090cda1b9405e95232d5d219e7688d4d03ee3a8a372c4090dc20cfc37285050ada19b444a8391111e1d2c39093868dcb1024336926b2d521b6ea9180bc8cdb1b8419f9623076a135642784cb2d9d10265a0840929264aa41cb8b8524d62d3a204c0bd2a462de2201c5e90a12223c20184d3248d02f605e8c0f08125a6c59c96e7168d10266078b70817b303c05e866d02b2580436d8ba7173a2e2420496f888730a3c1dd44098a12157c39196a5072e1d8cb69960f2126280484488eb11da1d0c28d84cf09aa47143ea840908721e1a36dc7410e323024336cc0f017a30045d685092c022f443368159067e1c8c1cb93e910ce42148e986db0dca044c08a884b109a213c3b591e70fd6223c3d3816902d61d342e380ed2929303e3a0871929b62b5c5a040bd817a303c59c40bd817a0414a6696f2adeb03a44f256f395ae2824074834b1c2d2b5e27f86e72de502f605e96f5181e58045c4948f15ae424cb7cd26b175d424e39183970ec6474a607c0bd0e821c64604c6e11e1102f6b7a8c0f175a58045e880bd0cdb49ac60940bd82b20cfc391839727d258741da91d30db61b940898115109621343b591e72126585c3f587a7181205a433680bd01da4caab7bc39716855bd6b7a94cd8dbe1d04a6656e7867e5b9ab7ac7410e3252c478454e3a1061c9c19994e2ade70564966569b8a0a15b444891e72da61d0438c8f0924d65a6ab78c333067e0d2c4fc56ef86923b8aa49c5050666524ab6cc3432db12b5e1a4833f15ad12b61e984acaddb25841968970add706b414244ad89fe12b21f7c11d07dd4c6e39f931aa2af09748ab55078a3e02040d693b52be60bfc85c9506add31cf41d487b2adcf0e4c08b9622a7d30e5c391961d076a132c9f4884eadcb047cb71c08121415b8638786fd0b315b7e24788d6a1271c8c8f3961721261e9ab6ec517091615d2b6dd6d113c15b662f58748a16742cc3a556d7872e27dab6ac63d086d5b4e1cb933eada30ae4ae356cf911e4e02225c87108955b362f49162ad971b8436f8b38a26f143c89b569b8dc25a6aa46c34506722e1a9d0c50f245259da433c7232c391d3e24583eb0a2e52348c24403911e219c3a793a108055b2642783b8a12702ec3339092a94b19e424794a5216215d2b63d1f90f595b1639e87acad870f4436a95ecad830f4422256bf81d64702b5ec23f1e995aee39383330e955ae62d88618ad67045c8c3516d8696223c913883f22c641eca92916d06120c3436280d12d655ade1cb839317b12c3e5ba828d161d5ad65ba828f15955ace15b90dd11355ac617f85b92be51e1636f8784ad5f0e5c5bd56ad901e20bc15b55a786ee569c1ba56ab8e761ed2b54c39316915a9e3e08814ad4b1c8cb51c3970ec61e8c477919329a953963b694e4a7eb16349fa56a183ba0fc42ee8472accb1634b32569f8baa1862b4ec21d2296089ab4dc6df175d5a668af8152a51f13fc9475697812e5a4ab4ac2152cb55a4e02980c698df328463782d119a95a4614e83cead1f479c3d353ad80864eb2b46c3df07ba437c01b85b5044d2bee57d83dc971f0d1419c8b8ead1700fc0e05689a84e0e64184568783a64202b42c03f2c9d5a0e0d682fead03025c063567f8e7e1ce48404079a74601e4113567d87e613dab3dd0df2bd959e60ea81d700c245a2b3bc50f226e1c7cae1567583b2018418f5673882e42541f043ef87de4472b38c2c121e14cbe388932ea10f089c10e85d7210d59be1b3827cacdb06b4a51566b8d1217ac56a52e5882a4b92b34c0d906e549be27f926eaccf18d432d56658b26196ab31c4e109c60c7ab30c58f0b2e1c5ab2fd6532a3d597608783450e4649f2af7c7632bdd4ca651883d3144d40be1d193289dd340bc774565b8b8209a4624502f9c3a04bc6a450279f76409c349902eac5b087cb1682268e2b594c38a430f86220c3c27b56599f8240d4349902cabdf57bc99f565789ba153ab2ac6cd2c65594e2c885970cb559463709634ac8b08d4b22564f8b7a070ab26c23506e9592e2e081c08e2b16e438a51db8ff2476ab24c3090daa0abc17d56478ac60fac88e5645839e0062b21c39f21214e8e9d18226ac831c64734563fa9322822b1ec2a1078d58ee3278598a1ab138486a5639aba206b49d1d3a30109) (ReplayFast.packedGroup 6 0x16d430f5771874a0db2bb7c2b9243a0c7c2ef9100aedb0644ab75379a6f214929f6c14f27da052ab44c72d2d111e761398cb48de3034425586c501e21e743784e5d9cba0b5c1688fee9cbb39ac1658e5caed707940fb8f64aed338841688edeaecf35ac1ff903a85db0bb483657658b661d4438b4473886211cabb1c957051e2532bb0c015002e03221d6d1130bba032c3418681075a163c90c50678d261a648335151acca4542bafc7eb112615ba613cc272cf151a628294689d970df41e74e299d9638a2baec3ab02c24e1c84884f521a20622badc8a70f8e07342c382b4aeb308ac87481c8aeaf00d4baac5b7038159ae25384a30211589e68f8ceb173f1d0c6974ad5acd62b542f78b9eaa77145407d9626a4ff1554a9d927f0f255d4e17a968aaea30124ba7c01d00d950c62ce85c908021a5c2fa528ba55603bc44187f302dd372e00780c89b57372c6d5446788ce50c2885d52b221604940c448dd8a2a23723f7c5110fdd46fe3b191bf24751bfe1cd95cb05720dbc18d82f705f207440e7928b0e261bfc11c8598ab970e6cae5558f83d2563a473c763072e05643b383b709ae239aba6d1810325115e43991e708ad4e4e06f9392a91b1ccc3978599232a5232318c6350c620dd21f9c46b08de0fcc063574b8cca004c0ec55d98e3a576438b4f4983f25582793cf251e8207b47864e299d223a4c1018e9c9bd338a416a8f449b97372c793824b1bd1372e128824d1b9536ae7a48dab1e4d3b2e76581f903ea3b9a765cecb03fa3b2274ccea11c1a12ac74c53ffa2d24ffaba4c76d24095d1e1d896f120e90c36396830cae8b039c45855f1871a57c2ba1ce8b206e0b5c7af574181ae04029b9c4a3094a1c723bac081230911661d4877488af116422b84d326e55cfe3bc87acae7b097cb27573b8aaa1c0c90f5739872a460cb0457378726045c0ac8766ae6b1cc49e55733899246dab98c635225d1c7e07491e8806f130490a81512dca00dc38f543ba8760beab97c3a30e7a4e1ab3ac31b0b2a1ce4b3a54b581d222c206ec16301b94ede39c93b68a4b13f4a5a404d8a4a01329c1c50d27054bbe16492eea2df14048b7440588ee1012b96c6030ea94dee289937aae570bacb94c6cd0e394dee381923e89bf137c9bd57278bba459ab15c1172c552f4e1c9839717a51ff605087fcae334dbcb8c57258c121d6ab91c66506f1239e473884aae4343348f387a50f4e14bcaf3571f8b821c72b8ec763064e47426d5c24f1b555c6e399875cae3322442b757178b721c72b8ac2c1063d59c61619670ae271d8c3c357118daa45fab87c4a7094a0b1a5f2c7db0dd92f8636a91ba88fb2f8423e8be497c312245f0570d8a0e510ab15c72d211152363048756941b1414b1549fba91a27ec1968a0cae170cfc1a58a0aae1316f40d6865eae0f06b417b570582860892a1dd43b05ed5a3eb478890ae073c847ad82491b655c0603a8868adff35cc83240dd85820372b7ec0772141426684c8786adf719143c356f9854258dab79c85b11555b9e1a68ee2ada71b7c3a3550f8546543a921c599214a490ab67c73d07461eca931c6e72556498c3a45469a8d215aa23ec48908f9136626c84b097c312045f056c387e213da085c10b20ed5a9628a93e4ad3717ac973567381d212c2971c10f068a4b8ab1ac38d2d054b261c192c8ac471db4a9d95f6a9bb537490a561f8daa5082b0dd215098e144486f55f7abee1eba9d3c0eb0dce58d25f4c721274d11f623e8be8ac1f120c5a94ad395a6273c1a189fa95a70d141a68ad2a9b7474c9e6d3cd0769534e06c803f021153361cb8b7e87c701041f15495a956213aa49c28d076d51be244856a9093212440b508f8bd2423a9f8c39707694fbe260871f242905ce1da918702e6213a9f4c03f03752f4619f83490696272a079c0f317a14f7e40181a8a79b21343f592b0a3eb47d484150b5851e17ac85a53c187063be29c9c6d5226d4e0637d93b6a65f07acac247b58bd60a3c350467b8cf61ed2940c71125014bfe2aa932ea4f3017400c526f8dc25b628d0c7ad23d647e28cbc5bb0b7248428a0d0eb0c924e4c9ef50eb8c96192493c8786a1bb164c32e48d3a1ba234a43dd33f10f649ba86ed20f113d424e32095dd0492093c7bd50798dfe4dd27c0c4ff28dd31e628493c0815702ac4ad4c09804206a24cdc99b07a6263a5e8c1631f0122fe0558eed06922b3a444c381157d1f6e44488be8c9302b40b5440996f202ae0558c792da623ac8e287eb0ec6157c0ac816b0faa10ec3c3415b88120ed2055c64902b602acb008b4889ab223c36a84b28157056c3248b7b17a24604055415b981202ac164815b129512de15880d10fb5056e282856d113a215444a888f112220f4866872706660e4c08b84d5096e41e4186874d077205e436b815b009e17240f682b721ba072a604c5050ada227442a88930fd62f4405582c90602047c15c8edf02b252440b58ef901be0ac49e98833063e207c1c88357076e43ac7624bd197a23022607c0ad13bd3026b00894a97a3210432480ab24d628dc282856d11261fac0ac816b1df20e0405689e28e4b3c2478187431dd919265e887250a365b4c477919311d61fac1cb8648914b2294b0f893297a302ac3928bd109fe1b7c0ac91a101be580428d9197181e02d46048da0981f0e0477c4c09815a)) (q (ReplayFast.packedGroup 6 0x607c76185a509563c0443087cf1d7204bc3dc8d491d6e0ffc1728ebf0b6e508a780c01f047a073474786411d9a607401d8ebb303e3b0c2d2912107fe192c75f85b703863ae416482e5025e1bc475b4efb8c8260840e68e8f047a00d4af582150b863af47578ee98886363276dc013015d3abebbc80ae9c3b172402797da9c0b08449204d9781a256c26a4c06f009202dc70241cd848e3b1200dc23d272e531c2e094c52846077c00d8043006a365c7668d492f720824c168ec11c3a3bec7808ee91d5e024c2e4804b00de1f2445387b7039a034418090ef1db5365e0ef823d1aea60746ce8d971a665ee410485a71b36362c6c983ff0b92012c097806f0f9e223432385f49deb3bd46ca582d849260b26a4cd4904923502af5c0352bd560c675d82451d2953de2cb871c9de708f4a6387e705de166c2de823d2f72007401f8ef30376077c104982f04923c0477d8eaf0b92012ca7b85f6b05f3b04c16c4431d793c163c796610cc53bee78083ff1df53bce11e803f305a3c1477a85bd037e085c7708ef30e863bda782c7e70b6e16f4782582d847a0924c168ec30fce16dc75f93c38e863ae2782cf0527863c0277acef5305b092475d582bb056363411f8d88b057092c1208e8eb053608cc13cda11da2090476258258b2e198ac11c23d0169608611e8ecd016a6072c0fc2f129893b36766824f04923ad2766cec104823b32c0ecd8f1b3a090c6c6581b81520a1292ec0e924b9606619e948aae43434c262544b8102088aa02c3972e414f8e28b848b28964f8a9bfc51d26fd16be2d783d5280a2282c0bc05d01916026c048524b02b06740cc811b26c542361c983312119604e9a084f6a6eb1cf4191476782b21d9c1db84d7109621348f387eb25621e8a3b7c76f26e9604607484aeb01f1554901870328ba1e4c0209402b01b0e5c918568fad1e12fac05c6df2789602643c88730cd9601e3989386a5230cf4948487190e21e1ac02c6490a5e5322b28c0e72ca1600e1a584b32a494cde43e852f266d4ab61dd92ad026560062a992b88df71bec3b9906d06e55ffe01880852ffb004c05857fb8e6244cabfcc3850f2d4bc60c792f0afef1cc49c657f58aaa153abf9c1592bf95fc628d85530aea1c0ca2e920301f64b943ab57efa19a5002bf6c159072e05ac3f490cd23ce500426b933cafd701ec0a857e98e162372bf3c89f06924a6203ec1ad00f95f960468018a38313f48e046398c7210dab64d2272d915f8e08c91f688531474214575388c21a0aaecc5c12ea60dbca8b82eb0d9a2044aec57e18b825d4abefc1610ef20eac1ba57758b9618b4bba469f8c861a7abeec8a71032433c2c2822eafb7072caba85f2afb31c8c3d356ab83ae32fcb5557d78cae5e3abeac5b10cb5210e1678842a6b71b7c93051838ec6460c9ad55cb8e6a148499087590b665ca29bcc34701d201a49bc52fba5f615b295fd5cb257d5f4e3738345251d5f4687383c4af9f47bc25f57cd86664742abec0990161486690c957c94eb29d41e98a76af97086c0a557c98236060a452c28915990a2e4528b0d12560a2c4c057c7a43229f2abed57d14fd5b2e05180c8a433486455c86eb154d486637086e7155119ee90c867aaafb1b7c53b54b18aca55f246fc11d11bd430e8618e909e27092478950dd8b1a4372861ceb5048a363a604d4b121852fb65f68bf917d61bac5cc4411882201641fa45ad8b5a3022a58d6cb29622dc2be2c63708b610dabe1c39702b21d8c8e984d7230d47961d391e4af831cd48b951458c3a186c39a9144af7f488c5bc57bda02a3d340f18f6eaf7741143a1903ea0270ef41e08ef89e77397c79d9012af73085c91a57b7873641b2bdac39f06d901f614e95d1043e015ca95407780ee01f4bd9c0192c9b4454b2654898ca65222ab7c327231143f629087310236159c0c6956f0a6a14e429d84f7277243f40c1540d831a5dfa9ebc52128191be62cc861b214a1be415f93d6af6305fc065484386a2210c15a56f3803e167c1ff84ab07aa5bcc2fb51298042073489481a69e2b099c78a54ff8b520944ab0522b831e53fa269c87323ce48ac26987a0af5f1cd418f57ad823e0c7aae4c39b23c6047c90e8735057250a41bd923f07921d74384951d0bae5722bd5d1f3211600cc08457a98b1a175c38e875aaf4f06541e457a582120542bd1c38b2c79463e073918ea537148494d57a1864e0ed2af8c6572be14d5e28293568fb722cc1db46ef867a1f6c37750b5869242d2bcfc7632f255e7614082ef04fd478e39a91e2af371cb41ca94daaf33018c0ec5797867610e29b8c84b11661fd48f384c926e15e5608e8077213d04de0888339026d5e4e19891d0af231c8c1a591d2af1f1dcc1c28798af1b1fac32453efa12a4fbabc5c551212a59dabc4c70928b55e1e14988290f7a5622888d111045d455639887b28b0316042c4915503555e1670c8ef705b63b82379c5ab0de55e0e314822eaf0310541ee577f8a3615f23dfc23d0cbd1bce25591210f7e1bcabbec4ab22421efc3774ba7903a20144188ba6a22f047c28f931a83b7445c0ed806109ed5dce20c9772aef735d43788d90aef3004c007808681e3034407842b58d8a0ad2410c095227e03043e98820aeb70c14bad5777902e208cbbac1cb000e08c2458c397116152de19894b6a85b19e492d942caee7) (q (ReplayFast.packedGroup 6 0x363e17893969b1b1ccc39786be9b1713d483e80812146428235fc6c128321afa379c5550946517438192030eae45c42da804109da1ccc39797410b324bf43794d8980664e2a6bac37f1a970e6c1e44d498aaa144c38192369a8f19c431f4d4389ea1db4bae816107564d8cbef87b106f20e0c33c97612c193506289875c9a7f3dac0fc8f609a7b1cc48aa94330f5d34de02083de8e3f0564280871e9a6b141ca234d3382b24662506c5950c3d27460758a0c918354fc9cb87949157063c8ec485f82b24b5240dc15923d11f3e0c995228f73124446b479da94a19e429c93b88de743dc3c946f180920ffc03694f50afd17c631786a926a10f5631786a90cbd07362da939a805b1a5c3a18401040e15fa00dc1cd1d4600b477e83d50036090c7688043047a170c0e182e521a6077cc0f87e7049257ac10b8209016a34cc6c98d9b1b3e35d46c88d8b060a1d0c09780d110850f56320823d016a3bd20dec5c90bea55d4867402d839a3a8c016801b049208f40de80b51b3506f60de80231df2169c00d82490486190411e85b70fce17c4c0e8d931aea5ee409782c905e20b941ea8d9e8be308f42db87e70046169c01d8cb52846607c10b82c905ca3b247098ecf1d8e04bc32586f0837b00b400d8249048608f46a081bd1a8634ccaed8d46837b08f4ad598231b3502de445866e805b3be400d82490c52090c0e6823d037a0fdc1ff802d0be23a446c48d3d007202bc05b808f2ef238040ef8d3f009e17240e5880f0467206c11945f18be202d46c745f185de17c2376c515242100b60de83ff07ee3be400d8249048607340168e0d1a6e385c6ba8e13042a00d478a96950116021c9f682e51c3e4f4c02b811d0a4238543a18e0f064207c41828ae6805b07340168ea28bef4f4cab6402d837a0ffc77c801b0492190411e802d304217c678a80b51a6500b60de83ff07ee3be400d8249048608f4178802d1d9e352c6cf8215006a3aba016cef905ca0b2401681bd07fe0fdc2d3801b04922744c118d33042a022c09683d58c965dea0decef90036092412181cd047a0f540de8e911b1e00ec881981f05920bbc7678e130be23b220dec3d51df2006c6a08249047a608c37681bb1e2a06f40068d330b1a07642fb8d8a8ddb0b2417782f11aea367c6c985f18e8617c22fbc1f30f390f5677c801b0492090c0e6823d07aa161c2e485f71d22363c753803b0416607c7648d431d9e1bb416482db059e508c7098ec70b22036483683130212040428a81528bef0f542e485871df2006c12481cd047a34d469f8d4104123aac6c5803b303e3ac437682c905b60b3ca118e0f1d52164406c906d02125a9408043d583be3be42d3801b0492090c0e6823d0de61ee47488d8f10be00ec3e7981f1d923b3c3a196f30bee384c45582ef07a91ee637988c10036092411e8d410412362c3dc8e029a83073475146f383be1bcc00d8249039a08f486789d11a82082405a8d889a8302d46c54d3f9a6a34fc1048d3c9a6b083c10a8e8c8de7169c37948c183be1e7400d82490486073411e87cf10be08546c48e0110c300c405b485f847a3a446c78e07006a02da3e7c23d1a7a34cc69a87b9807602da3cec5c907fe169c44d86f38c8e55da2f8c02d0b4e2184379977d10be19142c388af0be11bb63a185a7040e192c32386ed118215fa00dceb90f9e3af42d3879d07ee07347478641047a352400d8ec31d761ee40dd81bd007e00d42db8e111a8257a475f82db040e04bc4e5401b847a006c2e087b9037e00ec77a4d499d76077c3e78ebd0b4e1e741fb81cd1d1e190411e87b913a2006cbdc8f1504123b0c75f8d411d4a1d0c2e4982f0bee5bcc6c688ab1c2200ec1ea49d18c826082430c02d22411ee63dc82ef005a38423e7c79d07ee0734747823d0b86010c86981c303be0b2475c87cf1a8256acaf5820b1d7e3ad4752859d0d3217242fa8ebb1152607c17288a70f8e3b0c75b86c521b51f3e75c81cd1d1e010c11e87cf1d86607c75d47cf839a3a3c021823d0b86434c0ef879d07ee19043e78ea5041208347668eb51d7e607434c87431d7615fc3f388af1c221f3400f812f1a911f3e0e68e8f008608f42e181c30592434c0ef879d07ee012c3e78e11003e04bc03787c910b63adc1728eba90b70344bad47cf839a3a3c11e85c30f9d1e760e68e8f0f3a21823e7c7e71d751e763ce81cd1d1e1f3c10b8ebf04123a942e48efb0b3a077c3208ebb1a820ffc01183d11d7208f43dc801b1d8627443a1803f1de617dc6c688ab07ab216c1ea47b985de0bc47088ec30f7244823e7c1cd1d1e08f48698ebd0f9e3afc65a8ee88f9f0734747823d0f9e00fc0dd82ef1d751f3e77d8d41039a3a3c11e90d31d7a0ffc011879d1c221f3c77449d19c22350475c814b025e0b6c4fe47b985e23b0c25587b88f9f434c75e85a70076596c0dd8ec30956448475d87b985ca3adc3dc8eb88f3b3bec6a081cd1d1e190411e8ecd1d6a607401d8ebb0f9e1e7486981bb1d7e3af417783ff040a384475c814b025e27423e7c23d039a3a3c3208ecd303a00ec75a8ebb303e3b0c2d28efb1a82077c3e787e705de16dc2e18ebf1d7a0ffc34c83d510be22bc9e1857e87ab008c1ff83d50952042400b915c8f9f07347478efb1a8238443e78861a1be3af23e7c01f03be08f40e68e8f0c823b34c0e803b1d76) (ReplayFast.packedGroup 6 0x9b41aa835b070a0e041ac81930332146c21985370ae2154408493b510d2054423591bd021a199c1ef81791c5a1a7c4be848512e525f62428953122e573c4be469f969626041938f01088210f46ef4179a1622cf40bc8a75208d05e60bc87fb11761a7c5a050b192d2425e24289628bab005400b80c688670f040bf81990326146cb1097b10ac610cc1d788692cd617542a74433878205fc0cc81930a365ec42b198112f16153c84b8433018d425e02d805f2162231e84b85d588ba15d204fc3c1055a085c10d82ab2f6205fc0c981990a36027c0a884e900b605ec06380970142028c14185b12eca571204fc3c102fe064c0cc851b055a085c10d82ab2c425ec42ea80970142027c05182830b625d94ae285453022569cb3545d5878205fc0c9813d0332146c89e97b1305603f42ea84e7302249141d745d582fe031c02f83c10326066428d82ad04360aacb1097b10ac613dc2ea96d52b4614dc2b880b108d646f43d59167118d568eb6a82ab2c42605a037c0210346568c037582b818e017c00a82ab2c42158c084966b215e15442ea96d5302f15d42b1845d09160da405888c6b02315142738535078205fc0c981990a361eb4bc5d2670ae957160cc81930ac65e2c29c85710aa2154c23583f309e24ed400780172b8a569c084578b8a9e1dcc87c57658b62499c2ba855329d10dae316836aadab1cd439883ae86d75614874823086d30dac1b451238e72448ab44c0d90205426684c856a9b933724b448f2504823c5ab44c24b048a3dea861d82b2185504e0b09412ace702b46f844ad8dbe12b2b1cc09708c2605aad6c6af29e14dc61cb9370ab330074acc53c589f64f1209bc50d026d4976050925c9a8f1ddc6a345af805e16ba9bac11f26e9553e2809810a9ef143cbc54f4984963d22a37c2432f05441e12f91069b2f0b546cb54158a0259ca9efc6c92ec92f463bd8bd0a76f1dfc055427784ee553a9d0c0a72da94e068808593225d46863bc91a097130e6c5c45149853a58e226cc4ff09b101e600680788a531c8c2944f6b822e5a227b1c50328dd2f4639c938095a72f4456948458aa24e82421c37b282900163a1859f10860d4400293df10893d86177803f02013c9e39985d72ad93c3e08b81749e1b03a45054f0b8ef64eda764cd8f2e41357600380032b5a069a6acc35f0c6d355e7a1824f1b511a166ae8d570d0a080c1008d589aaf35746ab8f61040a3daa6aecec91aba07ac0f68d669abb3b246ae81f31f713b260f481f103de357a69fcd3f1d923c9c0f481f11e5134fe7858d3f03ea07f47b14f0b9e1a3c2c1018f0e9d9307840f38ec8a04735a40f28f469ffb18d48a44e7b8b1e53da4cac479132935fe7fe8e7b059a408a6becd7f1b0a0b3c6be58358b52559ac19cdf520b209447aa582fa0aa1d0c81250f3860e0a4c87981c895232a5454886df15255f9e14497e6b05b1d8c87550b9835a42e2c10c5e920c93a3e27f849f0ab60f9c747581d8aa65f5a2bdc5530af64f8428d819290eb13d49c6445390ea23b422958158e4e0444442580ba4220bd426053c581d24f120c3d815030d0c76391831d22fd5f6e36f8df8acdb14043fb85f92cda59cabe9c15902ed5df6398973eaef70dec1e3575b8a06540abacc39128015d5e1989470ae5703a4a5b56f3a3ce5822915c16124554f0e1a693c2ada70d2c80a56bfac022d2ab52cf5b1bf609147d453499f3a3f2412190409c63570ca6395ec9c4f13ec9a44de99c62389c16782d31bd15a662499058a7774eeca0056958dd64732b49c5530a324b82b36c6d52c0d10e61a38438a5874824961565b8a025afab1dc3952a05576e3858eb4ab631414c055577870e59b275ac5151d693d160c785789c63389c71882cd05a23d12abac2192ead53f62a2853f09ed529688083229b7736a46dd82471bc5153629d854ca8db084c0a9485f8a1a0d1442f543d84ce363aa19c5552421509e1bf837d0cc14ffe32a963aa7c3154c2ba5213a1ee484a9e4c03f05de06ea9e1cee309ae22d29c5d03b26cb110c6f65327897e039c9f052d58b825caa956c3c7079e49760bf9692a48318a4b055237870e3be28f4c4fd0bd25b4a6e5c109001a372a8eec0532ef203226e4cdc91b5208fc6dd517985e2592a890c56d09924cf2850c5092605426e2e587c49e0353f473346d18da20b1a77dc1f51ec93bd610e946d044d3bce1988eec90ef479c3f592b123c119b643b866c9dd31724bac4ed781ce4ab2767c8e9212a020a229c3e708fe19ac22993649d9b039cbe94ec983c63ee23b7c6fd0edd3b1e391833f29b53b0eb39981117cb16ac5f24ebf8e6a3ab275ec73527913aee088872722c64c9c2504eb98e720b0c18f4eb7a13605ba75ac0fd09893ac6a0291dc9d5f045ca13830c9d5b14649e44ea982b2461a74bce971dad3a9e1558ed090c70d2c92e46d98dc61b644314ea5820a3882748c33d01d64b0a214c51924ae124430891b30aa21d5c27884289d1f221443c84ac9a6f34dc9a9814a9d1b54b4a62471f86961c7a214c421085216fca1e485d90ba4ffa039c4fd07a611dc1f380729c270cc496f4e1182b247fa707c8d7226e57b402092e49283120c4a0417582b24f748bc81749c0f107c24e415582aa0de2701c3211c03084cace42ed8d9a0bb26cfcead03fa3a326cdc11f2d31364639985fd0eb9))))) (q (q (q (ReplayFast.packedGroup 6 0x18723d4c5d1094a16c4a0b47a78d521dd631786808e8b012403647158e862cfa34fc20f2b3900e601c966a82f31e3c0bc45c3809e071a2b9cc5d025e30ca2b8c4db2cad11a62e59589109219ba22fc23d048636f43f38d788867424caee82411f210f7e8498fba86b70d6c125824f04823c721adc3191b5e08fc6e04319848609346d14317a1be5f84908431183720be2187d4b308d505ee2218d0882f316e49b94129868e2b7204fc58d0b1e19fa02dc4411a1900160bf97b10ac60f04002926708ba016c1d787792e7e139c04f817b0a9e15c40cc409f82fe0f040cc805300ba05fc1e0805b075e0014933973f09ce1de4bd8845d013e158c247857105560ab41b4874480b75ec4002845d08be158c18783110ae215cc02d84a50e72153c27b812902f5016e0bf83c12f62158c04f800508be11740bc8741061e499c18885710916123c15582ad062e016cb6283190a9e11a438c962686331754b10817b00ba014c18c819280b71754b1084a30a9e05ec02e805300b6064c857873906331ea41114317813e05fc00292672f62117c1e08311091e0ab49ca82ab0ae25e3c18b8bd121010c5e1878005062215c40bf83c124ce5ec424782ab070a1e5cbc786590ca2027c22f82ad272a15cc0bc87410baa58840c9811f062e2e24434871b041e1ce43668320862f5b84084431182fe0f040cc430faf6200140bf83c1061e0c44156430f861e027c0bf800524ce5ec422f9395078242940d882ab0623123c0cc430faf62001422f809f061e0c441118317063253f2188c17f000a0f042b98198861f00140bf962107825ec40298433029205fcbd883c12c42001402984330102050c2a2853902f21d0422f8563061e52c43b9835b05ee0664247967707be1c64a5f83108867066c245808486230f040bc921102fe027c143814301020c44219869e86231d045a98bed30422e5a0bcd7b1000a117404f817f0baa58842b183c103260664247851b0ae2122c15582ad02f2170c27383690eea0ebc188873906321e9c3b9835b0f52088cb4b8143050653dca1d87150af62cfa3d4c51b042a06b486f963310d257b408447a78b8605fc1e08005013e064cbd88199091e0ab428d81790eea0ebc18c873909ce0aac245857108ba1754b1085630a9e05ec1ac80752e02088c0d690df04d606c408495ed0f321c5a3bac17f07825ec42b1845f033215c427381930a36117427a8369091e0ab41559267013e231c3d4817b00ba01d43a2c22304d606c431f925a8b8705fc00292670782170cb9f83ae8b8705fc1e0809f03265ec40028199091e0ab428d8179055615c422f92670baa58842b1811f272a53f427b90af2d8a12942a3846902122cfc43482150af61c64840978e8af725f41aa8de888d30f0415682ab02fe58841c095a7035a5594856846888d713f492f446987820aac0bf82830ffa170a002c3c102fe064c002809f02fe0f041c880bb08d20ebc9908b5d033215ec46b846b130e2d7c99f88ef23265f4a235ca97152a2a449304469800a027c0bf96212f62158c1e081990af660443b288d70a360aac156857502f217c41ef85370a7211ac3d68469296213dc8898141044606b45f6871916a65bfc5ae45f18a3e02048e445c387820ab4155809f05064974111446b89e21eac2354179adaa1d72002c005013e05fcb1083c12f620a1c1c880bb032606643b288d7055a1dd41ef81792daa55b20bcc5c30be205e4242904720aa17a41e98aa68be305e448b45c3923a05e60ac95fa800b05fc1e0819302fe0f041d7809f2f62158c14383912642047c0cc857b11ae146c2ba85350a6e14e429d800502a249740bc83eb0e9e4f8c987830f084216fc2e186670e420bf46f483b71096479c3d38b4282f35a5c0299621050e4d4c043820f042a05e414f85f10e2a1c641c082828be30ebc1c885f107020d541db83211bd2212c42884f1167e479c45d846b0cce5f645dd94d9212e1a822f8d5a712fa1a7c59f8433af7658420bcc3af050e0e4421982b906aa1c644be871902f258446f697bb175510ce1bb8321071e13c417e846b0be201be2198df1208e11048254005878205fc0cc851b0aea14ec29c85370a6a5ec446b857b075e047c04f9321025a0c042ea9621050e0e4406f810902860b2415c918507be01bc27883f100be11a419081d9018e077c104809701420ddc1c082f305561ae432083b7109a17e48e2800517562eb43a29025087e407a5d6d049087e41525d5c0ad162a251c4738a5a8e8b1d143a18d7309621e2460040059b6637f46f28df7000a3772037c3af0baa588408482b90592158c27b846b06322eac1bb90ad00dd2eae177838104460a92037d62107be0ddc050956521a2031c11e8253008e10cc7b890471ada41247a881f3080201ba232c56309ca11942a744338866416421f8dfa886710f42218df487e7223c91392dc82f32eb45d59183175d027e1e097b102fe44f404f86b30d6e1ab4219819303321d9446b93e30a360ebc2ba853708d605e41f9469f975a29dc4738bae82f313c408f85d52c420c8415c817902121a7a4becf3b1e9638ac16c8e6e8d3f5de49da44338af606620bcc6130c02182c38c843307e610c40bc44338142028c852863f02f350b42cc8f0b075d027e2f2817f0baa58841e097b1050e0e4405d82ab055a086c10b809f04de) (ReplayFast.packedGroup 6 0x1b142b940f18052002465b82c909d2136c0d5854519fe096c1ae82f12b560544078824f157e08342c084e709d20c842218c371996336c1188cac81e3136c27481510a8a128c6328c3d1a1a333c6928ce3004a12ac09780f113a61f5c106885b195d0ac6221868f1a1d06ae2db8009196e18d4173825f0356180435890d30cc60e0c678843f19e508c6097830513bd06ae0048cb7220e0e0c67f4029805207840f48c89005207b40f581e9001232dc6178cd704b656ac66f40299966002465b802904620ac42eb81ab05ca07d40fb8c2f19c6128c926844319b50b9625182e5191e49346128201191106ae25281aa85cb10fc2218c9119321ac431a826322990ac601482b103ea07e466f42b185623252118c0290462175c64681f919e908c601481df22be32340fb8c3280530b940138009196e0b9417381df005230cc12d90d30f5630da014c587001232dc17282e70462077c27484db0402335c12d90d319ce05446718cdb049e00a22c3c2f11866080466b454589464eb2173c4a50c6a16f42cc42e58bae0b94100820519bd0b962eb82e51872080c61742e583be002465b858d006a06fc12d85d719ea077c0048cb70b1a00d40df825b0406335a118c2310bae318c1018c5a8463002465b8231004e308c1008c5a846312942518c5703f207dc6318c230bae49342c081ab8c6a4b120d4c1ed1649068e6758009196e18ec0d1819f05ca08f412790d10b0e06ac11d835706ce004c0478c5d19f2313c67a8cc70352009410180d1194e013cb538b248357068c2a3854503560bc417583728357002465b82e5047a434412782c9035607a411882e68b0f12942e885b70b3108c62c3823119f2314c6328d2506ba170c667880f01a220bc15a4231973e08c2173c2c905cd161e182830719de0d7466442e783d2315468383b3060e170c1a78847102506ae0d582fb194e0ae486b41ab86ba06ac65942e58346002465b8cff04b60d7417890d10356002465b835706f62c341d98cab18a2317c6828cc90122013c0128f9901a21f0441a41ab89ce13a417341a3850e02a4172823d0b0e0bfc14281ab0b8a177417b8009196e0b241b38589034632322c4c801114e329cac78cee8b0f0e04172458198ca110c63042e5801232dc31d84e709d216041ae82fd05ca0b9e86b8357063d0b961728287056e087c69f824b18fe139c27482e7190e0c842c1c305158916060048cb70c760a1c17b82ff0572435c17282b704963232172c4a5285d0ade10f8d3f157d002e1c08b0c801333ac0048cff05ca327c12080930592002c0d142b18406322202dc43f00b508c63d48d1e8013002466942298b8e080c3a188c483571294a0c41a98c8218bc2c340278416457a004c241012600240138c8918b6335c17881ab19cd009e004824101260b2401381a901a2316a0d4c581174e08c2005c2291001002612080930592002411488010346160c01280d10352365c15b82b10b120c041828231103a002c02393330b55161e25285dd03b216640da82fd0b7232622c1c2c90482024c00482291002068c62e8c5705e206a463586c50592090404982291002068c62b882509ce136c7cc82b318b20c0465f81df041a06b4148875b06662c4a114c81904550026004824101260b246348cfb01a208a464e81a3100220643e382310b120ada114c24101260bc469581ab9b2e06a6419881f04550026120809304520b242519513103a206440288250352161c0d58c5d0346315c1788c6b00124eb463041a3804e07d40d141ab906220141208093059200940688d9705620adc18083050b0606ac00580470522077cad085ab994e32c41788c7e8b0f09040499513103220940d485ab103a20c4402862d0592161c6318cf51a3a009406882f1056e32542c181f5034d16ae10195968b0f1b146cb8c6304061a4c2e3859f0ae71d0c9aa41a998da024c1209513103a22b44188805059200940688d9705620adc1808305065e0ccc2c185870352002c02388c5193e15cc67a82f11a3915ce2b9820d035a06cc653981f196115ce55f95a1036e329c8bc8cb08053128c25589e1025e15ca004c849001200a43d580a9196e090414384a309d2136c2d5979d02a215cc100844318ca12ac09789d28b572afc10085728053002401485738886338a014ccb7109200240d687ab0482128c27484db0052037c255812f02a22782014ccb70b6e08340d687ab03be16ac01484a50ae617442cc8625104631643f38ca690470904049804b2c16556c40e87bd0f96071c198806a8f57110c61e4009996e090400481ad127515ce10681df196e0904049857305de31a4611836b18b115ce10681df196e09040498cfb0c5a544c4118573184630a4174909b0d8a30b22b9c24101260dac6534009996e09044248573118e335c4248cb7048215cc463800905d23172004c8490f5232dc2b98241118e2a44619802901260b2467d8cc72a260dac21f86c5103a329c67988310f96175c00487ab07ee01b2548c2011865231e177827518b6308c1008abe8ae70904255857310a309d449d457381be136c27481510946335c61985730402274a424ccff2b56099c17782e504ea21242218cce90932124255844318c9212610c84a309ce13a42218cc319c621241908caf03d20c145714849843256723d6c7cd10560a423d5c5b10d62)) (q (ReplayFast.packedGroup 6 0x35e61bf95d69ae70dfc3ca4d6d821e505443c83c7219a5d626aed1df136934b6503861113f934aea0a91a529a917ee38285fa9a4f3f1c6f582411f3534961208dec997732ec712417782b23cc40bb4d2385b63a82664ccc91eb1347e25197f4997b03bc955909d02d9329e65e8ca69a3b14846c89195291a4b4268dc1472cd6414a68bc015001a04220b3c0ef02ce4aaa653cca71e4930e628a8d1096735bd459c435b86b630e268ac10529ad344e01a95ab298a1d5a688c555253a3a34a1944c78aaa131a687c2411c8a39441678e469a1b093c7bc4d0b9a1638ec7c982d51f09342e6858e41059a3e2a685c2db059e38e2684c2db1bc910ce219824104923932219cd7b0486360a1efc43307bd341e74692109a0b1cd4953832299f708fc1258dc499df33bc7974cf98c5e1a9489c4c39987233e41288f1299f336941238db6997b578465e4ce59b62090478f4cbd9e2e090c7a14cbb993a090c7174c3f99f232ec61f48239cba208c7194cbb9976093466882cb19c932ee65e82cb197533e6ada8cf91936093c6424cf9859609446684cf58102185c1134cf399e633d472382d11f5933d616b82cb1c8933ce7928e571c4933c600b8011015d33be7c182451ba533ae7ef8ce784a2374a671c00f1cb5337e6d98f2f04823c8266dc14319af00cc0804ccbae86331e6638cc985b20b6c7194cc79cd60b747a34cc3a02e398416e8f3c996f16dc3f34cb3816a3792658c5c1284532be9778f95047e090c1208f472066149c6f24cad841a48d2655c2471c99329eaef8f7a993b38fc71b824d1c4532661438fed049a092c6fd4c978b1a4d7264acf0707863f7a3ecd1a9073e186c3ec873b0f65321e2eb915f190d323e1d19374991b32346cf8eaa991b323477381e31d3932360f381f11d25322608785072775318e91b8c62990f047c845909f0c4131ee8b4915e98c7318c1cd83bd053a2b0c6438c8918f65e140088f3e9913321cbdb82ed0b225a2c9174c879dc23b5416582cf059a3bdc74a97e11c3131eebc2964b18f531fe6ae8ee898f73b8474a82d71c3131ae2d9842698d33a6c77282cb1db107062c881c098c70df41e44185830a14ec09d40d181a22b123eac11d2df91b4e3939614899b0afc369443b887607ec1008f2888773ee40fb8f4083570e5c99e84cd0ec615740ac81ab2fda1fdc8e287d508765c4a0d5c159035531863bc95f698bf2d3c98f8b5098bb5d846e54c5b9b560a1449d4be9822e4eea3dac89f112e22ec1a4828f2dde1ed45f4929498b34ac43c34c578e6a4b4262ac3952979314662893ae98a70544628c14b189f046c0cc4c3da4125492452c28d114930e61ad8f2b1efe09146e74c37a3ce483c8904c339bba3ce41228f8c985f0b2c1678f5e985b0414b4482f8985308ec612d42b02ca153a611cdbb0492094478b446789ce119a5ddcbbb18463ed41658f2c98470b641678f2297773efc79282d31f592ebe28e8731262d2eb6273863724492eae9d88756974f57b48bd9136973f123c9a74b89831a57525a9c0ef258e2bf684e852495b70eaca094a9780a6118454b4aa785d6592a54bc0a101912a565b4839714c92a462d181ff034d286e3e5974e8afb163464b41818dea1b4a065c0050d5a15f423097532152032c2b2818118f6103c24b49e196b229a459d8b6b2b9e2d22462c01b1b3a3b041228e9e8afb2314356800513c216d42e8857c918b2314356800513c33bfc243895691a7120c4a748c5a0262312463c62f2fa9231635685d1000a231403785b10afb15f44aa48c58d5a0aac002826d1df115f69a7857d0a2e1862457cfa11be609147a948898b7a09d43f34295848651bca4b829490e35d7c0b744498a5a14bc4388448910f3ccc6b5485b8e264852424c34516ed20d65db8adb140920ce287951890631fa426597ee805f00bc99a482f801a4e22411cf47059a3ce240fc4fb2331204e0e883228faf041473847c181de039c50d47ab801e4d7a3d4d6332cf518968b483248bc70b3c77645ab8a0a1b8446993ea81d70d1407586e71cd10bf617e923e8b1316d42d992108b0f00440434581832e3be22b9c3b320291516bde8abe85fb16cc3ae42f1859a39c2173c6e124ee238c4709159111e4e0a172c50f01d90ad628a80ec856300fcbaa42318eba55b428c8196836b16f444341ab872e579c99e417b820a4ff202dc05b02f634520d2c17f033103c627384e9063d03465688399148500a61ca8b7e801333fc0688009196e03c401441a38f1e4d42078c26306ba3ff417e40298052068c07881ab1a4e06d414382c90946347c69681a508860fdcb468d12805300a40788888845316d4bc041b58946349c2218d13088216d4bc08d168357034464f40f181a2092c64f40d199fe03c40048cb704b60bc40d580d1036a18d42de82b0836b08c468d40d18356136c07882f109ce1d6c0048cb704b600a40d184a309ca03448698afd036a16f417381bf21ca178a0dacc651a4a12ac68640d183560bc40048cb706ba096c078802903460b240da8d1b18ca348c6678d2519c60344362859f045222a445788a70f8e1f3415a90db060232bc887820b18a630f40979598836b06d40048cb704b618d4158c3830cc508c6692874319c506ae25193ad01e20bc40048cb706ba00a40d184430562343c6858ccb1a22336c31385c70b3a) (q (ReplayFast.packedGroup 6 0x59028d7c44302dd404e3bc9012a1fb049c9324ef7a49e46bcaa74ef1870a50aa70cce191de212ac77b486b833a21aa4ddc3812fbd22de9c683ab09ea4d8a3cec3ab02c20de23c4c7890f3a22dc4dd4ee980625de405848b7a1fa22dcc0383912c0e1b54774509d86760c9c5234ee9929220c44874d2da07a31de21e903a93771e243ce88b709521de49dc87310cf219d433898072e6a15949c6956d0c1246cc29083b11a3a066477c83590aae490c21b800f19c64fb23f1d2f318ed1e763c4909d13761f8c922980707221e7428c9607277a1b542f288311a5a01cc4ff49bb8fc649144dd4b3989522ce24ddc7792772199c3ce84292fee26d44dc8ee913754916c038391248a03a4280873108523ab4b0386d5282a220c3e194b70e624e349358a85948e4de45425245acda53523f1c5190fc548de0ce8eeca45f12a408283b1032e48bc4db89b501de0c9c70b522f81d2385c19e833114e5471e8e3856ca30713ec28089bea13f03a482947898f12255a774c0ef30111e2684f87892305103e207885c90630564963883125991e26774926b0f122524ae7894aa4232524193894aa33325b4ae78978a21f16548874ee9a1fa243a643d46d190d1e2687e91812c0e1b54ae6894b121e056484187f70fd64714b9b828712b60a341478789127624940b5864107023ba287ec5210e62159408d90fd281a04ec29a84f7081e137a8c1c955213e5fdc8cc84fb0ada227442a8891219a460c98f8391237a49ac904c95f23bf51ac48951bda1065e8448851a592421f94488519989f615b444890cd230246164a59083121d460e4a4912112b52b66197832715b145e652f912114dd45361d884a913c144e699c884ca24303bca80509fa13a23dc1d884a901d25fdc0c99120a13b23dc935909d2fee03a428084bf28a2427a84ed26b2fee427453451219c42041477c82f32c0d443e2cb8680a21b14043f280e9066252dc62c87df244e190432287eb109e05bc1dd80a9167624ec14396b5220f0e04b754c5981d21404a5b87df0fd6471462c50db81de27e2864c3932a112ce60778b38a16351ac4f250a996960444bab509f912a489ca5b8a60a13b5aa4a5a509796761bac5bc5093a4023c2c8648598a0b3279ca8489eea0a70cc497c94b6a0970e44c0340c5818a00626a3d25b046e351a80bc19d23b1404e1c19310a023093c7444ed7867a3b5a173c0e705cd3f1e9b3947f2e253efe0c6930a830f0eac0c34fa18326526a7cdc7730aa6119a7ccd2db0c913e4e23284f69f230e04b834f8ba52628027c2c4310c7d3dfe0c883c89ef708149734f798e720c7a5ffc48709062ffa7acc613035a58b27a9c0811de93d2ea99827c9e8704740a94f418c8e2c5279ec18b23b1303623c847b18193cee79c8ef4884310841f686869e730034bfe4f35846e3202798c37d1df13cae05a8dec9dcb0e743b9837f02c20dd494481270e6a5e8c772438987120f1cbc495d29e5358c424c4f25815a21c243ac12725120e741bd936905725dbc0d6887505ed3c8e1cd837b2f4d3c7e8e287eb30093c7629b85490f2d1c763ab872f0e393c5e8ad8a309e270e841e24eff87420f1a77dcfc9078240e2774c1ad30353b9e290875b02a238041914d438642350c00a81d898a302046284ee5a7020c8a770c7232dcd3b6e1d198069db31d8cbe64ed5867e0eea750d3cb25120e9ca524d438a4236449e58ea0980f350c9c645f1980e185c2f84ec195562a1c53b971d15513aae9ed885297532d2cab78ba89d4307648af800d2f493a7e5b997f316e13a760cc8ef89d374f6c4714481870e58f222bc48108ad3a561a690149d1b13d427186130eb539be39383392c510ee61ca83310a0e0ee272dc3311cb5398627493629cbb1da40f596ad2b09396e1ca97ce899b489429b8539283a4804266859891675d74bef4875a6d20e6c8fe823520d60e6c15c80f1194650a490e8161024e4a241b991692202429495f85b92aed0ee645983b890d721d492447298ef2119e0b0856707564e3423390908ddf5c54bd545a58ec65e4428391cf0ada492c4488893113a1ca439591e7238a21543d29713076a169431386ee862f21ac18b4e57850a09ec8cb9666974f4e841b4486ba1be602a269d52d273111162a8850f27ee16245d3442d8cd61d8c321842d09a621ac46d84449c8f0d941b193a10a9d0c5ea9683172c96586a272c50f2cbe465c5d3414d8a36063408d814c8337066c768446580be13942a784652d95370e6e1827b157d38e60ec832283ff35ac7a681ff207d275e4eb81289c5f0d544114e2d9ad234fa4ebcad3067a0cec4eb4dbb8a0e4bea611cc231f2236ec1228f4282532b4c5038129173138ae678953c985f30bc7f78f391bbf0b648084dcf9b4e3c8c1278f349b970d6c15b4a0d8b222832178c2f11fe130be6178f4705a640da6e0d5432a812eee6e48dc11775194e329945d244a010498c94029b830b2c1678ce49b7b07b4592c8c3164936de0068eda9b5f012c2e494f886ef1dcc1bb46f180461bc26d5cfc91a4b34947ce4d699b5635a4a438daf1f8207847b64daf83c63bea6d5cf471e5e08040f48d53290e3c426d2cd691e8e3cbc1008d529ad336946b481f51ac136960fd94069b4703043e9882a9b3f3e74b5e8fc89b3b0af48864d97a44a4c626c1d4a9037d35ee35d90d7043d) (ReplayFast.packedGroup 6 0x2d8e27d8b63252a477a5b1ca5f13c3510c59948e789520ec459d8a6913c205641cb88e710625ad436a913516a62d8a777cb4316f651ac5384ee7894e0ebc4aa8eef1dce1b548dd80ef12913b9e39a928902360e9c19185210eb63b9c2eb80df220244d49a1894e9ddf0ebc3c4895d18ab252c20dd29512910ebe1d8841b0f1200a425392ed075e0e0c4aa9077112243343bf8c5520b20664777505987620e546528a6098ab0ec41d78a712106317a20dc029284a255483b889d10aa1c143c4895d0836037c62a9635116a252c969892488375094164877f116a13ec83b889123ce252c39691e1090e106c3b587690cd22f9262ad077113a215445a9493127522d61ca894a91631cd4bd643718e5a0dc2253c8b5094e22c44f790b1136522c625383b1116a065c3c48c55116241dc44e885528a203a4254810514be0cf49059193077522c659d8e9114d1129e4588029116a129c3c489f707061c14164877f13660564b6b91ab1d6241643b587690cd20ae49418be4916327bc253c029116a1dfc3c48c550aba0e0c3829591095222c483b9451112629842fc87350572553c17d82f907a600fc53281030a3a44d4253812326a3221419048b181d222c45344c5596f6514453848b598aa1e2445a935126a60ec480b89e6a6a74a544f253518f1222d4014877f0aba0ec480b894a916b27dc1d888b5202e2d4262ac029284a252c014877f0f124cdc2ae8c55090e27ba62ac39513de315427d828d0fb531561ca872d0e0a0b243bf89ef13ba13ec83b8c55083622743b587690cd221545f292d301be58d44e4533793ee22d60748331022222d45bd447388e6125a144c2890fb54c2e30b8d8b27ad4bee05a8d86a593282c5a98a26a57b573c50551ff938e45bc54f51f9af1a1fda48dc7730aa6246c94a8913072e239c418828d0daa5fe449d491b8aa612a44af89110e5a46241b8832f2e6e19ac4938287051a259449d96dd070a5a344b183d3207506063b9872f057e0602481c91b120647e4484491b9236244ca28897492370444846833128e2246a3b3c3970ecd47e647d943711e5464e1d98e16a30b1c1496440298052256a473c39701de1d9a362c1ad2b8e0bbe95e82f68053255c362802925b6239c177890f23f22522177d30705de23ac8e28ec38c865c4a473cec3260e0ae448791ad11ce1b54147828d124a571c49d4ec39d860bbc477919323093b0e9828b8901be252cb04973911d60a3c146892523fe24ea442c4f722d25e62362c78900524bec36289f50f1200a497d86c5095203a4442810516820cf4735488580524bec3c486c5170a03a48f288b114dd1b164ae88f70e6a14640748501270a12c22aec55d093e0444280872d25261f744428395066220f418685cf1c260c2436287df0bf2479c94a8ec323c14bee97d878926162e1298bd2250eb54c461ca929306625b22985c90712f2414e1ca9052a5f74b6c97cc94b25bb5e7c47b52db8f1225728ffc1ad070247143f59339256205bc36a87870152571c3208367050547ae8ff93372829321e07791ea805312a41d880290a42443439a932118ae16cc08f946725460c840cc8c8697cb41dc44985f909f62f92886c789221a256a5f2d1bb17ca12ba886d10d12b94b364ba915b123544364aa90771122479c177d6091295066e8908b4280531e2401483b1033a4764177910d259a066c60a8a3b28a22ad2966c3b12307067477c510d8952041471080ef01d2282284fca41183a514455e42ef876206748ec8ef9213e443416482b903360bbc4f8510d8952041471080ef01d24434bf98a0283370ec40ce91d905920ae41c082ef2c4a0aac0cd509f8762067484f90a9895204147108f0d81de3c3284fc3b1033a0ae416482ef13ed00a63c480289d4f0e5492f8159211a542451a4a33af3e456c8c1909e8f8f1f1c4914029805228cc60a90a9147528ce01483b1033a3be45198381162a0a3475340298762067477c802914660e04966894b0ec65e7cb0488eb238a5bec4ee4a3389520414a738a32a59b0ec40ce8eed12f60cc448452c7949e0cbc54651d1865e4742962c6eb2e66515295fc159296a4b1c5044e9182b2140474846ef823e1cd48f186ee896352cc258507383a2087a066c72d0aba41cc08b80cca52b03bc92752938a025caa92fc39520a627128b7c111066245ba7c5cf8b2df549764e28347149d3b0e3b58ec2a49f0c9cbcd51f98dd646b2864c735023e572c18f47c782b21f1ca2890c914311f1eb5b85ada96a28da177ceed1dbe1cd418084a901d20d1c710955505e60bbc7848757254e3a8c36283210566175c3e381d91002084c2d68d4ca21b12a468a89b4a13f26fc4e389c52c7626da519c029166628cc62c90770222224450596f31411316662c8a0b1412280c1ca957a98b30cc48299471072a2ed2519cc59213d00a65a5802920a628ec8fc8a32a0a703a4280905298b31e0462c85011469427e8868c1d2f2628d262cc781183a28d41ca909e8f031d8c51b8c590f02384a8fcc4fb2a0647c41988a3ca21b44344f748738daa20c222ac38529a10f9e1f3847710e611528f5c6eb2671351e19791888dfb1bf41c694e50cae522429b91f91a8e5cfa37ec6fd23d549361278786a4931634305962c8ae715cc81c520781f25faa3c4c78912b13a467489207258d4916254877f0dd6)))) (q (q (ReplayFast.packedGroup 6 0x553c07491c50fd646bcb89430fa0ee224c8e285f90fd615a42d686dd151a26dcb8980e9235e553a039c789005205340cd83510762133439a88730a3210a49708d910eba1d6429b85e50daa0c3c0ac8397235a34ac512846b16a601cc43c8a0914524334900848f2fa619cc05d846e861f240c4e2830f1371240ea0a887d11c245fc54e9379149d21ce39a8873072e2902439c3b1032e12a455789bf149a03a48f583471c2e1b54aaa931915324b640348d44899b1e24014814d03360d4448d8429099a0e5ca5a87c7142e351c4ec47c7a2b6279a266c4cd24be4884bcf87a5865e26c2266ca85136d0d461a887a5099a1f1ca2889f68f8f2af44e38a5122420d1c54094712f9e04341c891e28f4b0d4439a84a90762158428c842925c21d743ac85350bca182436a94670e56056470892c9144e01ccabf8a2b091e4dac27993508e57271c5289379153d13365838ab1146e0d1c1d7c15901d2140496143518f8e1ba40ac84cd08520d441c983af2d651ba65588a8f085247fa1a8ca1915d24de45e64325afe660344fa419b829a00a43c48325033641dc44987eb06a21ba439597f3257d1cae0a691788dd30e5c8bc46ddafe6603450b4351864a1e24014814d033641dc44991c503be0b2443983011206290c1a897f313e90d4683b8893238a22448f384fb138a47c4925876322fe5c4c36e86e906a21cac3d286272471290e83b8893238a17e43f580e9301a553c0b784432e2629ba481c391072e478c53797111d1921ce1928789029a15a4481419b83361f1c15c887309f615a483b909f112617e43ed8a430d8b0e043624a4393ee41dc44991c50fd603a4a28816f2562493452e48738722478c74686d5278a5b5c4e347c78ad21f1a192c7890052053419288731d7e28cc5348a41a96a27ba519c39714d121ce014814d12364f1c75686d50e4241648db88731c22384c546491b883616b454494b5142516b63c48a331d4d106e1ca839715110c9620d8ebf15625abc192441b88362dea266d6b70649106e214841b12110c962d68ab0829b1e240148325099a053247ac6131b1523be56c8ae506762e2a43fc395169113364ae8183023614846c88c550e6a3a82257c3850549060e1c1929a829b0c9401484a9095e133408d818d027614ec0c1940d091e533c62e814d27aa4772266c11b031a04ec29d8183299e14845c493ab00a6322c9e382f31df112be19284af2219030e03d80c2895f12a48f283a72191066e0cd89ae888f0a7c7ac43e98afe53d4000432580520fa419284cd2c0a123c23a92f5303a600449d80ad11fe240447c84fd07a603bc223887f095d133601483e9099a0c92440d2a50eaa182435892fd0f2520ee05692fa899b12a4c008105303a24ec05a80e9015a361a192c02907d214642b387890952133441d8735024e47941d392891d7e2424440849124ae184429a875526364c3c880832528ce163c2dc86870d71220648388f911fe1d8c07791c09077133401483e9110220ea439c42910e5239e57e816e910310a443989070ec623ec8e888f490e74f1c36a8907239a45fc50788e3110211aa41dc4cd0f1227da266c02907d21e24266883b08523afca3286d5282a21f4470917f131e4de449b483b9d7e10a44c89379127119365d1937915bd13363c484cd0daa384ca0a887d11c225ec8bf8978899b00a41f487890852106c0148429278e414c4b993791251106e4bd916f13210fa6014841b0f120ec41f484cd13de405c83b889123ce224c3f5864d1672157683b88930fd622448f391bb0daa11542ae464d89521c14af89425070652243ca864d208a1574255903b1b2e0f722aed2b102de478460744cd883612a41d880e9099a04140ce8e20899b03a401487052be250941c18795291224ec32684cd20ee224c3f58525815a05ba266c0e9015a05bc3f6922710fa4a4c2928d9717950fa648483b1202e2dec2668f0d12f6044494983311dee0fa43ef843f1075133625487052be250941c194890f2a24ec32684a7244a02b498c8afb265202d46f344a7abe21c1449d83830f2a19343209489257203a428084a70aba15ac23a80ad298605bc3f69227252613345e7455d912a489c949897a894f2f64912916f2632301220dc7890836129c2ae83b1202e2d3a2aec55d13de44844f2455d8aba03a428091eb10e6425a2aecb850aba282c8908a368abb3c3428087e5176a15b444987eb0bf24714958816f2a9e110c3c344a788361e24253929511ce157450448e7894e4a541ca872d2f3e316450184cb2495129e2538a41183a2efc3c0c33d29e5129e253912118b2044450544a7976a28dc3c0965a88371e2420d91e5169e47945a889e70a0203a425388738ada224c3f585f9238a05bcaa784432e25129e8f28b4888371e2499b841b13ea5824477920f20ee27ba20dc1112f3e0cc4a388b78875f0cc419789da8053255c01483af0f12106c4ae9801094e252448d890f18ae0e5c43944a7a3460ec40c9441b80520ebc3c484a712ba106c95984a9020a2ce463685530a3215843b9816112961cd409386699f264a22253c3af300200a21d7c957094e0ebc77387891dde00a44738b6320ee227442a85210efe19a40779797237651ac52186d5226a4d0c53246698f123bbc5b1811f0762297c0ac96f723563ac43b587690cd22f9406f8199029d) (ReplayFast.packedGroup 6 0x30c004813b00bd19362518ece8277254c2a8813b0c9a256a374d76102b919a62a8934d091e495c3a885fd07ea42ba329ce0f0ead193637489530c9a194c39a8127074e154425185190ace1344bd7951b0e0e42948b483228ca719344a5979f2e3a23e2326d1e525f118260c695228b4b0cf407385ac80bf0024061805e89a305842b3866887730e541dc83b681870c444a9405f82c21ba42b380090762254c251851312aa134408d85a50c122d3c39a83a725120c7c27b805f018518262d2811b0a26128c0b0856712961cd41d3928909ee0c8c8b491010ca61b54383917f214a238c232920f097615b4b728503129d16964ad971d0e562522268c3b1033a47643b88b4f0ee20ec40ce91d90dd200244aa89530ec6279c25f85a5112219348f39819021a4fcc26845a58b4a0e44304907e8ee31ba44aa87711cb627d23b8d2dd0dd11cae08d870f8e1603f4aed93af1cf21d5a384ce790eb519a639a866881870c8c1609169110a194c38390a508ca12ec628815101862172374d7f712b90f661ec84c48773212c43b884c8613140c5b340e1897e2254913889123ce20f4283872d072a0cc408883b905ea0c348f0968f061204e40708e5c8dbb0cc45a446538e6a45c2326ce5b1665182627a91728bf7039c19e887f0b5b4f348e983b509ae1324957447988f25e822bdc0e7249d1576251919721f10c4690187030aaa128c2b381610ee60c443cb8793070a43dc32988bc88f311e4755454b890e152c2b7455b94322f7c5a584bf090e152e44980e38fd621b48e280e28a633c7c4268a00899b121c2b788930fd621b48e289f501c7586436a864301c61e1a253d29d119d11ae24386432132038e07192b107a223621eec3d709890c463b9980e85eb0cc4a7742f38a261c0c96542ef8a0627aa144c4f700c608720e7d0f70cb9019608f82b9070203cc0d69207029a569c8fe911500ea073c9f2821d06420014278806483a7156c29841a18a7648b2039c54b222a18fc039859883070bbc17c40f1857247f418d966301e208dc8b48598829b08dc11a8599003201ce39f81d280531c3c188400992b200a40a680730a424b6c00481a105ea0e5c0c18831258a1b5462b92a5233258142a988810e5e154c3b992f70f25060e17a84a90512060cc0e893b05e6257a144c2f509520f74144895e87bb420c3ff88f12c1225b217ac91107ba0bd20c1d60526421ac42a98d1d0ee21e6435b8ebf303a060c1ae893b016a3f0c1ad43dda5ea607407783519276245c05688e685eb2444254828912265a5449042899d7e572c0c141a1805205340398009121e0a2417a84a90762068217ad2db072e00240a681592a124822144c4a9076245340d0c7352796060c16081992f55060e2908d91023e1cd46a1400980e6564496d8521029a00a40048d910342060c39a811f05723afc62b932105ea0c820c1c42903060a241a88979072e1cb4841811722fa0bcc3fb87f901be24ec2fc883f0702263c49b832f2c9211aa1a8c5211b22060c2238b15169e0bce0ac91f921050a261cb8159095246b436a97ed22b61d5c96880ad0c121c8449f83dd267a0e0481d88eb0956513a0d0c5212b22068439a811f05723afc62b957f0642458444282f302a106860c189210342244c910832f1215068675693c70e421b5482c91b6801300a403992db029a068400484a6846303e40db82f680130ec4ac88231023e148439a82b90642221462b86d502b20d4483b82892376224c06f87eb001205aa1a8cc570daa46b41a844a7a5b600a40a680730342060c25389a109f6510c4bc44a7afe6106e8ad8b4886a3060c5bc41a183420ec4ac882310a42047c39a82b90642221462b81990fc50bce1798cfe83430d4483b88930fd622448f3818320b247c40d086d5239e29ba0d0c18314c20ec4b0491e1258e4ac474680df03410d460c183b108362abc54493b3239a488419788eb2e721b5452687eb238a0a1c74681a12e26037c320816f0152093c8838a58861f0d5c1ae831e85eb22140ec915f0a6a003400993af269a02c417982f50d621adc62d428989f6047c8f183910fb508c608f873505720c8407985210c26481c0e781d103421d6c88a801921260bcc3848239214d06860cc91f683371ccc39793fe82672abcbcf8a8880e700a40a6878909520ec403981332d26065c9e0810503361cd48d98a2103420e5ca6b82310daa4f1c22a8757127648d430483dd1d320a2416c857b19850a264e58289140508c61cb88311406389c4fe41a187625a4c0cb93c103361cd48d984a9020a08c436a93c708aa1d5c49d92350c120f7474c830f136206844da430f895203a470b8e1b067a29d2118c4a9020a0ec40cb82311aba26fa118c0e91c2e46ec19e8a78833712a408283b1032e48bca6b819b09f61574a2190da8337280cae78a12826704cc0cd8735236608c40ac830f25923a44326430f8e0a57c41c182b929124aea118c19b0e6a46cc099872a833708c40cd8a192b9e282c38285fb0706060497b87948337066cc0084a68463271c3748569094e48ba099c3b10c264f449e386d502661cd411890a8826704cc0cd92bd1431066e748908d172104ce4e38e13151d01ce014814d0f12066c1a88073061e0c944d9873520ee225491380e9278a1b5498c84cd24ba2a7452780690265133683b88930bf2)) (q (ReplayFast.packedGroup 6 0x53541a3850a81875f0c0618a11278e0d1c571413b950e26f4bcf8aa881c702f402f813b01c6243c0ba82f30e061b5417ad1ad12b50bce22c895c82eb038c39a813b017a05d408f90af0aa2146489b95ed0eb603ec2c4840d07c106ae8f381aa808344dcaf680410a32235c9728754851f42940aa85988303271c0738a8081c702f409d805f02ea038c4a585512fd248448c440e394d6038cbf88a6e81c7038c2a897e90efe11aa071ca6105e629bc46b84750aa25fa4c0383910a32038c3fb884d237905d609d80bd00be0ec43e7413382b24c04ba287fb173a19b45d240c381863c5c51740bd826602f46a4813b8012254a05ec13300be002405e89532406037c179818102760a3ca668174851f480c06f93dd0fd6224c243856e827729ac90180df02760bd449d418192a60bcc90180df14d2060460b876702762c3a0c0c95314d20bcc90180df02760cbc09d815916565abc7cc94928277144c2aa87030e6a1d6c2c4945d24062f441c28d5522f6180c84040bd80be04cc00480bd12a604ec0c0920301be0a3c1cb8174851f0bcc4bd920301be45f20c0d20301be06041478b4b249e29ea147c28f14c10bd62438f24851f480c06f924f0ee6517402087030aaa144c1dc828f051a291452a838527221e6c3ad9197099906061798a7082770bcc90180df0276480c06f917d169104ee5448a79249e2ac205ec705017a04ec289855524065174860858901fe0604382838305720edc95d4181a40603fc289870521824e44a2e413b817a4bb417a813b017a49ac1c98181301a27b20c0ca31030248c21c9caa5149626f40c085ac85eb04ec05e92ed24d61c1489a8bff0ade227442a88930fd60bd40ac864907266034b6d4393ada22c9a17ac705154a0604a4996d114ad06061c89184817b04ec23c84f9017a14b490180df09860bd4c0689f1072e05648d5876126e2480c07f851328ba1554382949312760e349409403232e19440c09081244a5cb217ac1590a960e4c17a87f513b64b4c51e454b95d228641a394fa8a5b480c06f84c30a5a160c2a585f10e5a1e94a6d45f1936e291c2d6c4bf051e0d1c92c45838986480c06f90590a5913363289224817b130c05e920301be160c91885ad099a45f45a544cda46205643fa920301fe130c289945d0aaa1c14a4984cd13be4efc328919727224c5a2d6d17d1431160e3bf839107260e5c62f40bd9062480c06f84c30a5a02f42a5cb4b05ea270205ed20328ba0f4407f84c30a261554382854b136e141c25f93bf2722224c320875b090e21b439080bd28f5152e90180df09860bd44d9452d951e0bd44e344f988f204ec27c854b0a5a2db22a5ca87154a2aac5258487072a3aac96944f9827611e45338bd3246213e42968b4b18225c6423a8c0d0be22ffa296c4870ade22448669083168d13e65188a2d14221336243971888f31cc48b983b12b9a065c98f8391027611e4266815924621fd45168a1125a6274a266ca87154a292c4de848725a647b49914479a63e0e44ae687052ff64b2c5ff84f90ad622448668479150e3bcc4de44799912420c50843b78e0a4efc32894030c061be2197cb0f0ecd04ee09d8b6b14d2130c36e41338266017c4aa926b121e256cbf9895c864b1dc44a4413baf822daa099c05f001204cc09d8479065e0c941d88199076e1334ab7854a899b25bcbf9896c876f0564b9a977d300e32fc1c88ef91d661fd41aa83b5076e3b7c0f4858288f30cbc19284cd08f24b342d64479ae6a23bc3ff432f864a29a423c832f08d711ac489432fae6a5df4c0386710cea0e443f1413b8012017c099832502760cbc29689548a9725ecbf989788a5b252c1d890832ade351c8be90cd12d2249c06f889118a23d8c4b1446b92462484b8e8910865f29a4290891d0a962482192c325065e11ac0ac88fb12be043c283929088d70e4cab7923111f10cbe36e832594d223cc4898781122104ce02f83b103320024197846b0a5a04cc4a983250f3e1e5a099c52d0f3e04cc42988f32f3e244a296c70912a614b448480c312f514b6385852c8e13299c8ba89228a5b1cc429691a0865f017c1d8819900120cbc235c9530a421c2c07e95db02964f4c384432f80be0024395895b12a61b741d8819908d6254c19786dc8e57017c004872b0fb61e222d6cbd92ade2ed2296c5130e0e5c9219ecab101ce0cf451985ac8897192c05690eb299214b4225470f8e161c3a429ca8d1cb627123d2c3310f4920c6530839514e11e5e3cb872122e51e5e3cb81591062214c5ec96a31425214e1989223146d20c6be1918917b104ce4df813315611ffe8c48b488fc7297c84e83b510a6483c2b6850314ca2ebc37b87070b31156e1b7941b06e913365d9956f17ad11ae0ac97c12fe63be42358a19147a0e4c3fa94930702278a235d7f30a264b5c2ad432f8e1611ac2668b4b21064624866832f112227542b697fb0a06288a266c46b0a261332235c70b0a26141c96b84bf1696224c3f5886d238a11aa3edca6f0e1626cc5358513097e224c3f591c510da141c2354797946a030c5eb46dd93de5aa40ac810f0dba461a387d2a70e1d1e2602f8a6882eb4f740ba87eb09964d1223cca8714ee3b04bbe98070cf20e4423c8aa08ee3043cc0c413b8e5604ec5d4472b954a04ee5b58b4714ce121c8fa856e81870cc48c4405f8012) (q (ReplayFast.packedGroup 6 0x15d62878551245202c43d58844868f143c2a885752dbe1f3c251856102c21dccb01981d0a9e02d449d8d1127420d1a2d6c3991d5d160e0f2912887c3150c1f0456f876e5f1a2afc4112dd9152e842805e80530e3401445318762275a18cc24f06310bf639a82fc8a5b4f24764452b83e650c2285c7790f3914260108a9089f3098c7fe42eb85d6595226ac86300bd133eb00805e899b168c7a444b795ae017a259d2a900bd11e601e92e488d7227c02f40098e820022233c76300be0e5c99f88eb238a1e1cbf6855f02b21c8c2679088889704448b644398a1a3aea21bc7110df5102e2ca97a8880f028495643e18a6e5f121ebc39b2edd0f462869814877316e478243b78e8248621d4d49100bd06ae2a8850f050a09f404d87828107020ca91418193ce05a61738b328107020c1db80fd2b86154446e87130356017c287816906660d245a78869212a2b3cafa83e082d30ea40c08168876f06ac0b483a908c62d020d5c16903560ea6041818d121d0c7604e87828107020c4ad4181872e017c391961d29b60ed406f884f09aa44da041c3b10f9e020c47b816900be14341a5831d0daa57b41e887630aa2143c0c083b907ae253c225840712765b44492418180be1d8c45a979082d30edc4ae41218ef641e2041c95b00be0edc041846702421b54370913701be05a4b7b8a5e82430edc02f808308ce0604090850d05ce0c74b7b8a8082430edc041846703025b5c4d9408380be116402f80830dc22522041c551010620cc090850f2a3657b423c80df02c2017c1db856109464ce423588cb0fbe0e44c01843707ae0ea478584288753242491088fa810711e406f805f0daa4ce446587df3006020c19f88f88107017c1db847901be1b5499c840b0722232c25e87412cc24fd428783a90e9217940419289087210de02f847901be4ce446587df30060edc02f89eb13ee142418e408380be037c36a933911961d242f2884d07760a1c20583910fbe600c25e87ab02c215442878561295a1d2c28484b3217a10dc92191970b821aec04184910849020e41785510a1e42540418cdb02ba444c10f44b3941e4884513440b91d62134205447982c2154402f8741076e0ea42b095c3226e0b949fa96610b7e1dec36686c9248611e4235839106f25b7c9d0446b88d60ed223cd2a32de111ae02f884b23ce4cfc48482e712dd119e02f833f06965c2c0d589b488b30cfc2954439a17a10e20b4c05f076a0604425884d0dc2479c3f5933f02d20564540418180be0ed4425884d109e43348f39339111e4cfc2599401030110e63d586e92b820322214c28f0e7e1892205c3b5267e5c2a1dbc3b7031a49ac21443b78ef215441d884670f9d0ea6287805f076e063420583a908b2307c55a8463177203f421c88692d7d10e6ae1843911ad118e1cb805f067e3b1c8428ea901be213c2659137111e587a22cc3a908160edc0c68a6b03562dfa205c40b12b510e620b94f688170ea41db818d0816017c21c9601035625ea21cc9231db2244a205c05f0752235c23a83b7031a1544287811f0872237407e86d52b8605441e88067082e11640ac81ab05722da42f485091f8a102c3fc8623232223443a344598aa2237436a80fd2b860f4402f8a651f8a23848bf8a7088730ea41db818d0aa210e40d5895c8873017c4888923067e1b84981917f0a12236c48b91e72dba4df448c43a9876e0ec402f874107520634214442d8666252a214c05f12965804487441186660cfc4af43a98ef206342a8850f0ac2128cba696e907521cf4a58811f0bb65eb416180ed01f60c8c03191150a9e18dc231440f911e52ac9c98748877305842a8856109460e9c15c92a30e7e1ce414743b792b60ec41dc81930822255c46b848b0ac2143c2a881610aba0edc47b805f069610b21dbc05f0e82111420783b705ce41842f489628823255c1d8805f0772235c0c985610a1e15440b0855d08ea10a41a582e7082210b621687631f1610e4321904088730e0449d442d8c8614c48208381128d10a6480842d121110464b2842d12dd103e02f88f9121223fc19f90a0881b4a7471843b98aa20ec43948192876f0edc173864312090ede321896887270d2c2f5949508710b9e02f834b0dc20b9c073852f267230f446584b2868f372435a8c2286631544394432f8b12186206ec0f501b906ae0ac91ad0daa44dc06f816903561fa218bc673046e3e1217ac5630e7e5b0a179d2292a5a09fa0bac3ab2c4504ee1d89016826712fc1989298821f0c0428a812d09460b2407e82b9243a05448b4802722be083c7298f2f1f6e00ac25b40e398362f54556915b1831030e3bc879d1de22b6a05ec70d1aa9017e4ac80098012017c05e85610a32038c06189530946154446b9257091e194c08787351d7a047c990840f06420c5c8578d910d6e19a41918411001a004c058836706aa36946e1410f8ca61c0c36a813305ea194c38386f70e061c3c087413391ae14644ae877927721aac9de410f88d61cc43bc96c6818714641d887cf2d2604cc06187351d7a10a43ac86d514ce0e5c08740c382660ec43e796930276030c36a91ad16e1030e3cf80c316e104ce1d887cf16e60bcc0ba83b10a324b8429c87cf0eca412c9dc86670ce219d49008429026627b2179c3b10f9e581c5b9417587621f3c533410fa35a28bc57f8c01021e) (ReplayFast.packedGroup 6 0xe441d9894b284a256c3b18785021e254a159c0a300be01c4199935712b650944a5407180be11ac44a888f0a0a5084391874d0b3e028c1648893238a22448f3840f072a252ca1282b912b63fbc9b397130dae0acc2e3862700e1028e02f80a3067e2522051c949085a4a2422591d902c2017c2358895111e1414a1086d50e461d342f2889d10aa159c9bb93031daa0a1c4a9895b0946145406e85550ee648542a784d32e0a028c93c444b9292017c2358895111e1414a1086d5113a215439183b126ee4c0c76a892512a6256cbb185550822228a216c8b509662522208c3850cae3552207d1ef08d5031647b80c5029e1044207918112b9103e207846b113a215402f842d08951046207895d24d611ac44e885500be1044225ca0112ad103e2358893047a25746038f1f12b50fe678f89ae830f218404b94630439031622c8161029e23dc4ae83ab0ef2442c20780c5129624ec02f846b112a223c393850506661d342f289572a92491c492894f035a512a062c0c5076200240c3846b112a223c44985f900be14142af83f912a64aac4a443f98ef2058408d8567094614542aa84650a9e13dc06187210e6e1d2c836936c818b1de41d5816122160ec4004818708d6227442a8895111e017c282938d0e420fe4225938d0e422d2c49f96ef137624a411a82370189112e1d883330e9a0eec49d97630bca0a1c2018924881f0eac2078c07265a404c1c28679271a2b6c374960c881f0fe43bc83ab02c2442c235889d10aa2254447805f0a0a24ec4a583810e4e0ccc3a683bb0bca103c49281ed1ed1103e14f8403835a087a1fcc46b112a223c02f850512965aec4a486e112b50dc62c4861a85c749ac171435180122d22186c00916750b8e0048b7a818b1de41d580f302361ec49c684e10e76481c0628680829f00244aa413b8ec65bea066c0090275020e335845680cb5bc4776400986a200241d8838306e21a24171830d00be053c1b890b506a200241c187730106254c0668397081e1e7c0b883b112961dbc15c88f7124a146caa8806486e30d44004844b303a255a066c49f072e017c0ac833306e23dacb1597370c561b1c066430d88b2017c041895309fe00240a7835107060c34ba486d51296538c02f430d829e133c4bd42e392760aac1468fc8829f0b8c487800925660024041895311ee053c186942512910c360a7830d12950d460a7894886630d4402f42e38012053c171846312920fe4198840312b90fe693583f888c724ec4ae828d121e25244ab83ab20250b8e00482e324d6053c4b783f9a84a248a171c2e30012112c1fc814f12de3efc48842e387f200243b98553029e0e141718391260a297c538974924a61ec4bc7873b0c5e5b82171c009070a0fe402f82e309fe25747df974912261b54393833321650fe6171800906620fe4225c93b015a112a1fcc08300be0414b788b391cd50cc6171800900be0e141fc846301d20cc436a974912b9118e4848f9b11e5112e1c18f2a87f30ccc1a58a191f3626da004c00908c6119c4ad40cd86e216b42e591db111e1c8c27f874b0e9a033437181ed00a2426c40b81ca861b017c074834b066213fc391839526224e7c088844b0fba1f0c2948ef711da20f446a91e12fb20c343a6876b0d26171c0f683f889ab13fc36f84b088c7118c4ad43f987f21b62231c0090106118c26a9307121d13563b1808300be5f345a38a6126b60e44982446392a6135447b440f8e3e017a004c95b00be00241d8895d276e133c0b8814f12965d344a4400980120b8c26a88f708073efc487435181d20d2c198d1b109ae4a3a004c33105c6020c02f80090dbe29c428d811b031a3c2477c92f30e310cc61718b8509aa27da171c08312a5053e041814f096e254a0a7c05f067e020c1a8814f12a613fc07786e705c651e49319377033e0abc2f485eb0e4e0cc4201840f031a248c9358912881f56fca5c8991291e24e2201c2c9020a208a198c05f06a2020c4a984ff01de0b2419891a5067e4c1c7df840e86a3017c19f80830e464ddc4a9414f829e100c28d80832566254c9f080ef123a1244c0e8350881f26bca5c949e829f100c0a7808300be254c955927b10fa14bc47092771241053e28d808300be046c0c68fbf260a0e440a792ab110621542a5414f80be304c0a786e101be44e42a544038662017c041895309fe03bc373833f28f20abc171819f059204149458e5f1cd20e143c7893b04a23c02198c05f010600244a980ef0dce0cfc16481052c81020e04183310986252420784630805103e2078459a4d62572207c3310106130c4a484032ade252a201c90f0c120cc6198960301050cc61988948868f52841ba4331866215441d88fa111ee039c02f850d0aa20cc419f80832542143c251856102c2100c2d2857b07220d1c4a544038aa21ca44ae4347824e4c6c5e8828f055e546c36a949d28410cc64a488f7080616943cf8331152a017c1a388f70696020c2f4840f109e280449d8453870a4052201c05f068e0cc447b80e70696017c041850f0aa20ec40c98577231a11d4491899102b2100c8cf433191ee0d1c198895d129e017c2bd834b0e46039c041850f094617a4207894b109e1fb44768453024e2f445008ed52562254417a893b0f4242041c2868f20810d1e4ab80832c06017c22c808307620d1a2f8cd8929ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac01440c580122d82055d305072206340048b45166a2d7c5b08b5d276623ac64391d516ad017e02f80a386fa01c44d981911df101c60c78ef880bf00a402f80658012298a02fc00912e24c141c88009130a25844c386e1239500a64f480098052019402f834b0012053cbe7945107520e444a980df0aaa01c43b680a30e225372051c02900ca0c940a74071805201940a7980d12b9002602f8065001200a409683b102e2065c055406580be0024014812d076201940cb884080cb0194038814e80e71cfc409407188d6227442a802900be0d2c0398a012f9e0e440388957202601c487e894b00e21de4014805f069601ccbe7839102c243f4885846b113a21541dd82872fce2254913888f11261b4c25085e500ce089478f8ace80e301cc0148161025a00241d8901708d600a402f834b2f9e0e4444a92272b2201c4051877307060dd4a158d1f0187254c9cf894a814711ac44e88550052017c1a58a0101862d445a580a3169d030e23580291126396c1fc407382c211ac44a9227111e01c4014805f00e60eac3bc90fd22162c2c36984a10266019c2f28287040a089455f407388d6227442a8895111e224c8e282c900e200a402f834b162e1c8c07096151616509458a83bb2e26028c34c8b1080cb017c014812d018601cc06280090762065c9358064818b49ac0b083ab018a1de4885802908d6227442a8895244e223c02f834b0776044c14397e715862ccc39381112c5103163bc846b113a215444a922700be00a41a584b301ce34d40c08ed5072236eca55815700ce1794102926b050e442c1128ac480e7030c0398a5f005211ac44987eb00e2039c1714073805201cc06680c51665044e0388b0880e70584235889d10aa224c41b87eb112a017c014834b29164e9c25980e71daa04344a983911b7652ac0b7818900ce0454143802901ce05842b3807100be0d2c03987731a3e50ac1bc82af05be067cb4e95ae8187044c9358113001205340618a68829b00a402f800902b5030e3bc83ab02c2442c0a6856500e200a402f850d069600240ba8d1f161e030c1dd82af109e489c146944716750a36014805f06960eec4268837109e00245c58b4b01ce3b5c1c994ab05be019c57285e5033e088a089c0290012044c19e8a7882270454089418188d6224c3f5923b005105a608280e91ce1056e4a983310dce2cea038c0090762017c014834b025a01c40cb8eec80e3045403840cd825a033208ac009076200a409690168147017c014834b08d6227442a83bb050e22544478893238a22448f3872301461794b0a4071805201c402f834b08a5044e014800916f617ec59d410f83624922038c0710052017c1c096d280e3056c0898115005211ac44a922700be1284033850d111e01c42f29447112243348418779113a21541a597cf0776043c1c882871ef60584561910b0449056e0048b49022600a400484cf025a0ec44358a68829b00a40048b3b05ce2de208acb4f02d200a2089c02900be0d2c80a838100e700a40968073018a06045a740c588d62254913802900be143472d9447168501ce004802916760b9c0738c1d249e2f5a038c72706661d32014c15b00520e0c0388009072900a60ad88f7018a11ac44890cd022a420c02f807100120ec40149181051a2d3a014c0c508d604540ac88930fd600a432483b48053056c062811502b211ac44890cd210601cc15c88f70052224c2fc805f0a0a0d447c880fd1d3d01ce5a795fd16a100a61cb815b07620e0c0148073054e24ec4528fc880e723dc0ad83970226047c03883b1071900a608a8159018a11ac44987eb0052192449d4029872e1dcc089815b05720e0c47b811f24ca03cc3b78115018a11ac448805f00e20ec401482310cae0ddc1a48ad1029a5014ad3866700e50dde0ad88f70226047c1cb83830ede0ae40148231022a0564062846b112243348c880f3112a223c02f85050e961b540d0814d06ed0ed658b846716290e5e02f811500e200241d88199117d044e062846b1122433408a908302b6227442a805f158a5f9c1cb8b4f0ee60ed45a590b502262d421dacb4f16160d2437e93f116a10e5e08a805f00e200241d8828c872b0ec474e438d871a1dbc07992650ee60ae40148231029a569c2a691152cfe5a1a1a8c2b90d8905ce1c0968282b725240b980c50752037c2598397096e056c03888f700120ec49358b73061b066493942b3aa42208a146c199276d05ce0b9815b24d6031402f846b113a215476a88930bf24aac19f82b3112a223c2828071061a254c2aa877314e229aca10828d0daa5fe4529430d8566017c062846b112617e4955833f112a223c3f5850500e223dc5388a67284214542aa86d5242a104406f82e38a4a294a159c07114be056c93580c500be0cfc282807105664c0c53742b380e229c20b9c07114bd056e08a80c508d62244866908312950456038890e8227121c3da410f94be29bc2d58a60818b01c400483b10332043c9e0800907620312087c05f021e0cfc186410f8566043c1cb815900be1c8c8e983b52c3a536c0ad876b0ed2212c42684cb02260454a0296170fd605cc2e3816b0b3e0094048932a85670b8c08784cf06a1043e004807114d103160cc805f081229a2038c8f7018a01c40a740a39f8e017a038c05f00e20ccc051846b1126471408d85670566) (ReplayFast.packedGroup 6 0x5b48d181930622041441d416d864a08f405a80ad1bc905ae9cb8157894e06ea070cc31110902ae2c8982480bf017c0ab8041015602b402040ab847a061202fc17101c2017c020816b030226840ac87630156106ca6491f311c6037c3f8816c81571d8c0ac899f12ce02aca648399197a238c4ba89530fe249cc06f816c830305c40708a692466055a0b5c17102ae038402f804103020564056816b0fe623944d08763299106060c58a6882e303844f74157819a038602f804102f60d1c0704113a90201c2070c1130302146c0c8834b23aa055c070896d12be1d8c91e91b5299103860c8934f08ea47544a980ef02b208f405a80e10cc205c405686471bf5074e0568dfa82e305c44d340e1847a02d45cf94cf1a6e03844cd967281c3127c3b1945501c213f446d81d313110d2eafc823d016a1c6460480ad1bf906060ac8181305a28220c0c34b047a02d40568ded0706254c08280ef03010e0e62585190ac208f42a8840d23aa36cc1e18de50596374c6ee8c9906be465c416434b93ca0e0c11e80b5069302b411e840d2a4637b46d983c31bca374c16c8c99077237f2089c113068f08f40568185816a0dfc6f64181847a20ea089c23d030257e408981850d122c7433080ad016a37ea0c2c191047a48cc53d94cf015a29d405a8d371be1044eafc8953047a03bc08986890cc202b43238dfb1c563a22089d5f912a6064411e811324662ad4a6780ad016a2a7469b9484822757e44a980ef03221d8ca2a80e109aa132427e88db11c6479c3f887a3072206149a78475015a192c08941858322061455994cf1535060611e818112a604141a4834b0cc20d1c78383518c8e192c51d434b847a02d40568d8701de28244da8763031e48aca6494cf173e02ec46d89fd07ce27fa1a4c953020a08f438c8349071a19841a58a09140e281458e86df015a02d46fc434b847a198407783510696191c743438d8e3204144a994cf06ee282450389fd26962194256438392a61c64082837781de3a2c1a8c6eb293228fa1a5ca3b09aa28e21a4c18f136a2714aff89c2868f063c47941818a1e15447a289b282d30364a9e414d847a02d408ac0ad1bd9017e020805f16f60314484811512de0644a40823d029a19840b44171815a05b432586e482d308f44d780ad016a192c6fd414da69e11d48ea895323ae26bc05689910dd6192c226411592de5204afc895302b203bc0a68cbd02da0454610407186fe01c208ac7f311ca58ba089c44902d9017e06289f7246629c2020c93b129205c402f8115008225740b4812d0302044c5bc418180be0454020895d02d2217c5bb417180be0454020895d02d205643b1974524761fcc472878706fa0e44b1e864316e905a60b8818106fa05a20c0c12d0302044c4ad41818aa2039c4ad921f0daa59744ac4171825a05640ba923b12a61fcc2a8850f11ca45fc36a951b06fa3fc4167901482470d141958bdc8083017c08a80c5068e03340048b3506920104091812d02e25a4c0c04123801205d45ab4041869200240208b5f025a0d242a8851902b25d1491d83910fe62394091917e8693002459a80090692254c9718b5c869304b40b887ce82471b54419951b02465eba1a3c05f022a00240628347172a2f0c0738330868f04b4004834706920d2c06f80e701d22e6c9018b92869705c400483312d262f1a1a4c1590012488c5c38ca52e890d1e004834706922e6c5cc8b870672114a1a4c00901ce0c941988bc50a1a329440d434782b200249118b8710be2f1219ec1592f7e2d2208ac11512a90cc60ac833126de1fa49584333a90223da198c3992c550a36251831c822b05ec08a88f682af047c39a93e52b96380c990411592760644798405f80be0a3408a81571676017c146811502ae29a402f828d022a055c49d812d0716028c198937b07420e2c80a83c706820d1414e8b0286630e2c09680710716039c09683310666041472f43338aaa0e2c073839d02c239c421b921e86630d145b7415792760e2c0ab81690a1e4bc452f4169825a05a2173c33914e5055e49d838b025a039c173812d12760e2c05181570a1e4bc4536415787160d1480a41158266017c14681150199010639a8703008104560048b0d06620e14032812d02ae041409680e705ce397c1a2811482af04b40048b0d0a1e049c2a985610ee605845e883a702ae4a22198c0e7025a0e141739015064b04b41a2907485cf1bcc3eb42e3a14a0d1a146c05f02f60a344aa42a787863bb20b4c16912a50a36153828d121d0b7e1be945e851b04b40c791d505190ad659e866b166d0a9e1538911054e29bc153816f123d0a9e0c7812d031a0a3668a8952833f1c8c766418d831e548a0c0c00916bd05ee004894c82eb14043f2416f8dc2039c99c88cb0fbe4e0a089c38b00e35cec051405f80be01c40b7811300be01c4066416f80be27bc038c93b00e2520400492b314c5056e0048b5a80e326cc014838b00e1055e232837506e642bc11b951b0e7e4b0202fc05f1275053e28a811f056a485439c86cd063d053637586e718410386375917e80bf017c07089ef019a3cf4534413380122cd208ac00916b90386070811507360df47bf4115a60e0192070c029115626ca02fc0e100be27bc089d23314d1038602f80cd80122d62055c6e124c1028e0bd895280bf028c02f800914c6)) (q (ReplayFast.packedGroup 6 0x444223dc307202911ae3579267031a5d4c2ec938c88d30fdc50d4005aace2004453804b1df2001481c8307038d119e31d8462846708cc40783a72b09118e12b9444866344f4705913f103a2014198983488b309748b5445780a6021a11fc41f047d07a60f4901488a7177431d81dd24d619fa216c057042610b2226c5dd0c761184889926b0d0d112e7e48573078e2c32224d3ad225a4a7221bc271016910be8518e70882f110c81d83e7882a437a1e9c20720290ed6227866e874f07bc80a423f8d560e9a059c23f016500b605a82691e9a095c7ce823d0ad235ac016903d07ce60d44008819076a5e0c70543b5816a08f41348f4d306a202c44688011032229c2d482571f3a54dcad6903b20860f4cbba849d1ede0fdc89e83e5207d0ea61009014868f1a7459241a7aa26000c0d342e19ad640ecbb380230b421d14a7a958c847f073c1a3903e816700c48568f9d048e16a431481cf207e02cc1fb841720760ed44509043101622341f240b3839e40fc01890ad1f3a127435790430b8e02cc4c980871c16015c8888f6e816700c48568f9d041e0a7c7b780b322220b820e7c6b71c0d06f61019014816f3f2401890412abe40ec2d391571f3a4d240e783f7083e02dc81f8e0b0d3251bc0de881d1ede22b42fa85c5004d073e01891571f3a3f24820849d092a113c1d48e0b047e51bc81f86bb103a19dc3de8027039d08fe3448219085a1aac02b823f208510b60188cc0885316340ec4411a1be31da05bd041207e16747e486990076025c059825d1f3a18a42078f6f2c72410c35d958d0b8e1264454844f016d103e2e485f5111a5dda204d53109390fe601d849d0d120a548ab8f9c87cf3d341988d6a87cb1a2cac543d38d121adc357903f20860ffcac5402d9e9a35ac21e903b066211d46b58021306a202440587cd111a0f4c2da85bf207e4114016901487a700f46b5939b07ca0fdc288806d008e01240258e0b1ede44f48e4842e877716f413595ea876b56b4ac98e0b1ede079cbee880111410eae0fa9014875300d4029952f0432021a1d3c5d1043222621cbc23d0a11064e049809103263e721cac569093a0e4e220903c839b40f482086c1087a07321c6c5bb273507360e6903a870702a482082850697110c15343498882110c81e841720750d1e0fe9014866307ec80a4325855a0f04bde8c62862341047ce862903be08f410d8215041e40fc1418f6f1e6617248888e0a800f229c40c94a7045608b470580070b0a18b40e590432ae23dba17ec26504ee367a170c0971c150a9e86f903a847f3dbc313846880a3173c02881ca839f06a47b74193aaca382a0c6c4612155060614f80b482db11ec2428bfa80d3253c0348924829b09146f64133893a40f2091ca9d07a62aa2089c1131e823052089c64b0c862ca2080ccbb193a08fc655405f82025d04b34404180be053402040c580624e8a02fc0c500be0dfc099405f8082048c02f80c5167608f41c7895301d2140408988ab0302519436a8e1102d906064a980e9025a041438c8c091d15044e11e838f12a603a409681050226063c710416d94fe12c45404123808203140918b3b047a0e3c455891102b225bcc16896c824701040628b3b047a0e3ca91818f022724444b7895f22b625b2062c0c506fe010408980c500be0604091895302ea2de2091c4a30082017c0628113030208f41cd80e7025a048c1a081930e6a144c3ac875d05fa1b5415383111d7a05b41e182170422388463e831b242e12ec1af835d039e23120b6c23d031a485c0b6866105c10c465828a4d160e05648df418d8a261cd43ac823d1ca606342968cb11d7a361c3309010831b208c0c68e32854f144c39a87590dee0bf43ae84a3073608f42b391d9024e05841e18323259e32b42cc80b5015a361c170819f897643da0c9c04100be04b407380c50226048c0c0819282470a9c09141939092017a091c23d1cd63f043d581231e8e3d8483882c1047632ba0c0c23d01ce04b40c08953020a39ac1a281930e32413c74541938736146439a94650eba0bf4a338823195a0c6a0c0c23d0ac2039c09684a30aa2143c20681812a46235c1e181930f5645740cf87350eba0bf417086b10cba484c31a835f18660b2c66f42e1847a0d6c64c81bb86ba4bba0cfc23d0f5645741a441939c66208c729818d847e0d747214185a32e073a0c0c23d081a039c09695231cd63d1c1e181231f8105b665b94c70ead048e11e824b0245044e020805f018a044c0b6832b12e905b6020805f025a039c0b6417183d63c420b6c23d015a39ac091d2171bc9044e0968123022605b44a9810501ce05d4735832b12f105b60918113047a02d40568382824705b40b8895306fe1404096810501ce1c64075812328aa2ae41988bda82e305c41a2832b12ed05c62a8850f047a10342bc8f4707863f041258cb282db039c096818f031a3a92091c123248a3082062c05f008205b4066823d071e1dcc073812d0aa603148d186f3020a31b40c98519024e1342062c0c502e204b400487cf030105c611e838f001205c41a2898282e300240b8818192a6067c4c1417182c21dcc1d381270aa61584073812d047a0024251850f17a2347c0b886d50e1a10a415782e1107220dc8ac88cb2706260a0b8c50f02c20e9ca8d942b06f105b6020805f019a08f41c780e7025a) (q (ReplayFast.packedGroup 6 0xd246f6824f0006077c5868285043235ac00e804b0f9601ac0969182869300147e480092082000c0ef83f90d121a3c34d9043207a174423c903b082208646b590bf07ee0d2401187450f9a20ac3238290882311e481d8fc90012410400181df1e9a0934204d0ff11410fe60048f6f07f208646b5901500960fec5fa8e351f9200240ef9349161a0a4c0d68829172e1ef419681c687f708646b581df0c2a38d47e4800920824d240e690430d56104481e43f9a0823dbc7e4818d1c16077c7a6888707a316a4126800905e9063600481df031a3d3410c8d6b052a3e7414c88290f7a4cbc22c9042831b002412685a9052620a44029567114235ac73c903a800b3dbc00490410006077c10b821b1e9a35ac80a804b000a37b412894ff161a2004404829f0506229c3e6815b04ae382c1e8903d031a410c8989039034a3be21e8d74f091225fa12bd4ff10121f34220823f207900161e88689000a3e7412b82aa800b000c7b783f92082085c7a685a9202a086c6b581df048e00121fcc2171e9a086c6b5904103be382c00f85771f39007e123801e87a3000c10d9041030200b4117417782ee24721c9c39d121d0d3e461932e864b5f7488442a797620ce4501423f847e5d4212ec26928c508fe1fb849c831b17440c640a380425694c1a401fafba2004c1a400381463dbc001801f207e3f240f690410d3224ca0f4d25b234d007e0518f6f00063f2482081e9003e35ac12e8acd0d361a3c81e823f2085097600f8d6b20823f24192800303d22afc142825d207a107c774425d8d362c0412e841918ed097634d848315ed007e0018fc903d241041928009054e007c81e81cd208614bc20a903b26ca007c81e8009064a07a40e69043157e09747ce86292ae60d26a788e0a803f012c0f4832500121a6c58084990536410c414852f0f9611a41fb806d0002007c75b84be854f41047e4832503d200247a690ff30690736347849880073f24820868900061d040e6903f0d821aec2e4859d03da38742f98e0b1152229c40c82a707262a5c05b8f9d248237b2153c89b1ad507367e49041001218440f482a71ad60d24355903d039a11046f642a78c2207a419286890932410c355903d053620a44029835087a0a9c7a640038d123f248208003207e1b0435d85c903da0d3c1c980b71bda093c55f8281152e549c70543939f9207b482080091e9a093455f827d152e382c1a9d0f503510d3e3448003207e1b047e481ed069e35ac02584752082167467e8d0100120d4c6f6801d049e24d44988daf053614141fd88290ad61ef43e5889108560f4403543539f9240fc0f690410b3a1724360868906a60fdc2fa8e35111a3e749a4852886a73f2481f904106a61024705435383da0fe21a7cd6b208216747e480091e9a093417ac0212669000e7e4904100120bd40018d6b0692174435597731a590d268208fc9064a2afc34480090d7a410c20f97871c16115c4c980350509000e1928abf0d12012c24c9043053620a441288050f962064c1a8f4d096e0fdc234806d1bda000c12e91fb1f390c9611e824f049a37b465a8f4c85eb07a47e441e5806a592a0e7d0f5113505f63a88753261a12b2057c23d015d028e1c98349039e07946f68f6f20820a1c05185830b4235ac01a85cb18c63bec1e09015060e2b146828aa70635028e1c983490e82073c00481e51bda3dbc8208cff1e9a0944a7f8abf1002201c14188a7108e0ab41928c6320724054898830720860d4c1a785c30c7604b416482d905ae0b2c0518e0b032a601c8228e711fe2144c0be867f0d060bd417643938692073c00481e51bda41042d28f4d0b4e24ac15085788693073c0f2857b072637b47b790410b0608f41298f9d0c5216846b58585006a40fc2e491111c16014c1a480868b43094c7ce8093047a0a1c02582ad18c63bec80a830723f643a40e34583815a2afa1c9cf6f039e07946f690411e9a094455f828329fe2004453857b0b0635ac1929039202a44c418390430b86382c54b83928b072afc7a685a91ede012c1929039202a44c418390430b0610ac2e185c5207e382c30d818d0b6a34b22bdd04103ca37b40e785a51e9a24d42d3857b00124054bdd85c10b4257aa2d3c6891bda3dbc8208d6b003a169c81f859d0b960a8486997671b5d172e0048ac68b4f37b435b85a7207a010c2d6c43f2075169e00485b70b4206fa2d2c00904a22afc2d0c2a11255073e0f28f6f208237b41d38d6b202a07c481f81cf072516163108419088640ea2bdc0092b560a844a64579abd656ac2e087568a8b125435c41e58a8a079412b82a888f70024577422f80122fc20f2c54520823dbc7ce8629055209a47a68325045e24940f28886845f3dbc81c8269047a382c117881d0f7a5ef423d85c28a8b15142bbc257016915162a2857384d202d22a2c17b054241047ce8f4d048e15122afc0612289152e9358cbe8a5f16dc42c45298c525dda28dc06911ed07feac986ad03fd1436569853106822872280d1012c4216340df44fd83ae07542c6800d037d135e01a802700ae02246c844d58b92168c2f995112ac1134e2e485f289a305240a084f6899f1bdc8b844cb8ace604a264d26b21ad12de2e885b70c3d12ce10f85dd2c5903160628226896300d461544ad810e022c29088de893f2064bba4499a1ea4cba242c6290492) (ReplayFast.packedGroup 6 0xf4c492402d84121a246818cff0d1608bc81f401f800e1a247ce80092082000c7a68247003e3f2413e869b0d321a3c586903d207e410c01681df078e1064705914b07465d4a016c3ab157d007e7a680070d124104001801f03be0844107903f1ad61a2c34b9043207a00b414e80b51bda095c7058461075900b67a68003003e083c7ce9041048e00245868283005a2d6200fcf9d20823d341238003009e2afc141801f039a410a00fc0071f3a410400f8002809f3d340278002803f091c345868d207e40f421683311ad5001e7ce90410006007c00381df016608247e483cf078e1064705817f034a37b461d90430882499c81e40b3800e077c00f90411f3a00240018f4d048e16a400e8fc9034e410c059822700ae0f1c1cd9332816700247ce81df2082091c2d480b31f91069e1498829104a201440c81a6837b0024059c21300a30bd46b5401d853a0a8c4a14007803a3e747e493490012014481f80b30526001c41240b3837a3f22028c003038e01446818cff045d014600e93491f92071c7ce80092082000c02880b305023f2435d86bd0bae10b480a8d6b2202080420c8e0a80a34104869903b08863caa00ec0032082007c0e3801d159a340c67f9015045e40fc1038d6b2b3e01448af422f8b6e073e06995b2803b0a84869801d2715071e8208f9d00063d3412381c71f9209f455f81f703f235ac700903e838f007c7ce8f4d2082091c00181c7009e2b320e3c2a1157e013e80a81fb03fa071a00fc0090006007c0ef804f041208349a48b0d08320a0470581cf2c721b044c041cf8d76056a027c01f20823e7400480031e9a091c586828304fa083c14f802d17e1007e7ce80092082000c00f8fc92692013c059d5711c1633dca37404f8166007c0049349161a0a047ce901500123f24001804f15de080c10081c7a07e56746b5404f80763f2482080030d761af42168d6b04020a54a9a8e0a803f02cc001801f0bba564c0ec81d700c6018480a8d6b0012340c67f81cf15de013c0e341cf9ad60024356822e803f02cc7ce8009003e2d6a0e3c207207d007e80a90432082002400181cf1bda092400f84d71ad6071c117c25d207d071e89e86b72b36382c81e8047038d007e00490151a0633fc001822f207e1ae400f8d6b04bb081c563422fa08600242eb913d0d6e16dc30f8e0b207a11c42288b54839f09a415240b3a0823e7400480031e9a091c5868283016607362ee8f3903b102ce0048f9d20823d341238b0d04fa0a0c80a82ad001241040018f392b3640fc35c81fd016600b457641c788a220820d2c05d02fe5a020c6c39b21ad061e0bf87fc82ef49ac88941319a2e4f62069c5d72b36018c2af40bf8bba152c8b340b78bba5d2a028c03500ae12c488b8086803f015c2588035003e021a027c5b72289007e8af959f023e10748b4401d84ba31240098428800b08446db959a8007000c0ef90411ede0024002801f1f9202dc0bb8ded049e007481f869906a6382c20381ce803b41047e48ded049e00240ef801d1c16013c10c8d6b078e073482185d1073e459c30a834a809f41047e48ded049e00247a6828529fe43444019043104e1a3c149401d849e002467e8d0103be013c04882911052209440287bd0f961f44a7f90cf00a2071c05f8f4d0b9a056408b82191ad6405400e9599060a1edc098812f01a61eea0bbcf6f02ee38d410f417781363f2482081df02ee1a3c34d9043207a18ec0c084591f9211e481d800908123d320c0c23d047505de7e481df031a382c71a8f4d07a2101c6b540b7803e3f2400490410006077c7ce93490c5202dc6f680932ab502de00f93491f9200247b790410006077c05b903f0d3206041a98d6b1e66382a05bc01f016e09f40548f6f1f924d2400280092082000c0ef82191ad60f1c20c81cd07220e74705904324ce40f434d83fb02ed02de00f8003016e061c70540b783be106200fc00500060a7400f893b0c8e410200fc2a312ad00167b790410006077c002903f0b92007c7e48699016e37b412795471c1640540048ef9034a43cc81c41cf8012073c6b540b7800a40fc820801f1f921a647b7800303be0aac18880b70d8240f41178e3520823f2434c859d1f3a4d243148483081d0c46002801f043e000a155c005003e08940014181a0823f2434c80092692073a00fd041000a40fc7b785c90012000c0ef801f1bda060410a8f4d04a253fc5868801053e0a0c453815b0d161a5c821903d152e433c7054181803e37b47b78005207e1724820800303be35ac0c083110d121a2c34b9043207a0aac7ce84851c16499cbef975285571a2412982aa862300241888f9d04a602b4586431180120924586829f02b5060600f8ded000a40fc0048f6f2082000c0ef8f4d04a253fc586880b053e0a0c44682570a56382c81e846b20861a2c0ad401f800a00248208003003e085401890ad1e9a3e7412383111619007e2b98d6b207e3dbc0ef8f4d03021a2c34b9043207a119cad68f9d003e382a0c0c18102b50016004904100060d2430b80051f920fe46f6824f07062c321fcd041000a3f241fc869b207a1a3c82180030692185c30981df0822116420c94571c1510667e4800920823e749a486292ae50fe600183490c26056a1a4c0092082000c0ef80051f920d246f6824f07f220a414843f9801200147e48f6f2082)))) (q (q (ReplayFast.packedGroup 6 0x747e48023207e17240f58689009600240018b251c1601440e5402383d6002400186a50d62410c155903c803b3dbc00e8023207e35ac036c1f31249008e011801d1ad63dbc001806d2aca3e7406590430c5a06a46f68193046506a621b80028197000c2d8955319f2032c69e406d800616c40118f6f1ad6382c0369043035240f41d384510096000cac288150fa6030404a95d31f3906a61d38003086e37b40c9804b2b0a20543e687d32ea203041fb844f093501b67058023003a3dbc6b583a7000644641fb85b1086e37b4ba880030f920f54ae9823d2fba3e72011c01d1ede35ac00480031f9207ac0369043265e0aac40a8817207a1f344468023207e1a4c24c81a90b3616ecbb3958c80473f240f5804b004506a611e80b5016f02dc001406d9ede00740d48d6b1f9207ac0258009000606d481f805129e240f434e8401053655e403641cb901a072a028c23d21a2367c0288d24836b3f240f5804b0012000c2d8911907ee0c943d6806d80065d3c0368ded004209dc7a641a99ad63f240f580090006382c0d4903f0b6206d4821932f05562054453903d0f9a209418882910c3a07a611e857c816f36ac05b899883533f246b581eb0012000c0d48815114e1f34412829105fa08f46b58ded13325d448699766836b000c3178e0b1f9235ac2d89553223217440da86810c5e0fac236822f29d106d60f5800900060c443e6882b052208f4906401d9ede35ac00181df003a06d4ab2829d1f3a07a482180b51bda064c056836a83ff1a4481e41e9803a06d4001829d05ea5d4c93384612ee243743d341b583be35ac7b7804b0012000c7e481b503fe40f41559043064a07a481f82210d3a1004028829b1bda286c41441e9800618bc0f48cf8864b000c111c23d274907fe00e8f6f1ad608947e481df0096000c0ff9043265e20543e68023893a0fdc20a903b004601b20ffc62f08c24e7200ec1ff053a007411182f5a07a000c1ea80b50b7616b46f64223a07a382c821845112aa255c4a8848908e2253a00ec1ff053a000c00e801f803e198200ec1ff053a0074001829d07aa16f4111401d800616c400e85b107a907fe70581df1ede35ac00480031f9206d40ff903d0556410c1a3903f19f25ed4a7442ab8d2a0d3a0ffce0b1ede3f246b58003036a077c00481ff05560bd4821932f102a229c3e68825052208f4188857d2d710c461fb84150e8a008c81d42f588ea33e4a74895912aa49d41b6850512960e445f48392855707fc30b849c83ff3dbc7e481df000608840288e6d00123e746928324819f082488085930b7a09ac331820904d654fc27e91010bbe16f40df80cf007e003c869913d00ba07fc2be86b50a02032421292ff024e3cf4a0e85230a86221214ad45f2d390a0631785dd0cfe0e8c889426984be5cc212ec62f228d081e2c6820684af26544ce422fa32a3c72103c5930cc507fea0492e91181073631a825f0b7a360a0e3d60f16b106f60048bf4834f5c24293418d97fa300c23b8c0a82ef0c1c4f3416d890e05b2069c5a305e902e628986f70ea9028e31a80a2816f097c059c6351b05028e3b98c2880a3089413b404f9b02379c2558dea803f3ca400e85370a9202e200ec65f0c663ca2003c5b928b50016c188d948007000c8208009000e00148738fc9003e077c106820b207e35ac34c801d08b237b4127829b10521f2c0288e0b009e2c340c6844a80a305dc22686c12e4d013eba883f70705011e35d8956803f000c003800521ce05ec00e945f197d0076002800700064104821801d21ce3f243478956803b410487386bb0d7a38d420b8dec800b001c0018005003a007c02385dd009e58dc8b3404f9e9a013c142818d2871011e00f801d03be3d3482080051f9209342d4800320861a3c023903f0d760144a5180a90b8e189c347824d0b5200241498b751052209440288ad111660d445083e50cde140c2024051800a000c7a690410b523f24126801d20861a3c02386bb1621011e0ef81bd1f91007e00e81df1e9a41040028fc9049a001c0048003161a0a1400f85dd009e459c2298177116e011c02b8d6b014604b42c0404f83be41047e4824d0b52002434494ed00a1007e002800920823f24821868f16b641040028fc920861a3c00e81df1e9a093400480030d76084c6b5911f306900767a69041000a3f2412680070006013c55f8285003a3f2412685a9003e410c3478acc803b41047e485a9049a007c821868f00120072027cf4d07563f22017c41f0115007e00485dd017e457c3448d6b03ee0bd200ec6bb0d7a11e4017903a800b3d340038003000a00742ee801f053a0a8c2649166803f4104003801d08ce37b400185dd041e35ac0ef801f22ce05dc12b8e0a803b000c108903f2082410c345804f003a0a74059404f8006084481f904120861a2c0ef80070012007c5f885771bda0944ab183f70729007e004829f016a00b458640058006001c0048005016e02fc15081ff125500167a690412086007c0278005207e1a2c56682a1157e02ce05a802c800b000c00390411a0633fc89e869f2b66382c6b5800501a6163c23182571bd900161508005157e00b61288dec803f00240278ac6800f41046818cff0006001c344801f005a3f2434c903f041a08ba016c01f000e1a248208d0319fe000c104802d2086564c6b5822f207e) (ReplayFast.packedGroup 6 0xf0c1df80b70ef240bc14687af0f6213c439b82e5105e0124245846108b65a8427284450f52153c1be83631b9501263d584a3092e18e42a780d72a32336c88d8c6b0e2d010e060817b2436254c05b87790e320414817804300920ddc4f2404980b205fa021c1050e3215bc4798051157229f4a268a8a801702540bd80d300160df44a2400b808605ec0c894cf2bf2254c060800b0ef240bc04a80cf0eca01240ac927b12a625b436f896512be03ac4b1404982f6030404a921b06fa2432021c0d30182002c3bc817b205e02540678049001605ec4a9804301a603043bc902f012a033c90d818514d9034e0bd80c10a321cc4c0380d32ef9010e060800b0ef205ec8178095019e1d040248779205e486c4a984ff0e8204140748059008634cc47c4059a5c60162074c7410e3204141db89b300a31d04074805105ce39a2024d5230a1e15443dc85f107860efc630858d0b2216243d4822703ae0df415b400b812a012404a800900150256060817b235205ec05b823d018202b408b9643012a059c09195f903221c64bbf80b513561a9c3258c091bf1048e3bc902f0246254c0c2c9f302ff0ebc7088b8d06562cfa0b3c1592c8602b411e817f2bf206444a987192efe02d40b386a712da192cbed417f82b202b43bc902f2436048c4a9816711f201660ac80588247590c33891a709ce1de411e8561024501669348058812b03040bd921b022e025448f411786fe05ea04ac0ad018205ec90d80b7047a1d948d3839f2c861384273817f022e57e40c889530e3215bca67977f016a13fc23a86a7012a192c6fc41178ce202b43bc921b047a15844da8c612516254c46b8551081a1ee42ba91970d5e045a0bfc6710ef208f42b0812d02fe04b4056921b047a12a407487190ade041405a8d8482ff254c091c8d70aa210343dc85750d5e1a9c08bcc2906b5014609684a90e320142075c727022e3a3a069c3bf269e1aac3ae40cf871624ea065cefd08863c1a060c569017f010405bc37b02f502562b7812327ce2a8a048c735023e0c82047c00917f102160048bf680871c64504963f008603bc734405994fe2e3c1d74055810a015402c90ae80db0e1449d4043971e010a028c10501d501261c3893a808728241968a16804727ec83a40218946061200fd15b12e100763939312800705ec000cd6b00060074000801f0d521ad415186b3054240f481f840100462afc0109565019e3e747a682451e5500868218e0b08a20082011c0010006007c359903f07a635aa010c92d252e24ba00fc0211ad6007c1e9903e803f007c00e8d0319fe000c2d881ce8043249400fc0010006007cab28f9d003a08247a6829d016a37b4122893a803f00740008211207e0a7401090430046007c001402383fe255a010ce0b00020074108903f04123d342d1829d03be35ac001825d09923e7417a8003086e37b4122956110121f3411f40019ad600240018fc900461a24000802103ee08147a6903f04ee1a943588ded208640f40218e0b04d23e74692862d19ee3f9a021c68900120124048845101821f4441280ad052d008649280018002410c00e802100ba077c01186891f9235ac004800302fe40fc2e380d3001218b461d82991bda209404b888b076a0322000c02103be008c3448fc9003a35ac00480030d4e1a9481e903f2872100480a8227079e09a40d28ded1a4a0a6c41488ad0f9615fc21f80012f7640ec097842e8043077c01186891f9200746b580090006382c028903f00da410c1708299032620a440287cb00863d3401084cd0e8a37b41fb838c808718d42dd804304be4eb41e783c72e7a198c261839d032901b67058fc900a240fc0ef86890012000c353903d080201b47ce82651bda5d443e6882b053101b67058fc9000601240ef86890012025414c88250fa203042279637216d01460ef80030d4a01b482140239f9200746b58023207e081406580512ae2410c349893280a3032c7e48d6b004640fc102801d0012000c705808f20861a4c17082990b7620a44028051034e000a028cfc900063e740288c3b04ee37b2047cfc90092081400485dd017e3e7404a808f1f92002400185bd04ee1dd405b844f030d032e00e80cb004640fc7e480030352410c349895681a73e74b988269047a034c7a641a985020f1a065cfc91ad6008c81f82051c16032c82182e11f9208140048693053220a440280030b76064c0d3c6351cda197c1cb8f4c83273f240048f9d012a560c11e80b51a49032e6b58e0b004600742ee80030c5e3f24024903f040a0024340867f089e032c13284c91bda08f404881879b460a42065cfc90012000c7ce809501821f4441282911a4a069c6cf408f9b3e3d3487f850880473f246b583a9003a175c6b58023011e032c880817f803a083414a40cb9f92410c81e8695000616c42eb8e0b08a201b457c84710c39023e01190430bae032c705910100ba3f24004820d079e0f1c0bf8187018e3e746cf808f2b05032e0119043000616c42eb8fc9001201b430e83110f9a20ac148823d016e09dc32f863500a101b67e48009000608347a69015078e014413283671bda26647f88291059655aa028cfc900123e746cf95808047000c1e3839f19f100766b580031ede007401182a30d6601b481f4023803a1a247b78d6b00123f240f58023069e410a011cf6f1ad6)) (q (ReplayFast.packedGroup 6 0x48cc004804d039a019c25f80690a0e04d2034c569009a405a033c029009b013447b84bf00d25dc41d298070a0e2254913944700e225e4b288976809b023403483a5300e23dc25f8071112a489c447889310da22440b097710ef215644b6895f12d6458c83d813709420ce42cf8c0901ca0134344910b19d23db421c81f2809b019c83d86d722c6167c2f287270222141c2b489692d9a179c4b185112752190c243804d2d81020e270873701d901c6b97806991ee12fc44a92270a0e0734a2380e7111e05d4034808d00e2020c2aa8b4d286a4e0a041c4bf112a489c283944712a64e9c5a6401d8632071400e406982ea01a41d0837f28723b940b0877306ea4a2405088f7011a159c0d2823a80d323dc25f88930fd605d41d0837f02c21dcc1b982c306ea0734093808d00d201cc0418237017a254c08293c50daa069c4be408381ce149449d406991ee05d411981cd01ce0aec03482bd135101a61d0816106fe1dcc1ba823711ee12fc448823306e60b0c94481270ace0b844a985551a3e02f40e5873f223a022c03489a512661f844c540698176020c22e88d300d235ba170c4bf112617e44e88958857723dc0ba823307420dfc0b0877306ea4a2405082ba857b26b49e189388107020c4cb8ee1125d069622a97d70daa15540d240bd8aaa420405e8598857702342b3823ba856438c11d8d1f2a0a1e52119c12707421cd49bd832312a60dfc9e28eff0daa51243ca8757247e001c28e8e0483ef4f1c30982a32c5a17040e18d13001a0774af2417582ea256a0e7c37d078d05d647b81cd2ca2256447b81cd02ea254c99386d5097e22549138507288e144c91f894a839b02344a441a98dd21b420d3c1b105c505de74d8ec28273049c1d085670a261cd475e80e981d20c8a09ac895244e511c5a24125acf2075c2518232818302dc77c408d811a02dc2b49182811b02dc04694750181040e15d8f7881830e7406084810119030649d839d02c2030404680b7026a256c1708773024a580c17e83750f2a0af487181cd001e040c1554135873a4da40fb80b5015a37946f781771b6903ae6fb8de50e8637f2060c08d01820e740d340c1835202340e782a1097e224c2fc80eb24da254c44a9227026a252c8c584a1026e1b5428d80df018201240df82aa81d706a405b808d039e0a8425f8893001203ac09c8f1f21c104e60888569097e22549138507066a04e4033800081d704d45a681a90ad202dc075808c835302341ce81cf054604d40fb80b7054222cc0d489e713920cdc80a41a993ee15a418881a909f6140c4a989f30e161d5c30888fe835302dca8181a920290c4605b82a1054628544e680010af25ef20d9c1b30555069e151977a81d7069c3ab861106210236046895681874d8477a408d862e030c075808c864b1b5415540eb874a55a2046c0c311ee0c5c25f8895244e223c1d2836d016e0c9487e895913762b6c11b8235057a0234aa4939f026e462cb66895301be1b5449684a300920304288925b2fc9023625f8895111e224c2fc892912f25b9c9e183f3281e49b439080df12e61b544a985110182128c046934101d50c9625f889711760e9405b873122aa069c3ac83c70cce1d5c28e82870bca234c3504319822239ba18bc0c3016e22ca188c08b0001030e2b480c28617079c26a430783be143211fc24f047d0bfe05b912685fb02dc95d401d867200720c6d6f113f5008eba3802282db05b40c642fb8efa0c5a118c0b704610be605b83b885ef14f41f040b98e5e02e217ac4c318710b9e39784ce85cb02dc8fe42e1816e522215bc0b719450abe05b82fa855702dc17f429b816e0be214cc0b705ed0a5e05b838e82f302dc0bc4039816e00e214ac0b71e290a4605b910281e30e04078428d83ce31fa140c0b7217109a63a88d8c84cb02dca834183816e060a0f9c1f31b5d097e0198d1a82ab1df40aa425d89da2eb211fc45f063108ce399840a845f02dca1d4221816e1bfa0ffc0b72d6107ae05b95f2839713ac232412b82563392092c6d50e220692061c12511ee072c25f8895244e5094b0180c283970e7405b81610ee60dd41c48958824b07ac4ab812512b504d609383d7251104960e588f7024a0e744ae893b12b255a439196e7124904960d391e512ba0e7425f8895244e141c05b893b1296044439681ff124a06b414e82ff01be04d40338ef52d3a04920ffc4bf112e22ec44a9227112220f428380b72386037c17d82af090e190c18586a283ef33840ea8125824a4d8a0e5c1cb03d70a1c0e7c0b728e5072e11e80b70396073c5a581b59f923be40da82a8839f08f49b441cb847a4da44ad823d016e23dc7e484bf05523be444981b5238a04ea0dac003202a3bec10781a9860e3dba0d3c6d50e1606969e28952827704ec4bd4193823e478a0c3cfed1932339c64a4185993233ac7f6417f85460f320b3ccef19f6337a0afc8db186e238a091cdc504a23c82069c15901a5045e0ce8ed081d751840af40e98946144c44240d38c8a02b42439140819f03fc060c51107b102561e18f0880b3006c783405184823ea2024c51107b9010e6f28fc1049e40ca005c17b018246a40bd837f00160df40bd400b816e002c060817b234e1cdcb21839f03225cbcbb6853b0a7257e49e98ce320da5c8a005c0c102f6002c2b080430946235ca91850f0aa2) (q (ReplayFast.packedGroup 6 0x141408581830e4601c20c1c5050e961b8428281828267254c38c810501de30649fc8bb0824314540998120811b004c007964c807b0704046803c83831e0c72b408da4e2545c79f8235002202c404685b9042104ce40897e12c9613040088f3f24e100f628a9271007a131407d906d2ca6023201ec13307b600f41084133816202342dd82108243145440886ed098a49c407d81c120d901de1be80ef0242009c2b4811f01ba073c1e481f304a614542b485390976054403b88d30265094e15e814e83e708ec08f80e90e6a1c1c2a083231e4e0b8a0e7c0ef004e0df40908569039e094c28a83c9057e0df41e480ef0a2a047c15b80dd0ad20af429c85150ad225f426281511cf201dc469849d03e6415215fd215057b050c00042539022094ca8b86ec8577047c2b2873d110a323a15bc23b01d21cd4299853f0a821d6c19183750b123cd2132d57d0ab908ee161967484430df410ac39f2a99020e39d8737010614ec171412182420df41cf856901765e9a0f9cad515ba2edc2f68ba0824305640908569017606541be8d4a836b094caec4121836a463c09041b5804e05640c1850713f2488c50540e98e6a03a2067c15913ee463c5a1402782b203bc05b80c1004e01f40dc80cf054658dc4a5922312b9033e03e8027018203bc07e8515019e1c4c0da839f18c106d607780c10a2a03f403e80cf0daa06e409d8159017603fc282889f11222254866888f036a4c9498480d0837303f428a82b9290621a414c885b044256a20dac97b113e224c8e2917e80fb03bc060802700fa0a8438780b72c6e05640da8391047506d6240802681ff2d348ad8b8281f303cc07e8515016e237415582af0a7206dc0dc87d52f6501f61cd80f6804f030407780fd0a2a02dc2b4807d027603fc01382b701f2099410a82ab0daa07cc14381b484cb215c27a91a681f3009c3bc839f0aca04ec28a80b709460f1407c871304ca01ec03a8141010254acb4f821f05d644541b9426581f21de42b2813b016e128c42b84f5023a1ecc77a82eb06de49c431d8c2883e703bc09d826481f31de407e8eb5055603e486f87d5010254ac0f98224856f03bc06786d504ca2564282889f112a223c984892484cb2d2c4bb889f11264714437893a81ff03bc060807d027603f442180ff0722099207fc0ef027615a405b80fd078e0a1c1548003036a085419280fe827703f428a870b01ca033cb7184f5226503fe5a589770a0a227c4488893112a479c8e2888f282204ec59040cf855603fc157407d81820adc03e829d050e03bc3bc839f01e603f428a80b70576227c44b88bb019e4e1cb2184f50cce05445668077211e2b22067c2bb113e2254447850501de03f41cf877901e602dc15e969b18f24c245b286d50faa033cbd9407d81de030415b80270ef20e7c3878cd901fa145405b84a3079e0afc0d98173035a01f4843871302825a7a15fc0b7073e03bc01387790e1e03cc07e96ab0576141444f8895111e012415e89252d3631e4342807716c90af607780271295012631087d90b1a012215dc0ef0e1e256215bc0ef01821c3c07e80bb108609941c8956901a20adc5c18b512a922dfa15bd15b129509960ac823bab2a2e0c44f8891219a4c945a840c18ad202ec06040498fb2453c02442338ba21eca0f9c1f3016e006488a837306ea0afc11c941e842309ec14282370cb506e617490df098904863e389f681ff0ba4b9040f785ca08dc11a82b90242040c14c829b01fe03dc38990f082070b9411a82b7036e06e446680f0804f03f428a8869023e128c2b2873d0746323c474810322d2076401395f505561c4c1084177890e05da108c56507461cf4a588c8f10d223a42f0867b07e9073619b9018839702dc1cd92b729060b9415b83c70a8e153412c80a2836706b414e87d51ea505d600a8586826f02ec537810b969e510c5c240ef92a603bc0d9810b12b103be0e580ef02ea254c05d946b235213ec2b4896f2886257c1cd873528ee35d40ca8521026e047c99080df0646175c0a8821122bd072e4a980ef02b206cc40f895a836705d44a440ef92a605d405d891101de46a449184fb28aa24841bf81b30a420e4c8dd86d50f2a06843ac8631000e48920d9c0bb0ad206ca0e2c39b0799060e4f08b4282eb060c0e580b712a613ec0ba926b073e5ed4a1c91a70e4215b444a888f12b2252c4ad8233124905d64a9817520ee224c2fc81cd12ba13ec0e241cd89f60732119c3371f01060e15d895302ea41dc44a888f039608cc0c1895d2f6a08ec393895712b655248f495b1124a253c06980df04ca24ea11dc9530476252a15dc1cb12b108ee27d91b90399060e0c19077112622542fc922712b20aec4bd97b504750aee9cf88f6847723ec9368978830715a405d819509f64d1c0c1423392a613ec0ba90772886224c2fc894b039b02dc15c839b0399060e05b82b90736487417297d10305073690e81cd05c907ce05b8d9c839b060c87383c68397254c8d4895d09f605d42b494432b92252a0e2d443129506ce08281951c4103060ca80c0834f325c0ec41a585b238320bac0bb121d04de5f08c56826b16ac4b840f981f206ca076d3d711ea4f1a072c0fd0e16576c86f82aa817b037c140962c817701340bd408d9e960a12045cf371dbd01c65a18b850b562d42034c17d1919019e3458fd0809b) (ReplayFast.packedGroup 6 0x452419785d30bae015410e4079809206b414e80c12ba201e4062936103fe55da060c1ad050202f6aaa80c280ff01240d6829d0a2e01fc0e08551001615840d582651cad01fe02481ad00160a7403f81ad0502183caab906b042101feae8807f2c5a163464b8c2d03d5020e92b851709221544a8786c10e9e12cc31793ad084101f6bff8f3a80e300740058049053a58dc2b4804080c7007402fc00b00920a740c883ce807b01d47a1401d8206012414e80f9007a038c00e403d86fa0074024829d01de02ec01e81ad0e1e1c2c0ca95c7278e0aac1e2836706a609ec79c96651dea58b430b9360807b02ec00e837d009200f4af1819501de144c30993c7053a3644b16837d2bc61a2405d83b1129240547e48001207e050c10582f11ede3cfc6de85d51c1500f600e803d235202ec4ae876302be56f4b898643123900f600e80bb004e46a44ae402786ee243a00ec049053a03e4024829d05be017c01e80b700920a740138195078a0e44060808307062dec20d801d137d009e02f8049007a018c0138083009200f402f806301fe009c1c881ad016e0a74038810f00fa03f40b982990daa0d9c13e86412bde268a03ec38f00f901c6024803d035a336414e80710946145407e817303661c4c843807502825454b4f840280e3012401e81ad053a03c403e858d0179009e1c880ef004e03f40d98071169a2aecbad8a9a81ff00f402480b72d2103c60f580df00fa020e5ea82fd183501f64a9887b16f501c69ab892280c700f4ab4804880bf00f402480b7042900f6081803d00be010200ed3b311da223c913883f0039017e01e80bb00c6017c5c8831114e5017e05d805f14bd018e031897b251a25da031c0bb0b5603fa02fd15b00e201f201ec0f100c61de4024829d06fa3b2c1cf836b007a0654a8e950d2fbe5c3c0d482372216042c09081b1035e017c04187b30cfa049485f849d271e52ea092c51107d6132a090c21f043a5f54a7582848217254c09983251efa2e2c50182a725bd00f6024829d06fa0e7c765836b00c600f44a98b3b2bfe2dda031c049053a03bc05d837d1d9603c41cf836b032a00f628a84a30ef2159401e81b1035e042c090812502c65ecc03a811d044a018c0c184f68217145425181930216181c09241938aca058cbd983ef03071cdc92d82370ab504961ba82370aca496c3d981250bba176c2688224824b0dd41b982e321560b14bd9811d2cf904862b2969f0c3213d4119410b86ea08dc1b985650b32496c16283ef2f6500f628a803c8207012414e82de81f30df4a3940498092249207bc7570d0a079469f40f186fa5be2024c37d009203c41cd91650ad203e402480f10ad23cc40c89165073608ec02082b901ee487408188432aaa069c14d40f98a321cd43ae8393008103c67988049031e03e48d480f081f33cc4024818f01f203c6078895a81f33cc402480f9054206448d384e10e76042c4a58111066a256c4ab89590bd6495481689530aa20dc2085c9e713ea0e244f989f10bd640b48a8931c81f358dc4ad818f01e3252c487915b12b901260248077809a2552024c0491e62065403b80f11db60e6c0c9804081e301dc0248b7901c746a41c0407780923cc40ca852101de01dc08f839b03e60ada03bcf3100920654077870f0a4201dc1e081b52f7a567c0014077986a04941a74049809201dc0268b7680ef01247988e95009a062c4f7404980ee2ddc798810b0782012411d82a101c601dc0ca811f0082336415c9429108603c407b8103063e4a1406f814312a60a6c39086d5262a16fc26c84270bde17ac60140e380923cc40858195191e5b3cac9800280ef3cc40ca804901de038c08582a101f229b41cd8077170103e61cd80ef01ee227c44a888f024203e455b8abd24de2a02090c39b01de03dc03b8b850e462d041a18ee316f9042ea2f804881f30afc53740e38a2a128c15d404980923cc407c83c10216038c1c183850399042e07c82a10092094c0c18a610a0a04841a1810a8307552419b812114d503e602482e100920f1c1c882531e62065407785150946227c2828895111e060c07c8b5114c256ec5a741839f820cdc4a540ff81fe29b2085c10b16650486282810b030503e619b92e719da07b4b3c8f6c80933cc40ca839f0ef25aac4aa80ef009206d4bde40498a2a128c1cf96f90ef2159409080f901fa1c4c02486851a7e06dcaec82eb046e0dcc88a925b11bd0486b7c839f06d61454090803c872b078c6a94393a3c6514c90e438f81be07aa1c6cf57205a07ec6b84389866e27ca1c3d15b13650e165bd839914d10e0e5ec8a8908362f5a1c0cb4914d205649118b7a86f7002c1e7407d9836308403e8bbc836b06d407c812086ef0e644a5436b86fa0e7c3bc808c86a759bc14d434f9f9200047b781e103da3d34aba903e869702ec02041c1836e003c005850f0aa207021a4c46d08de0fc48b343479ada4b7c489431981de255218bc65904b21c6c161836e81cf039c561417186320c5cbb58170867b234c4aa433986fa487c591879486630fb41f88496864b254c08293fa86330c5c6a981e11ab50c5e6b0976b1e5d075e92d938683ab075c0ea8595002a0b1a188c1590ec6488c599928716990bf68ad8aac85c329a419e8b7a821701f408542bfa51a297a129ca6d01fe2e020e7d59f184d060e44f8895111e))))) (q (q (q (ReplayFast.packedGroup 6 0x37cb42906f0c161b0423a8f2481e30e6c074802d054600bc00e943901e2047c75c877f2a3e02d40b3835d185e252207fc39b01d205fc01640fd84923e0a074c01d0ad202d407e819501d103f600e80b501e603f41e1811481fb007428a816b073602d43bf83c701ce059c1ae86350636436433140f3803a02d4074c0ad1b4100b6026802c819f4a7403e85390a76033c26287ab1ec241c406c86da819f5984175981f29520de2062c6830c7d01f694e8d0680df0074154402dae5e00b401780c300de007403e8a5b057e2972061c5691e4501be0178569005a065400e839b1df201bc28880c51dda0f344a480c31d464a7410482952f72542c07440c58ad2065400e816b1d463bb4061883511f225bc4b58ee1124d030e16c82d701e501be2b481951df2030c776894905b20b6c1678ea31c423b7c06c8f60805b5cbc00e81b900de145408f802f0efe00742b4839b1d7200b494e9633094e070c2db816b01024ea2016c06f0ad20314040948f005a0f0c001402d80de0314040811f0efe0e6c75c801d005a00bc113860f0e2e042c06786e11611031600e802d005e2afc06282a9003a36940a180cf113e224c44a91c5111e03f4663893c81fb040c8bf96d9165d033e59881771659031600e82a9038901be017877f023e0074062839b1d7214542b4929d2c66129cb27806e818b0074016839b01ba15a4017877f019e145407e80ff0786000c03d8075028600640a780c50472545a062c569029e14dca8b8941093a44bc1a48e7d018903fe28a802d005e1dfc2b480cf003a03f408f839b00e6037475c80ff0216043466d822721965ae4037410d8a2a15a466584c51282127458d90cb305d042e7af903702060b5c99c8893113e2c4a081cb1902ee2c7a07fc5692a3e1c5c2df806f816a127403740fd87360c049f281c507923a8c10d820f1e060c6c75985a306ba0a3476240f99ebe41947bb8fab0b460a32067c515023e128c00e862102d62afc5608f57205a34841c681e318f63dd2016c515003a06e401680cf2dca0204a47877f003a15a400183c30cc202d40c3929d20de16dc9d440f3a672224c44f89ad22fe238c3f893dd123d033e2b4801d016a234c24e80ad1be9030e0618763135a033c44f402d805e1dfc1cd811f1d7200740dc802d2c66547c15480f1816a039a074d251064500b63bf8515003a055c33080b501ca039c1e19041005a3d32073c187078d03967518f0704a23682069c30f016a059a067c893238a21bc4d440c3a38e466c281898c80f30baca8f835a805f01e409c802f011b007449d402f8e6a01e48b886d52f825cbc03f808d019e00bc4e3408da8fa1d8c8bf88e3241e12fc17791c680ff0e6c39a91712f8200742898ebd272e364408f88b1064603a40ec8d03194236dc1ae8cb880f3013403c407d82b22c248c789dc80f33b6c487895701a600740bb8b1680e3110c80f405f9c5a567c6d24045839e34fa017d3271501009e013895c803b007402f8f3107165cec3b9807d025a01e42a98519269a60040c78d79243e041432c86510daa1bd4038873528ee0e6c3ae829d04b209ac138808d005e08a41b780452ce101c602f801d2e76254c3b98f31071601c41e08d6d1222244c195834680fb0074199807980be0074b9d831880bf256400e838b00be01e42a994810ac249d4180839b303a072c6bc94770672190412c826b2cfe0a1c14e86d5062e0dbc11d850f11ae42043268475066242bc086831300fa01fc0738ad10e4649f41a2913a80ff0d34811804880fb1b544f889c90bd61a8c45c888f2db2279203cc955009a3cc402f819512aa0e6c00e838b0ee6047c07784a30aaa145416f829d0f3259fc12c832306ea15044424063817625d202fc06300be3cc40c7890e80ef02ec4cf405f9e62017c03b819480c7252c4ac805f00c60074798940b0aa6487c36a88f720f623249b7895c80bf3cc40c5890f003a5204031805e80e30f1c12c855a80c75ed400e405f929625544ac952912b901562898ebc80933db46ad81fb1e210076024829d003a03fc05b805500be03c403180c328ca5f0436a895313ea35b4537405f80be015402480ff035a0a74078851900f9017e024829d00c6015402480ff035a0a7467a80e501de00745bc405580920a7416f805f01e6012407f81ad016e0a7402a9637021e01e403f850f0aa201c400690951de9017e02f80f381e6012414e80f881e7012407f80fd01e60e6c15c82e5243a08c4b2240ff803a2d040788049053a03fc00e8a6f01e2012414e837b0322002c1e38391003a5d144fa40ff8016063c1e540f180920a7416f8049053a03c407cc37d01f206541e740f181e2007407e8b790092007407780ff061204da07fc61727ae020483e875709ea12f49d740fd803a2de400e80f1026e14145c040f184420122061c00b031e3c4a00ec103003901c646b8551035a002c14e925703561ac48a4406383220dea00ec01d00920a74031837b0a32064403881ad00fb038c223851901c658b430b800b00fa030a071c6052e35031634190c5092e2d0c15a905a818758b4306821081830b1c05ec72f0eb1020e38e875c80c700740058049053a58dc2b0806300e206b402a963d021e01e403f84a30aa2235c247807d174e09ea03fc0bd03d501e630a808280ab01240d6829d00fe01e428785510382) (ReplayFast.packedGroup 6 0x2dc0058d410e6a1cbc8368c2f038a428c0b9855d205a3d1c0b081f9038101160ef8044813f0214289814f00360a5c13a826304de09e411e80b700161d5c05c80070eba12f42768735244a41b40cf81c502c2073c0e04085829e006c14b827504de02dcb29965f185e41b49358085013e53a2042c1932cb240dc04286e10379064e61782c1032602dc0e785cb044e336c3928958839f07d41018f56839b2b4c2988af0837306e467641cb8332055c776414f918e053a0e2cf2f1f820b2c7db41c182ae3d1c7ca8de5203e024c115912b2981055e0cc808a829f594c05b815720da16c400d829704ea098c1379665214a07041bc853b0a820584617951f2e2e1d443a9814f01f6071488a83ef0c39053e00d800b032e053a0e2c5410a8e03ec88a811d11be0a220e0c0b702ae41b400d829704ea0d640e0419f816e05e40cf9716838302dc617951f2e2e1d4c25d855d036f33b465082cb19a9055e0db8156837706e42a78d2f05b2327a0dccca105b234c20dbc01b00165ba40d98198836b3d5416c905c836702dc1a541939e5e3f0416c8fe282af006c14b8275016e02540ab9716812b3bb404a8ea282af02dc005965f0ea605cc0a7c01b052e09d463e8eed1d461574165835f1dbd0536290875a8257342c0ab8192816b3724095814f05b60b64836814d016a38920d8c0ef017d06be1e1801d026624ea0abc2db05aa055a0c9cd0f1af9053683682c71c76390400882d92c9e388a024c049204607bc1ca40e59b224ffa05ac2411aed01460a68f4c8037039405a8051003a24ec1e68357003505fe16a8eea81cb02d4028819301ca007449d83bd035e439c1ae8e35063605fc0d8832b015a364a0d8c0e5035e02dc71a837f003a5ee414a80b500a24a74005893b06a257a4056833d093a36620d7c051003a24ec00d80b4835b06b40d782cd047e38da0d7cd0d1b7106b6219824304920b346e341ab87be06a416681a6834b06940d58feb05aa40c20d5c1a505b60b3480541a99f6237641208f88816b0144a138f0680a3064c0729427016e007405a8c952066014474494c70fce41a42c882cf201a41b493580050081014605b801d12760b6c1669069201a32c41ae80511bf502d61bf801d0016044c1e183bf032624ec002817f035a02d40d581a8835b007449d8249049e06ec7c141ab9ba637bc12183031b8a0d746ee41a99bca093c7e041a7886638fa0d2ce871cb20b3c7334193a84e02dc59e8193003a02dc49d837f163a074a0c9c0e50522007405b8cb12846163c2c885b706fe2cf458e9427206641a45d5871520c1061e6e78fb1049637620c1c01d016905fe3238b4a82ef03440028aca82e712ec2ab40e5803a02d4a1380e4821b007449d810d06b505ae6418c9b048632120b1cc911926153a0afcdcf1c660b346ab41579baa3eb20a7cbbb1b8105062c582568273002c902412b8256374479641378cae24ea099cec51d4609146d0412d9d463b7c1698f08824b159c2a741219f823e541219032822b00746d5893a81cb007449d81150786039208ac01d030e24ea086c3c31189042e29091432ad9040e1418f19127503febb48ea2809b0a1c026807e81e307c426940e995d629245768af1091251a2073c00914910376130944481a71cfc067c32306aa0c82061c49b1a31019e0338fcd1faa1a347eb406780ce1a5c3488fda80cf019c7e7407fa0a21a5434d905e809b1a4c34e9056806f3104adb402f994234a4626402d8e06315a010c1a51c2d00161cd8005016e00749b485692f4e007400281b901dd0016016801d0ad202ec0178195000a35d458a4005817615a40178195004203bc251839b003a00dc1bf87730aaa1e6405a8c7d287254fc0518004806f02ec2b4802f032a0084016803705463bb45a08acf068227d201bc0bb0ad20132017c01d12760e6c0778021003a15a4017837f0ee60bd42aa87991aea51dca1c86b301a500be1cd8021005e50e4017802d0736047c07785150042128c00e816b1a9601fc01b814f02a214cc05a80ad18f636cc6f28db503c62b3a01bc569057900be016839b023e3ae407785150042007401780c3054600dc94e9633094e1314056964f01be32dca208870806f0a8c017839b006d030e077802d005e14541cd801d0a5a03cc1e1803792da007405a80ad02ce039c6d98de506ba0be41658dde80430e6c01080bb0ad200dcbd34021803a00b41bf8b15017615a401b819501de0e6c0618eed05522d0401084e109c6144c86a8eb9061e082402c8ea32a3e025616c8f0880430dfc1cd801d00425ee497580ce804331f4776837f003a3a8ca7082cb05b21eac76f809522ba0d7c25d802101c9030e05d8569006e01360ca81c4806f03bc026855506fe047c28a80c301ba00dc2b481430005037600e837f07360aa41e340d3800240547a6903f028607f473882d7124d030e077804d0aaa00743b9837f0736037428a811f09460f149f2953b018600f41079115064600641ba84ed1849030e1cd806f07890136016895a805f0e6c08f87350646007401783c3264232b4069402f8a2a047c251927327ca03ec9908c5718fa084c0be402d81de00b443a802d003a06e4061402d805e5cbc016801d128e2514946893c805b01342b4802d032a03fa016c02d01d20a8c1cd802f0efe007408f85151d7203c494e9633098a)) (q (ReplayFast.packedGroup 6 0x51c05b800705f6428c07285a3026e0884119823703c2079c400880b111a041ca8f86c303b23e0c7f0862d28b1076605b8007026e168c11b82332146079c405888d020e1c6425486a703b216bc7e541d99f960ff47e941078bca001c1078689046e1d042f985c50b8e041c0ec8cc50ac61a1a083c007016e0a4437b819b02f2214411b8565020e4f2c08241e1800e0b4c0a382fb214603942d1822104660a7417981e120990bce7cf8df101265584895951285a7051c05b800701ca168c09b8221053a2284405888d05a6171c88287412a3e1b0c3e2862d1f1a0b2c7ca42d3800e0bec8518233053a0b4c0f0c6a703c10b4e14e900f059640d20ecc007016e066c0bc85e510a208dc08393cb05a5041e08381d880ff214407285e5046e087c03f42d38e82001c34480b70be6171414886f7020901fe0a3807e83cf2284ab08dcc828f02dc00382fb02f20394428823703f2079c7b281df0bca30c49ac81070111039617d800710a208dc05b814705e60bd40ef82d302f230c408380890876359c0fa8d5e811304dc019915f0b2a4fd404480e485a70a7417e902b05a63fa217ac2f305ea0a7417f82d320c90bfe179900685fb0b2c16c900485eb0bcc17d8007044208cc14e90a305fa0b2c6eb8ff31f0e0bd404988a10d4e2004654900285fb406c6f08f8f1142024c21f880120422064353951320510bd67fd8dd7087e3fca0cdc13703360bd2083c13700c2015c113801522d222143648290802b005400684b50e32148408342f390a20a7461780070d620bec119829d214607860f082f31ffd051e17d885104660a740a381c5214607860f082cb1bba10fc7fc41e1a03e10fc6f241c5985e0a720dcc851046e071414e4147828e001c11b86b11fa63dcc00386a50d620bec1108851053a0784a65905b1f46428c0dc9047100253020a3c007046e19040a396131f99051e7ba8851046e02340f0814685f7214417cc82305390bbe005819905dd05c60b885ca800f0a74036800685eb1b24a8f42f3859640920dac1b520490816102843a85e3002c0048aec813f002c004809e85df03fc14e41318262077207ac0f500310a7605b894884ff02dca1e827b84f61d5a03fc08d0b95019e0aa829c8007000c13f8fc8809b019c026869900fd0b966ee8d8705aa37f2171ce531f6e0b547f142e1af1a224a11ed20301be3c3a0e7c23d039d02d611e80b4815708f405540e581ca24ea03ec23d00f9043e087893a827708f409d4207847a081a0fbc23d03ed0b7e11e92b4814708f405142dd847a1122089c23d02250b1611e93e8857f08f483742bd847a0bd215dc2fb12750ae6179893a8337066c49d42b7847a438a15ac23d1c550ace11e8db6855308f46bd42a7847a5512152c23d1c610a8611e8cb6853f08f4658429d847a30a214dc23d1a250a6611e8d10852f08f467841a3847a068a145c23d05150a469ff893a851b08f491a4289847a607a142c23d1b1d0a0e11e82fe850308f417c427f847a57aa13ec23d253909ee11e97b884f308f49cb4277847a508a13ad78f127509ce11e942a84e308f4a62426f847a593a136c23d21a109ae11e866484cf08f49774265847a54fa131c23d298d098611e912e84b708f48ae4259847a435a12bc23d21c9095611e90ee84a708f4838423f84d624ea0e1c23d038508de137893a846b099c49d423384f224ea118c273127508ae130893a845309b449d422184c624ea10ac25b1275084e12a893a837f08f40df4211847a0a92107c64f1275082614f893a83ff08f433041f3847a198a0f8c27f127507be32a893a83d708f414b41e3846a24ea0e7c1c3058e00d4434401d803a60a449d40b3803a0dfc05985c1189237b40e0c01d015a24ea0dec01d016617040df800f037a154c8718d78837b0dfc00e80b30b8256a400040b3816600748698d730b7a06fc01f84c7001e09dc1bf893b12a6438c0de40b3803a434c6b985bd037e00fc263837f0ee6254c0598e1907825562059c01d1ae616f405941bd9a4e392402782411c7a12ac7cb41bb817624c204cc0992f9106e6453849e82475a94b8182470245067e00e89991275064e8368cca829f0ca41a18bc481f30b24020409f88fa2f8c5f3847f17e1001e042809f000e006c14b8275016e0aca042c09f0b72021400d829704ea09bc37b80f90c5e16642e885dd1a7e051e10f85ca81f3001c00d829704ea38bc8aa800b0036001c14b827503660664a7040e9893a0cf473e4021804203a416b8d2281d33bac16e8e92813f001c00d829704ea332a010c0211c3d0216003801b052e09d405b8ccb1046020e2dc9728800f006c14b827504de02dc00580df029e021408280070a42051c0a2851f0e32089c6d28c2f08f60d548bb800901d1001e042814f00360a5c13a8263016e027c07c8007010503e614b823d016e1c6461786cf20da0c0418a80f900122fb205cd06d185d027e00d829704ea053c042809f016e0414137875d0e3230bc1af836101b2042401982271b4a11ec05c859520da047c06985dd22d2596429a8543037502e600d829704ea021405b814f0eba1c6461783552ca609d413780b70eba1c6461780d9021200cc11381051a2e41b408f8e38813f02dc276875d0e3206e2042c14f010a144c04f84ed0eb9027e04f80850a26053c00d829704ea098c1378279047a) (q (ReplayFast.packedGroup 6 0x5e614e835d185d03ce079808c82b70aac4be8948828311d40a08471067904a62de803f037d049e0ff86331e3a16e43df405180a2371203cc63500f1043e2908d9081871ddc061410d8412043a081c10d0205044e14180068217083c15d407f86b607c203cc181011901860f6840e80ab429421a8598809b16f44cc404382f204a200ac263051200d40268015008606e469d404384c602dc026807300c24b54b8f85970512003c14f829d0086068c02a4043802a01cc05b80612e3e165c96a80470e82013414281df04fa0a7c14e82630d12184c05581ab1cea39fc13086f11bfd005603980b700c25c7c2cb92d5009a010c144800f053e0a741668015034606040d44015850a02dc13e804d008e01cc03092d52e3e0a7402182cd00f204bc3a081df0d12184c0559001002a3fd203cc07900c301cc0f5801b008e02dc13181b90a2601340218289006a003c14f8285053a184c1128ebd04aa01840d5407980e60134144803525aa06e46b14061841a09ac08586bb00c22d2c19589f080e7013405b829f053a098c3c7807300f209cc0d5407986fe011c381878f009a0a2401a80b7053e0a1414e826306ba01fc0d3820d021600243e04073808e1e443c5878f009a010c05b829f050a098c039825506be01fc39a8571041a1d72039c29d035601cc1b1854f19a20b346334073999e0b346324047809a02dc14f828904c6011c17596610502003c14e8055830206aa023c04d008602dc14f829d0016098c36a878f00aa06ac093804706fe00240118bf303b22a4c15e81592a962faa02ac7910f161e3c0268289001e0a1405b800b04c61704366825506be0d5486382990fde138c86a857100e608342cc8431038e05b4b4c404d80860a2405b829f050a0a7400582630b8219040ea81ad00f21b3412a835f06c208340e8859900aa07ac0898791218e128c14c87ef0099044e02a85c10c82010c131829d016e0a7c0ea81ad0d9a01e4142825503a21664106828906c20c541af803504fa002c0f5879126fe1d7426d804d89ba15c46ac84310d76124c026815a80ab07542e086410086098c14e80b7053e06b412a828500160dfc00282eb2e52015408941278512003c1ae80b706ae598c0c082992a09011e144800f06ba0a1414e8263024e08341358061008d049e1ae804306ae0a7419f832d016e002c18d837f031a06d415e8a8315ae2f0203cc641008602dc14f829d04c617040d686cd04aa0d5486a807f00f20a64863407f816e098c36685c1051200441aa825521aa073c1428035044a1d443098617019e13a4279812700fe027e00d81ea80ff02dc1bf829900fe027a0ecc0bb17e507561ae8043016e0a7c131829d03b2093c0ea41d984ce0a720eacddd059a361a0e6cdc5048637ea021c0b7053e06e402141c78d820bdc35d41b9838e0a2401a800d03720a120e3c78f03fd06e63c780b705020a0c05582072bca5c5c02a81dc836b02ec5e1419b817625fa0bcc2c9060e07320a3c00b028d019e1b1806682df1e4c2aa82b480af3f7402b413582f20a74005808d026a02ec890819b251a227c370816f17922fbc50f88932672037c186419b811a2d7209ad26b026905e61808135853a023409a8b5c82e305648c7829c826f00245798a4915c2456c57a4131afc207940a841079e7e0bb4bf140e18012556a06dcc7118ea0b2c63940cd811a05ea00cc007016e04143d5882f06ba036425d82b90031022e0458eec8187159431b93b8813f0a74044c0090f823882041c00b011a066203fc00b032e047c27b8563013e030a030c06100fe3eec7d882cd1c9901fe03f8083059a393c3458e4a81073ee43458fbc80ff3ecc3458fae80c3018434786991d02400c166902880c3409c03082cd1cfe1a4c7424061a0021a4c804405f8a4202dc9e78d91026100561ff83e8800f002c04680cd0332005403f80b700c23cfc06d8007026e54843a086cd0522020c289817900be1a2442882331b423c0c7518c7d061645a47594045808a172a030c0cd016e001c0308137002a01fca9086cd0522020c289819b02f2017c42882370016023483980890b96065c7144089823e0c8c03980e10b9501fe003806100fe017c00a8851046e041c0a681710586047c0444171816e41b42ca962c829b332c14e4107811a002c066819710a2034e04a829c819b018400381ef016e31841a5408980e60a4203fc00703de018463081b3016e001c0f7806118c2017c00a813710a208dc04685cb1a7e075418a800916c20a7400580cd16be4a347148b5d029a065a030c3550029017e4288007002a017c148808d046e1ac414e86cd036a0b0c6b485cb0c2a002c00481c680bf001c00a81ef026e214411b829d016e02342ca85d70c0217f42ff8717199641b406994af02e1015e6d382cf1b6100560038015020e08cc428807f0d4e0bec0e290a31b663d5421f8f50802b08dc4288007026e01fc02f81b905f607bc107829d016e077c00a820500c2015c0448c2e80c335441018d4e802b077c05b8c812b3656cc252806122463c2c00a80e0820f06e403f80070d1208844288233020d051e0a1819c820f3c846d9955d1eb9017e02f810681cb496cb9f405f811a08dc42882fb028e04f40728143043a017c2e54147811a002c0ce410790a201fc75140e5800e0c840698739052101fe42881c500fe) (ReplayFast.packedGroup 6 0x1cc03f830f1de9038605b8d17211603340398ef481ab0ba4a69403d80f2145401e40a7814e035470f82cd1db9035616782db1c2902ee17880e7001205c44e740a79da605fc70b40a583021eac15e8ce2806f0a7461f835d006d02760b2809d0a9e029c091408f80da0122032c00b00120192024c08f00920a7404680b700160d2c0cc80948093002c046808f014a0a7405b85b322a64dcc365871927ea4f7c8768717097612d407280492546072a03cc0fb01e9012614e81b709520294003808d016e002c0248a0d0412024c070800720d63e9a024c0a5011a0a7405b800b07ee185403c81db01aa01246b4841304be02ea072c08f016e16cc87680a50e3212a49fa915327ee453c1fb81df01aa0a7405b800b011a03861a5815681ab3d1c2d7901e811f029405b829d0aca1de4935919d0192023c61785b322a61c64b3093df27ee1c5c25d84b503ae03949c6910f06b2591c1f5924301aa116c211408f814a02dc3bc80c9000e023414e800b01c216cc9b9966127be3184072938d06ae1ab40f8808f01e7065c04540e1814a1de40e280c9816e03641aa960d0f5d029614e80a5199502ee0468209008648da052c5b3000e02dc17c90ed0f2209d201dc03b0b6e070a00fc009003d028605080c88127027405281f0811f1de42b280b70e32145417784bb063901ae6648ca68097002c5f98135011d00961188007042a0a7417281a51a16024c8fd881d0f96009402584431cc611041f38e6480970a7400381a5042a342c314823105ca024c11a80b72aea02ec02582cf1a720804070404b8882110c6bf83e71ced009614e823105ca001c0d28235016e55d4221802501e602ec16d82cd1aca3fdc100812f102201ac106804b1ecd03ce14e823105ca001c0d282151a1618a4079901d08820f9c6bf40f3812608d405b829d05aa3eb47f2881103be0382077c1a505ca093c17140bf817e33ca071c29d0016066463440c7816e0ad411440b3850e326406381cd016637b2063c24f20820a1c00a9069053a09047d4835d201a0b3c81940bf82be092c1268de30596061a05dc0bb05b60b347da40bb9ca20b3c72240b3802a0a741ae8dfd1bca0b3c6ee405b915e02cc128805a816736b46f982471b7d0286050809700fd029605290ba80cf0d5c1ae80668157148407140a389ea138416f825b02a101e603c833b067e0c9c5734079829e2bc41968ae080ef0664032c0bb15d9018ec1188c4803f007c4c3405b9e3609246d6405784361d72026d5750eb900b68d4817a803f013400f802d000a002c0ce91d900ca00240b888fc805b007c026802d06fe015c02d890701760e1a02dc04d003e015c14e811106560a74a45804c80af002c031891302e223ea016c04d017600b400f804d122a244c72d88f2805b007c026800911fa5c344b8401f809a0a7400480bb003e00b402b805b00ca25c44c2946b073208f44a9405b803e0dfc4ad4057809a002400f802d0176015c1bf892112f254a44d54057809a002400f802d017601944b89529130500b605d829d000a01944c2815928d601b44a9802d13060b8444f401f809a1dfc00f8005009f07ac066401f809a002402780bb003e0192027c08d0002608c32581d2809b1e7c05f4027821e023409d81f68027016c6218c47087a3112006c3c30339000e132823e800307040098183011a013c00180010d5218bc0f9837f1b5500060c18de5009a0234027800d016e070c00880f3000200541bf80ab077e54e4444829d0026060c01382c7000a03e2013c12b1afa0b346ed400d8002060c0098114800302340c18013009a000c07983c307820a8c059800d01561acc1dd86b50252099400082eb01d62562000c22f11ae0002006d5d9287d000e026804f01e602340ff801b03d21efc11180b325fa009c16e8057050e0eec10b937f25d2137c0e1800d001e000c0c79605018e11ca013c08d0036004c0798183004e0f046d54027809a013c04681ff03d24bf400d8013004e04e416e82a5218e0dba013c08d03fe0db40c180271bdd015e04681830026006c6d5402792aa001405d8026809b004c0798183011a01340c1801300a3059c046404f8b7a004c0c1808d02ce02342de801301e6060c026c3c300a1004e0798183011a18d4009818f038201e402781ff03e616f42d88057009a50fc075807680af0a741ae80571fba36a2026c04d0119013e1bf8013073a0f1c079837f00f23c740d097b50382004c1ce818b031e159c0c1808d2aca062427480ef009e028a077d56503d20502051c08d054606f415b955702b501e6009839d0ace18d404685b903e61e3403c95651cc2028a03cc4f928e6004a027c5550145004e04680ad0026013c2a9808d0ac2060c62580a2809f004c0058635030602340f985b90b7657b44a9804f002618d404681f30b7216ecaf680f30322555c15b40138c6a03cc0c1808d00260dfc27c83c303e616f40c6401382ee049c31a808d0b7a07cc0de80f3032a0af4a1c8079001e5cf40c181c106ce01e40538013073606546268c4b1bca37741b4878d055e04f40a295151b6a03bc182897482ef049c0798183011a067c35482a30d660f0484880ad1bee37bc6d98de503fa05da0cfc183033d049e0c18e6d033e02340ff97b503d2060cab28127015a05068b38f29028237d20d1cf471ebe1d0c7ab418d9332)))) (q (q (ReplayFast.packedGroup 6 0x7404680b702f209ec00e8179004202341ae829d0eae0a840774021811a02dc01d8756803b02dc0bc8215003a094c05281ea803b05e410a80ad02f20d7414e8e3505c90066c03800c802f419c7ef868b0d323f82009c29d19a6327c1688c6c801b02dc1a58011053a02dc0058197001a0414044400d8a2612a40058011032e0a7405b801701be00340ef804100323a8c0098efd28ba07ac00385af1e0e120c22188708033002c0088197016e3d8401f80d91dbe006413880cc80330a742f18f08801b005c05b800d05625f843ab400d801600440cb801d03d6144c14e802101e60044176800d003100860058011032e034a00ec51300220a7405b87030aaa5174a8d88110259005e0058011032e0a74a6f80110051004e25e84b92a3604b2006c011001a0a7405b80130a26041400b802104fe08d200bc0b7020a003414e943d29c1004e008800d0e6a004c3ac400d80160032009d43d0022004c03791d9053a02dc00580f31d463bb4a7080bb058207ec66b8d4c8027004c39a875d002e16cca1e926b0bfa03940f5839b04761664031835d061e08e418d82571199005e14e86b30109004e1bf84ae8023148400980110e6a4c8408f8025019a005c06781eb0bae0f0c6cd4017803a02dc00880250a42004c00b811f02624c8439a80cd019e0d740f5800100fe0accacd4025802e0044012801d00161c0c1bf835503321bba008c017002602dc00e8f3f0022592c08c835d05da00b404691f7052e0f0c028402d802e02dc00e8025001606640834027816207c2012c0b72fee0d2a00ec03d003a00b40d8401d816e005c009803d011a09e400e8521004a364437b87070b324294000804d02960f0c013404d8946023407d84bb009a0f0c1de815309de047488a8154809b0a74026823900ce096c61f404d80fe395465382a7059605aa013c0b7002e004c01e808d04f20a74c118026807b005c009800b0a42007462997e1005a06cc019c29d0016072a00ec0b7002e004c0f2802d0a4200946c8829d003a457c04882f9028600f491983bd0066034474b4033816e005c00981e50a4200946c8915f05f2050c64680b7002e004c0f282f9006659ac0a1813f053a036c0be403d816e005c00981e50a4200946c8915f05f200ccb358143027e0a742e580db00d1009e00080be803b00b402a8013016e005c0f2829d104614840128d910026457c04880b7002e0794016800b027e050c019966b004e18448d9979501ee13b4134848d02e6391c00e92332676044c050401d803a04da013c0b7006659ac0a1813f0a4200946c8801322be024400b81e5005a05d4bbc80870212014c38384bb26764294013817d01ee04dc046825b00ce430a013c0db0539009600d80170026002c290802518a65f8414e81cb27560ab40058da5001201da012c02500da009404680b7002e004c0f2829d00160be4013834b0395009e019813f002e004c05b85650e6255b42d9937302f90096009829d003608441458266802f02dc00b808d00261d5c14692d10e5e315c14e8193016e02343ab828d0389005e01280170389009605b8c570a42009400b814c804b02f48364017802e02dc62b80130a421d5cbaa80110181007e6fd86991bed005e00b81eb016e004c3ab82b10049005e0098c570a4202dc14e92d10eae4a9c3978017056202e200bc37f053a02dc0a895751bd20d74163806d002e028c10880b500d5004e290829d0026007c3ab92a702a20864665401f804e007c01e80cd016e07ac14d878f3046061201ec01f0026148414e80b7275e21a408c80cd1e7e0054411401f804e004c005803d003e313c9d7401f804e148402b8731003d00f6be585f6804f006c0098521053a02dc9ea93cb0c263af4397803d011a0dfc1e18015004e5c5c154807f194e040414b82cd058e395201ec01327961cbc27684e70a423af4076861327aa02ac0058199007a1afc026804f021a4892027c00b02161252026c0ab01da4f2c27384ed0026002c9ea8199007a148475e861303d601cc02f821e807b184c10481eb02c21e448ca878f0f16153c31b84310099004e01e805b0026013c15181eb0411013e00d805b0026013a02dc03d053a02dc62b92d10eae1cbc10b80b8802702dc00587031a2e004c06b835f021200fc019930b00b64f2c00d807b093a01d203dd30b00160cf203ac16101c5016e05587350ea256e2009c03d0f221c0c3c580c70e021e3c0559195053a002c851930b00ea085c3098013092605b403d805b02c64a7c0618355199a0b2c66e40138ac610c42a7849d002501ee985803d0016124c0b6805b3066084c062405b816e18f402d80cc80eb4c2c01e87910e0614843c580c70e021e3c05580b7232a002c3ae84e709da09742a7863d08620134249816d00da016e15f805a809b002c2a2403d809a00f4398805586fe007a01ec04d0e5e02dc39a906d09da139c05580e1028601ec03a911501ce1d44b16971f0b8212ec02a803c81cf0a743ab8219185d0386026873101c24f1c04f80e5811a007a070c04d0ea2089c13180cc809b01349e5809f019901369eb85210eb20f8c05b945d19c641ac29087590f161e3c05580b7232a1e449eb83e328ba4f2c00580e100f6013424e966b021201fc00d833d01ae036431e812501c5038605b93d70a421d641f1945d1a2e038409e806d0f1e) (q (ReplayFast.packedGroup 5 0xa7400d8113001e332c12281471d45007600680a9000a03340b3812304361acc00d8210801f0014790829d1f560b647ca400d806a02dc006881101520a540168007011a0024005819b0332032a006c0a9052a00d4016808d000a0a7400e800d1d8a051c72182db059a3eac7c6808d028e002c0ce801102920204863800f05d5003614a80a9003a082c01a802d000e02dcaba8029001a3f640108fde805b02dc1378014801b1a24105829500523d9405b95751fb217240ef800b011a001c7ef800d090a1a5c7048fd308c2126c0408116805309040664023903a20643de882503920c9c14940218b3a008431482490882437caaf83f720aa3dcc0308fd2804302dcaba8249053a077c10584431f9641247b8859d2482207440c88ad104a03c419f8292803b001405b8fc11f2a090400381f1206655d4816801d102201c200ed0330b3a1a64314820b1eda01841fb90df1f4d005e14e8d091b0d005600280b31fbe03f46e9400f8aaa4fba002c00500da003a009d4e10539003e002829d042a0d744118005011a004c007800b202e00141ab808d003202dc00e8719097a003c003822b00463e9a009c00f000a02341ae8215053a002c079400f86ba0d5c0078013016e0014046801d00321c640f18079002a08540194015a512017418d4013800a0d7410a82f8801f02dc1ab8005011a006400e87190a2a02dc002808d003a0d5c00c871909464fd410a8213009258b4022400d802e418c830868f1fb10016002800d05060072006c001000b0a741ae800d000a30ba006c02106ca0d8c1ab80b704e6004c14485c1001e09ac0c090910b2e003438b871b0f2215c403e401384e600841b2836306ae005405b80290f2200642b880130136118ca829229015d004e1ab8021005200643c8827306ca0d8c1ae80b7005e347ca82818119c60a746378013013900a60f58021803602dc1bf835d002a0f0c15182850052060401680110e32128c1b28020805b0a7405b87ab01fd00a605b837f0b1e4dcc73d801505460a141e1836506ba008614e80db01fe12ec0334015805a0084141802d002a00a40c2402d80420072014c021005a0072010c0010042005401d8029002202dc14e837f06ba0d5c1b18037017e041404f84a305ce12ec28987071b220a3a010c021005100ee0148021005b00541ae809b005900a60148047030a00a405b837f2cc20372016c29d04b6208a014c179000b02dc00e808d00420dfc1ae8357053a002c01483cd013e38d407782a1058a1aec136802d2e0a096400280ad01d62dda016c00b1ec205740ca4029803a0d7414e83c3014e02dc00e808d058a0096151801a8043) (ReplayFast.packedGroup 4 0x394c0fa80051c860034411800f06aa39cc00c83b3011e43ec74188190ebd005ec118008801b002400280b704620a542938121001208c405b8527052a0a7c0069575000a0a7416d801d0036005c1218fa4803702dc0048527052a08c414f800f053a394c00d8266803b0a740048231016e149c14a829f001a0b6c167800f1d12403400dc1eb06c205ba00bc29d001208c405b8527052a0a7c00682db059e09dc2c7858d001e001412186991c863e340f5836101aa49fc4ab4009801e0024002829d016e37146f2801b052a00d4aba8dd3005a37dc0038dfb003e00746da820b2c9637f43ab80170086050c6d0401d8c52080c2e480230459006e0048de5053a02dc6d982d70596361c6ee80d919b63682007c0050306003c0008102801f060c0468295006a00b2006c0051f5641a41218fe28013003c046800d053a0024411814701150026007806d001e0234005801d0036067400886cd028e020c00280a9000e00340f8829d016e1c5c2df80210012082404080e88043001c03890328013023414e806500120d0c025401d8036003c003800d016e004c06c911b0195006e007808d001a0a7466581470129003e00680a9000a059c0d7800d000a02a409181130152003400281670246006c00e943f001e09140d189588037003400280a90246))) (q (ReplayFast.packedGroup 3 0x8c42938058801f00246a68007306a3c1a006c0b70f5641aa004c29d016e003c004800d0032051c00b91250115005e0078019028e003414e8095002e003400780090032051c01c8007045200c4002829d016e002c00d81cb18fa05a41b084bb0126009a00dc00f001200640a3801b012e026200dc00920d6006614e800d1046006c7a38e6b0056005c0039033001208a47e0800d1e8e00147ca800f06aa006404790fb205a20740fc93308037005c003800d053a006c7ad82d71d11006e14e800d1046002400b8229001e001400d8f211e5e0d547a780190766023c87d8f571032080c3af401b8012005c114829d05ae) (q (ReplayFast.packedGroup 2 0x6641a58003001606643bc819d02360024002850b271a032427081508007001c0bd8005016e0234c138059026600940014007802200340048005304608a40038ec51d46219c7839587001d0046c118230801b608c114800d0306002c0cc80110012023c6d28227037500360c18005016e002c0ce800d0026) (ReplayFast.packedGroup 0 0x5ec04680ad304637b40038003000a02341e180010029001605b80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33965 : (runProg 6 (evenMask 217) (s33965,get4 s33965 0) p33965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h64 h72 h78 h87 h92 h93 h102 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3993 u8 8) u23 23) u72 72) u87 87)
  have u81 := (R (R (R (R Z3994 u8 8) u23 23) u72 72) u87 87)
  have u33 := (R (R (R (R Z3995 u8 8) u23 23) u72 72) u87 87)
  have u97 := (R (R (R (R Z3996 u8 8) u23 23) u72 72) u87 87)
  have u14 := (R (R (R (R (R Z4754 u8 8) u23 23) u72 72) u78 78) u87 87)
  have u38 := (R (R (R (R (R Z4818 u8 8) u23 23) u72 72) u87 87) u102 102)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s33965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7723,(R u1 Z3 1)⟩,⟨Z1006,Z4985,Z1006,Z1006⟩,⟨Z1856,Z5805,Z1856,Z1856⟩,⟨Z2661,(R Z7053 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z187,Z3713,Z187,Z187⟩,⟨Z1145,Z5246,Z1145,Z1145⟩,⟨Z2057,Z6296,Z2057,Z2057⟩,⟨(R Z2836 u87 87),Z7284,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4744 u8 8) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,Z5408,Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2983,(R Z7388 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z767,(R (R Z4864 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1550 93),(R (R Z5584 u23 23) u87 87),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2491 49),(R Z6908 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3163,Z7576,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7754 u92 92),(R u1 Z38 1)⟩,⟨Z1038,Z5024,Z1038,Z1038⟩,⟨Z1884,Z5872,Z1884,Z1884⟩,⟨Z2679,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,Z5292,Z1242,Z1242⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6348 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7305 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4782 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),Z5453,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2278 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2999,(R (R Z7422 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z894,(R (R Z4896 u8 8) u72 72),Z894,Z894⟩,⟨Z1604,Z5622,Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),Z7619,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1098,Z5056,Z1098,Z1098⟩,⟨(R u38 Z1959 38),Z6052,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2734,Z7225,Z2734,Z2734⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3843,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u93 Z1292 93),Z5324,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,Z6476,Z2203,Z2203⟩,⟨(R Z2892 u128 128),(R Z7328 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z596,(R (R Z4804 u8 8) u72 72),Z596,Z596⟩,⟨Z1427,(R (R Z5519 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u109 Z2321 109),(R Z6766 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,(R Z7448 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z933 u81 81),Z4933,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z6967,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R (R Z7845 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5223 u23 23) u87 87),Z1129,Z1129⟩,⟨Z2032,Z6206,Z2032,Z2032⟩,⟨(R Z2784 u102 102),(R Z7249 u92 92),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u14 Z460 14),Z3876,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1330 u30 30),Z5353,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2229 107),(R Z6552 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2959,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4828 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5550 u23 23) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6828 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3105,(R Z7502 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z990,Z4960,Z990,Z990⟩,⟨(R (R Z1780 u97 97) u102 102),Z5754,(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,⟨(R u113 Z2617 113),(R Z6996 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3434,(R (R Z7686 u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7727,(R u1 Z9 1)⟩,⟨Z1016,Z4989,Z1016,Z1016⟩,⟨Z1862,Z5841,Z1862,Z1862⟩,⟨Z2665,(R (R Z7117 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨Z1212,Z5253,Z1212,Z1212⟩,⟨Z2066,(R Z6310 u92 92),Z2066,Z2066⟩,⟨Z2840,(R (R Z7289 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4750 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,(R (R Z5418 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2250 43),Z6630,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2987,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z776,(R (R Z4869 u8 8) u72 72),Z776,Z776⟩,⟨Z1558,Z5592,Z1558,Z1558⟩,⟨(R u49 Z2499 49),(R Z6917 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7584,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7760 u92 92),(R u1 Z42 1)⟩,⟨Z1042,Z5040,Z1042,Z1042⟩,⟨Z1888,Z5974,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7192 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨(R (R Z1250 u72 72) u87 87),Z5301,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2155,(R Z6368 u30 30),Z2155,Z2155⟩,⟨Z2870,(R Z7309 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4787 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1415,Z5499,Z1415,Z1415⟩,⟨(R u45 Z2307 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3011 43),Z7429,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4900 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1611 93),Z5639,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2529 49),(R Z6936 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3250,(R (R Z7629 u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R (R Z7826 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1105,Z5198,Z1105,Z1105⟩,⟨(R (R u38 Z1967 38) u46 46),Z6088,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,⟨(R u38 Z2751 38),(R Z7229 u30 30),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3858,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1307,(R (R Z5331 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u43 Z2213 43),Z6502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z609,(R (R (R (R Z4813 u8 8) u23 23) u72 72) u87 87),Z609,Z609⟩,⟨Z1431,(R (R Z5527 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2325 109),(R Z6775 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R Z7457 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z4938 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5671,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6972 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3351,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R (R Z7851 u64 64) u128 128),Z161⟩,⟨Z1133,(R (R Z5230 u23 23) u87 87),Z1133,Z1133⟩,⟨Z2041,Z6222,Z2041,Z2041⟩,⟨Z2792,(R Z7255 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u14 Z472 14),Z3881,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1341,Z5362,Z1341,Z1341⟩,⟨(R u107 Z2234 107),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,(R (R Z7358 u16 16) u92 92),Z2963,Z2963⟩⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R Z4834 u8 8) u72 72),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1506 93),(R (R Z5558 u23 23) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2435,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2435,Z2435⟩,⟨(R u45 Z3117 45),(R (R Z7522 u30 30) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z994,(R (R Z4969 u23 23) u87 87),Z994,Z994⟩,⟨(R Z1807 u33 33),Z5770,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨Z2645,(R Z7005 u30 30),Z2645,Z2645⟩,⟨Z3451,(R Z7692 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7732 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1022,Z4996,Z1022,Z1022⟩,⟨Z1870,Z5859,Z1870,Z1870⟩,⟨Z2671,(R Z7175 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5271,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2092,Z6326,Z2092,Z2092⟩,⟨Z2846,(R Z7295 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4771 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1399,(R (R Z5427 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u107 Z2270 107),Z6646,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2991,(R (R Z7410 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z822,(R (R Z4875 u8 8) u72 72),Z822,Z822⟩,⟨Z1572,Z5597,Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z6921 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3203,(R Z7593 u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R Z7764 u92 92),(R u65 Z62 65)⟩,⟨(R (R Z1067 u17 17) u29 29),Z5046,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨(R u109 Z1930 109),(R Z5992 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z7200,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3800,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1275 u17 17) u29 29),Z5306,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨(R Z2178 u46 46),Z6394,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2878,(R Z7318 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z585,(R (R Z4794 u8 8) u72 72),Z585,Z585⟩,⟨Z1419,Z5507,Z1419,Z1419⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6712 u64 64) u128 128),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u107 Z3031 107),(R Z7434 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z922,Z4921,Z922,Z922⟩,⟨Z1625,Z5644,Z1625,Z1625⟩,⟨(R u113 Z2549 113),Z6944,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),Z7639,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z7833,(R u1 Z104 1)⟩,⟨Z1114,Z5207,Z1114,Z1114⟩,⟨Z2006,Z6138,Z2006,Z2006⟩,⟨Z2769,Z7236,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R (R Z5339 u23 23) u87 87),Z1315,Z1315⟩,⟨(R u43 Z2221 43),Z6520,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z4819 u8 8) u23 23) u72 72) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1437,(R (R Z5531 u23 23) u87 87),Z1437,Z1437⟩,⟨(R u109 Z2356 109),Z6788,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R (R Z7473 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z971,Z4943,Z971,Z971⟩,⟨Z1731,Z5696,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z6980,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3382,Z7675,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3677,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1137,(R (R Z5234 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2047,(R Z6236 u16 16),Z2047,Z2047⟩,⟨Z2815,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,⟨Z1351,Z5379,Z1351,Z1351⟩,⟨(R u107 Z2238 107),(R Z6574 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,(R (R Z7363 u16 16) u30 30),Z2971,Z2971⟩⟩,⟨⟨Z724,(R (R Z4839 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1514 93),(R (R Z5575 u23 23) u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2476,(R (R Z6877 u64 64) u128 128),Z2476,Z2476⟩,⟨(R u109 Z3139 109),(R (R Z7551 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z998,(R (R Z4975 u23 23) u87 87),Z998,Z998⟩,⟨(R u107 Z1827 107),Z5779,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2649,(R (R Z7021 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3456,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3517,(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1031,Z5001,Z1031,Z1031⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨Z2675,(R (R Z7179 u16 16) u30 30),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5280,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6334,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2853,(R Z7300 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4777 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,Z5439,Z1404,Z1404⟩,⟨(R u107 Z2274 107),(R (R Z6672 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2995,(R Z7414 u30 30),Z2995,Z2995⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4891 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1591,Z5614,Z1591,Z1591⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6926 u16 16),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨(R Z3208 u128 128),(R Z7601 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z5051,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z1946 38),Z6010,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2719 113),Z7216,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3828,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1281 93),Z5310,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (R Z6448 u64 64) u128 128),Z2199,Z2199⟩,⟨(R Z2887 u128 128),(R (R Z7322 u16 16) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4798 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1423,(R (R Z5515 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u109 Z2316 109),Z6753,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z927,Z4928,Z927,Z927⟩,⟨(R (R Z1650 u16 16) u64 64),Z5648,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6960,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R Z7647 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R Z7839 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1125,Z5217,Z1125,Z1125⟩,⟨Z2021,Z6178,Z2021,Z2021⟩,⟨Z2778,Z7244,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨(R u43 Z2225 43),(R (R Z6536 u30 30) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R Z7347 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R (R Z4823 u8 8) u23 23) u72 72) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1495 93),(R (R Z5546 u23 23) u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6801,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7484,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z4950,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1772,Z5701,Z1772,Z1772⟩,⟨(R u113 Z2612 113),Z6988,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3417,(R (R Z7681 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3707,Z177,Z177⟩,⟨Z1141,Z5242,Z1141,Z1141⟩,⟨(R u38 Z2051 38),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2821,(R (R Z7277 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z499,(R (R Z4738 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1355 u92 92),Z5399,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,(R Z6586 u30 30),Z2242,Z2242⟩,⟨Z2976,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4847 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1518 93),(R (R Z5579 u23 23) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2484 u128 128),Z6904,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7567,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1002,Z4979,Z1002,Z1002⟩,⟨Z1840,Z5786,Z1840,Z1840⟩,⟨Z2653,Z7032,Z2653,Z2653⟩,⟨Z3463,(R (R Z7717 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7724,(R u1 Z4 1)⟩,⟨Z1007,Z4986,Z1007,Z1007⟩,⟨Z1858,Z5807,Z1858,Z1858⟩,⟨Z2662,(R Z7054 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z188 u72 72),Z3715,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,Z5248,Z1146,Z1146⟩,⟨(R u38 Z2060 38),Z6300,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2837 u87 87),(R (R Z7286 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4746 u8 8) u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1361,Z5409,Z1361,Z1361⟩,⟨(R u43 Z2247 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2984,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z772,(R (R Z4865 u8 8) u72 72),Z772,Z772⟩,⟨(R u93 Z1552 93),(R (R Z5585 u23 23) u87 87),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2492 49),Z6913,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R Z7757 u92 92),(R u1 Z39 1)⟩,⟨(R Z1039 u92 92),Z5025,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1885,Z5962,Z1885,Z1885⟩,⟨Z2680,Z7189,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1245,Z5296,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6356,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4783 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),Z5477,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2294,Z6690,Z2294,Z2294⟩,⟨(R u43 Z3005 43),Z7423,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4897 u8 8) u72 72),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1605,Z5624,Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z6933,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1099,(R (R Z5194 u23 23) u87 87),Z1099,Z1099⟩,⟨(R u38 Z1962 38),Z6074,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u38 Z2748 38),(R (R Z7226 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z341,Z3847,Z341,Z341⟩,⟨(R u93 Z1293 93),(R (R Z5327 u23 23) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z6478,Z2204,Z2204⟩,⟨Z2893,(R Z7330 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z602,(R (R Z4809 u8 8) u72 72),Z602,Z602⟩,⟨Z1428,(R (R Z5520 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u109 Z2322 109),(R Z6767 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R Z7449 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z934 u81 81),Z4934,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1665,Z5667,Z1665,Z1665⟩,⟨(R u113 Z2558 113),Z6969,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,(R Z7653 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R Z7847 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1130,(R (R Z5225 u23 23) u87 87),Z1130,Z1130⟩,⟨Z2034,Z6214,Z2034,Z2034⟩,⟨(R Z2785 u102 102),(R Z7250 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u14 Z465 14),Z3878,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1333 u30 30),Z5357,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2230 107),(R Z6554 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R (R Z7354 u16 16) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4829 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1500 93),(R (R Z5554 u23 23) u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6835,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),Z7507,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z991,Z4965,Z991,Z991⟩,⟨(R Z1781 u97 97),Z5756,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2626,(R Z6997 u92 92),Z2626,Z2626⟩,⟨Z3436,(R (R Z7687 u64 64) u128 128),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3496,Z7728,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1018,Z4990,Z1018,Z1018⟩,⟨Z1863,Z5843,Z1863,Z1863⟩,⟨Z2667,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z192 u72 72),Z3733,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1214,Z5255,Z1214,Z1214⟩,⟨Z2080,(R Z6312 u92 92),Z2080,Z2080⟩,⟨Z2841,(R (R Z7292 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4768 u8 8) u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1384,(R (R Z5419 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u43 Z2251 43),Z6634,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2988,Z7399,Z2988,Z2988⟩⟩,⟨⟨Z809,(R (R Z4872 u8 8) u72 72),Z809,Z809⟩,⟨Z1560,Z5593,Z1560,Z1560⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6918 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3191,Z7586,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R Z7761 u92 92),(R u1 Z43 1)⟩,⟨(R (R (R Z1063 u17 17) u23 23) u29 29),Z5041,(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,⟨Z1889,Z5984,Z1889,Z1889⟩,⟨(R u49 Z2692 49),(R Z7193 u30 30),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3794,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5302,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2175,Z6370,Z2175,Z2175⟩,⟨Z2872,(R (R Z7310 u16 16) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z559,(R (R Z4789 u8 8) u72 72),Z559,Z559⟩,⟨Z1416,Z5502,Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z6702,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3016 43),Z7430,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4901 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1614 93),Z5640,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2530 49),(R Z6937 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3255,(R (R Z7632 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R (R Z7829 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1107,Z5202,Z1107,Z1107⟩,⟨(R (R u38 Z1968 38) u46 46),(R (R Z6098 u64 64) u128 128),(R (R u38 Z1968 38) u46 46),(R (R u38 Z1968 38) u46 46)⟩,⟨(R u38 Z2754 38),Z7233,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3859,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1309,(R (R Z5335 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u43 Z2214 43),Z6506,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R Z7338 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R (R Z4814 u8 8) u23 23) u72 72) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1432,(R (R Z5528 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u109 Z2326 109),(R Z6777 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R Z7459 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z4939,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1675 u128 128),Z5675,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2588 49),(R Z6973 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3353,(R (R Z7672 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3671,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1134,(R (R Z5231 u23 23) u87 87),Z1134,Z1134⟩,⟨Z2043,Z6226,Z2043,Z2043⟩,⟨Z2795,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1342,Z5373,Z1342,Z1342⟩,⟨(R u107 Z2235 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R Z7360 u16 16) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R Z4835 u8 8) u72 72),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1507 93),(R (R Z5572 u23 23) u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u45 Z3119 45),(R Z7526 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z995,(R (R Z4970 u23 23) u87 87),Z995,Z995⟩,⟨(R u107 Z1815 107),Z5776,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R Z7007 u30 30),Z2646,Z2646⟩,⟨Z3452,(R Z7693 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R (R Z7739 u30 30) u92 92),(R u65 Z24 65)⟩,⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z1873,Z5862,Z1873,Z1873⟩,⟨Z2672,(R Z7176 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1223 u23 23),Z5274,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2096 u102 102),Z6328,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2847,(R (R Z7297 u16 16) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4772 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1400,(R (R Z5428 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u107 Z2271 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2992,Z7411,Z2992,Z2992⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4884 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1578,Z5611,Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3205 u128 128),(R Z7595 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z63 65)⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),Z5047,(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨(R u109 Z1931 109),(R Z5994 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3818,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1276 u17 17) u29 29),Z5307,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨Z2195,(R (R Z6398 u64 64) u128 128),Z2195,Z2195⟩,⟨Z2879,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4795 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1420,(R (R Z5509 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u109 Z2313 109),(R Z6715 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),Z7438,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z923,(R (R Z4923 u23 23) u87 87),Z923,Z923⟩,⟨Z1630,Z5645,Z1630,Z1630⟩,⟨(R u113 Z2550 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3262 u128 128),Z7640,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7834,(R u65 Z115 65)⟩,⟨Z1122,(R (R Z5208 u23 23) u87 87),Z1122,Z1122⟩,⟨Z2017,Z6154,Z2017,Z2017⟩,⟨Z2771,(R (R Z7237 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,⟨Z1316,Z5342,Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z7343 u16 16) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R (R Z4820 u8 8) u23 23) u72 72) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1438,(R (R Z5542 u23 23) u87 87),Z1438,Z1438⟩,⟨(R u109 Z2358 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3092,Z7475,Z3092,Z3092⟩⟩,⟨⟨Z982,Z4946,Z982,Z982⟩,⟨(R u38 Z1742 38),Z5697,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2603 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3388,(R (R Z7677 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3680,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1138,Z5235,Z1138,Z1138⟩,⟨Z2048,(R Z6252 u16 16),Z2048,Z2048⟩,⟨Z2816,(R (R Z7271 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z488,(R (R Z4734 u8 8) u72 72),Z488,Z488⟩,⟨Z1352,Z5380,Z1352,Z1352⟩,⟨(R u107 Z2239 107),(R Z6578 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2972,(R (R Z7365 u16 16) u30 30),Z2972,Z2972⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4840 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1515 93),(R (R Z5576 u23 23) u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2479,(R (R Z6883 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7556 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z999,(R (R Z4976 u23 23) u87 87),Z999,Z999⟩,⟨(R u107 Z1828 107),Z5780,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,Z7023,Z2650,Z2650⟩,⟨Z3458,Z7713,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,(R Z7749 u92 92),Z35⟩,⟨Z1034,Z5015,Z1034,Z1034⟩,⟨Z1880,Z5867,Z1880,Z1880⟩,⟨Z2676,(R Z7181 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1227 u8 8),Z5282,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2100 u72 72),Z6336,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2856,(R Z7301 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4779 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),Z5440,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2275 107),Z6674,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2996,Z7417,Z2996,Z2996⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4892 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u93 Z1599 93),Z5615,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2522,(R Z6927 u16 16),Z2522,Z2522⟩,⟨Z3209,(R Z7603 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5052,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u38 Z1953 38),Z6012,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u113 Z2720 113),(R Z7217 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1284,Z5311,Z1284,Z1284⟩,⟨Z2200,Z6452,Z2200,Z2200⟩,⟨(R Z2888 u128 128),(R (R Z7323 u16 16) u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4799 u8 8) u23 23) u72 72) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,(R (R Z5516 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u109 Z2317 109),Z6760,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),(R (R Z7444 u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z930 u81 81),Z4930,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5649,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6961 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3321,(R Z7648 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R (R Z7841 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1126,Z5219,Z1126,Z1126⟩,⟨Z2025,(R Z6194 u92 92),Z2025,Z2025⟩,⟨(R Z2781 u102 102),Z7246,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5348,Z1323,Z1323⟩,⟨(R u107 Z2226 107),(R Z6542 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2950,(R Z7349 u16 16),Z2950,Z2950⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R (R Z4824 u8 8) u23 23) u72 72) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1496 93),(R (R Z5547 u23 23) u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6805 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3102 u92 92),(R (R Z7485 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z986 u81 81),Z4951,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1777,Z5705,Z1777,Z1777⟩,⟨(R u113 Z2613 113),Z6990,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3418,Z7682,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,⟨Z1142,Z5243,Z1142,Z1142⟩,⟨(R u38 Z2052 38),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2827,Z7281,Z2827,Z2827⟩⟩,⟨⟨Z500,(R (R Z4739 u8 8) u72 72),Z500,Z500⟩,⟨(R Z1356 u92 92),Z5403,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6590 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R Z7379 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z752,(R (R Z4848 u8 8) u72 72),Z752,Z752⟩,⟨(R u93 Z1546 93),(R (R Z5580 u23 23) u87 87),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2485 u128 128),Z6905,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7568 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1003,Z4981,Z1003,Z1003⟩,⟨Z1847,Z5797,Z1847,Z1847⟩,⟨Z2654,(R (R Z7033 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3464,Z7718,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7725,(R u1 Z5 1)⟩,⟨Z1008,Z4987,Z1008,Z1008⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨Z2663,(R Z7055 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1147,Z5249,Z1147,Z1147⟩,⟨(R u38 Z2061 38),Z6304,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R Z2838 u87 87),Z7287,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4747 u8 8) u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,Z5410,Z1362,Z1362⟩,⟨(R u43 Z2248 43),Z6622,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2985,(R Z7393 u16 16),Z2985,Z2985⟩⟩,⟨⟨Z773,(R (R Z4866 u8 8) u72 72),Z773,Z773⟩,⟨(R u93 Z1554 93),(R (R Z5586 u23 23) u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2495 49),Z6915,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7578 u92 92),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u1 Z40 1)⟩,⟨(R Z1040 u92 92),Z5027,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1886,Z5970,Z1886,Z1886⟩,⟨Z2681,Z7190,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5299,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R Z7307 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z4785 u8 8) u23 23) u72 72) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,Z5478,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6694,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u43 Z3007 43),(R Z7424 u92 92),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z4898 u8 8) u72 72),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1608,Z5632,Z1608,Z1608⟩,⟨(R u49 Z2527 49),Z6934,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3582,(R (R (R Z7796 u30 30) u64 64) u128 128),Z87⟩,⟨Z1101,Z5195,Z1101,Z1101⟩,⟨(R (R u38 Z1964 38) u46 46),Z6078,(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,⟨Z2749,Z7227,Z2749,Z2749⟩⟩,⟨⟨Z344,Z3848,Z344,Z344⟩,⟨(R u93 Z1299 93),(R (R Z5328 u23 23) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,Z6484,Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z604,(R (R Z4810 u8 8) u72 72),Z604,Z604⟩,⟨Z1429,(R (R Z5522 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u109 Z2323 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3072,(R Z7451 u92 92),Z3072,Z3072⟩⟩,⟨⟨Z936,Z4935,Z936,Z936⟩,⟨(R Z1672 u92 92),Z5669,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2575,(R (R Z6970 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3328,(R Z7656 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3653,(R (R Z7848 u64 64) u128 128),Z139⟩,⟨Z1131,(R (R Z5226 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2035,Z6218,Z2035,Z2035⟩,⟨(R Z2786 u102 102),(R Z7251 u92 92),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u14 Z470 14),Z3879,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1338,Z5358,Z1338,Z1338⟩,⟨(R u107 Z2232 107),(R Z6556 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2961,(R (R Z7356 u16 16) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4831 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1501 93),(R (R Z5555 u23 23) u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6837,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3111 45),(R (R Z7511 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z992,(R (R Z4966 u23 23) u87 87),Z992,Z992⟩,⟨(R (R Z1782 u97 97) u102 102),Z5757,(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,⟨Z2628,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2628,Z2628⟩,⟨Z3437,(R Z7690 u92 92),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z7729 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1019,Z4992,Z1019,Z1019⟩,⟨Z1866,Z5853,Z1866,Z1866⟩,⟨Z2669,(R Z7173 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R Z193 u72 72),Z3735,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1216,Z5256,Z1216,Z1216⟩,⟨Z2081,(R Z6314 u30 30),Z2081,Z2081⟩,⟨Z2843,(R Z7293 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z512,(R (R Z4769 u8 8) u72 72),Z512,Z512⟩,⟨Z1385,(R (R Z5421 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z6638,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2989,(R Z7401 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z810,(R (R Z4873 u8 8) u72 72),Z810,Z810⟩,⟨Z1563,Z5595,Z1563,Z1563⟩,⟨(R u113 Z2506 113),(R Z6919 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3201,(R (R Z7587 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u1 Z44 1)⟩,⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z5043,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5986,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u49 Z2694 49),Z7196,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3795,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5304,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2176 u46 46),Z6374,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2873,(R Z7315 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z565,(R (R Z4790 u8 8) u72 72),Z565,Z565⟩,⟨Z1417,Z5503,Z1417,Z1417⟩,⟨(R u45 Z2310 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3018 43),Z7432,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z920,(R (R Z4902 u8 8) u72 72),Z920,Z920⟩,⟨Z1617,Z5641,Z1617,Z1617⟩,⟨(R u49 Z2531 49),Z6940,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3258 u128 128),(R Z7633 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R Z7831 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨(R (R u38 Z1969 38) u46 46),(R (R Z6100 u64 64) u128 128),(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,⟨Z2762,Z7234,Z2762,Z2762⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3860,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1310,(R (R Z5336 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u43 Z2217 43),Z6510,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),(R Z7339 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z613,(R (R (R (R Z4816 u8 8) u23 23) u72 72) u87 87),Z613,Z613⟩,⟨Z1433,(R (R Z5529 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u109 Z2327 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z960 u17 17),Z4940,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5679,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2590 49),Z6975,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3357,Z7673,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3672,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1135,(R (R Z5232 u23 23) u87 87),Z1135,Z1135⟩,⟨Z2044,(R (R Z6230 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2804,(R Z7261 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z476 14),Z3883,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1343,Z5377,Z1343,Z1343⟩,⟨(R u107 Z2236 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),(R (R Z4836 u8 8) u72 72),(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨(R u93 Z1509 93),(R (R Z5573 u23 23) u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6868 u64 64) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u109 Z3134 109),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z996,(R (R Z4973 u23 23) u87 87),Z996,Z996⟩,⟨(R u107 Z1818 107),Z5777,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3454,(R Z7695 u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z25 65)⟩,⟨Z1027,Z4999,Z1027,Z1027⟩,⟨Z1875,Z5864,Z1875,Z1875⟩,⟨Z2673,(R Z7177 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5275,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6330,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2850,(R (R Z7298 u16 16) u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4774 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1401,(R (R Z5429 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u107 Z2272 107),Z6658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2993,Z7412,Z2993,Z2993⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4885 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1579,Z5612,Z1579,Z1579⟩,⟨(R u113 Z2512 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5049,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1936 109),(R Z5996 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3823,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1278 u17 17),Z5308,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2197,Z6436,Z2197,Z2197⟩,⟨Z2882,(R Z7320 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4796 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,(R (R Z5511 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u109 Z2314 109),(R Z6732 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3035 107),Z7440,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z924,Z4924,Z924,Z924⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5646,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3263,Z7641,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7836 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1123,Z5209,Z1123,Z1123⟩,⟨Z2018,(R (R Z6166 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2773,(R Z7238 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z5343,Z1317,Z1317⟩,⟨(R u43 Z2223 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R (R Z7344 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R (R Z4821 u8 8) u23 23) u72 72) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1493 93),(R (R Z5544 u23 23) u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6794,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3099 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z4948,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1755 u33 33),Z5699,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2604 113),(R Z6982 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3403,Z7678,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z175,Z3683,Z175,Z175⟩,⟨Z1139,Z5238,Z1139,Z1139⟩,⟨Z2049,(R (R Z6256 u16 16) u92 92),Z2049,Z2049⟩,⟨Z2818,Z7274,Z2818,Z2818⟩⟩,⟨⟨Z489,(R (R Z4735 u8 8) u72 72),Z489,Z489⟩,⟨Z1353,Z5381,Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R Z6582 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R (R Z7366 u16 16) u30 30),Z2973,Z2973⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4844 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1516 93),(R (R Z5577 u23 23) u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R Z2482 u128 128),(R Z6901 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3143 109),(R (R Z7560 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1000,(R (R Z4977 u23 23) u87 87),Z1000,Z1000⟩,⟨(R Z1833 u97 97),Z5783,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2651,(R (R Z7026 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3460,Z7714,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3521,(R Z7752 u92 92),(R u1 Z36 1)⟩,⟨(R Z1036 u92 92),Z5018,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1881,Z5868,Z1881,Z1881⟩,⟨Z2677,(R Z7184 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1238,Z5283,Z1238,Z1238⟩,⟨(R (R Z2101 u72 72) u102 102),Z6338,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2859,(R Z7302 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4780 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),Z5441,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2276 107),Z6682,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2997,Z7419,Z2997,Z2997⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4894 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u93 Z1601 93),Z5619,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2523 49),(R Z6928 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3210 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1095,Z5053,Z1095,Z1095⟩,⟨(R u38 Z1955 38),Z6014,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2726 113),(R Z7218 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨(R u93 Z1286 93),Z5312,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2201,(R Z6456 u92 92),Z2201,Z2201⟩,⟨(R Z2890 u128 128),(R Z7325 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z592,(R (R Z4800 u8 8) u72 72),Z592,Z592⟩,⟨Z1425,(R (R Z5517 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R Z6764 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),(R Z7445 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z931 u81 81),Z4931,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1653,Z5651,Z1653,Z1653⟩,⟨(R u113 Z2555 113),(R Z6962 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3322,(R Z7649 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R (R Z7842 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1127,Z5221,Z1127,Z1127⟩,⟨Z2026,(R Z6198 u30 30),Z2026,Z2026⟩,⟨Z2782,(R (R Z7247 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨Z1327,Z5349,Z1327,Z1327⟩,⟨(R u107 Z2227 107),(R Z6546 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R Z7351 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z4825 u8 8) u23 23) u72 72) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1497 93),(R (R Z5548 u23 23) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6819 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7487 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z4952 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R (R Z1778 u97 97) u102 102),Z5706,(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3432,Z7683,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,⟨Z1143,Z5244,Z1143,Z1143⟩,⟨Z2054,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2054,Z2054⟩,⟨Z2830,(R (R Z7282 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z501,(R (R Z4741 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1357 u92 92),Z5405,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2244 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2979,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z755,(R (R Z4859 u8 8) u72 72),Z755,Z755⟩,⟨(R u93 Z1547 93),(R (R Z5582 u23 23) u87 87),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2486 u128 128),Z6906,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7569 u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1004,Z4982,Z1004,Z1004⟩,⟨Z1849,Z5798,Z1849,Z1849⟩,⟨Z2659,(R (R Z7036 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3465,Z7721,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z7726 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1009,Z4988,Z1009,Z1009⟩,⟨Z1861,Z5839,Z1861,Z1861⟩,⟨Z2664,(R Z7056 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z190 u72 72),Z3718,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z5252,Z1201,Z1201⟩,⟨(R u38 Z2063 38),Z6306,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2839 u87 87),Z7288,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z509,(R (R Z4749 u8 8) u72 72),Z509,Z509⟩,⟨Z1365,Z5411,Z1365,Z1365⟩,⟨(R u43 Z2249 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2986,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z774,(R (R Z4867 u8 8) u72 72),Z774,Z774⟩,⟨Z1556,Z5588,Z1556,Z1556⟩,⟨(R u49 Z2496 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7583,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7759 u92 92),(R u1 Z41 1)⟩,⟨(R Z1041 u92 92),Z5028,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1887,Z5972,Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z7191,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1249 u87 87),Z5300,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R Z7308 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4786 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1414,Z5498,Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),(R Z7425 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4899 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1610 93),Z5638,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2528 49),Z6935,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3236 u64 64),Z7628,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R (R Z7822 u64 64) u128 128),Z88⟩,⟨Z1102,Z5196,Z1102,Z1102⟩,⟨(R (R u38 Z1965 38) u46 46),Z6086,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨(R u38 Z2750 38),(R Z7228 u92 92),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3854,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1304 u81 81),(R (R Z5330 u23 23) u87 87),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2206,(R Z6498 u30 30),Z2206,Z2206⟩,⟨(R u49 Z2911 49),(R Z7332 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z606,(R (R Z4812 u8 8) u72 72),Z606,Z606⟩,⟨Z1430,(R (R Z5526 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R Z6774 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z4936,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5670,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6971,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R Z7658 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R Z7850 u64 64) u128 128),Z141⟩,⟨Z1132,(R (R Z5229 u23 23) u87 87),Z1132,Z1132⟩,⟨Z2038,Z6220,Z2038,Z2038⟩,⟨Z2787,(R Z7253 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z471 14),Z3880,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1340,Z5360,Z1340,Z1340⟩,⟨(R u107 Z2233 107),(R Z6562 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,(R (R Z7357 u16 16) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z4833 u8 8) u72 72),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u93 Z1503 93),(R (R Z5557 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3113 45),Z7520,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z993,(R (R Z4967 u23 23) u87 87),Z993,Z993⟩,⟨(R u43 Z1789 43),Z5769,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2633,(R Z7002 u30 30),Z2633,Z2633⟩,⟨Z3439,(R Z7691 u92 92),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7731 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1021,Z4993,Z1021,Z1021⟩,⟨Z1869,Z5855,Z1869,Z1869⟩,⟨Z2670,(R Z7174 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1219,Z5257,Z1219,Z1219⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨Z2844,(R Z7294 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z4770 u8 8) u23 23) u72 72) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1398,(R (R Z5426 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u107 Z2269 107),Z6642,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2990,Z7406,Z2990,Z2990⟩⟩,⟨⟨Z813,(R (R Z4874 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1571 u78 78),Z5596,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2507 113),(R Z6920 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3202,(R Z7592 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R Z7763 u92 92),(R u1 Z45 1)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5045,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R u45 (R u38 Z1898 38) 45),(R Z5990 u92 92),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u113 Z2708 113),Z7198,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3799,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1254,Z5305,Z1254,Z1254⟩,⟨(R Z2177 u46 46),Z6386,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2876,(R Z7316 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z579,(R (R Z4792 u8 8) u72 72),Z579,Z579⟩,⟨Z1418,Z5505,Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),(R (R Z7433 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z921,(R (R Z4903 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1623 u87 87),Z5642,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2532 49),Z6942,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),Z7638,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R (R Z7832 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1111,Z5206,Z1111,Z1111⟩,⟨Z1996,(R Z6134 u30 30),Z1996,Z1996⟩,⟨Z2764,Z7235,Z2764,Z2764⟩⟩,⟨⟨(R Z352 u87 87),Z3861,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1311,(R (R Z5338 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u43 Z2218 43),Z6518,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),(R Z7341 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R (R Z4817 u8 8) u23 23) u72 72) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1435,(R (R Z5530 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u109 Z2328 109),(R Z6783 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3078 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z970,Z4942,Z970,Z970⟩,⟨(R (R Z1677 u92 92) u128 128),Z5692,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2591 49),Z6978,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,Z7674,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z165,Z3675,Z165,Z165⟩,⟨Z1136,(R (R Z5233 u23 23) u87 87),Z1136,Z1136⟩,⟨Z2046,(R (R Z6232 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z2810 u23 23),(R Z7263 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u14 Z478 14),Z3885,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1350,Z5378,Z1350,Z1350⟩,⟨(R u107 Z2237 107),(R Z6570 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2970,(R (R Z7362 u16 16) u30 30),Z2970,Z2970⟩⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R Z4837 u8 8) u72 72),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1513 93),(R (R Z5574 u23 23) u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6873 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u109 Z3137 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z997,(R (R Z4974 u23 23) u87 87),Z997,Z997⟩,⟨(R u107 Z1819 107),Z5778,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,(R (R Z7015 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3455,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7746 u92 92),(R u65 Z28 65)⟩,⟨Z1028,Z5000,Z1028,Z1028⟩,⟨Z1876,Z5865,Z1876,Z1876⟩,⟨Z2674,(R (R Z7178 u16 16) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5276,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6332,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2852,(R Z7299 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4775 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,(R (R Z5430 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u107 Z2273 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2994,(R Z7413 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4886 u8 8) u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1582,Z5613,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z6925 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3207 u128 128),(R Z7598 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z5050,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1939 u97 97) u102 102),Z6002,(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,⟨(R u113 Z2718 113),Z7215,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3825,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1279 u17 17) u29 29),Z5309,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2198,(R (R Z6446 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2885,(R Z7321 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4797 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1422,(R (R Z5514 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u109 Z2315 109),(R Z6748 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),Z7442,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z926,Z4925,Z926,Z926⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5647,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),Z6959,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R (R Z7642 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7837,(R u65 Z117 65)⟩,⟨Z1124,Z5216,Z1124,Z1124⟩,⟨Z2020,Z6174,Z2020,Z2020⟩,⟨Z2775,Z7242,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,Z5346,Z1321,Z1321⟩,⟨(R u43 Z2224 43),(R (R Z6534 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,(R Z7345 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z618,(R (R (R (R Z4822 u8 8) u23 23) u72 72) u87 87),Z618,Z618⟩,⟨(R u93 Z1494 93),(R (R Z5545 u23 23) u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6796 u92 92),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z4949,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1771,Z5700,Z1771,Z1771⟩,⟨(R u113 Z2605 113),Z6987,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3412,Z7679,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3684,Z176,Z176⟩,⟨Z1140,Z5241,Z1140,Z1140⟩,⟨(R u38 Z2050 38),(R (R Z6258 u16 16) u30 30),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2819,Z7276,Z2819,Z2819⟩⟩,⟨⟨Z495,(R (R (R (R Z4737 u8 8) u23 23) u72 72) u87 87),Z495,Z495⟩,⟨(R Z1354 u92 92),Z5386,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6584 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,(R (R Z7368 u16 16) u30 30),Z2975,Z2975⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4846 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1517 93),(R (R Z5578 u23 23) u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2483,Z6902,Z2483,Z2483⟩,⟨(R u109 Z3145 109),(R (R Z7566 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1001,(R (R Z4978 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1837,Z5784,Z1837,Z1837⟩,⟨Z2652,(R (R Z7030 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3462,Z7716,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3522,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u1 Z37 1)⟩,⟨(R Z1037 u92 92),Z5020,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1882,Z5871,Z1882,Z1882⟩,⟨Z2678,(R Z7186 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1240,Z5284,Z1240,Z1240⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6346 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2863,(R Z7303 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4781 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),Z5442,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2277 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2998,Z7421,Z2998,Z2998⟩⟩,⟨⟨Z883,(R (R Z4895 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1602 93),Z5621,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2524 49),(R Z6930 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,(R (R Z7617 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1096,Z5054,Z1096,Z1096⟩,⟨(R u38 Z1956 38),Z6044,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2731,Z7223,Z2731,Z2731⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3842,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u93 Z1287 93),(R (R Z5313 u23 23) u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2202,(R Z6460 u30 30),Z2202,Z2202⟩,⟨(R Z2891 u128 128),(R Z7327 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z593,(R (R Z4801 u8 8) u72 72),Z593,Z593⟩,⟨Z1426,(R (R Z5518 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u109 Z2320 109),(R Z6765 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),(R Z7447 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z932 u81 81),Z4932,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1654,Z5652,Z1654,Z1654⟩,⟨(R u113 Z2556 113),Z6965,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3324,(R Z7650 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7843,(R u65 Z127 65)⟩,⟨Z1128,(R (R Z5222 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2029,Z6202,Z2029,Z2029⟩,⟨(R Z2783 u102 102),(R (R Z7248 u30 30) u92 92),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R Z1328 u30 30),Z5351,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2228 107),(R Z6550 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4826 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1498 93),(R (R Z5549 u23 23) u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6824,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z989,Z4954,Z989,Z989⟩,⟨(R (R Z1779 u97 97) u102 102),Z5707,(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,⟨(R u113 Z2616 113),(R Z6994 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3433,(R (R Z7684 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3712,Z183,Z183⟩,⟨Z1144,Z5245,Z1144,Z1144⟩,⟨Z2055,Z6294,Z2055,Z2055⟩,⟨(R Z2835 u87 87),Z7283,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z505,(R (R Z4742 u8 8) u72 72),Z505,Z505⟩,⟨(R Z1359 u92 92),Z5406,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2245 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2982,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z758,(R (R Z4863 u8 8) u72 72),Z758,Z758⟩,⟨(R u93 Z1549 93),(R (R Z5583 u23 23) u87 87),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),(R Z6907 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,Z7574,Z3158,Z3158⟩⟩,⟨⟨Z1005,Z4984,Z1005,Z1005⟩,⟨Z1853,Z5803,Z1853,Z1853⟩,⟨Z2660,Z7049,Z2660,Z2660⟩,⟨Z3467,(R (R Z7722 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33965 ok33965)
