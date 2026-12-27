import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 94567664648208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1098981675319574692) (lf 113261375242286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008921229187940496) (lf 792723698129174564) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 92918464454791) (lf 3178773) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875364007) (lf 819738703118647320) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738222026805) (lf 112163071557696) (lf 35738222026805) (lf 35738222026805)) (lf 679963)) (node (node (lf 113810124955787) (lf 3547567) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390243469) (lf 7084306415907579953182) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681079912863791333380) (lf 116012436029502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925315)) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 105564391079976) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 87970862792724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1639370194860933196))) (node (node (node (lf 1597579) (lf 17114816755) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 864770301345923088) (lf 106113677861009) (lf 106113677861009)) (node (lf 135252212596886) (lf 113261777895476) (lf 135252212596886) (lf 135252212596886)) (node (lf 9003002018649834406084) (lf 846767993571999782) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7379454317793767399558) (lf 3473695) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (node (lf 105565801316524) (lf 113263388508236) (lf 105565801316524) (lf 105565801316524)) (lf 9224371956932425629850)) (node (node (lf 26939175837705) (lf 3408207) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189349415) (lf 6863008537417445982238) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172895966150788) (lf 846751500763332616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906709733)) (node (node (lf 3691241495) (lf 98966986227764) (lf 3691241495) (lf 3691241495)) (node (lf 92484965266054652776169490) (lf 810743601981456430) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 846758097833099284) (lf 1695823) (lf 1695823)) (lf 140203773452463))) (node (node (node (lf 11074084997) (lf 8523817025) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 10200776728) (lf 1466531) (lf 1466531)) (node (lf 31339638497305) (lf 864791192066850870) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728711) (lf 103358254252088) (lf 1728711) (lf 1728711))) (node (node (lf 7453250302387237781643) (lf 3244331) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 98967589650460) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705567) (lf 14228062292) (lf 69823216705567) (lf 69823216705567)) (lf 2089183)) (node (node (lf 114909770817679) (lf 3391835) (lf 114909770817679) (lf 114909770817679)) (node (lf 34637770711055) (lf 113260301500446) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874249) (lf 936836692819181580) (lf 57729796874249) (lf 57729796874249)) (lf 16040927463)) (node (node (lf 10330573028832560988180) (lf 954875284275494988) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8929061901273685835922) (lf 105564659974208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 792727003643379754) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 893009))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 11543969816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 33539064487979) (lf 9371810782835944980538) (lf 33539064487979) (lf 33539064487979)) (lf 8120901705)) (node (node (lf 918828891648401546) (lf 3277113) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102815948431499) (lf 102262634922012) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362575921) (lf 116009886548010) (lf 4362575921) (lf 4362575921)) (lf 876647)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082866342) (lf 6862972514117985091624) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1663051) (lf 87970460188686) (lf 1663051) (lf 1663051)) (lf 1049465172316979368)) (node (node (lf 10671579283) (lf 7084234350616960499728) (lf 10671579283) (lf 10671579283)) (node (lf 64325524299813) (lf 7084360467899201519662) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510223433) (lf 103364830920760) (lf 6510223433) (lf 6510223433)) (lf 66528305913909)))) (node (node (node (node (lf 155659) (lf 1144050111280365750) (lf 155659) (lf 155659)) (node (lf 88521357582479) (lf 7379481334988652527632) (lf 88521357582479) (lf 88521357582479)) (node (lf 1499191) (lf 139649654702126) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707))) (node (node (lf 110510650499205) (lf 3424537) (lf 110510650499205) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11658630518499585720348) (lf 116561118134336) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1827037)) (node (node (lf 113811198828687) (lf 3293509) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577741) (lf 864785697058848798) (lf 130304007577741) (lf 130304007577741)) (node (lf 125907840344261) (lf 8559919828922833928200) (lf 125907840344261) (lf 125907840344261)) (lf 8929278100447367282850)) (node (node (lf 117108257235077) (lf 100060054863900) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783057) (lf 109962437656616) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323589) (lf 1098966279941685268) (lf 130306155323589) (lf 130306155323589)) (lf 130307833233580))) (node (node (node (lf 1089541) (lf 16846250171) (lf 1089541) (lf 1089541)) (node (lf 864779649745617040) (lf 112159850332176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 801737494453698608) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1812045835) (lf 3195173) (lf 1812045835) (lf 1812045835)) (node (lf 57728185999397) (lf 86869471903772) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823350956091) (lf 123158993305676) (lf 69823350956091) (lf 69823350956091)) (lf 6241820749)) (node (node (lf 10035244958226898321416) (lf 3375445) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 34637904994343) (lf 100066161770526) (lf 34637904994343) (lf 34637904994343)) (node (lf 4899528711) (lf 7674692286165279014920) (lf 4899528711) (lf 4899528711)) (lf 16443613413)) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 102816619602099) (lf 927837192293302318) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 846758097967349780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983726))) (node (node (node (lf 13221601413) (lf 991329) (lf 13221601413) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 6420223625954293252120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 66524816023593) (lf 112162400469046) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 1062977062656868408) (lf 2023623) (lf 2023623))) (node (node (lf 9887580933094851559428) (lf 3211569) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 792726454291169416) (lf 1409052) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 69823216607263) (lf 139653010145376) (lf 69823216607263) (lf 69823216607263)) (lf 123709890896033)) (node (node (lf 97317584773261) (lf 3440993) (lf 97317584773261) (lf 97317584773261)) (node (lf 91277957943850287122137102) (lf 123155906297886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135754527527676485861384) (lf 846753699786588172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040911047)) (node (node (lf 88520954929289) (lf 13826023502) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638579221) (lf 13423181896) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 93469226287146) (lf 44535523155985) (lf 44535523155985)) (lf 7047094321))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 783709906099617816) (lf 1368103) (lf 1368103)) (node (lf 103916399648939) (lf 927843785873408058) (lf 103916399648939) (lf 103916399648939)) (lf 14564368585)) (node (node (lf 25840603766799) (lf 3178813) (lf 25840603766799) (lf 25840603766799)) (node (lf 8633913991695816810658) (lf 954868679756480540) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 106115489988768) (lf 950357389318963242) (lf 106115489988768) (lf 106115489988768)) (lf 876611)) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 9371729708147047514152) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 8560081961807954444302) (lf 15772262603) (lf 15772262603)) (lf 7449976939)) (node (node (lf 12550627467) (lf 864770297587531792) (lf 12550627467) (lf 12550627467)) (node (lf 93091568025198314593337364) (lf 8264961095818015064110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858317001) (lf 127554087092280) (lf 114912858317001) (lf 114912858317001)) (lf 13724918087123332661300)))) (node (node (node (node (lf 1204357) (lf 8121131113) (lf 1204357) (lf 1204357)) (node (lf 999887088878010510) (lf 7084369458605781860368) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 34638441930791) (lf 100067638165556) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327672045637) (lf 846766894060372004) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 92919001391241) (lf 3391773) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663461) (lf 7822320290746845429784) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557187765) (lf 139650862661696) (lf 106115557187765) (lf 106115557187765)) (lf 1810587)) (node (node (lf 7600842271574581174410) (lf 3424585) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304812884109) (lf 8264925058224903012382) (lf 130304812884109) (lf 130304812884109)) (node (lf 125907571875973) (lf 7674512142180183867400) (lf 125907571875973) (lf 125907571875973)) (lf 7047258181)) (node (node (lf 954846693886673028) (lf 13087522846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106114751733905) (lf 954855488033030184) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886822541) (lf 7674584206371291693076) (lf 130305886822541) (lf 130305886822541)) (lf 130307430383788))) (node (node (node (lf 1409392645) (lf 140204578889967) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453030032) (lf 9371954874934276915216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35737953558553) (lf 7084387493895012302902) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 1044931877552980016) (lf 680007) (lf 680007))) (node (node (lf 9597722763) (lf 3326245) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 819747494782369820) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356146207) (lf 954876378753957966) (lf 35738356146207) (lf 35738356146207)) (lf 15101305037)) (node (node (lf 79724190736521) (lf 3490133) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123601455) (lf 102265185058846) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893165191) (lf 8560226073697495678984) (lf 13893165191) (lf 13893165191)) (lf 16443547813)) (node (node (lf 12282224791) (lf 12482797626) (lf 12282224791) (lf 12282224791)) (node (lf 133603213615283) (lf 918833291573428276) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858267791) (lf 90170691354660) (lf 114912858267791) (lf 114912858267791)) (lf 7449976937))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 95119098552453) (lf 7527028270378879615000) (lf 95119098552453) (lf 95119098552453)) (node (lf 94300641436780481776877608) (lf 123157516910646) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 1777753)) (node (node (lf 9887797112474236461060) (lf 3391797) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1044931881915941000) (lf 819754091852234780) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1581121) (lf 936823494854443016) (lf 1581121) (lf 1581121)) (lf 1013431976714764448)) (node (node (lf 114909770817673) (lf 3162467) (lf 114909770817673) (lf 114909770817673)) (node (lf 97318524477583) (lf 810742502201393192) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 1062926485121597452) (lf 128106595131529) (lf 128106595131529)) (lf 8121032777)) (node (node (lf 7969714099905612644488) (lf 15033720928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 64324987412501) (lf 13825835086) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 96767761170480) (lf 53331750412305) (lf 53331750412305)) (lf 16577896691))) (node (node (node (lf 40134926016521) (lf 3260685) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 7379508360984463310872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138001260109995) (lf 116560715481146) (lf 138001260109995) (lf 138001260109995)) (lf 14564270233)) (node (node (lf 81604190059559036492267526) (lf 3211583) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390292645) (lf 13422362652) (lf 97318390292645) (lf 97318390292645)) (node (lf 12953452704) (lf 950367284923760682) (lf 12953452704) (lf 12953452704)) (lf 1990885)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622097) (lf 98967321215016) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 78069486780430) (lf 1679437) (lf 1679437)) (lf 15906726059)) (node (node (lf 10478020865789331144716) (lf 86871082516496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99517816152213) (lf 7822257252446690033710) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573265) (lf 129753110380606) (lf 123709085573265) (lf 123709085573265)) (lf 134706416484532)))) (node (node (node (node (lf 1204359) (lf 8120901689) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 7084387473004291375120) (lf 123705863954585) (lf 123705863954585)) (node (lf 100617327796375) (lf 864790092555223092) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 8560081975002093977638) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 6198790635083801870468) (lf 3522845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061863) (lf 8265096191712208519192) (lf 31339370061863) (lf 31339370061863)) (node (lf 864795044787683500) (lf 123158724870216) (lf 864795044787683500) (lf 864795044787683500)) (lf 1728667)) (node (node (lf 26939175854093) (lf 3391821) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488486540) (lf 7527082316872943042590) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172896167502018) (lf 7674593206973476683784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693605)) (node (node (lf 954862087250813060) (lf 107215270019136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864788446778294416) (lf 9371954888128416448552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707800064226900869260) (lf 792714902036152340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773485263))) (node (node (node (lf 4630683653) (lf 140204243271902) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 756688302966538264) (lf 417827) (lf 417827)) (node (lf 66524279136281) (lf 102266795671606) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777875) (lf 846774590507515954) (lf 1777875) (lf 1777875))) (node (node (lf 10403045515) (lf 3424553) (lf 10403045515) (lf 10403045515)) (node (lf 92919941079177) (lf 954855485616750620) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638576148511) (lf 1144027563506466894) (lf 34638576148511) (lf 34638576148511)) (lf 778319)) (node (node (lf 88520417992841) (lf 3424599) (lf 88520417992841) (lf 88520417992841)) (node (lf 61026049810471) (lf 9371810767442782191646) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874309) (lf 639588116658765836) (lf 57729796874309) (lf 57729796874309)) (lf 7047274535)) (node (node (lf 31337759301641) (lf 12885450816) (lf 31337759301641) (lf 31337759301641)) (node (lf 6863008549520194945170) (lf 100067101835318) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297862) (lf 91270202982438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449944113))) (node (node (node (lf 2617434119) (lf 3227907) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 810742501127651352) (lf 99517413499013) (lf 99517413499013)) (node (lf 94300641436780481642561560) (lf 139650191573046) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 5973385241)) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994736881380117200906) (lf 1144013269854748700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 4362592313) (lf 116009215295500) (lf 4362592313) (lf 4362592313)) (lf 876645)) (node (node (lf 7674638247921714299016) (lf 3342697) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403384971431) (lf 918828893258481704) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 6493920524759159963662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 108807751456828358694338600)) (node (node (lf 972865490711117960) (lf 17047249022) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 31339638464533) (lf 15033794656) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 846774597218435122) (lf 44535388905489) (lf 44535388905489)) (lf 16846315699))) (node (node (node (lf 79791760605869319544422404) (lf 3408145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 98966247473176) (lf 96218610196615) (lf 96218610196615)) (node (lf 1126003273486385306) (lf 139650460008506) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1007709)) (node (node (lf 96217938927759) (lf 3375425) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460059301) (lf 15033171996) (lf 103915460059301) (lf 103915460059301)) (node (lf 1630403) (lf 1071972721200316458) (lf 1630403) (lf 1630403)) (lf 1990887)) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288670225) (lf 102265856147496) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114947140) (lf 1044913185855356942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15772246187)) (node (node (lf 85837127663780156267462668) (lf 92368640737296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 134702859460773) (lf 105564793733166) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085524113) (lf 6494001601647080685604) (lf 123709085524113) (lf 123709085524113)) (lf 2023543))))) (node (node (node (node (node (lf 90117) (lf 17114783975) (lf 90117) (lf 90117)) (node (lf 10551960982613777399822) (lf 11543904272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1098981675319574676) (lf 116559910174766) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728595) (lf 8560081973902582349860) (lf 1728595) (lf 1728595))) (node (node (lf 92919001325703) (lf 3277077) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875298439) (lf 100065759117336) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222026781) (lf 927847084408291392) (lf 35738222026781) (lf 35738222026781)) (lf 1007691)) (node (node (lf 113811198697611) (lf 3178821) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304007577765) (lf 92369580261406) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115941660810297348) (lf 127550328823870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925283)) (node (node (lf 117108257235091) (lf 89620399194136) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526737) (lf 7527172394363048755240) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 882793497827508244) (lf 114912724082885) (lf 114912724082885)) (lf 130307900154029))) (node (node (node (lf 1335443) (lf 17114816747) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 105562780467216) (lf 123705863905425) (lf 123705863905425)) (node (lf 1107986125593821334) (lf 954862085102796852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8117540287063797563540) (lf 8560172046994641551398) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7379454317793767399556) (lf 3490079) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061861) (lf 10201530392) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356244535) (lf 954875279242330188) (lf 35738356244535) (lf 35738356244535)) (lf 1810525)) (node (node (lf 44531361882121) (lf 3440975) (lf 44531361882121) (lf 44531361882121)) (node (lf 34637904994347) (lf 7084369466302363254814) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630279) (lf 74770951897096) (lf 1630279) (lf 1630279)) (lf 16443580645)) (node (node (lf 10268893331) (lf 107214464286772) (lf 10268893331) (lf 10268893331)) (node (lf 92487031319406406334308386) (lf 819750801236213806) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 81368021663764) (lf 61028331806735) (lf 61028331806735)) (lf 131407143362735))) (node (node (node (lf 13221568645) (lf 1040481) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 66524279119913) (lf 105565330604086) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023635) (lf 1098981670956531768) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 3260715) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 100067101294620) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638307647519) (lf 139652204838996) (lf 34638307647519) (lf 34638307647519)) (lf 1826975)) (node (node (lf 114910844559503) (lf 3318163) (lf 114910844559503) (lf 114910844559503)) (node (lf 61027123585063) (lf 954849990474891294) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485877828) (lf 1044923083876270092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577798375)) (node (node (lf 10330573028832560988168) (lf 13691805772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1482805) (lf 12886310976) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 801734202898137130) (lf 1712209) (lf 1712209)) (lf 892977))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 6715398552731947221016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576115755) (lf 109963645616186) (lf 34638576115755) (lf 34638576115755)) (lf 5973286937)) (node (node (lf 918828891447050372) (lf 3359035) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129205167038635) (lf 12482723868) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362543153) (lf 950352990869733412) (lf 4362543153) (lf 4362543153)) (lf 942183)) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 7084333443002902364200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302231115) (lf 1071944681774759950) (lf 5302231115) (lf 5302231115)) (lf 128108541313192)) (node (node (lf 10671579275) (lf 7526956208386795044880) (lf 10671579275) (lf 10671579275)) (node (lf 64325524299797) (lf 810743598491795502) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750363153) (lf 10737926200) (lf 53331750363153) (lf 53331750363153)) (lf 13724918087124272316468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121147509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 783705508053106704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638441930803) (lf 7084369478396991160372) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 846766893926121508) (lf 1990867) (lf 1990867))) (node (node (lf 92919001325701) (lf 3473689) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 7822284261949826400280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1423172670715281460) (lf 123158187999296) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 1810643)) (node (node (lf 6420178585566483398790) (lf 3342661) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 94568604172318) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713432342661) (lf 7674485120582419595272) (lf 112713432342661) (lf 112713432342661)) (lf 1876069)) (node (node (lf 117110136316053) (lf 1335324) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 7822338313941447966760) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724033677) (lf 6567779561946705330196) (lf 114912724033677) (lf 114912724033677)) (lf 1067481769849749676))) (node (node (node (lf 872488965) (lf 1144052310303654074) (lf 872488965) (lf 872488965)) (node (lf 1008894837821472912) (lf 113259361976336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 31339772813337) (lf 12080578612) (lf 31339772813337) (lf 31339772813337)) (node (lf 729159) (lf 9002812845468741419056) (lf 729159) (lf 729159))) (node (node (lf 2885787659) (lf 3227941) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 10603446300) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356211759) (lf 13691191372) (lf 35738356211759) (lf 35738356211759)) (lf 6241820701)) (node (node (lf 10035389090457605750796) (lf 3391829) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941189316623) (lf 9371765731446508404766) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893181639) (lf 936823494652968968) (lf 13893181639) (lf 13893181639)) (lf 15906676933)) (node (node (lf 10671546515) (lf 13087719478) (lf 10671546515) (lf 10671546515)) (node (lf 100617462112403) (lf 11678351406) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929432590) (lf 9002857866071852417044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1076488969238724782))) (node (node (node (lf 11074183301) (lf 991297) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 6641584554839210524696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524816023577) (lf 113261912113206) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 1071960072789671996) (lf 1630359) (lf 1630359))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881915957412) (lf 810743593928343580) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 96114251527134608856891438) (lf 17046683768) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 123709622460577)) (node (node (lf 114909770817677) (lf 3473761) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318524510375) (lf 10604183582) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 882782497342423052) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015)) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (node (lf 64325255864371) (lf 112161729740876) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 1062942981286101034) (lf 5436465225) (lf 5436465225)) (lf 663601))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 95667712540696) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399648923) (lf 113262180548666) (lf 103916399648923) (lf 103916399648923)) (lf 14564368537)) (node (node (lf 43432789811215) (lf 3244349) (lf 43432789811215) (lf 43432789811215)) (node (lf 8633859947400709554314) (lf 105561169854492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953551024) (lf 116009885696042) (lf 12953551024) (lf 12953551024)) (lf 106994141370981130044981282)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 7379508369780556333096) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980235) (lf 9002803819577788989454) (lf 13758980235) (lf 13758980235)) (lf 7315742763)) (node (node (lf 837756402512576650) (lf 79172890492944) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103915996995749) (lf 819750797746552878) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573325) (lf 134151156957240) (lf 123709085573325) (lf 123709085573325)) (lf 134705544077493)))) (node (node (node (node (lf 1335429) (lf 8121131065) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 8264961079325340647440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638307680295) (lf 837768494790950964) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 9002857874867945439268) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110511187435657) (lf 3440925) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174565) (lf 109961363914776) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557187757) (lf 112163608428616) (lf 106115557187757) (lf 106115557187757)) (lf 2056415)) (node (node (lf 7600842271574581174406) (lf 3457353) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 783713204634501150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 125908377247941) (lf 87970057535496) (lf 125908377247941) (lf 125908377247941)) (lf 7047258149)) (node (node (lf 954862087250813074) (lf 1008898686447255592) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 864788446912544936) (lf 116559507521576) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306960629901) (lf 9002749779680795328532) (lf 130306960629901) (lf 130306960629901)) (lf 1957999))) (node (node (node (lf 2483134469) (lf 1148555360443678942) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 9664659472) (lf 303139) (lf 303139)) (node (lf 66524816023607) (lf 7822257256844736544822) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 1098975073886732336) (lf 581655) (lf 581655))) (node (node (lf 10403029131) (lf 3162407) (lf 10403029131) (lf 10403029131)) (node (lf 89464347826477860678582280) (lf 837761893560287260) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956079) (lf 116562057658446) (lf 69823350956079) (lf 69823350956079)) (lf 14832804045)) (node (node (lf 88520417992845) (lf 3539285) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026184060943) (lf 9371783745845017919518) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486430125394151096454) (lf 8707800026287440527368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845)) (node (node (lf 12282159239) (lf 13087752250) (lf 12282159239) (lf 12282159239)) (node (lf 102816619585683) (lf 1144013272942362676) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967695) (lf 90170691403812) (lf 131405666967695) (lf 131405666967695)) (lf 909421))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 125905692598437) (lf 7822176175558769311768) (lf 125905692598437) (lf 125905692598437)) (node (lf 94300641436780481776877592) (lf 9371954895824997842998) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 6510288981)) (node (node (lf 95117487743115) (lf 3506485) (lf 95117487743115) (lf 95117487743115)) (node (lf 10994520702000933650442) (lf 918833285130780700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 35738356260921) (lf 950373879711924232) (lf 35738356260921) (lf 35738356260921)) (lf 1013431976714698912)) (node (node (lf 114910844559497) (lf 3309923) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221927) (lf 819749701456150568) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 8560136003903971360780) (lf 128107132035209) (lf 128107132035209)) (lf 8121032745)) (node (node (lf 972865490711134356) (lf 15033983072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33538930286629) (lf 1144027566593523790) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465169) (lf 1062946279820984368) (lf 5436465169) (lf 5436465169)) (lf 16846332147))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 7600869289869380583448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 846779546229620890) (lf 1008908579166224442) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008925627771322520)) (node (node (lf 87420906365067) (lf 3244351) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511147) (lf 13690830876) (lf 103915728511147) (lf 103915728511147)) (node (lf 106115489988768) (lf 950373881993625642) (lf 106115489988768) (lf 106115489988768)) (lf 1876163)) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477615) (lf 7084369471799921393704) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 936826793187803150) (lf 59928820162629) (lf 59928820162629)) (lf 16846282987)) (node (node (lf 10478164980977407000588) (lf 6420223621556246741008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134702322573477) (lf 837765196256067630) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1044949473497514064) (lf 123709085556937) (lf 123709085556937)) (lf 1103514964915290292)))) (node (node (node (node (lf 1335431) (lf 113643491687329514818043960) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 837748703581650960) (lf 106113677910161) (lf 106113677910161)) (node (lf 135801968418983) (lf 105565196386356) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 846767993437749286) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 954846691940007960) (lf 26940786663433) (lf 26940786663433)) (node (lf 105565801365684) (lf 13422755912) (lf 105565801365684) (lf 105565801365684)) (lf 2056395)) (node (node (lf 26939175854089) (lf 3457357) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 7822230222052832739358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7822338331541218279556) (lf 7674611221371986198536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549)) (node (node (lf 1237015) (lf 112161730093132) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 11275272232) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 801722101290909716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773485231))) (node (node (node (lf 4630814725) (lf 1148555360443678942) (lf 4630814725) (lf 4630814725)) (node (lf 1351843) (lf 94568200765464) (lf 1351843) (lf 1351843)) (node (lf 35737953542185) (lf 9371783759039157452854) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777863) (lf 97860696080434) (lf 1777863) (lf 1777863))) (node (node (lf 11476787339) (lf 3457321) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402149) (lf 92367030124572) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216705591) (lf 139651802185806) (lf 69823216705591) (lf 69823216705591)) (lf 778271)) (node (node (lf 97316511015049) (lf 3473751) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637770743823) (lf 109961766567966) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535120437257) (lf 747685508469276684) (lf 44535120437257) (lf 44535120437257)) (lf 7449927719)) (node (node (lf 31337759285257) (lf 13087801408) (lf 31337759285257) (lf 31337759285257)) (node (lf 8929061901273753084066) (lf 12215222326) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191291231262545068174) (lf 91270203031590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 909361))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 819749700382408728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (lf 6510288969)) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 954863182198259740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362592305) (lf 950352989259120652) (lf 4362592305) (lf 4362592305)) (lf 942181)) (node (node (lf 7674638256168252833928) (lf 3178861) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131403384971407) (lf 94569275260968) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 666610814337318926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108608430249)) (node (node (lf 2080612379) (lf 774702708455309328) (lf 2080612379) (lf 2080612379)) (node (lf 64325255864357) (lf 1409144) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 97867272798258) (lf 6510223437) (lf 6510223437)) (lf 2007157))) (node (node (node (lf 79791760605869320014209030) (lf 3440913) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 7084369463003828371480) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224218816401005428890) (lf 900825486644019264) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 761883)) (node (node (lf 113810124972175) (lf 3408193) (lf 113810124972175) (lf 113810124972175)) (node (lf 130303739125925) (lf 983068) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663171) (lf 1098994318964588586) (lf 1663171) (lf 1663171)) (lf 1892547)) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477585) (lf 7379562412976084877352) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 1062927584633274382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610)) (node (node (lf 10478164998020038557708) (lf 783720902826508304) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 134702859460757) (lf 109962840309806) (lf 134702859460757) (lf 134702859460757)) (node (lf 941365585509941392) (lf 747687701855387684) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147447))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 90119) (lf 90119)) (node (lf 10551960982613777367054) (lf 1144008873016803344) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1098977826827436180) (lf 123156980039726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 9002803831672416895012) (lf 696403) (lf 696403))) (node (node (lf 110511187370119) (lf 3375385) (lf 110511187370119) (lf 110511187370119)) (node (lf 6715398561535624495238) (lf 9371765728147973521432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 33539064504349) (lf 113262583201856) (lf 33539064504349) (lf 33539064504349)) (lf 614427)) (node (node (lf 96217938911367) (lf 3227973) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511117) (lf 783720903766032414) (lf 103915728511117) (lf 103915728511117)) (node (lf 97926681115943859833552900) (lf 1044949469739245648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990851)) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 7822320299542938452008) (lf 106114751783081) (lf 106114751783081)) (node (lf 130305886871749) (lf 936836693356052500) (lf 130305886871749) (lf 130305886871749)) (lf 130307497500845))) (node (node (node (lf 1597587) (lf 17114816699) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 9371810759746200797200) (lf 123708011454617) (lf 123708011454617)) (node (lf 135252212498582) (lf 116560312827956) (lf 135252212498582) (lf 135252212498582)) (node (lf 9003002018649834406036) (lf 1044928579018096682) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 1138699) (lf 3522847) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244527) (lf 116561923440716) (lf 35738356244527) (lf 35738356244527)) (lf 6510321749)) (node (node (lf 44533509398541) (lf 3457359) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189349391) (lf 8264961087021922041886) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 936823494652919816) (lf 5302198343) (lf 5302198343)) (lf 15638241477)) (node (node (lf 10671562903) (lf 13087703092) (lf 10671562903) (lf 10671562903)) (node (lf 92487031301390908245950482) (lf 837765199745728558) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 936830091722686484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773255855))) (node (node (node (lf 10000375941) (lf 1040449) (lf 10000375941) (lf 10000375941)) (node (lf 10773132748219717271556) (lf 711652312061558808) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 66524279119897) (lf 9371810780636921724982) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728663) (lf 127550328651832) (lf 1728663) (lf 1728663))) (node (node (lf 15944059559941) (lf 3457327) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104984289445) (lf 112161729380380) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672815) (lf 15033368672) (lf 69823216672815) (lf 69823216672815)) (lf 1843297)) (node (node (lf 88520417976457) (lf 3375457) (lf 88520417976457) (lf 88520417976457)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135164195684672269221896) (lf 1062937482385784844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257863)) (node (node (lf 10330573028832560971784) (lf 1144026468625399884) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33538930286643) (lf 1144019870012129344) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523156041) (lf 93469226237994) (lf 44535523156041) (lf 44535523156041)) (lf 7315529777))) (node (node (node (lf 11208417415) (lf 3178761) (lf 11208417415) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 6862972505321892069400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 94905178124558541550665754) (lf 7822338323837052616762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8120901657)) (node (node (lf 918828891648401540) (lf 3391803) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204227498123) (lf 900825483422728220) (lf 129204227498123) (lf 129204227498123)) (node (lf 11806208975238779568176) (lf 950352991003951142) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 843843)) (node (node (lf 12013707411) (lf 3195253) (lf 12013707411) (lf 12013707411)) (node (lf 1071953480082866318) (lf 7379481348182792060968) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5167996939) (lf 738668408375377934) (lf 5167996939) (lf 5167996939)) (lf 128108407095464)) (node (node (lf 12550660251) (lf 684626316250775568) (lf 12550660251) (lf 12550660251)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 107762877497400) (lf 5436416017) (lf 5436416017)) (lf 112434528969722038816768052)))) (node (node (node (node (lf 1106053) (lf 8121147449) (lf 1106053) (lf 1106053)) (node (lf 999887088878043286) (lf 95667175669776) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 31339772796967) (lf 7822239241346715402292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 1044925280483213348) (lf 1728659) (lf 1728659))) (node (node (lf 110511187370117) (lf 3522841) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 864774699392434200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11658630518499585720348) (lf 9371954901322555981888) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1810635)) (node (node (lf 7600770206283894702214) (lf 3375433) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 11544018974) (lf 130304812884133) (lf 130304812884133)) (node (lf 125908377215173) (lf 8781289765007005958152) (lf 125908377215173) (lf 125908377215173)) (lf 7315726437)) (node (node (lf 117110136283269) (lf 1597468) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 112161460944936) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323533) (lf 738671706507608084) (lf 130306155323533) (lf 130306155323533)) (lf 130307833036972))) (node (node (node (lf 2483101701) (lf 2089087) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079192) (lf 116557896908816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 66524279136309) (lf 1144013269855305780) (lf 66524279136309) (lf 66524279136309)) (node (lf 974937) (lf 846773490995888176) (lf 974937) (lf 974937))) (node (node (lf 5033271307) (lf 3260709) (lf 5033271307) (lf 5033271307)) (node (lf 31339370061833) (lf 94569274605596) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356211743) (lf 1144026463994839116) (lf 35738356211743) (lf 35738356211743)) (lf 6241755165)) (node (node (lf 10035389090457605750792) (lf 3424597) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026184060967) (lf 7822257243650597011486) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512007) (lf 7674728314962298044424) (lf 13490512007) (lf 13490512007)) (lf 15906676901)) (node (node (lf 12282159251) (lf 12482723875) (lf 12282159251) (lf 12282159251)) (node (lf 133602945179827) (lf 819754099771097140) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967755) (lf 9002947938064399990804) (lf 131405666967755) (lf 131405666967755)) (lf 1144045712696787118))) (node (node (node (lf 13221666949) (lf 8120967233) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 6715371531134182948888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66524279021593) (lf 116560447045686) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 9002947960054632546364) (lf 2023575) (lf 2023575))) (node (node (lf 9887797105876965343236) (lf 3195187) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044928033423917192) (lf 95665565057052) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 96114251527134608588390430) (lf 116009886015530) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1013431976714764496)) (node (node (lf 114910844559501) (lf 3514795) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510351) (lf 139648580960286) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 936825693676175372) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927)) (node (node (lf 119307817394313) (lf 123156242038880) (lf 119307817394313) (lf 119307817394313)) (node (lf 29140480991253) (lf 13691617356) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 96767761121328) (lf 44535523123217) (lf 44535523123217)) (lf 1990771))) (node (node (node (lf 22541666230281) (lf 3178765) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 6715425574329711493144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138001394393267) (lf 9371873833230728282170) (lf 138001394393267) (lf 138001394393267)) (lf 15101272265)) (node (node (lf 43433863553039) (lf 3277117) (lf 43433863553039) (lf 43433863553039)) (node (lf 8633913990596238000266) (lf 12885426204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12953551008) (lf 950362886877184042) (lf 12953551008) (lf 12953551008)) (lf 1892581)) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189333009) (lf 7822230227550390878248) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893197963) (lf 801718803158679566) (lf 13893197963) (lf 13893197963)) (lf 7449960491)) (node (node (lf 15944730714125) (lf 9663905808) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996995733) (lf 100067235512366) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085573321) (lf 103364830937148) (lf 123709085573321) (lf 123709085573321)) (lf 134706416615636)))) (node (node (node (node (lf 1597573) (lf 66528306077753) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 819734305072136208) (lf 88521357598865) (lf 88521357598865)) (node (lf 93696104730989123407855638) (lf 102266661453876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 792724797640802342) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110512261177481) (lf 3473693) (lf 110512261177481) (lf 110512261177481)) (node (lf 22542605918217) (lf 112160387203096) (lf 22542605918217) (lf 22542605918217)) (node (lf 103916399665325) (lf 113263120072776) (lf 103916399665325) (lf 103916399665325)) (lf 1728715)) (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 95668115193886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111747289221) (lf 936836692550746120) (lf 117111747289221) (lf 117111747289221)) (lf 7852630117)) (node (node (lf 7822230218758660702340) (lf 1008913530189774888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544912) (lf 1008898683561574440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132676) (lf 6494001592850987663380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735119))) (node (node (node (lf 4630618117) (lf 140204511772894) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 1143993478646005776) (lf 319523) (lf 319523)) (node (lf 31339772715033) (lf 8264979114614571089974) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 846773491130138672) (lf 974871) (lf 974871))) (node (node (lf 11476770955) (lf 3211559) (lf 11476770955) (lf 11476770955)) (node (lf 89464347826477860678565896) (lf 864783491727163420) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823350956063) (lf 123159127523406) (lf 69823350956063) (lf 69823350956063)) (lf 123160135106764)) (node (node (lf 97316511015053) (lf 3359063) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637770743847) (lf 864777997927317534) (lf 34637770743847) (lf 34637770743847)) (node (lf 1646665) (lf 8781587002582412951560) (lf 1646665) (lf 1646665)) (lf 1892455)) (node (node (lf 6715326495144419672198) (lf 12885426211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 133603213631667) (lf 837769597792239670) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 936838893184614436) (lf 131405532717199) (lf 131405532717199)) (lf 7449976881))) (node (node (node (lf 2617319431) (lf 3195139) (lf 2617319431) (lf 2617319431)) (node (lf 99517145063557) (lf 756688308335345688) (lf 99517145063557) (lf 99517145063557)) (node (lf 94300641405253634983526424) (lf 12214796342) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 5973385289)) (node (node (lf 112711552835723) (lf 3359031) (lf 112711552835723) (lf 112711552835723)) (node (lf 10994736881380318601250) (lf 98964099989532) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 35738356260913) (lf 936823495659749384) (lf 35738356260913) (lf 35738356260913)) (lf 1013431976446263456)) (node (node (lf 114910844690577) (lf 3211625) (lf 114910844690577) (lf 114910844690577)) (node (lf 131403519221903) (lf 837764099965665320) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 8560172032700990390284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047028777)) (node (node (lf 972861642219094152) (lf 1335416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538930286613) (lf 116559776251988) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750395977) (lf 1071953479075741744) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 7822230218754297856024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1126003273486450858) (lf 123157785346106) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 761939)) (node (node (lf 113809185431691) (lf 3277119) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318390292621) (lf 13825064988) (lf 97318390292621) (lf 97318390292621)) (node (lf 565315) (lf 1044951123436044330) (lf 565315) (lf 565315)) (lf 1876131)) (node (node (lf 46731190509573) (lf 3187075) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288719377) (lf 819747499211669544) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 1044913185855307790) (lf 44535388872717) (lf 44535388872717)) (lf 16040943819)) (node (node (lf 10478164998020038606868) (lf 7084306408210998558736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 134702322573461) (lf 102266258800686) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 1098992669026058320) (lf 114912724066449) (lf 114912724066449)) (lf 1103514964915290292)))) (node (node (node (node (lf 1597575) (lf 2056315) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 102264245534736) (lf 123705863954577) (lf 123705863954577)) (node (lf 100617260679318) (lf 109963242962996) (lf 100617260679318) (lf 100617260679318)) (node (lf 134705007206549) (lf 91263626313766) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 7379454313395251101828) (lf 3408159) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565801365676) (lf 1144024264971583560) (lf 105565801365676) (lf 105565801365676)) (lf 1663131)) (node (node (lf 44531361898505) (lf 3490125) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 810734802398773278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412634141899923931268) (lf 7674638242969750470664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564517)) (node (node (lf 2080579607) (lf 1597612) (lf 2080579607) (lf 2080579607)) (node (lf 32439284441139) (lf 1144006672785539112) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854107422429315212) (lf 7674647256766074994708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407411798191))) (node (node (node (lf 9463472261) (lf 1040505) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 810731499300290584) (lf 1368227) (lf 1368227)) (node (lf 35737953542169) (lf 7379562420672666271798) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023641) (lf 1098976173398360114) (lf 2023641) (lf 2023641))) (node (node (lf 13624270987) (lf 3162411) (lf 13624270987) (lf 13624270987)) (node (lf 97318121824393) (lf 11274616860) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638576082975) (lf 1008922872817385556) (lf 34638576082975) (lf 34638576082975)) (lf 1843423)) (node (node (lf 114908697059465) (lf 3539287) (lf 114908697059465) (lf 114908697059465)) (node (lf 61027123585067) (lf 7822338308443889827870) (lf 61027123585067) (lf 61027123585067)) (node (lf 48933166948361) (lf 87970325921804) (lf 48933166948361) (lf 48933166948361)) (lf 7986798631)) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8929043885775664726162) (lf 864793394579767354) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297806) (lf 1062940782262845478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 893033))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 125906229436549) (lf 837764098891923480) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638710399027) (lf 7600923351756606799930) (lf 34638710399027) (lf 34638710399027)) (lf 8120967257)) (node (node (lf 774698310208405636) (lf 3178809) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082665643) (lf 100063611633692) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738222010417) (lf 950352989393338382) (lf 35738222010417) (lf 35738222010417)) (lf 827459)) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 11544100904) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 747685508603494414) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108541542600)) (node (node (lf 3959660571) (lf 6420151563962208682000) (lf 3959660571) (lf 3959660571)) (node (lf 64325255864341) (lf 17047060606) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 936846589766008882) (lf 53331750395921) (lf 53331750395921)) (lf 66528306159701))) (node (node (node (lf 79791760605869320014209028) (lf 3457297) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005875314855) (lf 7822239225953552613400) (lf 127005875314855) (lf 127005875314855)) (node (lf 1126002723126591642) (lf 109964048269376) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 778267)) (node (node (lf 113811198713999) (lf 3473729) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739125901) (lf 17046683676) (lf 130303739125901) (lf 130303739125901)) (node (lf 1613893) (lf 950373883201585212) (lf 1613893) (lf 1613893)) (lf 1892515)) (node (node (lf 83418980840616371454885892) (lf 10939924496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11215908654132681310224) (lf 7600923341861002149928) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100344827885064449117683724) (lf 9002947934765865107470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941613)) (node (node (lf 1302559) (lf 810742500590780432) (lf 1302559) (lf 1302559)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229322190992) (lf 8560036937906308562980) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800631))))) (node (node (node (node (node (lf 155655) (lf 16577781943) (lf 155655) (lf 155655)) (node (lf 86441664369572064459407374) (lf 6715398548333900709904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1098981675319459988) (lf 11677925422) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1745107) (lf 801730897383931940) (lf 1745107) (lf 1745107))) (node (node (lf 92918464454789) (lf 3408153) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 837753101628162072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738221977629) (lf 9371873836529263165504) (lf 35738221977629) (lf 35738221977629)) (lf 104576584825608356753915930)) (node (node (lf 113810124955783) (lf 3260741) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304812916909) (lf 810742501530304542) (lf 130304812916909) (lf 130304812916909)) (node (lf 117111747322053) (lf 7674476113383164837896) (lf 117111747322053) (lf 117111747322053)) (lf 1990819)) (node (node (lf 99516071190661) (lf 1144021517937393688) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524493969) (lf 900812292504485928) (lf 97318524493969) (lf 97318524493969)) (node (lf 130305886871693) (lf 1044923084413141012) (lf 130305886871693) (lf 130305886871693)) (lf 130307833233612))) (node (node (node (lf 7158066364012550996100) (lf 16846315707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 109960827043856) (lf 123708011454609) (lf 123708011454609)) (node (lf 1107986125593821334) (lf 9371900851529957670964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9002984002601856041108) (lf 846770192595255338) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1006739467) (lf 3178789) (lf 1006739467) (lf 1006739467)) (node (lf 31338833158153) (lf 864777994168942620) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356244511) (lf 9371900864724097204300) (lf 35738356244511) (lf 35738356244511)) (lf 6510321693)) (node (node (lf 44533509398537) (lf 3539279) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026184060971) (lf 819742001653530654) (lf 61026184060971) (lf 61026184060971)) (node (lf 6912811079) (lf 1044909887320424456) (lf 6912811079) (lf 6912811079)) (lf 15638241445)) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 92487031319405306755432466) (lf 864786797510000686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 1098959680723943444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144045712696983758))) (node (node (node (lf 11074117765) (lf 8523620417) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599102173218) (lf 86871619387416) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35737953443865) (lf 109963377180726) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023647) (lf 1044942872669356088) (lf 2023647) (lf 2023647))) (node (node (lf 42333143965709) (lf 3178801) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447385737) (lf 11543707676) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216672799) (lf 1144037459111116896) (lf 69823216672799) (lf 69823216672799)) (lf 12986944728738600517712)) (node (node (lf 97316510998665) (lf 3408225) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585039) (lf 1008893186003435550) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485877768) (lf 1071944681640542220) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257831)) (node (node (lf 88520954929301) (lf 13825761358) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579237) (lf 109962706485320) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 846770199171924010) (lf 5436465229) (lf 5436465229)) (lf 860209))) (node (node (node (lf 13356032135) (lf 3211529) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 7379481339386699038744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94905178124557991190806554) (lf 112162668904506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15101272277)) (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 6862972516324592599178) (lf 927847081589604380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115557105825) (lf 950356289807319082) (lf 106115557105825) (lf 106115557105825)) (lf 942187)) (node (node (lf 12013723795) (lf 3228021) (lf 12013723795) (lf 12013723795)) (node (lf 1071953480082833550) (lf 95668786282536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893214411) (lf 747675607630135310) (lf 13893214411) (lf 13893214411)) (lf 1925227)) (node (node (lf 12550627475) (lf 83572547584016) (lf 12550627475) (lf 12550627475)) (node (lf 93089501971846011145191444) (lf 6863008546213539004462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223377) (lf 114359947362360) (lf 6510223377) (lf 6510223377)) (lf 13724904574675183108148)))) (node (node (node (node (lf 1138821) (lf 66528440295481) (lf 1138821) (lf 1138821)) (node (lf 999887088878043278) (lf 98965710602256) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 65424767508531) (lf 819754096281436212) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 1098968476816965668) (lf 1744981) (lf 1744981))) (node (node (lf 110512261111941) (lf 3375389) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (node (lf 1423172670715232284) (lf 12885884992) (lf 1423172670715232284) (lf 1423172670715232284)) (lf 2056413)) (node (node (lf 7600842263877932630150) (lf 3408201) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 1144008873956327454) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111478853765) (lf 720657313366704136) (lf 117111478853765) (lf 117111478853765)) (lf 7852597349)) (node (node (lf 810731505810817156) (lf 10940039198) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751766673) (lf 9371873823335123632168) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306960629957) (lf 6936714443421567451156) (lf 130306960629957) (lf 130306960629957)) (lf 1067481769849749676))) (node (node (node (lf 4630585349) (lf 8523735103) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079184) (lf 123154966773776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35737953558569) (lf 139650057355316) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 96761184452656) (lf 729111) (lf 729111))) (node (node (lf 2885804043) (lf 3309861) (lf 2885804043) (lf 2885804043)) (node (lf 57728186064937) (lf 810740295393411100) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956087) (lf 139651667968076) (lf 69823350956087) (lf 69823350956087)) (lf 15101305045)) (node (node (lf 10035389090457605734408) (lf 3473749) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34637904994319) (lf 837756400163045406) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503843527) (lf 9002893888271801679880) (lf 15503843527) (lf 15503843527)) (lf 16443547845)) (node (node (lf 10671546503) (lf 12483584058) (lf 10671546503) (lf 10671546503)) (node (lf 102816485367955) (lf 864790096044884020) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967751) (lf 792723705108496420) (lf 131405666967751) (lf 131405666967751)) (lf 1144045712428351662))) (node (node (node (lf 13221798021) (lf 794689) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 7084306412609045069848) (lf 99517413531813) (lf 99517413531813)) (node (lf 94298575369917379513745432) (lf 1008906380142968886) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 9076798002143725928598)) (node (node (lf 9887797112474035109892) (lf 3227955) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1044931881915957384) (lf 11677319196) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 96114251522628260181950494) (lf 950352988990685192) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8302034753247350751392)) (node (node (lf 97317584773257) (lf 3539297) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403519221931) (lf 783720904437121064) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 1044912086343680012) (lf 114912455598217) (lf 114912455598217)) (lf 15503777959)) (node (node (lf 720660063086346376) (lf 123158389522528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 64324987412517) (lf 113261241368654) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223439) (lf 846773497706807344) (lf 6510223439) (lf 6510223439)) (lf 7852679219))) (node (node (node (lf 40133852274697) (lf 3244301) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952419553314) (lf 7084360455804573614104) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (lf 15101272217)) (node (node (lf 43433863667727) (lf 3162431) (lf 43433863667727) (lf 43433863667727)) (node (lf 8633913991695749628042) (lf 109959216431132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115489988768) (lf 116009885745194) (lf 106115489988768) (lf 106115489988768)) (lf 1925349)) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 810740299956912168) (lf 3288719401) (lf 3288719401)) (node (lf 8634004080183119200394) (lf 846754799298215950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040960235)) (node (node (lf 33537050976269) (lf 711647914015047696) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702859460787) (lf 7084387489496965791790) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 1098981673909780540) (lf 114912858284177) (lf 114912858284177)) (lf 134706416615604)))) (node (node (node (node (lf 1138823) (lf 8121032761) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 100065222246416) (lf 106113677910169) (lf 106113677910169)) (node (lf 93696104730989123407757334) (lf 7822284277342989189172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 6936768496512700645414) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110512261243017) (lf 3490077) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241189) (lf 113259898847256) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557138605) (lf 116561655005256) (lf 106115557138605) (lf 106115557138605)) (lf 2056403)) (node (node (lf 9346855575561) (lf 3375437) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707655931444491223180) (lf 6715425577628246376478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125908377182341) (lf 7674584199774221926408) (lf 125908377182341) (lf 125908377182341)) (lf 7315693637)) (node (node (lf 954862087049461892) (lf 98967589773364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912512144) (lf 123156577386536) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8117504253868195217548) (lf 6494019607249497178132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449731119))) (node (node (node (lf 2483200005) (lf 140204511707358) (lf 2483200005) (lf 2483200005)) (node (lf 352291) (lf 139647641436176) (lf 352291) (lf 352291)) (node (lf 66524279136297) (lf 837769594302578742) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 9003056039848619868208) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 13624254603) (lf 3227943) (lf 13624254603) (lf 13624254603)) (node (lf 97318121824421) (lf 900812289282998300) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576148527) (lf 13825409102) (lf 34638576148527) (lf 34638576148527)) (lf 794719)) (node (node (lf 114908697059469) (lf 3408215) (lf 114908697059469) (lf 114908697059469)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 40136939708425) (lf 9002947931467330224136) (lf 40136939708425) (lf 40136939708425)) (lf 7449944167)) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 133603213598867) (lf 864791195556511798) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532684431) (lf 792724804620124198) (lf 131405532684431) (lf 131405532684431)) (lf 909417))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (node (lf 94300641436780481776779288) (lf 1144014369366933558) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 8120901717)) (node (node (lf 95117487743109) (lf 3408183) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994736874783047434250) (lf 12080021532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 35738356228145) (lf 1004417075240370184) (lf 35738356228145) (lf 35738356228145)) (lf 843877)) (node (node (lf 6493974569610265067656) (lf 3260777) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 96218744414351) (lf 864785697729937448) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 8781587004781436207116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 66527500509225)) (node (node (lf 972865490711134344) (lf 1597560) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 64325524332597) (lf 14228488276) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436448841) (lf 97867272749106) (lf 5436448841) (lf 5436448841)) (lf 16577880243))) (node (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 810731503863889944) (lf 100617059377319) (lf 100617059377319)) (node (lf 1126003273486450842) (lf 12483231802) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 761931)) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577771) (lf 14227767324) (lf 130304007577771) (lf 130304007577771)) (node (lf 1614019) (lf 1062965521945559082) (lf 1614019) (lf 1614019)) (lf 1925351)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416572945) (lf 100066832859176) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551661581) (lf 846754799432466446) (lf 59928551661581) (lf 59928551661581)) (lf 16040943787)) (node (node (lf 10478164998020038606860) (lf 756683910288834576) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103915996881045) (lf 864786794020339758) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 1099005863165591656) (lf 123709085556881) (lf 123709085556881)) (lf 134705476960436)))) (node (node (node (node (lf 1204363) (lf 8523833403) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 9371783738148436525072) (lf 123708011454623) (lf 123708011454623)) (node (lf 135252212596902) (lf 112162266251316) (lf 135252212596902) (lf 135252212596902)) (node (lf 134704470204565) (lf 1044926379994841126) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379454317793297612932) (lf 3440927) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833174537) (lf 1008889887468552216) (lf 31338833174537) (lf 31338833174537)) (node (lf 103916332548268) (lf 139651399532616) (lf 103916332548268) (lf 103916332548268)) (lf 2056347)) (node (node (lf 44533509398543) (lf 3359055) (lf 44533509398543) (lf 44533509398543)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 8412670170696942895236) (lf 7674647250169005228040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6778560549)) (node (node (lf 3691192343) (lf 95668451344430) (lf 3691192343) (lf 3691192343)) (node (lf 30240126951443) (lf 139649252048936) (lf 30240126951443) (lf 30240126951443)) (node (lf 8707854109071898083468) (lf 9002812830075578630164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140203773452495))) (node (node (node (lf 10000343173) (lf 8523817057) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 864774695634042904) (lf 1400995) (lf 1400995)) (node (lf 66524816023605) (lf 7600923349557583544374) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777815) (lf 846774590641766450) (lf 1777815) (lf 1777815))) (node (node (lf 13624500363) (lf 3195179) (lf 13624500363) (lf 13624500363)) (node (lf 128104984289447) (lf 95669054717980) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216705583) (lf 123159530176596) (lf 69823216705583) (lf 69823216705583)) (lf 1827023)) (node (node (lf 97317584773263) (lf 3359067) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026049810447) (lf 112160789856286) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259970569) (lf 87970325970956) (lf 57729259970569) (lf 57729259970569)) (lf 6912794663)) (node (node (lf 10330573011789929414664) (lf 1144024269602144328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8929061900174174208146) (lf 102266125090874) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125265038) (lf 1071947981517602854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7315726385))) (node (node (node (lf 13355786375) (lf 3293443) (lf 13355786375) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 94568201519128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638710399019) (lf 105565599039546) (lf 34638710399019) (lf 34638710399019)) (lf 6510288921)) (node (node (lf 918813498284261508) (lf 3211577) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218878664843) (lf 12214255644) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362575929) (lf 950352989795991572) (lf 4362575929) (lf 4362575929)) (lf 827427)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 792729753094504590) (lf 6641611585233067819048) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8560262142083443753096) (lf 792721504877281294) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108541542568)) (node (node (lf 3959676955) (lf 6641512492847125954576) (lf 3959676955) (lf 3959676955)) (node (lf 33538661720085) (lf 6862999539014284247086) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 1062947379332612146) (lf 5436448785) (lf 5436448785)) (lf 66528306045013))) (node (node (node (lf 84122371432583) (lf 3522833) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 8264961083723387158552) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548349) (lf 918839885153534016) (lf 1548349) (lf 1548349)) (lf 680011)) (node (node (lf 96217938911371) (lf 3506497) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511141) (lf 6715371534432717832222) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734412161093) (lf 1098994320172548156) (lf 46734412161093) (lf 46734412161093)) (lf 1990891)) (node (node (lf 83418980840616371656237060) (lf 13087408144) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526761) (lf 864783495485456424) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947084) (lf 738678309751390228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742797)) (node (node (lf 10551960965571011592206) (lf 927836090902626320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 846776247694688404) (lf 927837188803641390) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008921229322158224) (lf 6567833613938326896676) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783987))))))
set_option maxRecDepth 524288 in
private def p29030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c68a84d1063e342c565c13f072916660ae823b00961664699872d04c6099c16283c307e20ff46988d1f1a6e1c3c565459f916a25dc466459980960574692823b0b32341c2cf83c307ee0fc41fe8d291a3e34dc11c87cf0e2a2b2c13186ef0e4e34c440a87e312c6214c4658b590746116c2308d1b016a0bb25acc40b1a552b2e3e7823916b234922cfc5991a0e012c0ae8d250476099c12f86f10e161c9c39882b71a6234dc68c859f1a362b2c1e583d71a3e34a40b28e53032e063c0d4866b03ae139c2504acb9a6e20541478acb01ba052468a4acb8e72007c0588d0b1d6622cc4298963032e183c3f4459f82ba08ec0258e5704be166468380b505d60e1c74d45998b32167c68d804b02ba34941e183f107fa347c69b82390f9e1c545658ed316b30a3c15b82c51a3234c420688150fc6258c42988b31196157c569c00707492b2e69b80c30efa0574692823b1a5a05fc2bb8acb04c60b14698881517952b2e0ae8d2504761bb4377872704ae34c45ac82a11a320d2c4aac28912a3005c175459f8156166456983f71a511666061877d00960574692823b04ce1c9c39987311a6234b469b8577102a2f2c0bfc59f0d1a16620aec23b06060bfc18082f11a6634a46838d1b0ed602ac76a89511a5a1ccc0bf8265051e0dfc15b82c51a3234946988739159634440ae81970e1a13dc307861f1a6e0f5c40a87e912ca259c42b885b12aa25743ac87810a6a15c428e415d846e05740b28d1f08c2103416c88c112d60f1446783a0959734946838d2903de0f5456583351a5505fe4a88d2d0e660c0c69982ff1a520c0468382f11a363b54055876b07862b4c6888ebd1a3e0fcc69b87151a6e349468880ab0ed608dc0bf8853117a0b64439c45f1a5521b64a1887282ff00c40f784f710da22044748963019e123c2b885210c1e05fc22587e89d7b00c40f784f7015608dc230815f05b222f4429886d1102033c0be85710c1e1482569c3c30ed608dc1f883fd1a4a347c69b84610e2a1f3c16c88bd1182214c42d88e912c6233c24587e308660e8a4a8c3011a0e0bc468d80ab060634cc3b5823705fe34a438b857712a23af468f846105b22b4c45e4ebd806a13d41f883f31a2234dc0f78613019e1414482c86f12d624124a8c3011a0e00d41818d330aee1c5c27a82ff1a520bc468d8ed501561dac11b823b12a2099437887311a6e1e044ad895d10a6216c45e890505b2141422d84610c26347c75e8d1092a30c0468383031a6615dc38b82ff05e2346c3b5823b051e0dfc15b82c5071a34646928d310e722544569c85312b61e024a8cd331a0e15dc38b84fd09ea02ac3b582371a5222cc45e89511d660b5c16c86eb1a160ce422d84610f9a34d468f83bf0032007c0b2810f1a2216d40f783d50b322b4a76ac0ab0ed608dc11d80110052013c12c804b1a5a344427a87170aee07bc067886d10de214c42d88bd120a0b64282845b08c2184c68f8d370e6f1f541df425d809634440238d070052004400784f504761bbc378870b0e4e1cb4398825d1a6234cc69b85770c261414481890510a6216c45988bd12a221bc39b8d1b046e1dac05582d9019e116c0f7849f1a511cde175831f069e0d341a58d351a1634643b4873700ae08d437582750f9e10241de8d1e9da708ec027873304c53b4640b8d249d9f10346924ecd92d622aa765c719006e0932764c1651d8f1f5423483be9d7f3afc6888ec59a4a0f541e483dd1a52347c69b84691d871cc4760c7d5077e00441334ebf8096099c37887311a4a34dc1eb83cb1a52347c2348ebd82ca0efa4cdc99b04ce1cb475dc7bf1a653ae64368903019e05dc2824eb786560cb475acd0b1a6a02ec3bb82ea8f231abc33386ce8f1b1e3437787909d6708dc02b833704e13ac643b8eaf92f6226a756c7250eb9044e31b889f12e224e2088c111002e044a755c7d507e61fca526c4490866112c5264ea99a52137c6924d2f89ea00ec28285011a5e14e43098d109a5f34dc29c8d2e9d4f2d6c3aa8bc69d4b0b3c16487270eb93a8e3ea87230fd93a8605d877105dd244e4b089128643346468e83211a351d9635e866d0bf21b3a3b1c7650dda1d8a74fc6bd0c0e199c3274e9d8d7a17ac2b385ba9d3702d417a80dc9d331ddc3d548299052209c3844e979cda084c74ac1e3004d157e39c82728ab3157c31d85589d2713dc30f872f0a411dce3ba87730d413a4633881d49d1f19c40eb4e8d92f224aa745c6ab0c2e07cc744c92d1d0f25c44494e85959609dc5684e83912225e44a34e81890e10fc2724e7f8ac615ea73ec66d0d7a17b473c868d0d9939ee0c581d48bd31afc29585670bd216ea2dfc6bd0bda14ac2df4e798a561af42f685ba9cef209441b4e758d7a17cc35886cc9ce720943ec83be9ce31ddc17747af8df21bfc3ec87ab10751eb63d786f70f5939be0e18475913625ec44241d983ba121423241cf83b218fc0e7447388ea1a7c2394e6d835607841094e6b8f321e6c0874e6986ba0a32733c7230eb939961bd85df018e04aa731c6bb03b63972730c1e50419397e1ce84149cbb12b472d4c0f9cba303c620842b183139765468a81085229da607c43d0862303a72dc1a10401396669a8d330f6a347205bc0b3016e1a8272bc7030dde012c1334e55846e0cf422f82d49ca705941de4e5184660922727c04501bd) (q (ReplayFast.packedGroup 6 0x98212ec3c304ba08ec774872d04c20994186804b1a523b6676c8d10872734cc0ae8d1d0e4e0e4a779c23b009e1ccc13247158e2a15dc3c0425d84ba347c69283c50c363bc66948eef861a3ba24cdc23b04ce1ccc696872d1a66057468e8d0702fe15dc4cd4eed808e099a30dc3c304760f241e58d110c3634da775cd25078608ec1e283c9079634a46888d3705f2186e025873104cd16de30d861f0c9e15641dac4f900c616dc3a4853284bb0f0c0ae8d1d04760974688804b076a099c75dc7270e5a3aec69845998ed60b521dacd250b32097468883c302ba347411d83b51ca61f5469b83d71a520c342498d331a56135c3df8d31057634642088c42876b166412983c3076a3ba41868d2907ae1fbc69b47c38f8634ca774cd33069b05741a64ee58a0634b22ccc25d1a2205941e1823b0e6e34dc69283d71a520c34699816504760efc3eb83b90096057468e8599031e3b8e0d484248c3b1cdc69b83d71a490a0e11d8e5302ca012c6698cd7050613ec350861d032d0a0e384802705061c2401388071db706cc212425d84ba346c75f82f91a523b661ea8d249d8b007c17083be9d7f08ec1e18ec484bb0f0c12e84091d7e3b6469b83dd1a493b6611d87310faa099c00883bc9dab1f543f7425d84ba3afe75f8d249d830b1416a8d070ed60c3c6994ebf82ba0f54694830d1d730d34699459985760e4e3df8d30869b1f0c68e425d9a4a0f7412e8d36858b02ac169425d851e0f0c0ae8d1d04761cc43ea8267002a00a4023804f1a0e34b405584f51a560c8c16988bd117e214c42b88b504ba346415d8d310e223ae43df85711db1097627a826f0dae1cd439d8eb90e1234d42bb876f1a65057611d815d1a4a1664688834d07860f2475f83dd04ba347c68d8d37051e0adc16287d5046e1cc468c8d3104ce1ce400880470e6e0ef4683845b081234ac55f826f1d8222d44bb88be869b34ac1a68ee3056e097476a839292ab0adc11d834b1db6098c37686ef12a93b8e15b825d02ba08ec11b82391a36347c1a58edb04c61bb437782870752123276dc00d001e0a2437b82ea9dab0adc12e815d0476116c5628d1b0696123417386ef001e098a562c45f08c62b12246c34b05d109760ae8ed31a5a08ec130825d04bd0e4e2cc8d1102ba0d3415b8ed31a5a0e4c69b86130e36349411d848d001e005c05282630dda1c9c39682891a6234cc18f834b102a346c3b582db117a214c76a4ac59a3e0fac694448d8b3205741a682b71da634b41c98d371a4a08ec246804704c61c9c69888151a22184c38d803909ea1fa44b4885d120e141468a85710292037a479cedb091512362cc8d1102ba0d3415b8ed31a4a08ec683848d0812102c68f83eb1a52134c562872d04c60034142831f06963b7468d448d9a0e1664688815d069a0adc7698d2d072634dc309871b1a4a23cc1f58d2909a62b140f7872d091a23ac42d89670fd220546988ec78e8e1d7a479cd111a6e184c38d80391a4a347c201815f0f9e3b7c46588531102258c0bd87e51a2a113422584e716ad0e4e1a682b70b3234440ae8d2504761cc41318261008e0fcc1fc8d071a3e34a40f7815f08ba102c26983a11196214c4748488869b1664688815d1a4a08ec68c8235072634dc3988d2b08220d3469483f904c2099c14782c5001e00440238d311a0e1ce44798abf04de22d442b88bf119a3b0468d8edf1d8e347a76fc15f07413b0605582db0ece1dac3c48d32957f0cd47728d1a91e7116c39b8d1f08c6346c17687710eee34cc45bc7b11a690d3669583931a6e1cc40ae823b069a116c22e8d1f07e63b021a6c23b02ba34646958edf1a363b9469284d3082208d42cc8d111dc6341c0f78abf069e0d3469a8d0b0e76015c13a88b710b623cc773c82f09952afe11d8d2b157e3b9618f834306823ad2771cd1902ba34946958411072634dc39882350b32344411d8047016a098c133828f058a0fcc6988d1f0e72057c1d088cd10ae22d4137831f06863b8617587771a693b7e0ae8d251a56134c68c8411072634dc39882350b32344411d833508be3b74683804704c6099c14782c507e634c468f873902be09bc2cf83a09dbb07bc05584891db70b4c72bced711d12b2e3b8878887273464692839312cb1044695495789ee013c399851c8e1f1bfc3c4455f89ee013c399851e8727346472b8d1f0b3234440ae8d2504760e4c14782c51a621c3c40a87390abe183c3098d2d09ee013c399851f04ce14d41f5875912ae21744708ea908a1157e68c8393058a34c439c815d1a4a2054387828f046a3b6c42988b304de157c18f80571a162b2c46f885712ca1fa2565cd2508a213445658d149db71c3c76ac9630fd10e4e2cc8d1102ba34947698d2d0e36184c76a8d31102a0e4c3f44ed98f1a34ca1c9c2a10e7208d44b1896510a6215c45988df04de114418f84d107253b562cc8d1102ba3b4c69686131cae347c11d872704c6098402383eb1a0e34a40f78ed4958b341c68881ef158a34b276bc97511793b56694871b1a4a3aa475ec8130fd2259c42d88eb091d1e2e3b8878a958b34cc0bf85771589395e11a85991a220574692815f0f9e10341d288cb10a6258c72b8ed31a5a1c6c30988130fc9395e0ae8d25081a08d43e785991a22057c1d288cd10ae22d4465885311ba0a3c1628d31102a1ce42af845104de) (ReplayFast.packedGroup 6 0xef405880bd0dfe209c68383190d423b743c38d110d66065a778c283014a218c0ae83211a32346c11b828f061a34cc3b582d7117e215c45a896504dd3ae614184e1049e094c431815d06421cd47788eb590c6346c12e823b08fe3ad44398bde9d6b00840f4882908f11386052886302ba0c8468c8d1b046e097468e8ba11d6a116c16988bd1182214c42d88e9119e13843718d251df6347c1f58d2909ba122a270c0a510c6346c11b815d06423ad422d82d3117e215c45a825d17423464141828f04de3acc68580b11e0234442708d2907d63ae2780c3f11d733b3c68f44e19a0e218c68d823704ba05742708d1c9d6b057443183211d69167e1d2859f04d92146428800a9d6b218c68d825d17423bdc5d2486382ba3474692886309ae34aa431c8631a55266e3b88e5890c73ae46928283051e057468e823b10c6214c459899b1a3208d41948411119609bc136873b00ae3ad24cdcf01016a02ec4cd4f0185060aec6988eb902ba347411d87bf0f7234cc69a877106b20baa565c35700c20bac37b828c9337341c14182bb1a623ae40ae8d1d1a1605641978119133627ea4b3c48b1a51218e463886305060a3c0ae8d1d016a02ec6838d0b065e04641be486382ba2b2c43188c70506259c12a8eb9051e057468e823b05d60c7c1be8e59022a0d6c06e8d0b0232341a565c28312ce095c75c8aca92cf3ae40ae823b12ce3c043938267008e3c0c1ad8acb1cb13c0e683825d02ba34746858159023227f2780c9670506057468e8d31059e266e1ac87b91a69259e75c828302ba08ec4b38d19057634c44cd82eb0ee2218a4cdceb913353bfe15d87c71a613bf60f384769d73057475c4efb846a10341d14ee9916625d4463837c9337003c05a899a90ab21540054eb792d623aa4b3c25d02ba347411d8eb71741232e18f8235082209bc136873b00ae34d41ad8d0a90c71ddc72c485d89a2127236fc60f0c2634b430ec4f70a431644290461b89ea1c6c30985048b1f08ec02583f704cd16162c785850d41100e4ba88ca8727135422f848885f7070c17cc86311190a0e69282f91a52186c69b815d1a3a13741c98d071dd2187436c86df0e3634b47698ef305f6346c14180ab05ae22f442988e90fd234441f884028fd3341c694825d03de123a30ecee90e5a0e4c683815d1a3a0be469484dd0c3634dc12e823b08061fa430e826505f60fc468d82831a2208dc05581ef0062123c47488eb11da214c42d885d117a259c43882d7019e1b9c2b887e70c1e184c6968ebd89ee14823f4c3931a0e057468e82f91a52137430d8d3704ba013c0258d2d1a2207bc3098ebc8fcb204c3f444039dd21cb417c861b0476347c3f2861d04c2012c20147e584723ba40ae8d1d05f234a426e825d05f6346c14187e49df3019c3274ef590261f8a72bc95f12d11f962308ec11cae122a1c9c0470c3a0c3c1c987e49d7721cc76047e59a66057468e87bf1cb234c43c5c7410ebd18760ae8d1d04763aec13142f98c3634dc0ae8d1d0476349417c80470616098c3938d31055e20545ad42f98c3a34941f58d1f07ee344430d8d3704ba341c01882f91da634b427a871b0c260e9c28285710fca15dc699872d0f151f9668382f91da634b430d8d370e3618741fb8d11006213d4309825d07d6347c69283a70a0a057c3e7815d1a3a346c1418ef510a62204463896302f605f43f280c7089a112c1be4ef58c3a0fac68f8239117a3bdc16243a782be1f3c11c8903120e214c42e88cb110625a477a83a485f318741fb8d1107d6347c0af861b1a6e1f3c11c825d05f20c3468d82831a661dac05582d71182216c46783a71def2b146954ef58fca10e40bd461d82ba347475d861b1a6e3bcc696871b09ea08ec130826505f20c2c18680290096346c1418d071a66344411b80ab0ed615dc30982d70a0a22f44ba89028c3708ec398861b0c3a34a41fc82f904c1187630d815d0c3a3ae617d8eb89dd701841444edf92ee232276ccd351a1602ec7384ebf9a320a1414380170dee0bba5acc7471a611876398825d02ba347411d826104c60ff41f980471a22349468f8d0703de137430e845d1a55187611c848911d2214c4658b591dbd186e398825d02ba347411d8d1b046e0a0c30d826104c60ff41f983f9008e34446928d1f1a52341c26e84611db9186e0ae8eb91a361cc411d830d1a52186c22d84611a3e0fcc39b801104c9186e1878d07061a34a41418d1b046e09740ae8d1d0c360ff46888d2509ba3b72141cd1b02ba3474190832505060184685461b861e341c1868d291a3608dc398825d02ba347411d8265001a012c688828309c3138476e42839a36057468e823b063e0c8419382890e9634d212ec28304ba116c1e1823b0c3a349430d8d1f1d8634dc1ee8ebe9d8708ec7614ebf9a22012c0b282670de20efa30ecd250c3a347c141825d08b60f0c11d834d1a660c3469483d507ae344469b81650e6d1876141861d04ba346c2308ef08c3b0be4694861d1dd6347a30ec61d02ca3b6230ec28304ba116c1e1823b0c3911be4ba88b285070f0c11d82370472346c68f8ef51a4a3afc12982f91a520f541eb8d111a6e059439b87d505c20b8c238846f05053afe69282391a3e08dc68d83c304763afc688804b02ca099c3788731077e34dc23483d71a513bd611b8d1b078608ec774872d05f6))) (q (q (ReplayFast.packedGroup 6 0x34ac11988a7032a0b5c16986d90ed6117c7288d331a520c1c36d41959182216c46781951a3222fc42b88b5114e016468b80331a56016468b823304ba394436b826f0822349212ec0591a2e0a4c69241e98cd2193a0cac903114e016468b80331a560654698874703d2347c12e83c3050639441a68d2d09c234cc1b08d2d051e1f542cf46db9a3a0a8c692459f8e4213d43b085350a06183c3fa44e189ea016468b88a700663944147895b12061dac2bb87150a0234dc29a87230ec10d361e180591a2e0d3469b8d2507b234440b28393809a187c0cb434d80b20d3468b43619a6e0d361ed8d2485070f0c02c8d170e161c7438f8d371a5a1f543fa861f1a4a0f64688425d8e8e016468b8233049a0914385828f0ebd07a645380591a2e00cc119846303d2093436d83a3081634920f4c0591a2e0f1c6924195914e016468b80330e2639441548d2482bb1f54729405980b2057468e8eff050505f60f481e7004d0166431815d0642346468d823705060a3c12e8d25059e1c9c02c817d1a3e103413788b510ae22fc46681951a52118477d86e705a906560ca88631a3608dc12e823b0b1e34440af83a50dce1f3c16b8d3701560fe47768d06832b218c68d82371d820d3423080ab1a520c2c683417d80b23494431815d0642346468d823705060a3c695841104de22d442b88bf02fa3b0422f8d2906160c346838d3301561dac16b417d85060a3c4318d1b046e34640ae832100b23494695841104de22cc42988e91a3a135c12e817d07d62b144b3417d85060a3c6928d191a56104412e815d10c6346c11b832100b209bc4598853116a215c45f8903059e1c9c11d89971742099c1b08029008e013c02587411a0e34b46888ea501560b1429a82d708b61b6476185030c2634da081c00505ad01666928d1912ca0e4c0ae88631a36347402c80ab1a0e0c3c3e1405985060e4c12782511a321cd437286e10dae3494081886302ba0c8468d8237051e097468e823b104e0b5c68f88bd117e214c42b88dd120622d4136800100a234ac26b8059089e34440db8165032a3a94013860f0a6a13dc77240599a32218c0ae83211a3608dc141828f0dc20b5c45f8857116a09b402c8057000e000447888bd10a6237444088271a3e0e4c127873d0e7e0b3c3938d2504ba347466a8cd109ae114422786650c6e24e4430889f1026335469b87d50fe620f430784cb099a05f40ee81fe87271cd437286e10dae0a0c0ae82cf0e4e218c1908d1b046e0e4c0148047009e012c6838d2d1a2202ac41382d71a3e22f442989031d4a14d4281860f0c263aac69b43938dc60a0c0ae82cf0e4e218c1908d191a3608dc147825d0476099c1c984e11a520fac2c78d1f1a22209c0af80050b3d138611d828302ba0b3c39382670dc2218c1908d1b046e138477b82d489c3057468e8d2509ba0e4c11d8283059e1c9c1338d1910c60c8468d8237051e097445e88bf10a6215c46e88b508a209b400288271a3e0fcc4098d36872734944b28d1882071f9c37184e11a3e040c007886302ba0c84141828f1a3a08ec69282cf0e4e099c1f883eb07e634446948d3709ba2b4c45e8853118e23a44ad896306fa04545ef87e70dae0e4c68581191a0e03942b886df0f0234ca36fc25d0dbd0e4e4318d1b04ba057468e80b11a0e34ac0f783928fcf057468e8d2509c2347c007823b02060a0c167872704ce0fac69484dd10c60a3c56988bd10a623a41f88d110fce34643f48d1a97bf003c11d810305060574167872704ce2b4c45e885311d2347469284e11a3e0fac69484dd07e234443f388631a32346c14786e10fd33acc68580b10fd12b4e052886302ba0c8468d82371dee0b4a3f3c4e11a3e040c052800f10c605741908d1b046e097468e823b116622d4429885711d2258c45f82d70db21b9c3b58d330e5a099c1f883eb07e634946888d291a6e13743f486df8dbe1f9a270c103014a218c0ae83211a32346c11b825d09c222d442b88bf119a0b4c16b84610dce1dac6948d330e5a163c6888d2502be10341d244e1814a209c431815d06421382413c86302ba0c8468c8d1b046e0a0c147825d0dc21b8c16b88bf1182215c42d8d25116a233c5694103814a218c0ae83211a32346c11b8283051e09740818d1f069a22fc460885710b622d446788270dc63494569c40d15a609b2413c86302ba0c8405281031a3e0d3445f8857116a138668c8d1b046e0a0c1478ecf04dd0d364318d1b046e3b0416b84610ed634a41868d328207040c7778d290506093c00f886302ba0c8468c8d1b046e0a3c11d834d04de3acc2048d0b07720ef405c882708f10d364318d1b046e22d442b88bf1d75040e7778d2909c20294431815d0642346468d823705060a3c68e86e10e6a1cec16b8d35117a22fc42988571a4a231c47884dd06fa0d34699830f0ede341c08c8d0b02061e9c695882d08be104426544e19a4a0a0c270824f014a218c0ae83211a32346c11b828f04ba3ad468f840d17be34a41868d330ed60b5c45f88c110ae216c45a88cf04de09b43718ad297bf11fc230847317bd3ad614184e1049e094c00f886302ba0c8468e823b1d723bc469484dd1dba0efc37c8eb49dbb34a4141824f04a6029400f800f10c605741908d191a3608dc147825d0476334c66b845b03d20b4c45f8857116a09bc75984091a16) (ReplayFast.packedGroup 6 0x3442440c7210e8e0afc3af48639a4a136422c8817102634c469b872107de3b522cfc1b705b20654692824100b2345c1498411157e167c36fc23311ba23844ba895f116622b4137826d0dae0004125445385b234ac02c8d1704661c642298d310ed21b7c470895f115a091a3b4c0591a2e0b640ca8d25048208cc14782931a321d1c4298d0b0e2a346c3b580af06760b5c460896b11563b2c68883ed093d1c561a582e7002e0a2236fcd2b08a634c402c8d170e3206dc16c8d2b1a4a09041198247114e25d445988bd091e346c3b5859f0812104468c8747057e214c1438d0b063e1da22cfc4d9089d123e0db82d91a560654692824119ae1e0417382e9002e003c00f802101761bfc3bb83c11a1634d420481a9068e113c74b8ba5094e2c12229cd2500b2345c1548719036e0b640ca8233048e229c454897512ee22cc45e88df1da2116422a84ab09462e942cc87811a350b6669280591a2e0f641ed8d11091e34da0cac195060e34cc16c87bd1a610b660ca82f31a3634941208d2b0b3e1c5468c833b08a506560ca8d1b05ee34cc16c87b31a69123e120886288a7214c68542d99a4a065468d80591a2e08cc69483d305ee34cc38c82f51a0e00cc12688a712ea22cc3c088ab12d623ac16c81b70eee114c69b8d2b09a6123a290c72f0fdd114e02c8d170466349469483d30e3200cc12688ab12d623ac454897711be0904754881309161164229845b051e0a4c2048ebe891f1f5469280591a2e0f4c120848f091607bc22d8d1105de0fd476241959a4a06542cf8d18832b349402c8d171a520f4c1208233032a14841548d3110a6342c69580af0676231a290cd2500b2345c1e982d9036e0c2445388a912ea25dc45e88df0a420b6c1a986de85b7090402c8d170466233c143801900c21be43a583c11a1634d422d80af0eda0cfc16d41959a4a016468b8d2907a608cc147837f0612229c4ba88bd032a1d2c4668d351a16216e3b6833f0ed302bc16b419585b206dc694828f1a4a016468b83d3061222a44bb88df0a420dfc120828d00c2342c69580af06760652290cd2500b2345c1e98409089e134c69542d984821da468d885b1a321484030835105b234a4467838b11da233414642d985b22202476c2d910b6346429083510ed2346c69280591a2e34ac38a8d2907a6134c22f8be107522fba16cc24110b6346429088531a6201841a887370ed2346c69280591a2e0b6469483d3119a0a342048d2b09a62182466c0610e6e349402c8d1707a60c244538975117a2332467c7371a4a016468b83d30612229c4ba88bd04820a24466c74b0dbd214e1a88747057e3baa39bcd250482016468b828f05522d6414442d98ed2346c1828d070156016468b8033060e34cc3b5871910b6346429083511a4a09041198249114e22a44ba8977117a237c16c845b1a5612dc19e84a51a6a1d2c77582bf1a62233446787371a6e0f6c42948cf9a4a0f0c1f78451102a34da466cd2500b2345c0b28d1107b22182290c7691a36342c290833b1a5514863b48d1b015e2332184c0591a2e08cc290419580b2345c1198d2b08be0b4c46088bd12d625d44558195048e341c38c83091a65233669280591a2e220469483d30ed2346c1198d2b118f134c22f88f291031da438a8d1a90b71da468d859f1a491f9e02b83370466220413886d70dc2091c3f3885a910308cc45988b512ea25dc45388bf048e1b6442d459f80b2345c14982331a560cd420887151a520f4c4138975114e1486123859f048a1c6469b85211a651c5602c8d1704660c1c1828d330e2a341a39ac3f50e6921ce4af88ec90c705941fa873690c308cc3898817048e1144454897711bd216e057833705ad09d6208827490af117c2454853902a11423f2c88312be22b23e6c6af0c491da63b482f51a0e0bcc6948d1103de0bdc69980591a2e08cc38c80331a4a34a41e9824d115625ac4758ea9091d1da669280591a2e08cc17b8d330e320bd4683803305e634a41e9824d10a622ac4b5895d04821f341fa8d370ed2059402c8d1704661c640198d2507a60934456895f12d2064430787e4868708cc149834304dd1e0602c8d1706963464695829311951da602c8d170e32003c0268d2d0aee1e043b3876905de0d3c69a47cd82ca0bcc69482f71a660bd4683885300b2345c1198719006634941e9824d115a257c4b48241077e1cdc3e68ef51a6d214e02c8d1704661c640198d2507a60934455896b11d6116c69584d30915209e45988bd04e91fa627a85770a091f9e76b88a68e7f016468b8d370e3a1e243c6872b0e4215c46968d2f1a611cf64a189088e6b1c7469b45878b0e164c35047158ed602ac0ca8ed705ad09d619a845f05aa0b4c370800504e91c2e3b587808dcf13d430985028dcb090437b86ff051a00641e04283815e0a0a36fcd351a560c9e3b68e548507016468b887305050976120831f04ba0c9600b801f051a1be41e0425d863e0904193828d003201841e08d0b0dfe0c9412e4327863e1bdc3a582ef1a6a0c9c68d46db80b2345c014803b006e34b4688861f02ca065a290c72900b2345c014803b006e00cc6968d111a0e13dc30f85208b3f08cc38e83e1048d1386053811901910d86455896b11d6122a1a6c8bd11660b5416986e1000a09c2141c23305a509761778d1a832b02ac02c8d170066)) (q (ReplayFast.packedGroup 6 0x346c69a80af05d20b4c47a895f11850ba62688ee682cf349402c8d170526346412087371742005c19d83471dc2346a0aec2e709a20b3422d819505d20a3c0b3815d07861244694830909123adc455415d82ba2b020b3c2e705d20e441c2828f059a34ac0ca8d250482016468b8cd708a6341c019832702ba2eb44fe8ba10822031c26284c31a322ec45d98b07104a079422b83bd003e059c736820d1596139c23c445784821be43eb87af051a159c03080670b750576692824100b2057468b445388a60b9c1748391070a0a3c166845b1a560654692824100b2345c1198e9b01ba346c00b801f014a02c4685833b17460b4c20888c11a3225ac15f828d115634c437c8713077a0f0c123445385ce0ba41c2828f059a34ac0ca8029064e00440068d250482016468b83bd0df21f541468d371a320f6c2088bac864f134422d80591a2e08cc1e18491048a0d8469442e985ce1344166845b032a0ba419383c3092234a41b08308864f349412080591a2e05745a842e988b60654692824100b2345c14982a91a3234c43a3828705160d2c1c4800d002e006468d8471118222f44b58975115623a417483bd0de21d7a174c4d108b6016468b823307861244694848901ba341c01981ef049a1cd468842e79a56065469282e705d20c9c22b83ed08a5115e02c8d17032a34ac17382e908ae34dc38e832707860b3422d8d2504663444203803708d2093468d88a712ea22f42388b5716a610cc5ad44719a4a090402c8d1704660a4c1548d191a621d1c42982871a160c7c05782d288af0c9c69283ef08a734a42698bb716ae10dc5e043279a4a090402c8d1702ba2ebc5d6842f16a10ba61668d2b032a34941d482e909b22eba174c2cd07520b9c69581951a4a090402c8d1719ae0f641ed83d31a2234dc6948ec908da346c26c8b5705260aa468c8d310836214c41a8d0b178a0cec4178ba706a634d2173c2cd08b634ac0ca8d250482016468b823319a6335c14782e71a360ba468c8411157e0d344ba88a7064e0ea419e83d907b60f4c6888d371a521b6c236846b04920ece38f87191a5a34cc02685851d250cf602c8d170466091c122871d0db634da193cd2509b22eda174c28f05ce346c166845b1a4a090402c8d1704660afc698871305d20c7c13b83531a6a1db416a88c112d622ac12383c302bb0f641ed8d1102ba34da174c0591a2e34c438982e71a360b3469581951a4a08cc6698cd705d210241d983a90832106c26c8baf174e0f641ed833b067a344469b8d0b1a6a1b6c2db8249115225dc46f881708ae06dc0c942e988b634ac692824100b2345c11982e9051a1d2c69a876d067a0b545d38ba3118210a44b588ab048d0ba66958d2519ae01840328d0b06762e9c5d184d3095a34a4582846b04250b9e1668d2b032a349412080591a2e335c23484711a520f4c2698309175e229c1d48975176e22cc20887811a322e9c2628bc505ce34d441d83470e9a2372173c74b0eee254414642cd9a560654692824100b2335c16c8453051e0ba4166848f1a52134c18488a712ea22cc1938bbd1332117c68d8781091a0b9c5d386e5002e003c05d84bd08323a5c584432785b20a3c1208309114e25d445e8d2509a6016417482cd1a62065468b83850e2a34cc36f8d1b08be0c9c5d28d3506761d2c68580611cd21024430471585b20a3c18488ab12d623ac69284d30e2a215c68d471580b20ba41668d31032a09042468777116d1bde2738d148dbf1dc4246448f832a218a174c28f05b20654692824100b2345c15f8d1908222afc36f82e91a52136468a845109ce204c69b83ef09310ba61208195157e349420882d900b2345c1198309114e25d4459882704de346c39d88cb1a6a1ddc174445388a634ac0ca8d250482016468b8233091e0a4c15487151a3234c468d88531a160cec05786f71a52134c22f8a5d05a62e9421a88bf06a625dc69a88f11dcd1bde69280591a2e0a4c68c82a91a621da44408d32891f34ac0ca848f1a361bdc6948863919e345237bc45f16a9123e2478d2a8b3f016468b823307de0fb469b8d110e3a00dc125448f85b20654692824100b2345c1198b51091e1e044598975114e0c2412288c71a51123e5a782e705d22afc00b86f705123462229c2d91a56114c694848f0b3e346c4318715832a349412080591a2e0a4c1548d191a621d1c38a459f84823494269819500b2345c119845f16aa0a4c1548d191a62214c685833b015e2e941698353117e34d44bb88f10b3e1024773459f96aa2ed421b8bbe891f167c12084531a52349469584d3036e0b640ca828f070a0c2445388a912ea25dc45988bd11be113c24784090822346c68c845f064e2e9469a833b0e96237668588cd80c20a322cfc4531a52349469584d305b206545de845f1a36167c14788638612229c454897512ee22cc46f848e8b3f3494269819504822ef422f8d1b00b2345c5ab859f05260ba468c86f70e29167e26980591a2e2d5c5de829308be34641a58d1a88a734ac0ca8d2500b2345c2298d330b3e3464431828f055234c439087470ec22334467c4e70939233612081cf1d1e05941f681a90771218e69281950b3e346426c81b705b2090443188e112be22b446684e7039e05941f683bf0e1f1bc438748cd85b2016468b8233110234c43898ed104963064463c03707da) (ReplayFast.packedGroup 6 0x78401347358cb6178c36346478c8e193473040fd81fa17a238ac6070f991bde48088a48dd31ac42fb86ce8dc325c446c46df92921b6e4b888888db31b04106869f106911ae35b81df0d8e25144bd819d097a11aa236c46d1135188641188210e11187e3608825107516de07d85ba8b3f181c35986248b33181c31245938a0e18822c8c7210f11161e6f184dd1ba116163038620899f077424181f4899b07d4265c2fd110d0b660ed819d05b20802247c4750381028e0ce834c8143028400680a2891b1e6c3d08708891305c4192c605064911c61ce8e3e88db25ec4a2446b91360802234c6c308af06c410643318cb218141984453929a23fa20dc11703e50ece1d4842086c306c473043578a5615721a6c6bb094e077c100434b871213c21a3c549068724ac19ec979121d0cee4b8892c866318640e0832f925625e444343278d8220d2192c619064724b44b8889303e90c860d481d28613253445142fd92f22242176c1a905cf201421042db83b6398c16cc1f505a7226c4bd888e859b069473042c58d7a1e42141c1e30419092601d824884eb1acc283862284bb1d3c3a6864e832b20940b3c8051069057616e84a0826b1cbc30f87f682071c843af40e58e461d7a057c7290f1102ae09a80dc80b334ac057831f015634640b382d9032a229c4ba88bd1166349402c8d1702ba347415182330822232c137826d1a361b8408140af80b2057405582c91a32059c16c8195114e25d445e88b31a4a345c68e82a3046602bc68d83211a56135c13a83311a5102be05783271a1502be0558d1902ce0b640ca88a712ea22cc69280591a2e057468e82a3048208cc19587e700ae346c138873b1a6a39c405a8d0709c60bf2055cd2b02ce0b640ca88a912ee23244538975117a349402c8d1702ba347415182410466135c166840904ba0df40578d070232342c072835d06ae34d468d876d01560b5a072c06105aa0b4414240af9a4a016468b815d1a3a0a8c0b382cd0812097426b82d9032a22a44bb88c906fa04544538975117a09041198cd705060b1437280e51a3602bc694833105a21d1c16a828d1a16003400c885b078234d43d4845701bd02be1628d1b02ba34740b382cd0812097416c8195114e25d445e824100b2345c119845f05b60b4c16880af05aa342a141c15d1a3a059c166840904ba349426b82d900b2345c1518195115225dc464837d05da346c1418d0b06ba0b9a141c11502ce0b640ca88af128624244538975117a057468e825d0482016468b823319a6335c14180af1a520b5c3b58d33062203842b885930b2234b418480dd003e02dc3ec83c08613016468b803b02ce09040088045077234441f7861b1a6d0bb60b3815d04820d6417642cd9a4a057468e84d702ce0904166831f0646346c1ab83591a160bf468382ed85da396217ec16705b2349402c8d1702ba3474151830885db1dc405a82fd05d90c8e166831f1a4a057468e84d702ce0b6402c8d17054608cc0ca88a7115222bc4ba8977128622f446f88c912121144227837d036e0454173835d1a160a0c05781191a520b5c68387670db21ba43b58d33062203842b885911a5a0c8c01d85010a0a03743a8860f003e34c40c88ea30e7d0c8e0b382d9032a22bc4a189091a4a016468b815d1a3a0a8c01480451a22141430d81711a6e2ab41f78e84859b057468e82cd02ba34743e1874b065e057468e82c51a360c8c69284d700b2345c151816705b20654454897711920df4453897511de335c3b787ab0f5220b426584cd08be07f46948325001a01840338d0b0b7604642b38d070622038a198cb4f16be125c5b14325822a057468e824100b20a2408582d11a161c8408c875d1a0e17a4192432f82ba34741628d1b0646016468b816705b206544538975117a09041198cd7002e008405280e505ae106c3b3876b0eda34cc69a874b0f520a2416887210e121f6441a42c59a4a057468e84d702ce0b6402c8d1705460b141938d0b065e02d4683830982320654184837c865f059c0ae82411ce2266c177432782ce057412080bb1d4239c472c43099dbe22a2162c16702ba34741208331065e3b620b3cd2500b2345c0ae8d1d08b634ac26b82c51a3611a469483d306c2059a174c4110e760d0a16ac74711990b16692815d1a3a34ac26b845b00b2345c151824104660c8c17482c51a52059c45388a912ea25dc45e88ef069a232416982d51a320df405280af0ece1d2c08a8d0b06ba01843d48e69021620b420481fd099d0b16695815d1a3a0c8c02c8d171a4a135c22d82a30466334c66b846d08d60c240ca88a7115225d44bb88bd11920b142cc837d1a0e34cc08a8587064b0c44070430982ba347402c8d171a4a0a8c1198cd319ae0f0c1ec83db1a2234dc36d83090492229c4ba88bd058a166416a8d071a661d9c2c383110e521e3a184c0591a2e334c66b83b285d30574173cd1d059b1eec69a419582ce34a469280591a2e057468e82a30b3e0cf20b3cd2500b2345c0ae8d1d05460f4c18440e584820c92070c0e1001e03920aecd2500b2345c173815d07a61bdc694415d859a05741d4840905ce134469581951a4a090402c8d1702ce2d441c28ba1157e346415f88611a61059e166815d07521024173845b1a560654692824100b2345c11982930552346469888531a16059c18f834b06a6)))) (q (q (q (ReplayFast.packedGroup 6 0x10c04d4d1f900a20ca68dc05b0135250607589409a33026c68bc019031d345641283269a231e444504d0b8b2a012428f4d078d0a15ea66bc5690e1133560f2821299a7007c0c74cd1807a165a5f7c7231cce1be43f64343868618523b9c89f124625022dac7730b6a15ba5f0c52b0b752f7e29185aa978b067c21c81c2978314942d34bbf8086146a5dec64b0b752ede0ce81db03fd2ed627f89690af22ece48d892e93371aa427f899b12d10cf62a1833d0af1233629288cc975f06ac0134bad8e5e14725d3c5670b711fde3cb85aa8fe31fdc37887f082d306ac0b4495f8686151242fc6ad02e21e0427f895e8dd7217c3754ba5900a0c9a5b1c66d0d992c16392851c955b1ec42d2497b865e06fa4bcc277084909ee13d8eda92ef1abc33386cc92eb013c399826692e3158c2d2496f8d4e2d8a4b5c3a908392586026851c92bf0cbc4b449598d621b324a9c6af0da1253601f80430c45250e0d9805f0c9d250635c8b0491d3173447443258d560c9239bc1b10e6d0b6635d82d889131aac24443a787960e9a49fc6c31d2d23be3028e8a8e6b1ff4477446b8cbe11aa1f1c3e315591ade35b873484931c7c12447e98e2e1fa2280c2331d950e963358e7a84071aec101426d846a09b21d1c23d1cd108e611c83a4874308e41d142d784720e82138c23504e109be11a826e846f08dc16b44f589ea1402281c4f50a05141627a8504848f08cc123424d846609322d3c6b90b4d186630286188c2b181430a42078d76081a0ffc6bb03fd081635d82048b571ae42d545a58d7216922d4c6b90b51092e119824a848b08cc1224897929a225a005c96b001521564bb8854915325dc454491b92c2246a43ec96110f922ee4b088ba926f25c449b48b992e222e249ec97112dd24ee4bc893a923325e448c48d192f22342343c97b0d0d238e4bd88e291ef23dc4ac490b91ee242a434c94310d123864af88e09107257c441485192ea2142375c9530dd51a1e49f8686927725043434637927618da49cc93d0c6d24de49c863690b324dc31b400b90b2002a5d1c73904e708d41394ba18342080635d820096c7197c363c6b70d8d164e33486b30b252d7e0d2820c96b71aec72e46e98d7a1ba2141c6c30505186e01c861a85ab08f416a4b59847a3baa5abc23f1d412d563608e7696a709047394b51847e39c2133c23b04cd099611d82648a3313dc28c451f89ee147a0b4c60d02d1098e11d826284bf08ec12f428b847a0a2a146c23d05191b4e35e86d28da31af436846cf8d7a1b3a366c6bd0d990a2611e8288850f08f41434285847a0a12314c6070c51188e30386228c4f181c313456f89f615ba28dc4f70a3502ce0598e4e8a3b13dc28e45bb8d7e16ea36ac6bd0da914ce27c853285df08fc17742eb847e0baa2dec6bf0b7916e635f85b88b831afc2e048338d8220ca41bc6c1106d2d3e02c8d1e877f09041df43c184820f021dec24107790ee612083b8877709041dd4a5d8482394a108c6c30421082e361820a841b1b0c106420f8d86083a41cc6c1107125563368a5c90a708f442942f185e22552584c66d1ce92c1e3618e6c84271b0c1094b0583fe1a142d34ad38a5617bc2ae4acb8ace166a562c03d01312b0637c875e957f1afc295864e955b0f741f28e0a94bb1af435885f30d9d24764a6891c867b0cf448c49fd835207524cdc3430a852246448881a81ef03cc07b80269333069439f4997899a06f2166c6bd04320b3245ec18b117925b62fb822892231aec0ce820092031aac0b884ce84c308ec13048a392e2244230bc60502e2133c744861688a7228c22984e49133240444c481f903e12ec3b448e980e223a22dbc6c30a5617bc2db41678d86059a4b4c6050c2d259e06381f6866305bc35587e1066123a6474812d12cb24444b8887a92c714942a348c592c223141a44951838a21da461c6ad11851d961118764864b05dc192493589fe150a498c17703e9105e44f86e1082d217e005894310bd24b60ce81c0925701b40e144c78d76131c72d41958d820652049c093039d249635d84c31cb5247e17e88789213244c4454903929a24c243fc90110fd23d60de86db10f523ce031810e91e322140e2c97b123d06f60e2862f0379223644686b90b52240449348ef898a23723f3c6bd04321f9a476c6050cae05dc3f086ab0c31164e303859291d7031c2e4812a84eb181c13a48e98eae198403885250b9a151a472c3a905d9237e07c82308f0319643c048dd84d6105a46cc9611189235e0b881f48c4b181c31248d589960702444c6ad018e222474381f2919f1b0c0d881e5042523363a8854691970774242816f03e9231e32586490841230e06381f29183159c35048bf82ee1aac3f08324883f1af40ca441d883a193420f48bd835222de33581d291671a3c348847686c31b0c1b048ab8d7a1f9a452c5b30221115e348868908ad226e0498e8e91233a344b6486383ae074c01f873690c3105442dc46510af235c41dc97911c920d630284ff0c2920b64bd88d4904f0e7471d47e78cde1b423e6c79b0f511f0e29287af92f624d431b47a98ffe200c384479192c224923c7c06f03851e060b881c08edb1fec2168e5e8c8f1b0c412864710691da61ce81d88c4b062c312476780de06fa130c72704c11cfe3618e608e6f1b0c39b805b04211cde36184690506) (ReplayFast.packedGroup 6 0x2e60b180b9004d3e960308f7c9f470d3c1754fa1870213aa7cfc26b1c312ade3a98ab69f3b1d4455b4ea796ba1d4c7534f9b880e05941e04f9989a20e3c110880a9f2f003400c81909f2b072c04c401b803600743d44f93871613aa730c6531cc13e4610b820c9e47194c7914f8f890a0c92097c0c7025d3e361c784ea9e4f17ac3664e5f9e4e227271ec2fd1cbd382604180269b7712dc1358dba9c0f0b0c12f4d9f8d4e3c047544d9b833e235632f88d49b17007c0cb48919122366c70483dd1b15366e1ed83d91b3d224671e8d9b07ca381a33dc657117d0e8e3f0889083f71d2c1d141f183e219ec0fd4f8b8b5219dc3634f89906e20e440186208203192c0d581af020216ea7c3c107020304040134f8580923e0e05880de816b02d406f4f818df61c043d547078dea004c383818f0fde16627bfc6ef0f553df614688030e9620ca7bdc8a10f22227c35d8f7a921319943a8806f038624242a44f7b81d6149449b867f8cfe169a7bcc7a516a93dd633281c09ee7199c3578f750faa29747bb47d98b0a3dcc2cc47d787761f643eb83269eef1fbc39786229eeb16642c281651ee701340c74f718d1e1a4423c4f6f84ba0a327b6cb071eda084c49f869d0a6216ea7b6c64b035e16ec2b680269b7f1a7410942758cd209d2195c32b1b7d3dae02280490c4503de7ad80f69ed31e4431b40f781ee3a567ad8211041e06bc74a40878f5220e2040c0870102009a187c047061d3d9e36f87809ecb18843e6c3270f9a20da7b1c21b09dd3d8639787089ebf07941074f5d8e5e156a7adc1e10356083246dced109e905a60f081688edb12e40d0876d03be236c184820690af23b40bb8485073a215a46ac16f0d4e23544654f598ac616a27abc849154128c641e8a309eab1db479e8e5a9ea70b742394ad9907a2b627a8c69b106d2ed60f383bc975f06bc5d74aad8bae158c5568bb49e9f03e41074f418d623d02247c1710cb2076c247485b873a12e442d876c9e9b17c43694a918cae19845484f4b81f208427a4cd350da218f431f86d89e8f20f451b4d358d221a3c69a83268f871ae43e14f45914620442a14f438cda17e436a48918cae224430c4f418bee1b4a79fc66500de2f123b6c1a10ed93cf618488da9e773c5c1034bb38d5213fc5d9476d89721db2247c1a1091e2e8265ec52519793ce6411883290af215c1f44f378d1e0c9a62bc63f0da12c4e3988266898b131461b8c57097e2faa262c4c517e612e458944c5898612dc2628b329e6b20f45994f338972376a3a2c65d0e893bc677889289e63067424789109c171aa42b1899b0f7a2ed265ec06f1c152a660d0819f14891d1632b866515311d0e3a287430c9d2a6e54d865f19793cbe0ce848e98a720f4629430f8e5a0c3c1334f2d833e0702795c4ff12d13ca63f08a0e92070b7423c48d385c61c2242bc90311a51ff63f08a9c8977067c1ce84bb0ffa207c42b84149e2305bc7884f2785fa07da792c89711cd3c8e2368f068333113403681bc8327066400881929e3f1d1c146480b90162f5a4bdc4751cb5202e5308bc315922f6478f821f044e202c41e8bda883706740ed865902e21aac4bd8619125224cc7578899083607fa405cb0d0cb205c435586050d76076c0ce8bdb14062f7440283270d1e207434d8f2317921794037875112f606fc1a3880b110a2f343d78eaf0a4614940ff8bd101ce17ac2dd4f238d5618143368b090d9a2f342f680c717a207cc2b18687111d3c8632a8bb49e3f29843558605043e089c0b8865917b6280c5868bbb0d76076c0ce8e530ff622144438eaf0f5e0bf40ff852303e6039c07580c717a23a745e64f1d979a3c6e5848bc8898f11d42634f019e02223a776c37502592f667768bd89e3311fc2754f179a2216aa78ac68d0d993c4e1d887089e2310ac0e0492b889a24aa787c415105a2212562c05d15893c3627d86a09e1703bc0ff4f0980e204b277ac4c91de93c1e35286c69e0b0dd4074812c9e071e9441c4f019d5e396a77fc64d04253bde13f80269deb03a41024ef19d5e2e82777c44d0ea60de403682b29ddb21245ed4eeb83be3b9e25e82029dcb011c1334ee18e523b7e3b787089dbb209423b4edb86ba1eaa72cc0eb1cb216a276cc0eb03fd3b5631083269da3242c45847998f3e1e643844ecf8c9a0c9a765c4ff02ee23ba764c17713353b160138ec383c6040410544c783b6131a760c1db04013afe299864e976718545d985809d77223c75781c51cbb39740ff4eb991d61ed42bf4eb78e46399c75ac6f90fdd3ace39785188fa71f4c3f740dd81620372755c52b0b713aa60ed81f49d470d6c74c4ea18092146a74dc64d03a53a5e397851e9d2714944b84e8b8a3e1cac2cd4105842603fe07f8105004d0e8e03083a2928314944a04e8788da1b1a742c091039d39ee04881d69cef18ec32581d49ceb1ccc75e4e73812e3a42738c3ff1d46101a736c64d03ad39a60d281d69cc318647468e5f928e1b1a72ec6330b4d396e25c81df1741396634281fe92a7199c4a946df8dbe25ba72ac6490b81394e0cf84390f0138ee27e857a911b0674075888d03810d1e27f86a9068e25a2705c19d01d606fc6e8c6db0ee534de74686189a6b19341064d338a4a03ac699877292f725ec30c4d339146151a698c66d0da134be0d882e69a5b13f40b586229a4b)) (q (ReplayFast.packedGroup 6 0x1662832c4fd20c93aee07585631d7607da503c37b140d420616e8316a0ff0ed4327507d9132249a69bc16b1a6d41ee16e8f7094db10cc21f844b14d941e63f08c209d6b112421f8b70970b1d445c24b7b8ea61d445bd46159d6a185283bc4ff0c293fde43f8932987b30f421b8b7a8c2b195c354861483d3069c0f44f5d8ce2025c1278e771fee101c7388f5ca01314ac2f790089ce706a473949358bae24d283ac66d20bd41ce2e48e7ea0e30dc4095433d8a4a0cf2836c06b20d941be2f68eaa8e2b199c38a506d8cda14ac2f68556a0d7096c18a4c0b888a10e4605506990ee04b2833c877025541960b58ba8a0c7199c7b5852c9ba314946e845558e561c842aa50619d6204aa5e9cbf906fe2f0a49dc799106518c635d856301d617245e981ff0c6224ec44e505f8bda1b3282ec7210eb9404613b9010a0b7101c3948ff6a0b309dc1c3835ea0af1cf42814f598b8e03bc7ac50558b8e03bc1038d111eb13ad63c8892e8d0f158c0e286870c6225c2721c6ed1d690f7e72183df1c1d414e37987050fdd4146146852f0e961702145c25d0515202637d870510123e726a7c6f30df61d723a1c7430eb91bf67248d4f0aee391a37ac6f50dfa1d7a3c6c75d05950bde17b878c8217016c085504f884a107440083be9ceb013c73a504d8a3614644ab80430e4a0b42825c44508723042824c04b04c9411e2a98762a08b03a40ff5043849e101a7cdcf9b0801410637786f1105540fe0b283be8a6314c4327458192ae3fd2032c285050e019412e452d8cce1c545d68ba88a3b153c4a6851c817f02fc17741e98a5a07a22bec57d0cee160281ec2d105921d1c7335019a0321b425c2c75317092c162a68b04a077209423c503981d20dd409550378e5a09923b8c7710f0d40d607585a6a067016c04c503191c6119237fc6ef0dfe1fb2817c41d084a06b41df502d8e5e012475e502b833a3b62814c8051071409e37886ff0f0d40961708478a0471cc4132502192f62e5a80fc5310b8125ee4bd892aa03b1afc29581e8922312f4488501b8fe2369a77bc7fd14f10d961b38ef706c9287e50f80eb18d9406631e8d1481eb14ac07a46018e621fba2dec5bd0b8214ac3005017887224b21ffc23b07fd30ee0748202811f023c12a82c8895f12b42538c3a895312bc2548b329eb31e5c7ac5015801a003c0854bd38ac603ac0ff8d110b4d28165878bd301d62812809cc1b0fc23222808c24f05913e7627c86090c9d2ade55b87571f39034e06980d7004d403e1a98832a01b18e432281d29d3718f474d4069834e01a2805c241047a108a254c4a7095140262ae85570e4a3af21a1c6050d5224ea03ec3430a8501ee03d800100f9401e0d48e7a92f320140d48978a00b069c04281d098af083c108869118ad2f862f78be0a00706c410850018be21b3c31d863f0b761a741054f2b8d523caa254c4a309522caa42dc1df10b5259e35689669e23067c788492b8cca24aa1a3c655068d266e32a899a9ddb19947764f95807e3e52730c4971f251a963528e60920b0f744824a9b8e8a2a6a7ffc49312052f163328bc49d531a9c7544ac5857a2b12081c74102053c9e3588f269f2306947c84fa38eee3e8a703c0411c0d2a463328a909e97086c7a54249846609223f4c0350fd116d60d285b49753199c5d44f49843e3d227fece9f12ee16c43a487aa9f5706a47d54ffb844a254a2dac2170e7d07a630381e8817b1a8405e85b4876720141d94ff98352025c1d24ff7880e0ffc3ea87ec9ddb1fec21c881a8b0f01bc77644d58b0e134c26a8dcc9afb03ac6be4ff58cce1abc2c24ff389ee13ec35885f70b293fc627b84f90df61bcc33685f90aaa155c04a875e9fdf0e3c24b84f29fdb13dc38286f30cd6188c2c2818b0fdd3fae4488da7078e364a7f4c2c304c53f9e44c81f89fcb1b0430484f91fc320147f04f999f3213aa7f1c56d13ad3f860d4864e9fbf12140ee81f49d0725bc74188ca9e473c8c10042db890e0b6a7eec1b108490b6e0bb86ab05b515b642489d281eb03d42b685ba9fb71494356866309fe05c44b4899b125207145564ba98d5e188a4ffc49505ba096c18944898cb212224fdc9fb175203a44ff49fb81de03ac4fd42eb81761ddc1754fbf82363efa30ec0490e56187263cc84318f11dee3bd8708958b051c5624fd98e4e011c1314fd78e8e0a1a488c1df12213f5639382c70082098a3b5c2c10ed53f4e457886900e93eee43488ae9f6f3eec36086bd1f6d3eee36086bd1f76322a7e8c55301393f3e3a3828a9def0b7c77b4fcd964631142608c308ed71d1c02e828a846f1dac11b48479996211c6624fcb8e960a1a7e4cc09180a20fc6034fc780c20a127e2c05d05113f0e02e82849f83045c7dfc05300e93ef60f78abc9f77210c6484b218e3a1f3c3f144af896a12bc2548b2084e301541384fb98e960a227dbc84f108a33227dac05504e53ece420884d19911cee02d810e84e31cec1384fb18f061c227d7c0bb16a13c1e3298f069db71d2c5ac4e1380660912482c3d507b2384a065c03509ea24140654e518ede1d2c2d98eda921700cc72842eb86b60baa435c90b10d512ee21584ba9f5b19bc11186e89f5719bc11281d29e9f086c7a74f838faa0ef2098c03d02623e0a7d4c76f0f0d15462a887250086147a7d3c6191d12230a5d9c6551765) (ReplayFast.packedGroup 6 0xdd45fc509996961f845a2493b8c4224ea7f0c6c11fc13ca65198f291459404e8098c8e8a97152c02f853288c71c7484c4363847a08fc1b1433588c60cd42098be6a00f226449c43e38cde088c80343e183c6082a1efc3e107c60f7a7bec05d1ef90216042808d204b009c0be9024a0af201486c82ec9f671b04402864f1d4b1a5c19349318d5624c2738c5d31cb1242e10c850091e71c64485480f843e083a1b3c6610b9a228c36d8963101e1e3a13cc08b11e501a6041827900d20d9c3a48ea491e7061c12a8e708db3085c0d28f910db20842367c31907ee0c5a05cc2190cde02e486f45b1843219bc0d886bd100a11a422b90df05061a64367864f0b6223ca6e4c067051102e605c820c9b8f067c21c81c088a710a42298ba08a5b1abc4a6852c81ab035406d802691bf083446f821289ab42b426a90af1bc11dee304860b0d2a1a5c3bd4d638e4a147a27ac5730a7613d2280c66f0da90f9638c80370a020f92646c4611bda11742318dc6908f211c7d98849107a3232230c45d08c23722280c8af0c26415a1f2c3e50a0135766038c05109a2fe2195cd5d1baa0cac6b14d5d9aba0ccc1a28db69abb357c1968d5ca22b0c1c1cc4a31802e003c04e483f946220fc51b5113802e003c04c511182be05ea3e7c7cf0471443e38e83e5006e092a886c713049511be206846ea2170a4c12551099f0a04c42ab51078362347c882c69f04253cb62188f2ca20708747a14b638bf22d8a880c22311551e3e331878e9e4b1fe449b41f99e4a07e287fc1e10415419e0758e5920cd43f611288aa9cbb071475781db1cb940062f890009fb30c2c7ec490782f6241c282417982be05e287dc7230fdd43e600c801f021d3e061ae81fb0e9604447c087ad0f56059c3778620908f211c64750f79d7a156a7f3cfe7126543c60b181eaa06f08841c784f09baf21245cd4b998d5a32a25cac0bb05dd21ae4358b9510862e72435c86b107a2e62435c83f173d024e110809288df11bc2018fb50dc608e2388c7110a7e01ec43584f49b8b40dc18c825e93433d2487889a09347378c6e284631bad26860d289a3042e08344d086d98db218f405cc1d703a6016c01f80b8a1eb0104879c72704c943c64248c28a1df18343038196a0930ff482450ed80a600ac08b80769dff23b40bb8933113207c205ec0bd1dfd43ae31786330a8d06be7be8fa5035e084a312c66b0c493dde2f386a48b3f19ac3598f770b3d0d2613583489b1b00c40f780c8813f017415c809e853b3804706829d1bf50f466c683d11c1d43a612e8ebe94db13445368c0ea1cf05bc16c50e58702438e24984e8a1c3158c2e480ed0b52254447547f58c0e182c3fa45878bca161a46ec7fb086e2372800c0fb2002087434686910b76192c1054eb98ac6172407586ad018e076c0ff90a5113a228448c887d1d71437e0d2821904211c36015870d0aee14fc27a43e19b42369c1f08d8c9f1f07747c750dd82e23cc286dc05d057a0a2286ccb53064d423e0d98420a00b05c416c4f8b900a3c0a643c621211d31b663684c1094e321a636cc5d096a31b2630c79518c139660e28eaf218118ae4508f8b0f2218ac2d544af81d63abc0e288390f263962254c4af0951400610e90009e57195479547798ce2401205fc779017d2ab62928aac9f4f1aac7d349098bca2422383c0230e0d382e2e58e0a9ef717347bd4ec98caa3b224a0c5cd1281217e32c885e9d9719547654ed5900a3b527edc5c71fb5395672a883897ff03ac0748bfea14b03ac85285a8a1af065462148c5918a228286ac843193d434e21e842b1885434613a8c9aa19f183430583bca19b210c6174735886a1cd2865c843154943264218cbaa18f210c665501f8ace407a862c06d086a070a605cc0b14de10b453d507181d241c207ac5ef01e939c673882d09e1b18247865079a0f232ca1ffc24107fd430e62687e11821241e4418906918301ac0ea46bf8d7e230228ac5150c451bae0778a2a8acb159437550c181d6396672c86330b5542fe07485869dcf077c77350bda05230e272ec56301d639727c5c8a11d5e1e444a28f8aa17728742e88c6a9dcf03a477350b9a01e109285bc4c303b62e8285ac47f1d5139b631e8e6c8c3305c430c4331833a0cc20adc0c302b50cc622283308c531664314866912ad3af63958ebca16700b438c824aa163012c0cb4bad8c462eb42cc44998706126284ec3832139056e0ab815b01ce170c2d344af896a12ba14dc3a9212509c614d8270a15f134c26b8dcea15b13546f650ab848208fc23945458a4a17142a2433d8ea2158c19e48dd8342130c46e50a98e561ca42c244178342130c492826b082d429e0228190a14b249c37b81fe9e77172c29280ef1e75428e265892ca143093c16e8495062938ee2b18e3a9e7712f43cb8f3a8fef14943fb4e6f833a39bc0ff45f58bea141c2cb509f80b6009a84ec2dd0625426e06384ff11dd4266016824a9d173a2c2cb509786e60dec50650958116061c0e74ea18b163a8283dcc0101d62832830d061040528ee24a907a947328ec1278a38a12712547a9461589fe185474950919ed6037a749c5c51d25423e2468d1ea11b09dc845c805084942261bd837313b92e0e3a987511705421e2898ff48fa71a6c34785930a0e1f4c3948594a10b121c57150838f4a347a290c6230a42))) (q (q (ReplayFast.packedGroup 6 0x3dec49b86811db11f2e0ed912311851e7e268880a8ecf198c3b34347868e23dc5e14347868e2f6a1c2c0eb033a17946e8878e868f0d1c5ec8f49161a1f2c501880d10322f243cf866114c206743c788851d5e07144a08bd11e061e9431e8e551e4e039c56483851799206650184d117b22c245e68ac901c2031c69e8225101629844bb86650bda0e140758bd0870b06740ed8e6f03fe01b444e8b5d05fa0e1478c8966901b1f2c5018bd91e922c341a384d1175603a44068b09179a2b2407080c71a7a34e4112880b20be0442406cbd91e922c343e58a0301d20d1c5e486610f3e29840378e6f03b62b223cfcbc917b20d1c11290fd1ff61ac45eb8bcd09fe1e7a3e5cbd9044e3d047a18953179a2f245eb84ff0f96298433790fd0d1e203440c8762901b2f641138f411e86254c40690fd0d1e19bc1a38e471d4e20667678e7a901b146c5df81ce8f972f641138f431792254c5eb8f41179a3d2458683470d462b223cfcde51d66146439288108d47067442f434797b23d24268879f06d20d1c1138225101625dc2e186a3161a2b24530844d16ba0e145d58a03033a076c5ec80e903fe228443e812d025601bc0638f1c8d472f641a3822509a2202c4bb85c30f3e089c1b48f4916162b1c5008a5f0d462eac1c28b5d086a01b45dc880520523c0c3c98bce8d4706740ed8bd901d207fc450887d0b0e40e45e380c716122f2a103c19d01d24504103434797b62f644a98bd70f3e3d244098819161a1f2c1a386d10daa1a3c35186b115922e940ed8bbb087210dc0d08a6116ba0e441c285fb175627ec04b84c3040e073c69b889c868f1f2c1a38bd90c7a18fc3378a61087211345dd8b5d174a4234212882304fa1eaa3e5cbd91e922c34409895317ae1f2c5dd8ba50d1e13b487e847f14c2451c56447cb97b20d1c3d28bab1e922c34409895317ae10e42618a610cde14045648f270bda076c5e48bcd1de241da1a3cbd9102e254c5eb9029177610e421b8a6116ba43f4280868f0d62170c419864d1d3639b41b6816b00d62f241a38bcc8f3f2f6c3cf90290f96298421c8bba8f972f6411284f08f3f2f6c3e58bd91e92134440b8813161a20345d58ebb0f3e13c411382251016280c4bb80e90bda16cc6b48e671ad53aee4068813102e1f2c75d84f09e371ac487e4ebb97b23d245868bab17a203bc3c982271592280c08890e11ad235ac5e687411612399a406cbd91e922c343e587930f4a13c42758bd1044e089423f8ac9140629840ed85d31ce206748528ebb111e19dc0dd81f48f971e4c8a687cb0f4a2eac1ba8a028f972f6c5ec8f49101a206458687cb17a2280c07584f109d6089423f8e591592298444781db033a259c0ff8bcd1ef63c6a8a6cbd9044e13c28a5c5f1224d452633190e980de34ca5e7cebb179d235e35588d69cbf19bc7934b5b8d5a031c0ed8e5f16b53be677c90e880fb195427f85c50a4a01f27fbc17100de3cac7fb812e9c3f076c0748e1ea28f076c244514583b63aa416982008997132c0df4d9b8856366a37cc6f9100e450e1df84209a3300fc68c51419d62161a89fc4c121cd215e3f0842d10ad249635381db1d0e249289ec43122753d167a28922a277067c89cc90109961e0273dc2211cf5387e1ba80c720c12546037852501da173409689510b550a9670f82a51c2944be0ff894521bb18bc36350c58c9e42561da82128a37013428d506983b6196486e50058cbe3c4279ec65f1deb067c8624735833e1cd479e8ef48e9b0a1c7e5874d10710c261848e5a9fd30844107864d0d3e0c9a142c2871f8e0a1437d800d1d290e8e3fd83a29e9b121445f43a382ee1aac1d14f31844e3d3275dc0eb1cb241a26fbc06d03be39ba6f5c21b08d12c16355900491ef212c5ed48b18d5a3aea238c4a308e121860ed8f308fc718b443047598b162c1238ec3531f7105360a6858b01c11b9e22d83c0807300e4373446f82be11ba055c0b101550aae38e853f0556118c45688b11cae23dc3f186e30eb10e9e3098035074e1fa26f4c0411fd120464088deb102e37da408c813102237a2589c3f916253b1610e912e83a7069484a836d03ae074c2fd808303023b1289bc37f06253c5633685ed1e2a3aaa88fc225223d44d638f85031da33b44124512da25a3caa899c4690d3e059a898c4690d3e347a897c0f9200539fe118822f034a3352247c4ad0862123a16cc6ab02e2129c24182d8840b179478280e910ee21ec75788a321d608120adc5250ac6056c73f48758a4a17342d5485582e225a2078c85510ea03c2896c929038a3a4a0abc0f901ee3dac4a68156a2570e3c7b146198d5618627a8c7a51cab3d4472a4fa782e219647d3505f8d5e199c82f51298d5605c40f950738d5a031c839512784461402045c08b03a944960b588c2a0e31dd475890709d77076c06385c91d75448e72e888ea2431e9441b511f892213b261dc06b049e40f23bac4b1187515be3ba856e9f0b162c7c2511d8b661eb205cc1a5017141263989048a077079481d511b8dc609ca88cc1db01d639ba283c6b30a0e1652747c10910661a6c34f85c10c96084a4b5c4eb06a640a21b6c0971d1d0d261b683488803212464742f1875225ac239840105e213a22ffc117037d17f62fe85930bfd445e25684a7186d436684c8b1ea15f090411f847c97ef28841ba8bf6a15b) (ReplayFast.packedGroup 6 0x41ec07486ea88a3114424584090dcd04de05881370b66018469b4711904a1f32017c02f0e2126ae11e8f80934b199480b48db8a4a236a124c03b0491261e0158fc0930b19946e3407d8d5201f24c0c66313b125fe01d913490ab06a484547178cb22152296c6670a5913d638b84f492bb0f3c590470b8e321c2a282c71f0a0916463b7859092b704dc7c246198cb2186201cc71b0071027e020809e8fa31f4487d43658d4e2e621b1c36306c9241e3548aac8d0f1ae434348db8caa382a448c805217121063548f208beb1acc2fa48198d5e418a282c03b0a090b4e16989668fdb1a9c699471d8502109228ac31d068d0a960dd807881971c6c30980cb0012241a124c71f11b60922126c05d0e3908de1ae8eda8007256c4ae8ed71d9a08dc001824c853b1acc28a4297854a0a5c14e82990542380a152c7ed054a0a8c1548e188fdb37ec6fc82af1bf90a5e148829713f51e3636186a10c8a083205dc23f001e008405d8e94811f0954047878c8fc719c404681d086b70d6c7d747898362413a19acdf11bbe372c19a8dbc8e031bc456046fb8e7e193430f46f395b629f4606819302de121c6d0467986fe428227dc7a51d1d106e3d281091ca90d0e7ad83b91bb50bc610b8f551691060e242839d0972077c0d0842b21ce218433c87e2803b007464c8671100a06a42108cc5211628bc1e181fd2052415c7d9874b0032007c0b2852b1cee39cc65a810d0a962e5c07585d3088635ca00ec805035233148458af903b628bc36085350cc2007419381950d2e31d42428ee7117e301465f8f030cd63be200ec805035233145178af90ea2179433083c30d82227c75788a3003a32fc303866b0c9e148c2a3806b03aa060c82b401d925223b4662401593ae005442589ba802b3f8c38286f305e21fb42b687050de60bc43f784f70fda2ea41fa816b083612445e886af0cce0d0c36687010df61e9c27d801d03fa008408689d7139200543c485f301363d1c07588190f2a22446864819937e261c33089d88f13170c4c684fb13ae27247a387cb107a2712178c98d083613ec4e482f11fe225fc420841f161226ac4e181a11d710bc627b8ff5139613dc7fa898d083627244eb84fb0f120bc435c86050cae26f429289ab0ff606843d7892911da447c4d24789937a13dc7fa88191522005401281911a9e1d442e58985138226040ce878921d228b24c2c98502e227646638d86903313dc7fa8571002a00940c884f7139613fc40c8985044e38c24ecc5cd19792676337822889f7106c7f1899109f621044128166903326144bf898d1396270c4de88910b92149427f881889f7264427d8f491083275c41e89d889f726ec4eb884109f6193468a44fb93220794010801d17b61cfc66a821d021e13ec4ce4bdb93222f6c39f821f13753c667c8869121f93c5e3fd819f0f5d3c362c283fd0c453c2e27b8015004a063c82986269cff39fc7af4ef183ca345432688de86871c0437d8b5508e613ac1a787aa83db3a4c49089190d5a158c35c84ff225a0d0c0f6857a9d9f089c7a1441b883626ca75dc16f216a13aa759c68f0d223ffa460c16b11813a9e076858690231d544b144fb85ba209436084fb0e0a182401286a114762042743c1711e591e2627b84fb0e021bcc2fb8ff30d621e242cb4e83833a076c7854e678f2621d2407c1e5101d18ae35381db0ba203ac3158e59225d20461de847c8d1312e40d08f228adb089c4a9441b93ae37444e4856d0d12263427b841b1752254c4bb816b130a087c11385c30cca26444bf819d1d7232f44e18b091379106e00a8025032220f438286f3130a27643f689cb0cca3d240b889911022089c4bf841b07a2204c79748119b12204c6c046898e0a1bec37982250cde3fec87e87ed0d621a2441e898d138626444ec8fe51356068475c897f10223fc43ae478981b21e22723c0c7225134d60d28f4a9013088427846898d221a2469a8469101138c60b88d829c1f0e3404a90109bef19c47f04de5836242326e8cdd1137520260d288088f1f10c43c74dd19096275a6b5c21d1e81210642089d889f3182427c866b1fc123a61bc88e89ad319942268df69a7b077c79d4d3982ce06c48824d3786ba043a448c98500de26f2230cded08c2376a1e8c1df20550f361e6889107960f3c1e84d339d0e3b025eec21917b918c60ce8630998f089c4bf4a618f2629825eec6b111552f6e42289d897b3076c266892c97af1b0c0f28f0c85e3089400a80251f560bc40cb4bd18d5e3fb21e6c8911fd60f241e68e0e979f0b1c87a4bcd8d8606c47ce4bcb8cba2492349c6970d26193a586c81316192f2624b834691d703ac43b88ea978f1a9c7414bbba14607c25d5c19d22912d960a580e0961b431c6634a6786a22d6212fc04b07ee097a524c5eb0da523be48d857a916f077433184ff018e05c4477485990b229240378b6490b301b40388a668c6f062c45b415b8d72171429286050d5213fc42c87af0c6e2464486879102b52b261648f1f05a129863c88e92940714947644a018a221c224fdc2931c61257e1cd81d8928306c446f869f174924de27e907291ef201485c90da90bf0d541ca454586aa13c2178c49105e10e160378661033a34cc40b838482b71514035815a868f2f6c41e834717b92066355866312be2152406c5250f2a03ac78b8ed88d03)) (q (ReplayFast.packedGroup 6 0x243f4905d19ed002629b853d0c2213fc0668005001202a403a87cf03ea06e4207900680f70484876807b00ee33740dd800719be0fec1f68cfb19d21f3c204843105aa0c7c1be42738e8e336c1218607058215445ae8cf1062e1c843b085350aa609242ba8cf28193336c01982e919ce0a8c12288ad11c233d406483f4823b010c303851f0e560e82064ccf519ce0a8c03c82430c0e18343208639036e032466782d10376337c1fd819119f6013440a8cf10ab614fc5c340c9836e336c0008ce5047a1a6434a86090c0e183402e80c9023a33c40218027018204e468d8a2d0a9e0494679411d99b600cc17482a3048a22bc39e800119ca181c4bf87e90a7233dc6798151145a046466e8e5104e503260688cdf036e00cc17482a3048a22bc4368079000233940b884e119ba04e4064804319e2184c67d83ef023a09ce3dc8cf8823b190c322842103f5032601982e905460914457886d09c233740008ce500ba08f4304860d004e346c05280c9019e1ee40928cf919e6153c7288cf10aee33da03cc2e900023394303827319be01e4667811d19c20c6c67382a3096a33d41e98cfb102a308c0b88ad487a709cc66f811d19c20c6c67382a305d200046728079199e12d41e98cf4896b181c1608b6d02e22aba08ec079199e09cc66f82e9000233943058607023a403418d8ce7054612d4160855116da33c430989c119f512d6139811d201a0c6c67382a319be00dc1748cf5221a22b44708ce7082333d41fac81709c6116218dc079199e09cc66f82e90002339412682bd029e139c67c831b19ea0aa41fa8a7d0f6233da1faccf519f620545b7431b857a093411e86990d2e181c32287470aa21dac429911511ee33c43bd872319de084c67d8613182e2c6c25a8c26823b00046728079199e09cc66f82e90c0e29d408e82bd14960aa467a855119e2184c18d8cfa823b0ba40008ce500f2333c67382a314960b0467a811d07a729f41d0c7bf19ed01e61398cdf05d20004672823d0c16182430386450c7201ac15381bb03aa292c53a807919f6443c30988af19e221a408e8747057e1c94673814d0e120e8466d812100f6296429a878320990e86121831714b1053630380491ac61d6429a812799e6049c03d411d99f633d440a8a7680f30ba431c82730c8a01ac0ea8cdf03760a9c5258037000233941218a7d19ee42cc45788690742336c1e98cdd00a601e403a811d023633cc6738305057e053467a853f19e10f4e035823d0c121834320863900c202c4013804919e20f4c4298cf50ab614fc53843d38c16181c4e082d087430ba41538a7d19ee42cc457886904e6337c0dd800119ca090c0618987068e337418b885306531ef467a427385d2181c30683a119b600cc0cb8193007e01340db8ccf19e20a9c38f824b115e21a44c38cdd065229f41398cfa865333c438f82e919b600cc153824b115e1cf40008ce504861a543458cf70b3a15dc3868bb119ea214c18b427385d2181c0c981b70c8a18e43068197007e075c66782a7009a33c438f83a119b600cc12588ad11c20ca4457886910da09cc250432989a2204c22c4273930e3374303830719ce048403a807b000a14ec0668cf309fe09ca174c3c307b20f6c1e38cdf19f633a418d8cf505520e8466d860d07260ba46788329199d0e8602290ee865329f467b831b19ea14fc375431b8e461fd2174c6070c1a00fc1fa819685af0644152c1cb19c10a5601f90ee81a3181c306803f15b502b667986070192034405380ad0aee210466e8273828228b2137c31b068d09b615281b704732b0466f4001852609a430386430c8a109411c8001116a22a4136871f0e3233c467b861d1c26336a136c001116a22a4321864504d2109411c910b005200b401b8ccf19be015e57f8ce08003190c3228269084a08e467784110526181c02b8403114e00045d1827319ea1b5c885803b005a33c42a88cce80030a4c303800100aa442c8868ccf0e3e090667a855119e108e61e183c7219e33a202bccef08220a4c02b826f063e0ca467382d719c1015e1d08ced19de1044321864504d2109414986990d2e1a5434586e300ae33a411c8efb000e09b419484bf094a12f46738c4309ce0c9c3c68b2a80af1ce467a86d719de0ba467c84110c86191413484250526182c306824107820ef41f683ef0922125466f8cfb0b22443c67b88af0e7a015c136831f06520d046738cdd072a045409d8295199d015e303805700aa33746678551164233c466d85770c350b5e1d08ced09ce33bc20886430c8a09a421282930c16183413782731f6a001c667814f05ae33a41e089bf07790b5e67784110c86191413484250d2e0b5c25f84a5064e31121d0ccef0822190c3228269084a0a4c34c86970c16183423f83d308f20f04674845d05ae0e84003911a964300f4304860d0162427a57fc6070c1a2b6e0e581909583181c30690a6852b0a5401683d903763f4c8854aad889210cc57f4a7d8e521fd24fdceb11e0920d632a883493b32114665446d88da3b9a4e5cc07138b177c70f49bf892a0e52482cd4d138a35421efc3df137e24146c783db1b55272663e84ff191127162b98d4a938730ac4258c1a93831c8c3f949bf87be24141e983d71b2526f601682451f7601e2375c5770491093615e824c89af36cc6d784d71b611b9e0f28edc8917) (ReplayFast.packedGroup 6 0x90c678803700730c4c1a340378002339402e800919ce0a8c1748713048e22b4470803d028a2bfc66f80370a6a026c0db83f4806f002467382a305d21c4c12388af0e7a0004672823d0c1618243dc803919f233ec3a58ee0805b33d40048ce705460014121860700d60b445ae8077062614fc30e8cf080130ba40008ce5047a182c304803719f21d2c1268ccf00121dbc38487210e521cac67a8cfb19e22054155400980f613440008ce5006e33e41268ccf054e00b4004800505d2090c12288ad11c209bc03c82bf009a3f5a03cc243000a0004672803719f20934667802d054e01ec67682e9048a09bc4568e5710e6238426880790c16183467a80ab19e202b467d881512ba114467440ad8c0e18e481680490b160d5c74b40ab8002339401b8cf9049a333c01682e9054e091445788690e7a33dc29f870d09ea336c679813719ba014c055407b800a33b426f800119ca00dc67c824d199e1d2c11e860b0c12190431c807b0ede1c2439087290e5633d467d8cf10ab6205429f8c7a80f70004672803719f2093466782a700f502ae13689bc80f733dc5c082bf065101e60008ce5006e33e41268ccf054e00240028ced09be0d1c03d8b81071a01e203dc6410c8a18e41c58fcb1f661eb203ccbf9190a288c07689ab19b90136204844f036e06ec11c40378f26000467286950c8200dc2e08853009900de01b80790f2600240008ce50d2e190c419807b1f8a1d1c67a82a9102e2e7203dc7930d2e190c4198009199e0a9c5c7879716d101e60008ce5057e01363db8cf4801300140008ce50d321a5c34a86410c8619141a9900f06a233e42e08cdd19de084c23c8009071201e403d804d166501ee4178a1e80f300241c483810d321a5c0008ce50c8a0d441098cef19ba190434a83530b82190c80780790982281203cc009070219140008ce506a21a6410986430d2e403c587804d800233941a98cf9006f20bc6774009800a33b40008ce519de134c34c869708f219141a8821319ba190434a83530b8233e4321900f001200dc4178b38806f31b42608ce10b4603ac6798155144900266308c5c800f33bc26986430c8a33a4210845d081630c2002c00119ca1a6434b86070c1a190c3228079000a001c182800907f60fb40228ce90156064401b8353201e33e4677842108fa084c20584a91f9a33ec34590fd105e2c3201bc009000e01140028305015601e41fd8cfb07da1a6434b86430c8a00dc2738491041633bc19384211026131201bc0070012011400283050c0e18340c883950c8a18e40a3814903ad00266708005000e0c140008ce50d32191431c814909ce0024109822903aa0af41cc4009860a052427383510729001e002807905d2000467286450c72336c0198007199e0a9c0048cf5221a22b445788e110d200dc66f81d50376261c66e835119c2139c677804d07de33ec40a845908aa12ac534404d99de1a5c321864519d210842058fa5150a298c2598a7a806f33d466783fb07da33ec40a803719ba0d446708ce90d321a5c321864509ce33bc210847d081630dc5f584a5188100de303860d21da261c29f81b719e201340c84009800e333c1538cdb0066001403c82e90002339430386430c8a0afc4298cdd00a6029c0048987036e06ec66f83ed1f2e10847e740098466219443388a90496118c36e8cfb10a20fbc1fd8ce902be337a003c00500f20004672823d0d321a5c34a86090c0e1834321864500ba001c1548cf50e8e214c2a8876b018233c447b802719de084c210803f07de0ea466f8cfb0c2622046788cdb0d2a181c3458cf70b3a15dc6328ca709822cf2003c0050002339415e824d19b608f434a86070d1633840a784e701a2337c0038cf50e8e154488a877b19e2167467b87230aee01ec5c5400780023394002824d19f20af43d8911519ed00166708ce7000a001c0a2800119ca00f402e82a30c0e00dc0048cf5058215445ae809d19e20c442a9824919ee15cc679400980121f24679400980120e8201bc0d119be00dc17482a3048a22b4470800119ca017401e81450a6a027404d82c1036e1042003c00519ce090c3038ccf000e33d41688077015314d429f854119e23a846794077805a0ba41518245115e21a40008ce50f7201dc67c823719b9001e667802d05460ba40008ce5047a18243068245115e1cf4434800700ee337403080b1004e011466f80a90376049a054c6090c1a08f403080b1004e011466f8747001233dc38c895b026e33c43bd85030e4601ee3098cfa80ef014c08d8076800f333c01682e9054609144578869000233943038535000e337c5608045036e358c678853b19e6002467b87b519f204dc7df8cdc800f333c01682e90546091445788690002339403c823d0c8a18e40b581bb03aa0534678853b19e6001c08d8cdd026e33e400487b519ed0026188858d16c9001e29d8cf302961824303860d00ea28b44ed805309fe125c66e89e30452278406d80ff2111001667382a300f20ba40008ce50c0e336c0198245114e22bc454840310da21a446480c904e6333c090807b0a6a001c67887251ac61464026857119be03340dd800500e9001e0008ce50e8e00cc1748245115e21a439e886d115a220c453840300f200240dd8075000a001c06684ff02f5002629d853508fe33343018cdf015a0fec1f68cfb19d2))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc210840b08ba30e2005c0790002338c02680410016001c6738ced19b600241e1823b0c12181c30686430c8a33ac03d831904b602942a8803b19e200d4018829919ca1d1c3b58fc50ec210841b184e90a6a154c1f983f100a233cc67d8cdf036e04942ba81ef019500c60268607014a1544678807919b60024676800119c61a6434b805719be07bc55c861319f60fcc674847b00622aca02bc00119c601340208056814b0004671804d0082181c30682d7000e339c6758cf5055e01e466d8ced19be07bc40b8aba80f7001c673800119c63f545ae82af19e901e60268ced19b600240008ce3049e0ae41638ceb19ea01e466f81ef00f60fcc67d8815158d01ee6728ceb0c8619146748423081a2b0a03cccf519ca33ac0008ce30c8619141fe83f119f633a42118815081a2ee2026c0090002338c0268077849e0d1a026ccdb199e001c673812100161344004800119c6181c306804d0632096467582ad00f20ff467d807719ea205467089f70442064203bc00719ce0ab40008ce304b601da03ccccf000e339c67582ad19da336c004800119c6191431c8cdf03aa07bc0dd8a3880ef001c67381031d8e33e46728077065a3ba2026c00719ce2d741568cea8017001c6738ced00120004671800b04b22f0c26e8cea8017181c306800b03220132028c13920650136005800719ce33b466d80090002338c11d86990d2a18243068cdf03de33ac26e8bc3147e093c0dd8ab5199e338414c8ce500ba009c04c81390181002e6768cdb0016337c0f7800719ce00240008ce3047633ac26e8bc30632093c55a82af053233d4672874700f20132005c2a50002338c004800719ce33b467584dd1786093c66782ad1701002634b869908f2182c30683bf0012002c6758cdb19d233b4003800119c6190c32283c508460144667804105723712005cce919da000467186430c8a011c0528ceb08460f1405582bb21e50026305860d077e33a467680090c1618341df8ce900f6336c67580a5199e00046718047000e339c15680ad21e6002a056c0a50002338c05582bb19ca103460840ab999e00046718cf5005a3074054c6070c8218e42ad855d0b1639d2052c00719ce0004671830f19ee2f3c3df8cf480f7182c30683bf19d233b4003800119c6030c03d8ccf0082371415c8ce519d610341e28ced052a337c0f78ad080f7182c30683bf19d233b4004805180d633b40008ce30c8a18e4675805119be07540f781bb14790146303860d2161002e67a806b0002338c32086391de633c42ad853f16d500261e28cea800f0004671860b0c1a0d1c17f8ced00120e2c1278ceb00160efc003400b8002338c1a382ff0d321a5c23c40098002338c1a382ff19da1a6434b8ceb001633ec1eb800916e201441f88ce908f600c45bc405180120004671834705fe33b41808cdb1f7a337a004c00119c633ac0048ccf053e0ac46728cf50e8e1c9c3af400b99d60024667800119c60d1c1808cdb00560bfc67686450c72412466f81d507aa07bc0dd8a3d14720fcc14f82b119d2339467a817910a6220c66e8871022e01ea004c00119c608ec34a86070d160b0c67580091642336c0058cdf00a237a47ea8ed30e5a1cc467a8cf10b3a33dc67d88150c2615dc65140518012016c0008ce300820b0c09d8099001640346778ceb05fe33b42698cdf04762c8466d81ef0d321a5c23c8ae315da0e0410b8acf097a2aaa005c00119c6002402d82c302763e54670400999d6000467182c30d321a5c004904919f6002c7038fd504be0fc467a8ced19d211ec40a8c7700631174677400b8002338c1618009209233ec675804104761a6434a86090c0e1834345830105fe0c0c0608ced004e0f5c02e80a519ca33dc66d8ceb0002338c34a86430c8a1a2c678859d0aee307c1f8842319d21034624400999ba33ac0008ce300820b0c11d86990d2a1824303860d0c86191466f800906020bfc1818cdb018233b467b80a7006207bc013805100ba339411a80a920460fcc2118ce9081a057c558898900160a844378cf5019e15442bb8cf08153181c67d8abd15ee0a8430982408013337c66e8ceb0002338c02082c304761a6434a86090c0e183432086451bd23f54769873119ea33c467d8613102a2e441508ce500ba093400480270b8240340608cb1028a084c51680eb1685029673a855f0a9e166a03dc0a71b1901de196827080771d0403c40338e4a155a016c60701510026304860d047a017401386990d2a2b1404c813b0181001661784c11829000667582430002339411e82e9000a33b40048ce709ba0a8c0168747006622b445488e1119200ec1be831f00ee33741998cf9006e01e630586090e423b7a03bc74719da339c26e860705aa2d6420482c1089e333c0db81bb19be33845608313101500ee673804319ba018467684dd00760d74026c7bb19f1010e08a81190236047c66d8ccf19e600f402e82c11fa100ee3a38289051a0b042048ccf089e04840db81bb0472336a019c00919ce0a8c1748245048e00cc38c8cf6805b00240028243005a00de18a8346805b00cc0168ce08067181c01d803319e2187466d402d800233940168ccf00ba002467382a305d233d43898247115e21b411e86090c0e183401b8043023a153c75e861d004e33cc2b88cdb014a04940664037805a333c004800519ea) (q (ReplayFast.packedGroup 6 0x2182021cb4b087e3902020c66316c6326a01cc0391096301a01cc8250052011c268849b00760104271843d087e10a401c8821104638d4021883118aa2a8c81782ed056e40fc70883d91b51011e25884a51661010e71a8e4b008e388415b8e1107b20f1c6d4903f1c7d010602084b11c8101064128b31094a390201cc029104a00ec268849b00822cc458a8b03094a00e2020c04100a6129c7204041904a2fd45bc84b1007310ec7204029904a134424d882110461a7c02b8029100a06c410980410d8a01745ca8075046203ec099813f002a00e40218dc500220efc21382372051010e4028821104620948058425084209f481f870900860c641a34075904a208c014869f0362084c02e88052016134424d88210d1e01d4212842104fa2d4c81f8011004a39cc38480790cd6167c5d640798fe20f7c129834680eb20144108825084a1084030828916a640fc376801104ca390c1ef405d904a00a40d8869f1042084c402805d205d010e396872907bd010634f882509a2126c01d805100ae00a402080430362084c402805d0849014e21d8eb51735010e0d88821104a301410c8a6b087a05bc02182e68083010401481b1100a015c02888250076134424d8821094a31d410c8a89087a05bc2108043a07e3682020c0290d3e06c410988052016015c02888250076134424d882110461a3c0208053008601d45a9903f004a36a40b7817715422a7410e86671d3e188c2cc90f90a5e3d8203acd2f0051010e0d888050432085451783710842209463a881d0736076441d88fb1d023312020c0290d3e06c4109880500ae0144412803b09a2126c40e8041008608644bc8c75145e2e5c21d837709ca38d447c835111c6257c21340438d3e00a402081b104260144412803b09a2126c4108075207e36a40b789e706f6010c71a4075900a109c02ec35d2051014e02b88250076134424d8c05043229ac21e8e408053209441083bb09a2126c0148825007611c44258c54808b213c6284029904a015c0148219109e31d2014c825187210a441083bb0076134424d869f0052084c7208e390956104c5fa8e1b06a2136c716402980a22094544816f187226c44d688210776015c0fe803b09a2126c0d58209085239046b78e391b4212ac1cf818f0052011401f8d491a42029c08b805301e1015e412803b09a2126c34f846900ae30e42148de080af213c02881dd104a208434f8469077600ec268849b0d1e37641ce8c5118aa10fc62a88ab12a62a0c37990c30911015618488e680a3212c57d404d8362084a023c345067235dc5ca8e2680870d548144041836203e4109403b8902421201ac5eb0ace342c56540319df21092017c2231d0900b61ce8e388057153c5df400b85960a5c5ae400985723f12003c25b068d0006303800119c6002400580071faa2f3c2a8830b061a0fe41fb83eb19e2336c67b8cfb19d6337c674871b074d001e0008ce30c16181c003802b19f61cc43f9402b805633c40058ce101a2337c309800719ea181c0168cea800f002c004800719ce33840688cdf005633c467a800119c6181c1fc8cfb19d6184c15788151722093c5ea402d87ba2054611402b99ea0004671800b008200240038ce70476181c32186450abe1ccc2a78cf3005a0c2c5908ee504c62c4c66e83eb0572025467d811f005500b6303800119c6157c005854f19e61ccc73a8cf5008200240038ce70d2a190c322868b19b6166c092830d12ea098c58983eb0572025467d802b99d633a42118ce5102a103450a400b99d6333c004800119c6191431c803119be07540dd800b19ea00ac0178cdb008e0c2c054802d162629c41ee8cfa805f00ac0058cf50002338c004800719ce00bc4ba830d074100be0038ce7199e0484015800b19ea000467180090062337c0dd86390c8a0754156864119e2156c017853f0aee29c467b83dd14fa33ea015c00b19ea333c0008ce3001200c466f81bb0c7219140ea800719ce0ab41fc8cfb102a29541278a5e8017333c0008ce3001200c466f81bb0c7219140ea800719ce0ab411d86950c161824303868b0e4e002c66d802b05761d1c5298709006a0fe467d861319e239d42af8ed30a9a1e0c2cd403599b600240008ce30d2a1a2c1308ef3061a33c42ce8cf70aee2942018c6070c1a012c1fb81968057339402a802b000e339c09082ad037601d44328031006a33a41e4846e806b182c30686430c8a10941de4031800e339c15680090002338c1e183eb08de33a2005c00119c61c9c66780090c86191431c804706163f64133858f05760fac66f81d519ca108c67481bb081a296a004c00119c61a6434b8ced0012002c1f8847b0061002e01a800b001233b40038ce70002338c67584dd1786093c0038ce70002338c11d86090c1a2e041578299055a33d46728ccf00ba2c840698cdd0086288a01accdf0002338c004803507e633ec01d804d19e2184c0038ce70c0e2a741a3900d0442093c5168379172501360008ce30016001c67386071cea18742c58cf70f8a33ca01dccfb19d6002c0038ce70002338c11d86070376333c6708b21028a337401d8cf10abe15442a78cf519e6205408f8a328077338400581bb199e05140db8cfb0002338c0238009000e339c3038613068e093c04c8b9300ba0a6467240358d2e1a6423d8ced006333a467586430c8a) (ReplayFast.packedGroup 6 0x301409d8b49023e048c0cd81b1026e3144442839d096e40c2091c69f0d2e4074862411f8c7e19a41098c9901ce01bc47a8586819b016405681dd198a19940548485117e32fc22280af02de06dc3c9869f103a048c08f8ca91692033431f866904263264073806f10ea23c40de40cd90621e4c410869b0d2e1a3c360852101a242a4289859d01863dac0f8818f111e058458381c50c9e039c5ef4059836e20c4054802910421a3c36080590cce25dc03c80d10dda42a40928145019a3c9c2898126828b25dc2b685f1190903360ee816f1062033435688cb11261b6c0a28cb70cca1114642892d1e922d020a2c5ed0b5e1a4c0cd813714661d9c64d40cd9942320451485ed0f4a3d246498bfd019a2cfa092c68f00b2199c0db882100f2034485486ed12a602bc4188793015200a440e86c10b4203c409a8123024e32047a482270249049e333869b0d2e1a3c584859d1ed6063c00c81611d7d049659f811f1451048e0ee86ad0d0e223c465411f833a077472c90a5111e19dc46540f18dda1a5c34787d90b0a00640b0850d1d7d034634787071e1620c441087ef0c421f643a481610d25027e0c18a1680b301640db8193015212140b78029104a03c408d40598d1e209441080a9106202bc02c81b7032612140b7802902363d2404f80d30cb228b204fc1dd090a05bc3c9881d013e034458485ed023e32cc5a287cb1949047e3558659117e24c465b8cab0d0e223a068c1dd090a325c64d8659117d027e0ee84850cc6027c5a288bf1695027e0ee848502de06744c08767110a221c75782fd122224c465987a5180501660db819302de1b34328866d01a61fc46d28dad088a10ac1e583db193631546ce8d9100de40bc04f8058815f02a424280ad02de06dc01488250d1e170c08f80d1015e25dc36681930ca2046c11385d301a5046e3f8811a815f170c411869b0b96174c2e38c99145e32a4057812481a3047c2e180ad0052209434786d31916174c0688a2e815f17d4283859301b202ba08fc0ad015200a408f8c8b196a1e946028127028a28bc0a3813b0245051e060813b169105162e185e50bbe32643e98ca8827705bc0ce8911113e1b6c6628137888a3dd2093c0a9024b32fc0908cc482472d2407d8fe8824319640ee8f4c823f170c054848502de06dc01488250d1e1b4c4bb86cd03261fc431d86510cda046c2e181dd090a05bc34d8f49044e034c08f85bb01ce04842f28b3a824306740ff889d113e0bf436d81f1024606fa08fc5e51929046e24d90131b55034e0ee8485146622fc51640c19e92086c51740ad815200a406080ad0cbe05bc41888211046209408d80d318d6173c4b789490db640140e08c39088240bc5bc874b04ee1eaa08dc8250d3e066c0ce82131662034e08d8bc6815b1a7c056819b033a084c08b40ad8f4a1a9c34f869b015a232c5e388d5111e170c2228eaf0b76192c2958213169624442f08bfa815b034c3d2865f02de209434f869b18be2fd40568213166203a450e8be118c617844b7894712920bf436d8ebb037e0e440398b7881a7209406980ca815b197c0b7864b0b76170c056896e81a71a7c34d8bc701a6170c5de8212823b179c50e40d38d4e232c0ee88d5111e111475781ff169502b64a486db015903060738793104a1a7c06080d3023625bc5e389451292317c6358a1d1d5e071436d85ab0b5240143198685187207fc6f58b308237173c08cc849196d034e06088250196034c0ce80db01f6045e4248b4a81b7212451940d38d4e232c4478eaf03ba039c46a81ff088a2d2c07d8a328197212463b40c181ce2084412868f01961e942d985e712de2f1c4a789b3135e2fd443f879906ea04ac1a380c3018e030463340cb8f26179c32f816f104a25bc5e38945129231ac0e286db0b5618cc056c1c1088a31da054c029183602a40568b1e81831e1456540ad9e9202b2054c02918362b5c4128c150182307406580d314f2067433180db182212e407880a9185103c611380d081b7207434790290f26029c614856d044e3cc47a086d3184a308460f85c303d9034e06580291836088441280d189da13c41c7849e8197030460e802918362b5c4128c150d1e283c06590fd185202642f189451d5e396c7738c1117ca201478184af1841032e53c8a0f018230740fe802918362b5c4128c15019630a411586a70bc611ac1a38be5019f0e0427840cb8182307453c8663141e01bc0ce8825182a032c61085cd0a4a03ac1e887731ef60d9c61540cb94f2283c0608c1d104a305456b81dd0196307c793863d1e062f94066c4bd040d032e50780c1183a29e40378ad7104a3054410868f116e30940648be51e06201461580791822412c68c84b91a45032625e89c48183209460a8ad703ba00a460d881d0d1e02b4584866d16c643f460f86cd141e29e435686310bda3082058c2210352226a056c0a7185102ae2f38f06815317843f640a7909230aa052c75500e2081204cc6a70d6d00a6014807b89a2270a03cc6670a4101d63a4853280bb06a481f842080af40fc17640538cd61482021c1a50432083201ccb63045100a601480390086011e4258b4a8087129c4128041909631da01cc825109631dc02884d1093600ec0148039008620843478ded0082011c1dd847118a9011e4bc80531c8101062688aa3045a08a421e816f0082))) (q (q (ReplayFast.packedGroup 6 0x2662368098823705dc0b78a8a81a7003c66940cd8c021602057c0af20510306215802c8153039c2c340598f4a3c52014c17315d1007601488051042209481780a9003a01645208afb088a262c4c6869b0d1e40a43a58ed5019a1fc439787230e52034c81f80c081a72bec21088c70c7e06b4290818f1ed625342ce855b15e62bc43a886fc819b007457d8029100a016452080a90d1e0334210863f035a1f640c980ad15ed033600e8821104a02a402c8a4115f61a3c81f80ad15ee030603c884915f102b622281730fc2369a014c01d15f6015400e8adf104a2b8c0148aed01523d247aa8aaa80b300740148aed0d1e43f402acaf910922bea00ec69f00aa01647c880a90052209462f801d2052310c1ce88210776121424d8c8f085a38e202cc059005202a400e8055015a03044128c5f090a2074647885b01a50306412881d0d1e40a487e80c0815b1a3c59b90fd1691016602c8116813f1c94391858480b3015400e80a920521a9c412869b103a016444782fd1d5e251c04f86c70b8620e432485b90b9e033204fc62f0cba3b0463b84b918a90166412868f103a208402c8485019501660ed8ea9126205ac0298cc118e2216c6264055813e016402a801d0152209481488490239027e02c80a900aa05bc00e88250236027c63a8b49030640a4628409f80b202a402a816f003a209440e9029015a089c04f8485166230e450e81db033a04744d288851d5e07fc76c80e71caa033204fc0ad003a01640548055044e40a40b78825103a047433284451072047c0ed819d125a221475781ff01ce39540668ed9013e287208fc4450cca05bc4118825131e26445988b2913e21ea40ee839d1e22215c4438b4505fa23444b383e9167e1f6c843411d82de31dc5a5818318a902b600e868f015a1b4208dc0590152015400e8029166e209462f816f0306034a02cc055003a02a4014882500b2126c62f84852052209462f88210776310c869802c80b301547a480290152007402c882518ea33140908cbf090a27444e9816f10461a6c34790291072021c628863d2152261444382fd119607c41b280c30a26167202cc8250d4e016417e88cb18be046c4a486db200a42f208dc8250d3e1a6c4b785c310721934324820d0b72086c85d4059910e251c802896f00b2034e8148c4280b3170c34f869b205220e43268649041a16e410d8c4b0ba2285a02ac01d015200a45478055148e3d2455086a700b22a0c06989471e922a84551865d0d3e1a6c36385c310721934324820d0b72086c54b85d113cd034e4128a8900aa291c5518857153a3d2455086a703ba1214410868f05fa07d40b58521015b18f441c4059803a40a202ac825151220748148a83097201543b4405790922a8a00ec01d00b22a8c0568f56803b015c34f8f91015a02a4412881d003a02bc06080d301e3212462a40d3903a209405480ad00ae1a7c7c8801d015e0304065881d104a02a405680570d3e3e4400e80af018220841dd839d1e66045a060cc75169233140608c50815f215482b82ed09e2059402ec24d039d007634f8f91104a088402e8c751692331400e82f118a10176110869f1f220174057817701a3212466040af904a02bc35380d301a231c45a284851d5103463538825015e034c06880f11f1e047435240f1a1321f84754848518ed034e06882fd128e179c36340d18cba194c66040af943a28b432980d280bb20c44108825103a1a3c029816b00ba071c0578a1d13e228cc0608a16815f20c43c98825103a02bc06687a5203a045c0688ea9090a31dc08e8c3917962fd2068c88f05fa3abc4a3809918c63b9c5fd40cd98d632dc6258b410183121442d40af8d4e17443158b31169612140ee865d1c7a07d202bc0ad00b220c43c980a900522084412869f0d2e1a3c3608c5f19162a3c24281dd0d4e015c59b81a516be084c10a80e71446323c32e88bf191219ac02981230c9e05ac642852303ea174483e85aa80af02a4014882500b22a3c0568c8b093620944108c5f090a02bc0ee868f191e197445f8c8900ae014a056c059106202a40148821104a1a3c056849b18be2a3c24287e7166e02bc02e8053191205dc08d40af98be0eec621839d097238fa056c68f00b243f47a48a47104a2a240ee80a9090a208455180c1015a29ac05789e71dce227417e893112ce07c454e8a950186199c4bb85eb01a102b634788210152016487e80c11546209454481dd090a02bc05689e6818305ac0bb8079153902be87e856d16c62a7454888be815b1a3c87e805910623c0c54b88251512077405484851e92291c3c98e710ba6223c3e5893103e22a5454e80c30cce034202cc8310f2602a4014882502de02b402c8c5f18ea3d24598819d015e2fd47818c6b18ee0cc409b8c71110a15b47388a1c815f016441280ad18ea00a462f8f49166202a463b819d03b605bc198813718e222142b68eaf208a287202cc0ad0052016464580af03ba02a4242816f10621e4c34d8cc50cca111445f8cbf019a28bc0608b49027624b46028885110e3c0c0e282fd196a232c0f8867706ca030c2d285f50a4a3262068c83110421a6c34786c10a42034485480f1026a1672060ca2f104a1a7c7a780c11bd63014628839d096e0d0a066c059015a077466286650152121445f8cbf088a05bc418869f103a1b040668cb50f4a) (ReplayFast.packedGroup 6 0xf0420290a70d9e0d1a1bec74109a20df474c8077006d0df63a0879b028a1bc439387231de225047cd403d807a28c406f437782ee236a1b8c7a5002a12321b3c01d02cd0d961bf834686c71a641054357948e29ac4f389c515290cce1b98a06865b31ac631912d18cd0c664278b48862b17dc4ac430f8f4a187a021c7e70d22010a186cec3020e009a094c06f02510c2e35c86651e7e17342928885038a19fc78b42fb843219bc22b84692262437c3b28699076a3f8217bc1dd090607da01cc0391a6108d61ba8234858302bc16042f5843a1cfc31f86e8806700cc3af42c19912212c66042a39eb2344474142958cca01bc466422da26606c440285f30d96059c814869f212a1a4a0a1c29500e60bec48a40af815e2bda068c22509d902be06880af061d02d605a8314815f050c057822d05460b044128cbf203213b43488493064e13c45aa87ff1d36063c52e8fa303710b0688f830c85470894186422d861e02bc20f830c837708847f740af828602bc78c830c815f0c2c1518333015e32943568143045a28b406382c1165a2fc42ef89c501d240e42618879037630cc17e8c6f224a3eaa160c32d194908b6151830f0286088419980af194a0c34280805d0be22d1460182c1189a08b465942a3828602bc652830d0cde08945a28cc318e21aec87e8cc10d1e2e9441b8327224231343c9864d0ff232cc0d084b91d7228b47a18e7b192e1d8c5c28e930cc214946818f6882872bdc0578ca5028628b406382a306320c3410f873f0c7e203c7a4834706ae124c36886d509de3dc488e82f705ea35143d98d4686af087c872414386320c34151821f0e7e18fc40786d50286097c7b1430989922712151ca9d015e32941ab8a2d018e177c15180af194a0d5c516830906320c345a28c97033a19b475c8cb30bda41d436a8eb30f3d0a8e5a28c0301d20a8c81c436189862712184c357145a0c2418c834706bb124c7d0430986122d121abc30d044e0d0e278838f068d0c661868319061a0ccc54e834318e10d167d0834686872d140ce80af194a0c3c6608665068628b475c80c91966300c3d290291e2a39546268c9701ce10e40378e6e868733040578ca5044e3d0c64b85d70ea20d0c65985f11be62fbc6fa88131bcd0d0e1138b451a7a0d2c601433383b60774596432d968a032460143298bb625ba18dc01d17490bc61d58080815f03441788f1b197d017602e80ae85e32a7418682f1168a0c667a4830e85e30bc41868f41145a1ac436985eb16120c6464b419991261b6c0cc431999660ab466042f185e20c3e661830b907a3302178c30d044e28b410f8b0915ee2a745a28c97054a198c2f2806f18060c3c65982f101d61edc185430f9e0618f4793430d81a232fa185c5e50a4a21d44918927114621fc2a387c702590c261528c02860710dc20b430184a235fa178cb45192e2eac65942eb9eb603fc108405d8352201421282ed205213b427883ed00b90ba60cf892a85cf068c1a342d781de1fda163c2470cf2424c3c287831e250b0e384878520d50b0662684c318050af60ca8846857705bc21e8da28573125417542b7892a0b7481d42b18db64012157c82505510ab62e683848557131c5e242a983ca1b0c68a80bd16a90a9e10c84570fcd0a962f280e9217e0a8e7588bb6846708cc5cd42a1863a0c4c8548770853f0a643f5851d20790a664ab8f0c83df0d840f7415f8d5e199c75b809f02bd0a563318073102107463378219034a0742143c6b10d7d09f6768850484ef26bc4c58483136d09ce60d811b95ae120c60a4029823600a451f4271875e3bf2136c6a91069065e2ea87ec830705bc0c14019803200340cb426782ee1aac7f388ec84cb03fc74a42638bae13fc2be41cb89822c120c7c00f1b1500fe0e5803f031d0986222816f0cca2eea12fc493068d096e16e834684b30d1c125c49309d9091e3d088030c3d09164248c0484831134834423b81922e32025c04b092e13b2104c41d0e96082211cc8050362109489882370421078e02d8111021e078c7c89112846b1e5c87042338ea22e22116c1a120a908261438289100a423a103c7230ab507d66da8de7078e3772090c461191a048422f8dc2824b10b4413404b87020e2c276849305fe012c0928b9f107a2e6a092c1251749012e5b881cf12a61fc40fa804b173507d64a98f5b1e320ee40c983cc83df3d6c0d882110f121be45ac41ed803a0c9a0ecc5e71249073e6eb8b968347125c7d0404b96e22de45818f5516ed00be1f18223012219bc73d8391005e069c0d18ac90096254c0cb83f709e507060b888890f0106ee43b887d1d5e252c86e81fe8373209423e41b3818e225c48e8d0712cd06b60d6848709022b820d6cad50906304a0bdd117164e128c597417983b619ea0b2cab108922b720a4c149149a111c2178a80817b190c05e416182c2059471583c71c0905961ed83cb1bfd05867198e01079e38a20afcff512c21c520a7c48702ee24c40a6ce891e5505260a48a4f149a29520a4c14916e610e45bf4149886229345ba4147980e212c5fc4145802a1eac7b287a682771fac2cc413595361d143298659153d049e7fa90870a1a17ea043c82110461234043412590422094402902f20521d2c14480190366450a091c4b7162100ce0198762824332346ec411f801a345a08ec0e91ad1)) (q (ReplayFast.packedGroup 6 0x196401980130d5606c40118c771202185c44a84fd10fa023c519837b02ce1a3c34d869f0426039c7328cab045a2c242cb8c9b018604a2047c21d226500ce551809518aa023c307819314da05c46c08013043a00cc6d184ab180e28cc1bd80bd1b31036648c88a30a861ef42bc408f811e2a8a06bc5cb05ad023e04a803302e2196400984d1011e02f43238d1516aa051410e87f910be125462a8c070dce067c2188f2d09560e6c78740bf8bd62b2a05ecb5506aa0512047c0130c8e087405e8c55180e425c218808e817b0adc1a340bb96960b6463b40959696123c62a403398aa10c4019404d88623152019cc55227631da011c1b10765004e011801309a20af41c2831905b2035a011c013009a0e142478b4a802702ec26880232052004c05e8231072e0d54801401381b202ec2688023205206c4402900b00261b04307908d0102108413d824d0e960eb41d58095017a08c423482830d3239ac08780330b66156427b8a01061902f60118095017604fc89940bb804640a4402860f0176036405f80bd1a7102fe0d884d1017e108411883eb09a903661b38022817f06c48058255084209ec1d580bf01e603ec00a8026817f06c48058213127e1a7400a8bcd0b6e19ca05dc0bb004640a404a80bd846e020205dc4d1004602ec11891328177008c0d888050026025407980fb002a07b4805842105e20b4204acd39004500ce339907e804703642688033004500de3558781065e1c5a011c19509a2008c77880368047209441b84d100263bc40118095046239fc15c84d4812b13440098ef10046051468a80fb10063a8a047c4ab1c5d008e0f28825035e11e405d82df07d6002a009c013003a008c0b38a6d0179008e0ca8013004600de268860f032635740268385138612ac15d40238026007441b84d100260074011834f06aa2c1c01b808f03622242047c1ad0c1e064c2688a6d01ae0ee41c289a302e208c424c8da0806f2c1c00e82df1cfe233c1de83870e01008e009801d02ce183c0c98a6d070a05c46cc84db1b45004e2688013004640a406c86fb012a04fc11840238046004c268803701b206c40478763072e038c07d8dbf0b6d023e15f8080809b213c627403789a200ce3238231027e0512011c4d1004620e4326803311bd008e0118701002613441a78355160e3bc401b90030292035c1e089a2806f13441188383068d008e00984d1070e08c401b84d100260e1c11883551fd1004e05f802309a2004c118804d04721344118860f026a052406b808f1b9902fe01180bf0e4e1e2c3af8803107102fe26880130462008c37a8045001a191c4a084d102923f3c06b84d71b9a378c6dc829109462dd2011c077004502064028fdc808b02047ad801504c9008e26880130462183c09a802320521bec022808101ae023c6ea8d5d017e0b546db83391b822d5c3d98dd2817f37546af832b067e1d1c6e0828d017e407c2de408fa11205c448088930db63cb4199408189f604243268210808b1344009823100461bec8148081070a44f40224081986e2a1c6348c73033e10c42e78f66806f20e4326820d00671a7c41b402389a2004c118913309a2004c118804d00460d6c01981fb1eb61d0482e85350e423ea42b8828f0c1e135c04782c9049206442a88d8302e20e12019c033006d013626882310c8d00ce23f860f026a02041a3402389a2004c1188fe88027134400980230e4e1e2c3af90291006052430f80bc8047004c3b1802301f616dc34e804d0026008c07d84d1028a0392011c013004603e407190290026008c07c80e300661344072c149017900ce30f86fb0c7a19244018139028200ca071c7411efe1e2a011c01309a2008c8838149012a441c05e4095812a187a011c0130e021d8c307813509a21aac3a0878b01ca1bbc3d58b071de225041e0840502d60644853808902b2170c01184cf01af213c639402385fa251c3638cc48027035c011801301f6441c0a280d9817a0114218838481af213c4e64023802a008c39080131f1102ee24a903a804702ec01180f900262d545ca8823106d008e0098022817b01141c2819f01b102ee03b801309a200dc05d883916aa20dc326869f041a127409983168177004c814803708fe183c09a814510ba020618b80c30201008e41c88370c9a4412009c60f01021e9407d80bb047a004c011823f1306267c0c8817106e60d6205dc08101f61d0405d905d0e4217a47d440bb8e82020407d80d70f4a02f40a28b510042003c00b80fb017624fc7b681b102a20a3416440d9909e44e463940d784ae093c12a8fd50eba17bc2f480f501c6056205ec0810c1e0df418b80d701b21ad405e41018202224c36d80451d0e0e12080c6ab05ed02f607d80bd0d361a7c2db820f0426353c0a58100817b03ec36083270c9a192405e82110d3a052c2dd437d810203ec0a2885d006d051668a80958c9a3352040c741010208f411f87030f5603e41af40818e820204390876f028902063a084d106fa02043d58e99104602541f5824f05be12721c2c84f153d0d666ac8d97066e365216fc1e508f902563a0837d01021eac377875d012a208c0b3860f05be1bfc1648ac90dca3e5c20242f783e20bdc0b88a8685bf07940d782c8810300543a084d10f3603e40a28b070de21c9c3918ef1070a0d6424e82df01020b221c2c60f20b2) (ReplayFast.packedGroup 6 0x2e6c0758347025a0dfc61d404d86f628ca016c37b041900362688095001a006c05e89770b861abc33380a318ee3154251802d009a0394655837b00d503964ea89d90cce2c247938105002a021c08a803309a2139447e887d028e2a8c65b8ea71935003600d80bd012a254c4bb86af0cce181c05186bd09a231dc62a8a33043a17dc2fc815515322d2c1a6889d05fa00b414c8cab0d5a133c0b58ba90e2a2eb414f800d00221d8c0da828b052e2e6a016c49b1ee6303c01689c280d7031c35681b309c9006e4ec8141022a0254051806b08fe0d1c07989770b86006c62a8c07059a2d2c0ed8e6320e22284063879101ca32aa079c82512a61abc33384d11a2a057406c82dd16aa42ac3ff8115045207b41b8818b027501ae0798141022a209404a80a300360b3404a8bd1022a028c268803318aa2d2c0ed8b5b1cc6083445089c310fa32ac0c58ba912ee170c35786670c0e1af479382030b062ffc350812d00d60d1c0ea8495034e0ffc0be401b904a254c35784d104520aa400d8c5481e72d543d2801502820454051809509a203cc1668b4b03b63154256837b13aa114c388824d020a270a0a0c169012a05044a94169812a028c0ae897712a61abc268817f055e08a45a585f102d2398c4508791028e32dc7ac8caa82ff254c4bb84d10bee285400d822882bb254c26880f30283088c51940f396aa1e9400a8d150ffe254c4bb86af0cce03cc1578229007205540a0814b02fe1c44854815d13fe0d1a0aec0cd21020d1a079c95312ee17dc079822880c70fb41f7871480370794357860709a2209401986bf035e075c00d8c0f1ee61b9c16f84a105e638bc70a84131c51006e35e86af0c0e079441286a10ad215ac8578bd70cce06345d7802719aa018c74f801b020b1fac84340f383ca1abc4128bd7215e0b340f286af0cce181c35e882501e61a840c6856b175e04140c2815c82d3028c62a415d875e05a2079cf7301e5055e07c817f02ad03ce41281b902ba11da051c0130582025410980f30145092604f875c831b063414e40a38146025433386070d7a13444a9831516123c9c11489d9006306a440280308147025410980a301e7276433386af0d9a3b140d8880501e6059c5e6900b003a021c3f5812681e7201427d40a3849202f404a8213014613444a9822914662764402832701e600720d9c8fb11fe0bf40d98d2d03e109365198cab116232da051c0950d5e199c3668b63220217c40518249832a2762051ccab1546028c65b8c9b13b2228453090288427004c1608213180d08fe44e89212181084e04a8213047e025435786671696076c366831501ca28cc49386f70ee908fe6038095047e084e0d889d9100a059c814869f10463ff4109423f812a1abc3338b4b195612c44e28a330d9a44042f88aa3054632da11cc13b0e1108c635b90d0814731dc0518b4a809b0134551420f871a0d1a043c0870f990836256845284171abc880420383120a720f6c473176a11e20ebd0f9160d06b6287862683231434313417f847a08fc1af40758d5601d2009c8450026332a0acc5d91fed053e0bb814d8f2a44b2048c0911cd105260ed81dd165d04f6063813c827f09ac70e413d829a07c209ac0bb02fe166c2848cd6806b1ac401a41298bbe1954038875509fe04bc4b28548821f17ac5d341018c9e09746e440f5892a093c16e913681b30794481407f8eaa280a03dc29b068d01d61918f2a802701d403d8013003a2e9416d8c548027036403a807f035a025400e80130c1e13443f8849b169608646f780f51e520dec68f85b11b9e0d5486f40f580fe01d40d684d10936025400982191bda31dc2518c5481b301ec03f809500263eb41118c77195607740a78f43193501fe03d8013012a0b345a582db032a315203dc07b00eb004c06c8095054e201447281a90d5602f403a807f01e600cc63b8b4b094e03d44e58caa81eb129c0ee866f12b23c9c2e18bff0406227445082fd10fa133c460812c81e706a4402866f0d820dec2108425064e40a4140868f0d2e1a4c1a987a50d9a3be42a58e9107da38d426c8e2c80ff004c06c81a9100a025451980758cde1b04111889b2202452c0eb868b0d1e01fc32780751065036600980950cde036405e8c55104a0b340798b4b1466398c0d0889f01ea32ac73188a110fa068473283611d72039c6038f51196d03d635d860516123c9c64d8cb70caa1494792832681b3315407a8013012a19bc06c810102f628cc63b8b4b06f6077473181a1113a228475782fd10761e4447c896709ca32ac58489591e4e326c2e18cb70caa14947bd9035081e1a0c23241018026069410c87e70d221ac410580e718ee28cc65581dd12ce247c73240d9812a004c7d68223229644048938f430d22170c07d86ab169632ac65b8c9b1cc6158c32a84ff0a4a227406c889e81f7088c33781a5041604f473440f5812a315400982cd0cde03cc4ea89d714662d2c1bd81db1cc612b444e88a11d5e0bf43c888f912ce13941a38cab085e25640728b9b058e301a079c013059a088c8a58f430c0a2d2c65b8c9b0d76398c0d085250caa1bdc49c87f91a2903962f585f3196e035c64d40e38caa426a05ec48318ed02ee3c28fb0812b213c662408f8a4a17144cd408b830e022a019c37306f6282a009caa300260c6c0194013802602ec0ca80328027)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5c52382d70ea203ca019c0b70066006c0578107040600740c98ba505e71fc453c8ef705ae05dc6d342039792006a083c0b7020b20f455240b7820a28cc082801b016e3d240198203002a2c2408389d519362d2c0b582a51752301c289808685bf06743b342038066006c0578171020a02dc7a48b09020f326c65b89811695041600d80b70066041c10186651e920054584847f1456289c4f886b90a4a0674082801d141e0c9c0b78445026e1fe45ec88850cea1eba082cf4913e225f45848a270922041450e80871a7a2832101c01b020e199c05b8f49006600543588b09040632544e38b4100de1d441528c01010e1bc4082809f00f2308468c84451a4d080e00d810712a6139c4bb85c30cce181c33280b71e9200543588b090d7a2f2400e8707064e20dc5d288030ffe1e4c825807902d6034c68c8347092643c4350856104062234300903d16762ca4581819f0285041e00d8033016e02bc0b88f4908fe041c1a38497003a064c3f88ba51b121f840a44107815e3d2423f8107003a064c3f88ba5037b02b40a4cb1f20960ae205bc1bd016e32da01ec1db033a00f205bc1bd0066006c58481491466254c10f8c9b1696332c0ed819d016d05260de814914650b26057847f13de0b248a384911e510526019801b015e05c40de80150d622c2423f8bc90fe2064c0a4821f0da2362431f873f093e05c435589d5193631dc6658c2b00de077425d89971a1e31541ed80a106021cda0a4c47f05be24cc44c88d703b605242498b0a85bf05c430c90d91302326a0dec033037a079641e8cba837b06f47a341cb815e11fc10f8a37039612443f881931e5202b48a38b1e839727c40e58a1c837b006c0f282ad037a02bc4a9821f04ab20f45a641bd8b9a01bc292847f037a224c49188d70d0a07742d380e704aa097c1568f3484ab087c62b41e5961220f464f41bd82e2199445186db0676258c0de88150c31075e05781070fe2064c0568c1c820f134424b880a806729040198afa817f18d440d4033803600cc14289ed15ea3d241568aaa80672c24578401b8d622c2423f82eb00a2006c08785eb0ace3c9c3d286d312ee18ec31e822905823a7468a8107093a02fc16f84fd1a4a2bb40628a21151a31ec01985e500de3472062ca8f02e202f4497893312260be444c88d703ba075c50c401b80a22c2400d822912a60b0454780c5144605c46428c7d13022cda062cae5147e27a45758ae7055a2a9a00dc051151e0144647847f05d601440628aed1612288c62f8c8518fa17940ee8295121e245417e82f911ae3cfc160801b1885031617586b1018a08a480c40c585d620940ca80510d622c2435e8d1503ca05145aa863d0c861fe440186a101ce1b3412a85610b86031417982c1151e181432c82fb18f6320c62086b90a4a2f040cf8f6885f7288c6428c7d0616310a17bd0291a7226ac0404051801a0142179c0631ee50bae1408c91050220f464741bf9a4a3342079c0eb1ae9017e02f8e9c811b19640b881be807b196446b8171099500ae0d28219144626dc4dd866f005602448238b810ea60de401e808d01e60bac6218bf9072e3f0c7cf403d990231f401e84ff1aa90bc60d282190c6d0b7e2ca83110b2d0b5e82582d685b7130469f42d9832602b216bca79085a2a0a16acc0b181d0b264f58a3513de072c50d42bf8bee288a0a3d013028d0af654782b9166d0aee7fa82d1059215343a38eac857306740ed86ab02e213343c042b7875a1082154c2190cde39a20d5c1ab21fd065e32d8196854f0e2c1a3429f944601c463e4029805229ba14ed0cb15410a6e14d90c719890a6e41e884919910a5e5198849145d09161228c0685230994146ccc51096322a039c85900e62772142cafb039b20f457e41c9839a072432742819096276213dc36f06ea27d2132c84f0801095e393878a821f043c31d8f2683c720fc519415382a60d542d981e3072d056e32a815a84ab16cc7514073941201cc4f9424f995e319c2608b3e849b0fe41fb8628847b00343568c8084732c0421b8b2283af316c03785e50ea2075a119c7fd1545084e10b81a510c50136335804d0b3100b6303802c817f1ac41838305017d083621c8b168407421c66b411b9052046a0ebd0eb0ecd075624984ea83a731fc2f98c7a8373201c38e41b58ff6067c255841483673d5461441af830e1f8a0c6c09f0ebd0616411868f09f219ac0c5823882ff18547a28e9282fb1aac3568ca482f73a3427e80bc82d32efc28d81d081f74404893869101f503e610e80f918ad057610e8646828f064c80d41419c762ea208dc8d308f103ce0d482eb01e504462e487ca806700cc5fb40f385f616c201dc03b0235037609980dc81cb172472e40c5904a0b7a05ec6ab0e2d024604881d2810b42ac04240b78ba62032051c655120d02563328f1680d708f414240538ea608ca026c7d500a500b605b9090803708b44bb400d90960032009c6670629003600680130581003600d80a3012a254c006821902f6052411181b7017a25dc2e186af0cce004c2688c5514662d2c7318b5b1d5e32ac47c8f27005a270c312818b1752162402684e5085e01ac0888bff1aee41846bd8d5b07f20fbc0628d651ada44443f288f280d7028c62a8e631d5e23e4272842f09a200b44e1809516b632ac58480a318aa398c450887d196e) (ReplayFast.packedGroup 6 0x11fc24d8029001a00c4880914b029e449c35785c3058200e460c8c7f18f60ddc641403980c63202018c15d032a003416a804703d608f40068c1b151e19940b94029815a00ac24d8005003611fc01e8029036e065402c800d03c900a60ca800d05aa00a416089530d5e0abc1144029801a183c0148146805707ac05680390582254c4bb85c30d5e006c126802b001a00c41118b630be205540a88105151e31f40838b810cca067403ac44d028500c605680390582254c357866712ee00ac0fe8005003611fc114818b175204ec28e89fd006201660ed800d1446310c458896706c2041c4478bf91d5e3de472d8c5e807300e4056800d006201648a5814f224e170c031c6570c1e041c1308c7d0f6605fa02cc031005602b4002847f03b600344da89b9144622c406389670bbe041c449889511460cec43e891b02da40e463e805917f100e6056802b000a006c23f803d03fa003454782bd02e210e403a8c430072201479b402b815a003401582c1166e00140318d2f00361abc1578953043a0bc4056847f00621abc0068c5f151e288c62181dd12ce224c44a86db12363cfc4c28c7d02d641d45d48937020d00ae056800d00562cdc07d9103200202b400d803d001a041c5478fdb18f900ae056800d166e02b4006800500360314154890b007a00ac0638a2280570034307802a818b0a04056800d17861254018860f000a11fc0eb81670d1e41d44e480c4850302b40068bc3092a00c400282f703af02b400681d7151d00c601880ac84db277c4588a7282930cc40a4420d82e205341068da684bf09b412f8a9484db2c640a68a4283af02b40068c5f03ba310c0eb8a2284c70ae45828c55098610ac5f1425f8662307a0a6c1b70c1e0532127ccb7116228ca0f2c047059a2a3a0ebc19f0872070203ecc1d18421d4403e40dd81ba31f2056c1d703ca093c00d856d015e3b3c056914b15ae2bcc5788afb0fc21d4403e8af4815b15b43f880af03262b5c52080ad15f5075e57d89ed049e001400e81d7174a3d2412f8adf04c62b8c555876d01d203ac567912115e9098e1278ad684bf097c0eb42619912272463e8c850d520cf206eca2301ba2a3a0bfc4ff0caa14940bf416582ca10bc2198aba84130824814424f97920792109c36b157907960eb81ea8397170c4bb80ae82eb24bc34288ee829f17e48934075801a011c03a8c7c807b00346404031801a006c6404005839605d414280050ada02bc7678031007a0794551914b1996326c615814f196d00f60e58175050a00142b680af044e3b3c018817103ca06dc0c98ccb193600f42f885d71b0907965e481748397006c0188caa800b00c40028a3282eb0a140068031191d05ce0b78bd880eb076c03a40298c1e00340b8802880630a1400d803102e63b3c2b680af107a05d4893914b0b8607946578c9f0a4a1d447648bc9185d05d641e803102e615b40578aa517921fc416c8c2e82e700147a3414d83261fc40564105a07a0aea01ecaa3198230ac0b98cb7029a326a002c01b08fe0bac01e8ffb12a6087c142800503960d1c2498aa31696332c6558c2b18ee1ab489f4005850a0bac01e8953043e3fec00d847f039605d410980c704aa076c4b3888f020a3abc130819d000a3b02109ca95183e2cfc12781f98cca05bc222886082eb097c17540e181ce39f201ec17505d6006c23f8afb02fa02bc01e866f044a332c4ea8cab13ae140406380e1185605dc09e8b4b0b6a084c63b8c5503ba07e440f413d818e22c40ed8ecb196e17b464d40e1803632ac0638225022a124424b8c7701c2010c16d8b4a807b0bac0ba8afb003611fc0e580af02fa2a8c6558c2b02e2196406381f1027a224c64d86db06763c4430c896918aa13f401e90d9043e115c698403d82e204f464d88b1007a41b465b41cd83ba099a0bac175039a031c160847f03963bfc41e8c2e83972f241754175803620f4657416d8ea2198406386ad09fe04f449a826d04c615ec0ba816d0a4e14a43ef87dd0efe1592018c2810559006e018801b1e3607aa089c6bb03421fec0898e5a8063072c00686b100363c6c8808a2305f60b240e5800d0d62006c3378f271e362c24642800d0cde1b342e186bd01d631f4143803118850bee0e5800d00361ac43f38f1b166d0b260e5801b1e360034156c83d19210a1e29286610d7606843fd86810ee5072e425801b1e362bb2018c8051d4a00c200dc1cb00363d041138a410407003454741cb80363d0411381cb03d72bec0068c8e8397006c7a08227043a11fc2fb89770582011c0e5914703af212c57641cb8582212c40982bd15d9041e57a800d1909011e0238b3681e7041455140d781ae344477540dd991e32141568b36816f0dd43cb8950806b00344f64033801a2bc200dc6b11612006c01985eb1e4e1b4c4bb863b0c7a087c74e80b7006a2a8c057847f15f60b2464d80dd169502de2b38f03064e405400e8497016d00d6019801b0d6217ac3698977161200d408287f1032602bc10f847f015a2b6458f81cb03ae0376037803c806b3c9c31d8e9d0d6217ac369821f0c7225dc2b3810f1612124424b80b7001e004480a81eb0f3a0a1c41590410e1e00d205bc0dd1d1500ce05b8aa3006602dc4f34033816e006c3588b090066254c333821f020a2f2400e8ba5064e200c3ff824900f2034c08f810d1526)) (q (ReplayFast.packedGroup 6 0x2a8a005c13d022e212403e88431996002c004831a8017032c04c8cab0bb61a9c5518bc708d630ac1738c06801322f4110818b0cd627f40d486070d8213e440288551286018c12e800b051200247fc80ff0fd6036a005c1a900c6062c077866b0d82181c12e81851a3e27f4402894309f202ac4bc87a50fd6002c015809c8133032c0b18099016201f4353813b003a029c5d2848501e212e47aa8e5b03423abc8a2894502d608c204cc0b100fa1b140b180cb068e028c0c581a304ea091404c88491935036e36080ef100a3f8442a89fd12861d3c49d85328163036c0589037068d02c636280b102c60a5c06580fd003a2e940b640fd8d4e1b1486690cb090a2f1c87385cf0bc212f486490d501fa3f22058c6c5052e056c1a340ab8372321a03ec0ab078601f405786c502c602c414d801d032a2d5407887930c5605cc1229121023105ce32981d88163058c05583c300fa02bc05887e10196431c18d817281f713b4278838101f502c60bb8f768157029c055813b00fa02c40b18b551ef21e4c3158118816302ac09d80b111ca01f4057865302c61b1412281d901e105f601882c282a70de478440ab814e0b9c0a9816300fa02bc32980ab17ea076461c40ab82a6058c0ed807d015e02ac5f685e70d11054e0b180b1006201f40a98855205213ac134896b0f260da43628245019603a477384bd1189054e018834502c601f405786c51f9231e4055cee71d5e251405540b1816201f4057865302a6059c2f3896e82a7054c53c416792921b6c4a382fd128a3abc0ed8171033a2edc2ff9128816304f40a98b1e814700c4362813d022a08ac276407d81b6059c03e813d02760654078811703b6028c1108258814702bc058865312620c9444982b1014502c623f80b082cf059c0534179806209c203ec0cb00fa059c00e8ba5015e058c0b9c0a701e205dc2428d9e82db21240b680a701e2060c551416d827a2c745228d9b164d059e362834702a606ec14b4163827a045a0a9c031027a1b14276822b01633e64276407d98f202bc0b186a70d8a210c424815303c630b40bb8fdf111e0bf475789471cb63c1c03e85cf0bb6178465c8cad193a03f40588fc91222432a0a9c84302a5058e1a386c503c6056e0188f8c82a704f45a6408b8cd60e940458e08827b003402b8400824309ac71140b585061cec1084059816a0c7202bc05900ae16d4065405980ae04ec7c881e1027a16d434f83270ffe0f0410b81a5042220dc1ad812101f6085c0d282111f2207842da869f064e1ffc1e0883706b6048401889a103f613c4736805905fe0c1c1c58153066a1f040fa406b86a201aa032c6c31f8e0d8c032413d80ae085c234869f174a015c2da82171eb604f41e18789034a1be410884f1054e299a09ec057042e01e4866405782b604f43628057027600740b38297174a212432f816318a9059e09e80a682cb18f43ff852082c7179c36f8f1082b71b14148821b0685055e2428c5e827b04f41324151801a32220a4c00d18f9051e0068c42807f086c7a5803f1e9d050e5f98b6105d22f9a09ec3471cc204f42f3814300ae25bc4a486db01e23cf46eb414380a604ea09ec0310d8a0d1c895829682771b1414d41298b8a05fa093caad0471028e3078232811f028c047411f8062410a068c00501a1000e38c8002820b001427640ff8062101a07dc031093d03be01883fe81af00c47ae40d386f204a2066c03104f10316018905a815b179414a4081824e17f203fc00d02c90056084801501fd01f64218c5880f300c4276407581de035a031c801056d01662a28fe880a7020481482371a7100fe348863f02ad00e63a68e1c8057181c335818b00563be2018cbc9005f0014148402b8cd206b2014cbfd1222319a00dc5cb0cca01d2005c6690321001601480ad001615b40578ecf000a006c0158031007200fc8a59127005e170c6158c9b196e01fc5cd403f807200a400280ad005600745d2800b0ada02bc1138f4908fe0d2c5518063169500e6014800b1d9e001401c802f0ec6452c00d80ad005600c400e8ba50ada1fc405782271e92014c1a3838f0926016401f90d880b301f471b817711da1eec196892910ae07146258e93188d00fe3f090c320f230743fd81a102b500e623f8005015a00a4005802b003a2e942b687f1015e3d240c981bd05e500c6655801d174a15b40578ecf1e92097c0178b83171a307c6248443074500be113834b005d002e0028029015a11fc0058ffb0cde089436a802b006200e45198f49015e2d2c09e8c2a807300c4014800b1ff600ac002822500ba02b4057801b02fa0d1c2498039141e287442b8a16807300a424980051e9202b423f80c700722c7c0e68b308073076c13381f7182a3c046084031803632ac01580050052002c0568ffb015e3d2400d847f167e05e460f400b800a00a47a4801b0d7a00c4303897712a6199c35784e7005600745d28327106e19243ff8079023e034c01c85ed224216cc2d6905102be033435090f10926002a01cc0d30c0e17ec2b786a102c61f6401f8393040e1fba018c00500523d24056801b08fe02bc015801d03262e9401880590072448403182f313ca2a041b08a6880c70524131405983261fc486c8a47041a2d2a01cc1db007209b433d8aa280730524127403184be32aa015cbc9005302b4002802b0036) (ReplayFast.packedGroup 6 0x7a4015c7ff0f520b8c0f6402588ee009423c82e321561b043d4861f00561d2c3a481c9059d00ae23c84772156046c74c83b70132069c29840298d821d0c3ae864d0125005e23b8017004b009438283bc802f11e4171847721561b0438487a9076e07a404c40118cd6007436080110d66005c01482cb1efa0b42014c66b0c0e3adc04f8743038e166200bc0970b260b4456487d103d1002600b800900722af44fc8029044a087c52b8b03009600ac5b3404b800a3e82015c2a51712012c5cf83090055012e20f8b79161208ea01cc009002e2af44fc8b77039e0014112821f14ae2c0c01c8fa116cd00e61528361171200ae5848b8c8053073c004c009000a012c7d08017043e01e401480a3002e01e40048225043e00140258fa1005203cc050802b00da20f407d4029843e08940028ba5032a40a401c868f103a13ac104863f03361b341b4839b0832170c4528053005227c458a8b31169601b40ee892b110a222c47188bb10fa3bbc0968341066e119a014c6cd0b8600142758369005228cc02b844d0ea641a472280b1015d00a60ed806d01f61134332892b1cde2214445848b1d5e21f4793812f0051015e50e84bd1419014e4f38a89148e29ac5518753097a03a40ad82571af1012e02580170012087c112800500f23e84029805700da01c45948b1516960de43a9819f086a09ac495810b056501c602b806d03b603ec226812301fe03f202bca33019e28744f88a17141a1fec0ee841680a700240028fa10096005c10f822500f22a2452389e714d603fc1ab8b09014a2a4a025c35d002e002410f822500f2012c07980a3014200ac029883d18a9014e03682ab0e6a301a025c74d0096014c5948a1717da01b40464053886a014c5068c07162a01b4332875303b64464737807301c23002029c43504d6058c4f88b4b1dde01b40858bc480972a8c5418a4702da29aa004c017001208ac02580530535012e03c8017001208ac02b8aa118a228bc662806d178a222c17c88bb12e63144662804b086a01b414d83790ea63bbc15a8eed04d6090c3ed82450702068c61487d702c1012e1ae8c0504d63bba004c29b0d82005c10b8079052e029c18d8805174a06540d488550012068c34b800b020209143388c9918ea04ec66280710eae012c10240a7814e02ac0d1835d001631d466281b3169102ae0538245015603a485b84c3113e228437088d911ba0d24662879316aa002a03cc285002e041402a8005044a087c7d08079174a00e45718a410d1e18fc0cd86cd0b8627b403680ef159a2aa425e81df13f6080203cc055000a3e8400b821f044a04143a68ae3148203c403c4105892606547d080550e9a089410f8a4100f22b3c555816d15bd01e656e8acd1552130c03c40fb811a301a015c06d18122d340158cca811b06740748bb7113e228436d887d011a072c78240cf889a10d450a4079886a04fa035c171033244a2025cb49097a301201ccba510461a6c34b9029100a1b0484582371f721d2c08080670f561b2c2dd4017809601ac01c80790496033c276803101f607bc0028fc900160a740f1806d1992005c5a440cf80f213b4002805c81631d040c64017899203a468980171ac101e60358079063502867a38a328057076c074844d005501ce05080730ec6349a035c10500960a6c12580cf00aa002c7f484f100d60e0405840cf8072092c02a800b019e2d24550811d1989033e0058b2514fe284c6278c3503b6048c067811680bb017457c40d18bca054a02ec84315f9012e02584f08073041414d805d01a205cc125803916062af4005899513261b64435403982e6092c02a800b007226a44d38b25189e1b64629403984960154005817300722d1c4e789cd0db20a6a01cc24b00aa033c21b800b0536032c122826b007105ce1258173009605fc5cb800b157905ce082817282ff00142794173819e092c0b98055001633120b9c05503b6091405387fb060505b621b816384d6130c70e415b9ae2359c1498d648287124c412800e82772d2403e8aaa826f331463a8f5518a1048e0ce892b08ea080208ec19f145e408463a41198f86221208bc117164a12f45f441178972048a06dc19f02de183c06d8297026e221c17e88d103e2031c63a839d07d20f9c65487db04fa164c4848c98821722ec44540ff897a12e45f640fd943a2cc461c8bf503b6130c1478ba1113e1b6c37080fd02863bd4316841681fb2a1c46e8a6481e327b45208adf155606844bd40ef959e27b4520811d1555037e63a8cc918a230a425d8aa081b731d42428c28819731d460284b718a102c663a8c051b76314204ec92d08ea2eda015c6651cdd00860758286803f1ea468a4017a226042a007c021002e003c00f8098802300ac008809c8157045c5a440a781e23142051c255169500ae84882a080231acc4598f711f060b8400880df00b21ca4015409d8cd61acc459809d0c4e062452e902700b1027604e8517009200aa04ec0df00b21cac0154099a1564092049c7410c3d00ae189831d05c61e1a005c13d022e002c0658099012600ac04e80a71eaa03c204ec0cb03ba02646558c551856396c242889d05fa259c1a390371465024e424809d00fa062c00580cb013232ac62a84b90342065c64d809314660d1c06481a3180d027600580cb013200ae0788e5b1d5e25144248cab0652))) (q (q (ReplayFast.packedGroup 6 0x41a053c44b03690296038884d009501060208071801201c45118c5f02ba0072038c033011e01c4166801d801200746454071832a025c038809d801207aa04bc009151d024e0048aec80e30024038825b18862fe479f888b10fa02a40a2408f8012317a025c00d15f500ce019800918f9004e00486670d5e254c11480130532012a046c009015d001e0b88006811700241754087801202aa025c6670d5e25dc4a9804b02aa00aa03fc19f0f1d007e5aa801f00e101660048290805f00bc02c402b805e00aa03cc02f0dcd01c6017903a80d300bc28a405d805e33f2029c02f1c2d01360178d2880971b340a586d0807709cc01d804a805f0024017401f8eee007a025c15715d900b634d906e803b04f457640198f46043a00bc2ef16a23ce2002cc1b15da07ac00b897719121fc48098177009a041c002848518be007451185d31b5a064c0c78019059a011c0868d7c803b2bb460d8005090a317c0f5801712ee322400e8c811f5a0bd45478331008d00765768c1b03d6005c4bb8c8911da24a40e2804d020e05dc80987f10b8e023c6d680a5029e064a002c1eb002e25dc644804d020e2bb460d817720261fc40028e4d1b56064c2e98a231f5a171c640401783d6007457680050d7a005c02685f10bd617b46448a23190231f40af86af0cce01a40638751005a354a00bc1eb003a306c083801719121fc4809805303d62bb447689291d5e3a340bb85c30096011c0ed805d144608fc76c87931a3e0684621405d8bee17e464088db18f9012e33788ed125207142e18005059a317c242885719fe310c7f08d1f045a148c3c989711901005e0f586af002e1f9c0f5804b18be306c0238f550636310a025c01700960174083401780d2306c5768a8f02de1994222807106ce011c5ec8017047a17ac0834017888a19940b78bd9002e08f407582be80e3306c5768a8f02de00146218f730182317c373804717b208f44b68de080d325dc60d8aed000a121462f804b020e0174547819518863dcc373804703f2130c04e8bf880bb2bb416680470416288c0188c810be631f401090d6809b01341754053829a2a3a026c65718361f84576804b1f1e317a025cc1b15da07ac0258c89032a0534547866f059a3de4793914b0171012e0ca86af15da001402589770be217ac15780b880970c3c053809c8063172405f400f8fb60262003c0c70d5a038c79584ff02e9000e01890ab011602741d88b5506e2001c001808d0296002468a863d0d9a0a42001cd15001200c44128093045e08a45aa8031104a024c004808b01421924326809d076242ac1b880070f361e943c9825b00f6091c18f800f00a617ec3b1857100d201e41b4805d001a01fc001804d00950176018826f018617ec2b8876300ba000c5bd807080070f0c7068e251c92000c385405d8b8601c402e89f5086e284202ec12720ce017461f40538cde00c423c81791612014c7488187031602cc137810321ed01c62e18a2115d6320c59a8c4116fe39640d080eb10ee3ae406881d280bb10dc09380bb1879003e01890ab104a003c0bc8077010e025c02e80711c9e031205fc6ad018e0444072816b122e050205dc02116f902e6006804718862fe46408361144502c684b90ad144502be6218439151d026e04d827b17f102ae5c0800d1579029e3ff8a5d02c900862e6802080b7159c358805a814b052457840a39902176463e40a18d9a2674369409b801a084c567405f80122f4c5c0405b80b606fc04d405b80b6017a030c0611edd027e0ca8ade810302041a3409d9ea60d1a03ec07d068d01e603c834680b301641a3400f801e0d1a04cc11f068d025e07a834680d301a41a3409381b20d1a048ce0f068d017602e834680a7014c1a3408da13a0d1a045ca3b068d021e33c8346810b035c1a3408385ca0d1a015c2a1068d009e1f08026804b00ac0124081805604d203ec02b01a901e6015817c80e700ac7c3401f8056007a038c02b011501a601580ba80cf00ac05c405d80560b1a02bc02b010d0156015809080a700ac04240278056009a026c28f156e1d54577404b956e2aea01fc009007326dc006898a80573744004c009068d00a63588a48804b085407b40118fd60202005c62f017d0026008800505360044018831b0022124c018800500120e3c012821b1eb60ee4014800b13a630a46288c75198a215c09280af007e032a014c00904363d6c1dc838f131a2b7c5718ad715f6049425b8acf1a6a00fc520814d015d0096008803109260014004838f004a2d2457c8c2918a231d40c1880915410096008849300160044002805480233e34004c0091cc2004200bc16f0cca111404e4011802e0a6c18d80090716009400881d50052002c02e402981be2be2008c00907160754012828f005201540088c51198a31d4550885705ae036c0574025853600241c581d5004a13c2014cad7002230a2012c217004a00445a481371851009656f8afb15ae2aac7aa8ae2802f00240028f928023007436080090716002c03e813d0926438c0a18607045619ac00882dd1ea63ffc7b881ed009a079c7f686f10ffe06240e380990c3e193c01c83b500d1004633590ab0c0e0074360801104a6094400b8029004a1a440f38fed0132020c0d382cf00ce00ac32740178cd6181c01c80170eb6009201cd0ab0d821a440f38fed0132) (ReplayFast.packedGroup 6 0x1e0018039008e009c0068001006a3eb404b819d0066027400283150012065431f806f011e00a40568d3d00c2423400d80868007000401a866d062a000401a9103000200d40a78027001a01a40238001006a027400280970006001c05682a300c2002c03790690482023404880868017009c0068001006a00240024007804e00340008035000a00240128f428007009c0068069004e003404b8047000200d40028b6300123d0c3478025064e02b440282a300f2018425c8003011d00060038b09004e003403480c7014e001c336800f0002011c00580790342076c08a8eb90bbe02b43d285ed0a5616fc75580e7221215840ff8d57113a228448c887d0afe1ed40954007801e009c006800b00f2000402381db022a02740198021015a00440348f79011e396c00382d28023003c013800d0002002c03c8047013a00cc01080ad0f4a1d442f286610d6200642f58ba70c7619242918d15011e044c3028d0504920b02007c027001a002c03c8001008e045404e800f0066008405c80ad0d6217ac02a400f804e002c0008115161202e2005c0270016003c008800d00c208d40094011801e00040238027001a002c03080e903b6045400280ad0bda004404b807f176e2554162889d00d201bc17e8e468023003403088e5011e0324009400f8002011c013800d001601840028033054a025c472808f019201d40348e5f0159002e000800b001e3e2c056400f8066009c0068047022a02742d080eb008202fa005c805004e00340008047022a001401f800f015a002c35889550be601fc0d482ed1dc606e403183ab04fe01f4040400f8f4a00b4841400b804e0034034800f00f6023a000c09d004e0034002803f007214d400880790046023c0ee8067012e1994000841b1bca02b404385d306f201b43a9844d0096029c03480c70ac604bc43c887b05fa246449e88b90db607cc839857f056a070c1f2800a800300e4013800d0002004e58480688003009c0068061000a004403c8023011e201401c866d0bbe08d4056804d0bda1a5400080171cf1004601c8115004e1024008821913322f74009801500390046013800d012e067c204809d011a00e43368115007e2c2403480c7002201bc3028e53038200dc442867d03ba13f404a808f0a46191c0a2801f055e1b2488485551209004601c8b090d5e0abc013800d012e067c204809d011a00e408a8005007e023c0ee8b0900d2070416086af12ee41d4056823500c2004402b4013881200e43368027001a001401f8219034a06bc1b68045010e026c032808900260182013c051012500965b185f9161219b4024400f822a22c4088803102d6003a00ad0df0076061c0c0803f004a005403982a9034a086405a401d801a007410c81a5007a02940e887790fc602740138131016e003400e8219034a0db4043866d0142031c66c828b1a7609ac01580611a8204242e480ac8057154c3a98d42804f06ac013400f8162003401a81fd001e027c05d85dd1e0e194c4a281671d5e025c72d8671064201e2007c45b016200ec0ee802b010e0214059800f1f4d00ae04e80c703ba00340358097018e077400680c90bbe0de4030804300e214ac2f6808b0f4a16e42df869501ce37dc83084b9016d001e01a845b007a031c01d800d0066028c029805b00ba00ac05880070192034c043805f00ee02643ed8bb30efa0334017402b806a116c01e803b00660034029805b00ba031c33386af05322064296809d005603243a8806100be0d9405487631a1101760ee800d02d6230c071889300de1b6c0c582df0165014e01c808a80030004680845f00b9005e00b8083172900d601a80c0802709ac02940098d5e2d8c0094007812601a40038096800b002400240b9801202e204dc009013503060048a228147002405140bf8012037205dc009051900f6004803c816f00240a340b38012080a058c00902a102be0048260815b002408340478012011a055c009139102a6004829e814f002411e40a5801209da01dc009007502860048fb6813f0024117408980120e5a03fc009045101e60048c4280e30024642406f80123222034c009190101860048bf880b7002459b405580120282003c5d9000d013e0048a8f19123f6c642404d900a06c455f4049809239f2014c5f10d62159c01489590c7616ec0738133176e165c0bd889c8093012409c9008809319b429580890aae013c024850b0a222b4c3468eab0f163ea4107806880972c2401c404381ca23aa020c97911d2021a01cc00900a22bb4004805100b200cc647804d144600e420d8043020e2a3c056890d122a071417c8f3f188634e481480e71ccd00e60048051006601640268a230bca323c3308751008207740588bf90072086454780b700de041c02a85eb00b6012a02ac00900de08f464080c702b204bc644887910f60bf445181f320ca152201cc00900a22fe40198059009a02c45118c8f0ea2001401c86c12266254c62182c100e2041c0148c8102b22724547866f034a1f9c48590df02d21a2c02a8061010e1d8c090407180121e5c0768129061632045ee8a8e809b0024647821d200235ac07c8953020e32045fc82c10f2e04a2025c04d1a5611745a74041814a0104038804b001a00cc57c815d13da027c004800d059a290403c839b00fe2214445882d1226029c567841b015a)) (q (ReplayFast.packedGroup 2 0x9c00680030066001c03485d70072011c04e8661000200d403780ab0016025c8a580ad015e1ecc094400b801a01bc0db86a3017a013c04689291f16065475780611222023a003c0030072009c0068001006a00cc04e8005000e01e43fd8047004e00347d68097033a1984004806f0c0a00a472981190159) (ReplayFast.packedGroup 0 0x11601640018039000200d4013800d000a001c1058008800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29030 : (runProg 6 (evenMask 217) (s29030,get4 s29030 0) p29030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  intro h16 h22 h56 h62 h64 h78 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3041 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R (R Z4810 u22 22) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1355 u92 92),(R (R Z5570 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2101 u120 120),(R Z7424 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z173,Z3412,Z173,Z173⟩,⟨Z980,(R Z4999 u124 124),Z980,Z980⟩,⟨Z1520,(R (R Z5766 u62 62) u126 126),Z1520,Z1520⟩,(R u45 Z2308 45)⟩,⟨⟨Z341,Z3620,Z341,Z341⟩,⟨Z1133,Z5198,Z1133,Z1133⟩,⟨Z1754,(R Z6606 u95 95),Z1754,Z1754⟩,(R u113 Z2516 113)⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨Z1229,(R (R Z5380 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1969,(R (R Z7178 u16 16) u92 92),Z1969,Z1969⟩,(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3143 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,(R Z4865 u124 124),Z820,Z820⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z5636 u62 62) u126 126),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2202,(R Z7531 u95 95),Z2202,Z2202⟩⟩,⟨⟨Z192,Z3464,Z192,Z192⟩,⟨Z998,(R (R Z5049 u62 62) u126 126),Z998,Z998⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5821 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u109 Z2328 109)⟩,⟨⟨Z365,Z3682,Z365,Z365⟩,⟨Z1149,Z5247,Z1149,Z1149⟩,⟨Z1782,(R Z6839 u92 92),Z1782,Z1782⟩,(R u113 Z2549 113)⟩,⟨⟨(R u43 Z531 43),(R Z4458 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1275,(R Z5418 u22 22),Z1275,Z1275⟩,⟨Z1996,(R Z7248 u92 92),Z1996,Z1996⟩,Z2831⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3271 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1427,(R Z5669 u124 124),Z1427,Z1427⟩,⟨(R u107 Z2232 107),(R (R Z7733 u92 92) u95 95),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z244,Z3521,Z244,Z244⟩,⟨Z1025,(R (R Z5089 u22 22) u78 78),Z1025,Z1025⟩,⟨Z1588,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1588,Z1588⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨Z388,Z3735,Z388,Z388⟩,⟨Z1165,(R (R Z5296 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1856,(R Z6926 u16 16),Z1856,Z1856⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z588 u16 16),Z4628,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1306,(R (R Z5470 u22 22) u124 124),Z1306,Z1306⟩,⟨Z2048,(R Z7320 u16 16),Z2048,Z2048⟩,(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,(R (R (R Z4964 u22 22) u62 62) u126 126),Z931,Z931⟩,⟨Z1471,Z5716,Z1471,Z1471⟩,(R u43 Z2250 43)⟩,⟨⟨(R Z297 u78 78),Z3585,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1076,(R (R Z5145 u78 78) u124 124),Z1076,Z1076⟩,⟨(R u64 Z1640 64),(R Z6242 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u49 Z2495 49)⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u95 95),Z5329,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1890,(R (R Z7060 u16 16) u95 95),Z1890,Z1890⟩,(R Z2677 u120 120)⟩,⟨⟨(R u109 Z657 109),Z4741,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1325,Z5511,Z1325,Z1325⟩,⟨(R u56 Z2066 56),(R (R Z7353 u16 16) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3047 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z755,Z4817,Z755,Z755⟩,⟨Z1360,(R (R Z5586 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z180,Z3434,Z180,Z180⟩,⟨Z985,(R (R Z5010 u62 62) u126 126),Z985,Z985⟩,⟨(R Z1540 u22 22),(R (R Z5777 u62 62) u126 126),(R Z1540 u22 22),(R Z1540 u22 22)⟩,(R u109 Z2313 109)⟩,⟨⟨Z346,Z3639,Z346,Z346⟩,⟨Z1137,(R Z5212 u22 22),Z1137,Z1137⟩,⟨Z1769,Z6726,Z1769,Z1769⟩,(R u113 Z2521 113)⟩,⟨⟨Z500,(R Z4143 u78 78),Z500,Z500⟩,⟨Z1235,(R (R Z5388 u62 62) u126 126),Z1235,Z1235⟩,⟨Z1981,(R Z7186 u16 16),Z1981,Z1981⟩,(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨⟨Z35,(R u109 Z3151 109),Z35,Z35⟩,⟨(R Z824 u78 78),(R (R Z4881 u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1414,(R (R Z5645 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2206,(R Z7633 u92 92),Z2206,Z2206⟩⟩,⟨⟨(R u1 Z199 1),Z3489,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1004,(R (R Z5070 u78 78) u124 124),Z1004,Z1004⟩,⟨Z1576,(R (R Z5830 u62 62) u126 126),Z1576,Z1576⟩,(R u45 Z2334 45)⟩,⟨⟨(R Z374 u16 16),Z3707,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1153,(R (R Z5256 u62 62) u126 126),Z1153,Z1153⟩,⟨(R u43 Z1793 43),Z6850,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u107 Z548 107),Z4496,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1281,(R Z5424 u22 22),Z1281,Z1281⟩,⟨Z2020,(R Z7257 u95 95),Z2020,Z2020⟩,(R Z2835 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u56 Z3281 56) 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u22 22),Z4938,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1431,(R (R Z5685 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u107 Z2238 107),(R Z7759 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z268 u22 22),Z3546,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1036 u92 92),(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1592,(R (R Z5868 u62 62) u126 126),Z1592,Z1592⟩,Z2476⟩,⟨⟨Z393,Z3760,Z393,Z393⟩,⟨Z1173,(R (R Z5305 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1863,(R Z6992 u92 92),Z1863,Z1863⟩,(R u113 Z2613 113)⟩,⟨⟨Z596,(R (R Z4668 u62 62) u126 126),Z596,Z596⟩,⟨Z1310,(R (R (R Z5479 u22 22) u62 62) u126 126),Z1310,Z1310⟩,⟨Z2053,(R (R Z7324 u16 16) u95 95),Z2053,Z2053⟩,(R u56 Z2859 56)⟩⟩,⟨⟨⟨Z139,Z3357,Z139,Z139⟩,⟨Z936,(R Z4976 u124 124),Z936,Z936⟩,⟨Z1497,(R Z5735 u124 124),Z1497,Z1497⟩,(R u107 Z2270 107)⟩,⟨⟨Z308,Z3598,Z308,Z308⟩,⟨Z1090,(R Z5151 u78 78),Z1090,Z1090⟩,⟨(R (R Z1672 u92 92) u95 95),Z6406,(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,(R u49 Z2500 49)⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1201,Z5339,Z1201,Z1201⟩,⟨(R u109 Z1924 109),Z7113,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u109 Z664 109),(R Z4758 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1330,Z5527,Z1330,Z1330⟩,⟨Z2076,(R (R Z7357 u16 16) u92 92),Z2076,Z2076⟩,(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3063 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z775 u95 95),Z4839,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1365,(R (R Z5596 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2172,(R Z7453 u95 95),Z2172,Z2172⟩⟩,⟨⟨Z184,Z3452,Z184,Z184⟩,⟨Z990,Z5023,Z990,Z990⟩,⟨Z1546,(R (R Z5788 u62 62) u126 126),Z1546,Z1546⟩,(R u109 Z2317 109)⟩,⟨⟨Z350,Z3654,Z350,Z350⟩,⟨Z1141,Z5230,Z1141,Z1141⟩,⟨Z1773,Z6758,Z1773,Z1773⟩,(R u49 Z2525 49)⟩,⟨⟨(R Z507 u78 78),(R (R Z4248 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1244,(R Z5405 u124 124),Z1244,Z1244⟩,⟨Z1988,Z7196,Z1988,Z1988⟩,(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z829 u78 78),Z4897,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1419,Z5653,Z1419,Z1419⟩,⟨(R u43 Z2216 43),(R Z7647 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,(R Z5076 u78 78),Z1009,Z1009⟩,⟨Z1580,(R Z5840 u124 124),Z1580,Z1580⟩,(R u109 Z2357 109)⟩,⟨⟨Z380,Z3713,Z380,Z380⟩,⟨Z1157,(R (R Z5266 u62 62) u126 126),Z1157,Z1157⟩,⟨(R u107 Z1828 107),Z6869,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u107 Z557 107),(R (R Z4547 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1287,(R Z5435 u22 22),Z1287,Z1287⟩,⟨Z2029,(R (R Z7297 u16 16) u92 92),Z2029,Z2029⟩,(R u56 Z2841 56)⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z921,Z4944,Z921,Z921⟩,⟨Z1435,(R (R Z5700 u62 62) u126 126),Z1435,Z1435⟩,Z2242⟩,⟨⟨(R Z273 u22 22),Z3564,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1041 u92 92),(R Z5115 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1625,Z6005,Z1625,Z1625⟩,(R Z2484 u128 128)⟩,⟨⟨Z397,Z3765,Z397,Z397⟩,⟨Z1180,(R Z5314 u22 22),Z1180,Z1180⟩,⟨Z1879,(R Z6997 u92 92),Z1879,Z1879⟩,(R u56 Z2645 56)⟩,⟨⟨Z613,(R (R Z4702 u62 62) u126 126),Z613,Z613⟩,⟨Z1317,(R (R (R Z5492 u22 22) u62 62) u126 126),Z1317,Z1317⟩,⟨Z2058,(R (R Z7335 u16 16) u95 95),Z2058,Z2058⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨Z160,Z3376,Z160,Z160⟩,⟨Z959,Z4982,Z959,Z959⟩,⟨Z1510,(R (R Z5741 u62 62) u126 126),Z1510,Z1510⟩,(R u107 Z2277 107)⟩,⟨⟨Z321,Z3608,Z321,Z321⟩,⟨Z1122,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1122,Z1122⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),Z6422,(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,(R u113 Z2508 113)⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1209,(R (R Z5350 u62 62) u126 126),Z1209,Z1209⟩,⟨Z1943,(R (R Z7129 u92 92) u95 95),Z1943,Z1943⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z692 u16 16),(R (R Z4782 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨Z2084,(R (R Z7373 u16 16) u95 95),Z2084,Z2084⟩,(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3071 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4849,Z810,Z810⟩,⟨Z1400,(R Z5614 u124 124),Z1400,Z1400⟩,⟨Z2178,Z7507,Z2178,Z2178⟩⟩,⟨⟨Z188,Z3458,Z188,Z188⟩,⟨Z994,Z5042,Z994,Z994⟩,⟨(R Z1566 u78 78),(R (R Z5809 u62 62) u126 126),(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u109 Z2324 109)⟩,⟨⟨Z356,Z3672,Z356,Z356⟩,⟨Z1145,Z5239,Z1145,Z1145⟩,⟨Z1778,Z6800,Z1778,Z1778⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z511 u78 78),(R Z4332 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1253 u120 120),Z5411,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1992,(R Z7228 u92 92),Z1992,Z1992⟩,Z2827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3262 u95 95) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1423,(R (R Z5661 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2226 107),(R Z7688 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3510,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1018,(R Z5082 u78 78),Z1018,Z1018⟩,⟨Z1584,(R Z5851 u124 124),Z1584,Z1584⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨Z384,Z3719,Z384,Z384⟩,⟨Z1161,Z5276,Z1161,Z1161⟩,⟨Z1849,(R Z6891 u92 92),Z1849,Z1849⟩,(R u49 Z2579 49)⟩,⟨⟨Z573,(R (R Z4583 u62 62) u126 126),Z573,Z573⟩,⟨Z1301,(R (R Z5451 u22 22) u124 124),Z1301,Z1301⟩,⟨Z2043,(R (R Z7310 u16 16) u92 92),Z2043,Z2043⟩,(R u56 Z2847 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3321,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,(R Z4953 u22 22),Z926,Z926⟩,⟨Z1439,(R (R Z5707 u62 62) u126 126),Z1439,Z1439⟩,(R u43 Z2246 43)⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨(R Z1067 u22 22),(R Z5126 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u64 Z1632 64),(R Z6038 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u49 Z2491 49)⟩,⟨⟨Z402,Z3800,Z402,Z402⟩,⟨Z1187,(R Z5319 u22 22),Z1187,Z1187⟩,⟨Z1886,Z7041,Z1886,Z1886⟩,Z2652⟩,⟨⟨(R Z617 u92 92),(R (R Z4732 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1321,(R (R (R Z5501 u22 22) u62 62) u126 126),Z1321,Z1321⟩,⟨Z2062,(R Z7344 u16 16),Z2062,Z2062⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨Z165,Z3393,Z165,Z165⟩,⟨Z968,(R (R Z4989 u62 62) u126 126),Z968,Z968⟩,⟨(R Z1516 u95 95),(R (R Z5752 u62 62) u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,(R u45 Z2300 45)⟩,⟨⟨Z334,Z3614,Z334,Z334⟩,⟨Z1126,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6438,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2512 113)⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨(R u56 Z1220 56),(R (R Z5371 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1964,(R Z7147 u95 95),Z1964,Z1964⟩,(R u113 Z2726 113)⟩,⟨⟨Z696,(R (R Z4797 u62 62) u126 126),Z696,Z696⟩,⟨Z1351,(R (R Z5549 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2093,Z7399,Z2093,Z2093⟩,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3042 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),(R (R (R Z4811 u22 22) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1356 u92 92),(R (R Z5575 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2102,Z7429,Z2102,Z2102⟩⟩,⟨⟨Z175,Z3417,Z175,Z175⟩,⟨Z982,(R (R Z5000 u62 62) u126 126),Z982,Z982⟩,⟨Z1522,(R Z5771 u124 124),Z1522,Z1522⟩,(R u45 Z2309 45)⟩,⟨⟨Z342,Z3632,Z342,Z342⟩,⟨Z1134,(R (R Z5206 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1755,(R Z6609 u95 95),Z1755,Z1755⟩,(R u113 Z2517 113)⟩,⟨⟨Z489,(R Z4110 u124 124),Z489,Z489⟩,⟨Z1230,Z5382,Z1230,Z1230⟩,⟨Z1970,(R Z7181 u16 16),Z1970,Z1970⟩,Z2770⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3145 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,(R (R Z4866 u62 62) u126 126),Z821,Z821⟩,⟨(R Z1410 u92 92),(R Z5640 u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2203,Z7547,Z2203,Z2203⟩⟩,⟨⟨Z193,Z3465,Z193,Z193⟩,⟨Z1000,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1000,Z1000⟩,⟨Z1573,(R Z5825 u124 124),Z1573,Z1573⟩,Z2329⟩,⟨⟨Z366,Z3683,Z366,Z366⟩,⟨Z1150,Z5248,Z1150,Z1150⟩,⟨Z1784,(R (R Z6840 u92 92) u95 95),Z1784,Z1784⟩,(R u113 Z2550 113)⟩,⟨⟨(R u107 Z542 107),(R Z4460 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1276,(R Z5419 u22 22),Z1276,Z1276⟩,⟨Z2006,(R (R Z7249 u92 92) u95 95),Z2006,Z2006⟩,Z2832⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u56 Z3272 56) 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z4929,Z883,Z883⟩,⟨Z1428,(R (R Z5670 u62 62) u126 126),Z1428,Z1428⟩,⟨(R u107 Z2233 107),(R Z7739 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z247,Z3522,Z247,Z247⟩,⟨Z1027,(R (R Z5090 u22 22) u78 78),Z1027,Z1027⟩,⟨Z1589,(R (R Z5862 u62 62) u126 126),Z1589,Z1589⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z389,Z3756,Z389,Z389⟩,⟨Z1166,(R Z5300 u124 124),Z1166,Z1166⟩,⟨Z1858,(R Z6927 u16 16),Z1858,Z1858⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z590 u16 16),(R (R Z4644 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1307,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1307,Z1307⟩,⟨Z2049,(R Z7321 u16 16),Z2049,Z2049⟩,(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,Z4967,Z932,Z932⟩,⟨Z1477,(R (R Z5723 u62 62) u126 126),Z1477,Z1477⟩,(R u43 Z2251 43)⟩,⟨⟨(R Z298 u78 78),Z3589,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1077,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1077,Z1077⟩,⟨(R u64 Z1643 64),Z6298,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1197,Z5330,Z1197,Z1197⟩,⟨(R u45 Z1892 45),(R Z7065 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u109 Z659 109),Z4743,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1326,(R Z5518 u124 124),Z1326,Z1326⟩,⟨Z2067,(R (R (R Z7354 u16 16) u92 92) u95 95),Z2067,Z2067⟩,(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3053 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z772,(R Z4823 u124 124),Z772,Z772⟩,⟨Z1361,Z5588,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7444 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z181,Z3436,Z181,Z181⟩,⟨Z986,Z5015,Z986,Z986⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R Z5781 u62 62) u126 126),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,(R u109 Z2314 109)⟩,⟨⟨Z347,Z3641,Z347,Z347⟩,⟨Z1138,(R (R Z5219 u22 22) u124 124),Z1138,Z1138⟩,⟨Z1770,Z6742,Z1770,Z1770⟩,Z2522⟩,⟨⟨Z501,(R (R (R Z4182 u62 62) u78 78) u126 126),Z501,Z501⟩,⟨Z1238,Z5391,Z1238,Z1238⟩,⟨Z1982,Z7191,Z1982,Z1982⟩,(R Z2783 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3153 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z825 u78 78),(R (R Z4887 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1416,(R (R (R Z5650 u62 62) u124 124) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2212 43),Z7641,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3491,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨Z1577,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1577,Z1577⟩,(R u45 Z2336 45)⟩,⟨⟨(R Z377 u16 16),Z3708,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,Z5257,Z1154,Z1154⟩,⟨(R u107 Z1815 107),(R Z6857 u95 95),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u107 Z551 107),(R (R Z4508 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1283,(R (R (R Z5429 u22 22) u62 62) u126 126),Z1283,Z1283⟩,⟨Z2021,Z7263,Z2021,Z2021⟩,(R Z2836 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u56 Z3282 56) 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z4939,Z907,Z907⟩,⟨Z1432,(R (R Z5691 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R Z7773 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z269,Z3553,Z269,Z269⟩,⟨(R Z1037 u92 92),(R Z5102 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1594,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1594,Z1594⟩,Z2479⟩,⟨⟨Z394,Z3761,Z394,Z394⟩,⟨Z1175,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1175,Z1175⟩,⟨Z1870,(R Z6994 u92 92),Z1870,Z1870⟩,(R u113 Z2614 113)⟩,⟨⟨Z602,(R (R Z4688 u62 62) u126 126),Z602,Z602⟩,⟨Z1311,(R (R Z5485 u22 22) u124 124),Z1311,Z1311⟩,⟨(R u56 Z2055 56),(R Z7328 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨Z941,(R (R Z4977 u62 62) u126 126),Z941,Z941⟩,⟨Z1498,(R (R Z5736 u62 62) u126 126),Z1498,Z1498⟩,(R u107 Z2272 107)⟩,⟨⟨Z309,Z3601,Z309,Z309⟩,⟨Z1091,(R (R Z5154 u78 78) u124 124),Z1091,Z1091⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R Z6410 u92 92),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,(R u49 Z2505 49)⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1206,Z5343,Z1206,Z1206⟩,⟨(R u109 Z1925 109),Z7116,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z665 u78 78),(R (R Z4765 u78 78) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1338,(R Z5529 u124 124),Z1338,Z1338⟩,⟨Z2077,(R (R Z7360 u16 16) u92 92),Z2077,Z2077⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3065 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z776 u95 95),Z4844,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1371,(R Z5605 u124 124),Z1371,Z1371⟩,⟨Z2175,Z7459,Z2175,Z2175⟩⟩,⟨⟨Z185,Z3454,Z185,Z185⟩,⟨Z991,(R (R Z5027 u62 62) u126 126),Z991,Z991⟩,⟨Z1547,(R (R Z5794 u62 62) u126 126),Z1547,Z1547⟩,(R u109 Z2320 109)⟩,⟨⟨Z351,Z3656,Z351,Z351⟩,⟨Z1142,(R Z5232 u124 124),Z1142,Z1142⟩,⟨Z1774,(R (R Z6771 u16 16) u95 95),Z1774,Z1774⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z508 u78 78),Z4294,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1249 u120 120),(R (R Z5406 u62 62) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1989,Z7200,Z1989,Z1989⟩,Z2787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3258 u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1420,Z5657,Z1420,Z1420⟩,⟨(R u43 Z2223 43),(R Z7650 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1014,(R Z5077 u78 78),Z1014,Z1014⟩,⟨Z1581,(R (R Z5841 u62 62) u126 126),Z1581,Z1581⟩,(R u109 Z2360 109)⟩,⟨⟨Z381,Z3715,Z381,Z381⟩,⟨Z1158,Z5267,Z1158,Z1158⟩,⟨Z1833,Z6870,Z1833,Z1833⟩,(R u113 Z2558 113)⟩,⟨⟨(R u107 Z558 107),(R (R Z4548 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1292,(R Z5442 u22 22),Z1292,Z1292⟩,⟨Z2032,(R (R Z7299 u16 16) u95 95),Z2032,Z2032⟩,(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,Z4946,Z922,Z922⟩,⟨Z1436,Z5701,Z1436,Z1436⟩,(R u43 Z2243 43)⟩,⟨⟨Z276,Z3569,Z276,Z276⟩,⟨(R Z1063 u22 22),(R Z5119 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1626,Z6006,Z1626,Z1626⟩,(R Z2485 u128 128)⟩,⟨⟨Z398,Z3773,Z398,Z398⟩,⟨Z1181,(R Z5315 u22 22),Z1181,Z1181⟩,⟨Z1882,Z7004,Z1882,Z1882⟩,(R u56 Z2646 56)⟩,⟨⟨(R Z614 u92 92),(R (R Z4704 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1318,(R Z5493 u22 22),Z1318,Z1318⟩,⟨(R u56 Z2059 56),(R Z7339 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z960,Z4984,Z960,Z960⟩,⟨(R Z1513 u95 95),(R Z5744 u124 124),(R Z1513 u95 95),(R Z1513 u95 95)⟩,(R Z2294 u124 124)⟩,⟨⟨Z328,Z3609,Z328,Z328⟩,⟨Z1123,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1123,Z1123⟩,⟨(R (R Z1677 u92 92) u128 128),Z6426,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2509 113)⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨(R u56 Z1210 56),Z5353,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1955,(R Z7131 u92 92),Z1955,Z1955⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z693 u16 16),Z4785,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1342,(R Z5539 u124 124),Z1342,Z1342⟩,⟨Z2086,(R Z7383 u16 16),Z2086,Z2086⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3076,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4856 u124 124),Z811,Z811⟩,⟨Z1401,(R (R Z5615 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2197,(R Z7522 u92 92),Z2197,Z2197⟩⟩,⟨⟨Z189,Z3460,Z189,Z189⟩,⟨Z995,(R Z5044 u124 124),Z995,Z995⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u109 Z2325 109)⟩,⟨⟨Z359,Z3675,Z359,Z359⟩,⟨Z1146,Z5241,Z1146,Z1146⟩,⟨Z1779,Z6812,Z1779,Z1779⟩,(R u49 Z2530 49)⟩,⟨⟨Z512,(R Z4338 u22 22),Z512,Z512⟩,⟨Z1254,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1254,Z1254⟩,⟨Z1993,(R Z7238 u92 92),Z1993,Z1993⟩,Z2828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3263 u95 95),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4906 u22 22) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1424,Z5662,Z1424,Z1424⟩,⟨(R u107 Z2228 107),(R (R Z7689 u92 92) u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3512,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1019,(R (R Z5085 u78 78) u124 124),Z1019,Z1019⟩,⟨Z1585,(R (R Z5852 u62 62) u126 126),Z1585,Z1585⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨Z385,Z3721,Z385,Z385⟩,⟨Z1162,(R (R Z5283 u62 62) u126 126),Z1162,Z1162⟩,⟨Z1850,(R Z6918 u16 16),Z1850,Z1850⟩,(R u49 Z2588 49)⟩,⟨⟨Z579,(R (R Z4584 u62 62) u126 126),Z579,Z579⟩,⟨Z1302,(R (R (R Z5452 u22 22) u62 62) u126 126),Z1302,Z1302⟩,⟨Z2044,(R (R Z7312 u16 16) u95 95),Z2044,Z2044⟩,(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R Z4954 u22 22),Z927,Z927⟩,⟨Z1466,Z5708,Z1466,Z1466⟩,(R u43 Z2247 43)⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨Z1068,(R Z5132 u78 78),Z1068,Z1068⟩,⟨(R u64 Z1634 64),Z6050,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u49 Z2492 49)⟩,⟨⟨Z405,Z3810,Z405,Z405⟩,⟨Z1190,(R (R Z5324 u22 22) u124 124),Z1190,Z1190⟩,⟨Z1887,(R Z7045 u95 95),Z1887,Z1887⟩,Z2664⟩,⟨⟨(R u45 Z622 45),(R Z4736 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1322,(R (R (R (R Z5506 u22 22) u62 62) u124 124) u126 126),Z1322,Z1322⟩,⟨(R u56 Z2063 56),(R (R Z7345 u16 16) u95 95),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2946⟩⟩,⟨⟨⟨Z166,Z3394,Z166,Z166⟩,⟨Z970,Z4992,Z970,Z970⟩,⟨Z1517,(R Z5758 u124 124),Z1517,Z1517⟩,(R u45 Z2301 45)⟩,⟨⟨Z335,Z3615,Z335,Z335⟩,⟨Z1128,(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),Z1128,Z1128⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6442,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2513 113)⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨(R u56 Z1221 56),Z5373,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1965,(R Z7148 u95 95),Z1965,Z1965⟩,Z2731⟩,⟨⟨(R Z697 u16 16),(R Z4799 u22 22),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1352,(R (R Z5557 u62 62) u126 126),Z1352,Z1352⟩,⟨(R Z2098 u120 120),(R Z7401 u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3044 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z749 u16 16),(R Z4812 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z5579 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7432,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z176,Z3432,Z176,Z176⟩,⟨Z983,Z5001,Z983,Z983⟩,⟨Z1525,(R (R Z5772 u62 62) u126 126),Z1525,Z1525⟩,(R u45 Z2310 45)⟩,⟨⟨Z343,Z3635,Z343,Z343⟩,⟨Z1135,(R Z5208 u22 22),Z1135,Z1135⟩,⟨Z1756,Z6653,Z1756,Z1756⟩,(R u113 Z2518 113)⟩,⟨⟨Z495,(R (R Z4116 u62 62) u126 126),Z495,Z495⟩,⟨Z1232,Z5384,Z1232,Z1232⟩,⟨Z1975,(R Z7182 u16 16),Z1975,Z1975⟩,Z2779⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3147 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,Z4867,Z822,Z822⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5641 u62 62) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2204,(R Z7592 u92 92),Z2204,Z2204⟩⟩,⟨⟨Z194,Z3467,Z194,Z194⟩,⟨Z1002,(R (R Z5056 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1574,(R (R Z5826 u62 62) u126 126),Z1574,Z1574⟩,(R u45 Z2330 45)⟩,⟨⟨Z369,Z3684,Z369,Z369⟩,⟨Z1151,Z5253,Z1151,Z1151⟩,⟨(R u43 Z1789 43),(R Z6842 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u107 Z545 107),(R (R Z4464 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1278,(R Z5420 u22 22),Z1278,Z1278⟩,⟨Z2017,(R Z7251 u92 92),Z2017,Z2017⟩,Z2833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u56 Z3273 56) 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z904 u22 22),(R Z4934 u124 124),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1429,Z5671,Z1429,Z1429⟩,⟨(R u107 Z2234 107),(R (R Z7743 u92 92) u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z258,Z3540,Z258,Z258⟩,⟨Z1028,(R (R Z5094 u22 22) u78 78),Z1028,Z1028⟩,⟨Z1590,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1590,Z1590⟩,Z2435⟩,⟨⟨Z390,Z3758,Z390,Z390⟩,⟨Z1167,(R (R Z5301 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1859,(R Z6928 u16 16),Z1859,Z1859⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z591 u16 16),Z4648,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1308,(R Z5472 u22 22),Z1308,Z1308⟩,⟨Z2050,(R (R Z7322 u16 16) u92 92),Z2050,Z2050⟩,(R u56 Z2856 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z933,Z4968,Z933,Z933⟩,⟨Z1489,Z5726,Z1489,Z1489⟩,(R u43 Z2252 43)⟩,⟨⟨(R Z299 u78 78),Z3591,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1078,(R Z5148 u78 78),Z1078,Z1078⟩,⟨(R Z1646 u16 16),Z6350,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2497 49)⟩,⟨⟨(R u65 Z440 65),Z3843,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1198 u95 95),Z5331,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 Z1899 45),(R Z7074 u95 95),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u109 Z660 109),(R Z4748 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1327,(R (R Z5519 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u56 Z2068 56),(R (R Z7355 u16 16) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3059 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u95 95),(R (R Z4824 u62 62) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1362,Z5592,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7448 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z182,Z3439,Z182,Z182⟩,⟨Z988,(R Z5018 u124 124),Z988,Z988⟩,⟨(R Z1542 u62 62),Z5782,(R Z1542 u62 62),(R Z1542 u62 62)⟩,(R u109 Z2315 109)⟩,⟨⟨Z348,Z3652,Z348,Z348⟩,⟨Z1139,(R (R (R Z5220 u22 22) u62 62) u126 126),Z1139,Z1139⟩,⟨Z1771,Z6745,Z1771,Z1771⟩,(R u49 Z2523 49)⟩,⟨⟨Z505,(R (R (R Z4184 u62 62) u78 78) u126 126),Z505,Z505⟩,⟨Z1239,(R (R Z5395 u62 62) u126 126),Z1239,Z1239⟩,⟨Z1985,(R Z7192 u92 92),Z1985,Z1985⟩,(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z826 u78 78),(R (R Z4892 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1417,(R Z5651 u124 124),Z1417,Z1417⟩,⟨(R u43 Z2213 43),(R Z7643 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3493,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1006,(R (R Z5073 u22 22) u78 78),Z1006,Z1006⟩,⟨Z1578,(R Z5836 u124 124),Z1578,Z1578⟩,(R u45 Z2338 45)⟩,⟨⟨(R Z378 u16 16),Z3710,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,Z5262,Z1155,Z1155⟩,⟨(R u107 Z1819 107),Z6863,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u107 Z554 107),(R (R Z4545 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1284,(R Z5431 u22 22),Z1284,Z1284⟩,⟨Z2025,Z7281,Z2025,Z2025⟩,(R Z2837 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3283 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u22 22),Z4940,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1433,(R (R Z5696 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2240 107),Z7785,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z270 u22 22),Z3555,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1039 u92 92),(R (R Z5112 u78 78) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1597,Z5903,Z1597,Z1597⟩,(R Z2482 u128 128)⟩,⟨⟨Z395,Z3763,Z395,Z395⟩,⟨Z1177,(R (R Z5312 u62 62) u126 126),Z1177,Z1177⟩,⟨Z1875,(R Z6995 u92 92),Z1875,Z1875⟩,(R u113 Z2616 113)⟩,⟨⟨Z609,(R Z4698 u124 124),Z609,Z609⟩,⟨Z1315,(R (R (R Z5486 u22 22) u62 62) u126 126),Z1315,Z1315⟩,⟨Z2056,(R (R Z7333 u16 16) u92 92),Z2056,Z2056⟩,Z2893⟩⟩,⟨⟨⟨Z158,Z3372,Z158,Z158⟩,⟨Z957,Z4979,Z957,Z957⟩,⟨Z1499,Z5737,Z1499,Z1499⟩,(R u107 Z2273 107)⟩,⟨⟨Z310,Z3602,Z310,Z310⟩,⟨Z1093,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1093,Z1093⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),Z6414,(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,(R u113 Z2506 113)⟩,⟨⟨Z466,Z3859,Z466,Z466⟩,⟨Z1207,Z5346,Z1207,Z1207⟩,⟨(R u109 Z1931 109),(R Z7120 u95 95),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z676,(R (R (R Z4766 u62 62) u78 78) u126 126),Z676,Z676⟩,⟨Z1339,(R (R Z5530 u62 62) u126 126),Z1339,Z1339⟩,⟨Z2080,(R (R Z7362 u16 16) u95 95),Z2080,Z2080⟩,(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3067,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z4846 u124 124),Z808,Z808⟩,⟨Z1383,(R (R Z5606 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2176,(R Z7502 u92 92),Z2176,Z2176⟩⟩,⟨⟨Z186,Z3455,Z186,Z186⟩,⟨Z992,(R (R Z5034 u62 62) u126 126),Z992,Z992⟩,⟨Z1550,(R (R Z5800 u62 62) u126 126),Z1550,Z1550⟩,(R u109 Z2322 109)⟩,⟨⟨Z353,Z3660,Z353,Z353⟩,⟨Z1143,(R (R Z5233 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1775,(R Z6773 u16 16),Z1775,Z1775⟩,(R u49 Z2527 49)⟩,⟨⟨Z509,Z4296,Z509,Z509⟩,⟨(R Z1251 u120 120),(R Z5409 u124 124),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1990,Z7203,Z1990,Z1990⟩,(R u56 Z2795 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3260 u95 95) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4902 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1421,Z5658,Z1421,Z1421⟩,⟨(R u43 Z2224 43),(R Z7652 u95 95),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1015,(R Z5078 u78 78),Z1015,Z1015⟩,⟨Z1582,(R (R Z5845 u62 62) u126 126),Z1582,Z1582⟩,(R (R Z2381 u78 78) u126 126)⟩,⟨⟨Z382,Z3716,Z382,Z382⟩,⟨Z1159,(R Z5274 u124 124),Z1159,Z1159⟩,⟨Z1837,Z6871,Z1837,Z1837⟩,Z2575⟩,⟨⟨Z559,(R (R Z4581 u62 62) u126 126),Z559,Z559⟩,⟨Z1293,(R Z5443 u22 22),Z1293,Z1293⟩,⟨Z2038,(R Z7301 u16 16),Z2038,Z2038⟩,(R u56 Z2844 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z923,(R Z4949 u124 124),Z923,Z923⟩,⟨Z1437,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1437,Z1437⟩,(R u43 Z2244 43)⟩,⟨⟨Z283,Z3572,Z283,Z283⟩,⟨(R Z1064 u22 22),(R (R Z5124 u78 78) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1627,Z6007,Z1627,Z1627⟩,(R Z2486 u128 128)⟩,⟨⟨Z399,Z3794,Z399,Z399⟩,⟨Z1184,(R Z5316 u22 22),Z1184,Z1184⟩,⟨Z1884,Z7017,Z1884,Z1884⟩,(R u56 Z2647 56)⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4722 u62 62) u124 124) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1319,(R (R Z5496 u22 22) u124 124),Z1319,Z1319⟩,⟨Z2060,(R Z7340 u16 16),Z2060,Z2060⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨Z962,Z4985,Z962,Z962⟩,⟨(R Z1514 u95 95),(R (R Z5745 u62 62) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,(R u45 Z2298 45)⟩,⟨⟨Z330,Z3610,Z330,Z330⟩,⟨Z1124,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1124,Z1124⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6430,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2510 113)⟩,⟨⟨Z477,Z3866,Z477,Z477⟩,⟨(R u56 Z1211 56),(R Z5360 u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,(R Z7132 u92 92),Z1956,Z1956⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z694 u16 16),Z4789,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1343,(R (R Z5540 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2088,(R Z7386 u16 16),Z2088,Z2088⟩,(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3105,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,(R (R Z4857 u62 62) u126 126),Z812,Z812⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z5623 u62 62) u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨Z2200,(R (R Z7523 u92 92) u95 95),Z2200,Z2200⟩⟩,⟨⟨Z190,Z3462,Z190,Z190⟩,⟨Z996,(R (R Z5045 u62 62) u126 126),Z996,Z996⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5815 u124 124),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u109 Z2326 109)⟩,⟨⟨Z360,Z3677,Z360,Z360⟩,⟨Z1147,(R Z5244 u124 124),Z1147,Z1147⟩,⟨Z1780,Z6823,Z1780,Z1780⟩,(R u49 Z2531 49)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1255,(R Z5416 u124 124),Z1255,Z1255⟩,⟨Z1994,Z7242,Z1994,Z1994⟩,Z2829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u56 Z3269 56) 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1425,Z5663,Z1425,Z1425⟩,⟨(R u107 Z2229 107),(R Z7695 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1021,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1021,Z1021⟩,⟨Z1586,(R Z5854 u124 124),Z1586,Z1586⟩,(R u109 (R u107 Z2409 107) 109)⟩,⟨⟨Z386,Z3724,Z386,Z386⟩,⟨Z1163,Z5286,Z1163,Z1163⟩,⟨Z1852,(R (R Z6922 u16 16) u92 92),Z1852,Z1852⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z586 u16 16),(R (R Z4616 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1304,(R Z5454 u22 22),Z1304,Z1304⟩,⟨Z2046,(R Z7316 u16 16),Z2046,Z2046⟩,(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z929,(R Z4955 u22 22),Z929,Z929⟩,⟨Z1467,Z5710,Z1467,Z1467⟩,(R u43 Z2248 43)⟩,⟨⟨(R Z294 u78 78),Z3581,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1070,(R (R Z5135 u78 78) u124 124),Z1070,Z1070⟩,⟨Z1636,Z6118,Z1636,Z1636⟩,(R u49 Z2493 49)⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1193,(R (R (R Z5325 u22 22) u62 62) u126 126),Z1193,Z1193⟩,⟨Z1888,(R Z7054 u16 16),Z1888,Z1888⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u45 Z628 45),Z4737,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1323,(R (R (R Z5508 u22 22) u62 62) u126 126),Z1323,Z1323⟩,⟨Z2064,(R Z7347 u16 16),Z2064,Z2064⟩,Z2949⟩⟩,⟨⟨⟨Z167,Z3395,Z167,Z167⟩,⟨Z971,Z4996,Z971,Z971⟩,⟨(R Z1518 u95 95),(R (R Z5759 u62 62) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u45 Z2305 45)⟩,⟨⟨Z336,Z3617,Z336,Z336⟩,⟨Z1131,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1131,Z1131⟩,⟨Z1731,Z6578,Z1731,Z1731⟩,(R u113 Z2514 113)⟩,⟨⟨Z484,(R (R Z4042 u62 62) u126 126),Z484,Z484⟩,⟨(R Z1222 u22 22),Z5375,(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1966,Z7161,Z1966,Z1966⟩,Z2734⟩,⟨⟨Z724,(R Z4800 u22 22),Z724,Z724⟩,⟨Z1353,(R (R Z5564 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2099 u120 120),Z7406,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3045 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z750,Z4814,Z750,Z750⟩,⟨(R Z1359 u92 92),(R (R (R Z5584 u62 62) u124 124) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7434 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z179,Z3433,Z179,Z179⟩,⟨Z984,(R Z5009 u124 124),Z984,Z984⟩,⟨Z1531,Z5773,Z1531,Z1531⟩,(R u45 Z2312 45)⟩,⟨⟨Z344,Z3637,Z344,Z344⟩,⟨Z1136,(R Z5209 u22 22),Z1136,Z1136⟩,⟨Z1768,Z6725,Z1768,Z1768⟩,(R u113 Z2519 113)⟩,⟨⟨Z499,Z4120,Z499,Z499⟩,⟨Z1233,(R Z5387 u124 124),Z1233,Z1233⟩,⟨Z1979,(R Z7183 u16 16),Z1979,Z1979⟩,(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3150 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z823,(R (R Z4874 u62 62) u126 126),Z823,Z823⟩,⟨(R Z1412 u95 95),Z5642,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2205,(R Z7597 u95 95),Z2205,Z2205⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1003,(R Z5063 u78 78),Z1003,Z1003⟩,⟨Z1575,Z5827,Z1575,Z1575⟩,(R u45 Z2333 45)⟩,⟨⟨Z372,Z3688,Z372,Z372⟩,⟨Z1152,(R Z5255 u124 124),Z1152,Z1152⟩,⟨(R u43 Z1792 43),(R Z6843 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u107 Z547 107),Z4494,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1279,(R Z5421 u22 22),Z1279,Z1279⟩,⟨Z2018,(R Z7255 u92 92),Z2018,Z2018⟩,(R Z2834 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3274 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z905 u22 22),(R (R Z4935 u62 62) u126 126),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1430,(R (R Z5678 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2236 107),(R Z7749 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z262,Z3545,Z262,Z262⟩,⟨Z1031,(R (R (R Z5099 u22 22) u78 78) u124 124),Z1031,Z1031⟩,⟨Z1591,(R Z5867 u124 124),Z1591,Z1591⟩,(R Z2457 u16 16)⟩,⟨⟨Z391,Z3759,Z391,Z391⟩,⟨Z1168,(R Z5304 u124 124),Z1168,Z1168⟩,⟨Z1862,(R Z6929 u16 16),Z1862,Z1862⟩,(R u113 Z2605 113)⟩,⟨⟨Z592,(R (R Z4666 u62 62) u126 126),Z592,Z592⟩,⟨Z1309,(R (R Z5478 u22 22) u124 124),Z1309,Z1309⟩,⟨(R u56 Z2052 56),(R Z7323 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,Z4970,Z934,Z934⟩,⟨Z1492,(R (R Z5730 u62 62) u126 126),Z1492,Z1492⟩,(R u107 Z2269 107)⟩,⟨⟨Z300,Z3595,Z300,Z300⟩,⟨Z1089,(R Z5150 u78 78),Z1089,Z1089⟩,⟨Z1665,Z6402,Z1665,Z1665⟩,(R u49 Z2499 49)⟩,⟨⟨(R u65 Z446 65),Z3845,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1199 u95 95),(R (R Z5338 u62 62) u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 Z1918 109),(R Z7087 u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2681⟩,⟨⟨(R u109 Z663 109),(R (R Z4749 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1328,Z5521,Z1328,Z1328⟩,⟨(R u56 Z2069 56),(R (R Z7356 u16 16) u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3061,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u95 95),(R (R Z4836 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1364,(R Z5595 u124 124),Z1364,Z1364⟩,⟨Z2155,(R Z7451 u92 92),Z2155,Z2155⟩⟩,⟨⟨Z183,Z3451,Z183,Z183⟩,⟨Z989,(R (R Z5019 u62 62) u126 126),Z989,Z989⟩,⟨(R (R Z1545 u22 22) u62 62),(R (R (R Z5786 u62 62) u124 124) u126 126),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,(R u109 Z2316 109)⟩,⟨⟨Z349,Z3653,Z349,Z349⟩,⟨Z1140,(R Z5221 u22 22),Z1140,Z1140⟩,⟨Z1772,(R Z6748 u16 16),Z1772,Z1772⟩,(R u49 Z2524 49)⟩,⟨⟨(R Z506 u78 78),(R (R Z4246 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1241,Z5402,Z1241,Z1241⟩,⟨Z1986,Z7193,Z1986,Z1986⟩,(R Z2785 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3220 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z827 u78 78),(R (R Z4896 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1418,(R (R Z5652 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u43 Z2214 43),(R (R Z7644 u92 92) u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1007,(R Z5075 u78 78),Z1007,Z1007⟩,⟨Z1579,(R (R Z5837 u62 62) u126 126),Z1579,Z1579⟩,(R u109 Z2356 109)⟩,⟨⟨(R Z379 u16 16),Z3712,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1156,(R Z5265 u124 124),Z1156,Z1156⟩,⟨(R u107 Z1827 107),Z6867,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u107 Z556 107),(R (R Z4546 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1286,(R Z5433 u22 22),Z1286,Z1286⟩,⟨Z2028,(R Z7295 u16 16),Z2028,Z2028⟩,(R Z2838 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u56 Z3284 56) 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,Z4942,Z920,Z920⟩,⟨Z1434,(R Z5699 u124 124),Z1434,Z1434⟩,(R u107 Z2241 107)⟩,⟨⟨(R Z272 u22 22),Z3557,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1040 u92 92),(R (R (R Z5113 u62 62) u78 78) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1598,Z5978,Z1598,Z1598⟩,Z2483⟩,⟨⟨Z396,Z3764,Z396,Z396⟩,⟨Z1178,(R Z5313 u22 22),Z1178,Z1178⟩,⟨Z1876,(R Z6996 u92 92),Z1876,Z1876⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z612 u92 92),(R Z4700 u124 124),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1316,(R (R Z5491 u22 22) u124 124),Z1316,Z1316⟩,⟨(R u56 Z2057 56),(R Z7334 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨Z159,Z3375,Z159,Z159⟩,⟨Z958,Z4981,Z958,Z958⟩,⟨Z1509,Z5738,Z1509,Z1509⟩,(R u107 Z2275 107)⟩,⟨⟨Z320,Z3606,Z320,Z320⟩,⟨Z1094,(R (R Z5162 u78 78) u124 124),Z1094,Z1094⟩,⟨(R (R Z1675 u95 95) u128 128),(R Z6418 u95 95),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,(R u113 Z2507 113)⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨(R u56 Z1208 56),(R Z5349 u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1939,(R Z7128 u92 92),Z1939,Z1939⟩,(R u113 Z2708 113)⟩,⟨⟨Z688,(R Z4781 u124 124),Z688,Z688⟩,⟨Z1340,Z5532,Z1340,Z1340⟩,⟨Z2082,(R Z7368 u16 16),Z2082,Z2082⟩,(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3070 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z809,(R (R Z4847 u62 62) u126 126),Z809,Z809⟩,⟨Z1385,Z5611,Z1385,Z1385⟩,⟨Z2177,Z7503,Z2177,Z2177⟩⟩,⟨⟨Z187,Z3456,Z187,Z187⟩,⟨Z993,(R (R Z5040 u62 62) u126 126),Z993,Z993⟩,⟨Z1556,(R (R Z5805 u62 62) u126 126),Z1556,Z1556⟩,(R u109 Z2323 109)⟩,⟨⟨Z354,Z3671,Z354,Z354⟩,⟨Z1144,Z5235,Z1144,Z1144⟩,⟨Z1777,Z6787,Z1777,Z1777⟩,(R u49 Z2528 49)⟩,⟨⟨(R Z510 u78 78),(R Z4319 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1252 u120 120),(R (R Z5410 u62 62) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1991,Z7215,Z1991,Z1991⟩,(R u56 Z2797 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3261 u95 95) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4903 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1422,(R Z5660 u124 124),Z1422,Z1422⟩,⟨(R u43 Z2225 43),Z7680,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1016,(R Z5079 u78 78),Z1016,Z1016⟩,⟨Z1583,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1583,Z1583⟩,(R u45 (R u43 Z2383 43) 45)⟩,⟨⟨Z383,Z3718,Z383,Z383⟩,⟨Z1160,(R (R Z5275 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1841,Z6872,Z1841,Z1841⟩,(R u49 Z2576 49)⟩,⟨⟨Z565,(R (R Z4582 u62 62) u126 126),Z565,Z565⟩,⟨Z1299,(R Z5444 u22 22),Z1299,Z1299⟩,⟨Z2041,(R Z7308 u16 16),Z2041,Z2041⟩,(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,(R (R Z4950 u62 62) u126 126),Z924,Z924⟩,⟨Z1438,(R Z5706 u124 124),Z1438,Z1438⟩,(R u43 Z2245 43)⟩,⟨⟨Z285,Z3574,Z285,Z285⟩,⟨(R Z1065 u22 22),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1630,Z6008,Z1630,Z1630⟩,(R u49 Z2490 49)⟩,⟨⟨Z400,Z3797,Z400,Z400⟩,⟨Z1186,(R Z5317 u22 22),Z1186,Z1186⟩,⟨Z1885,Z7024,Z1885,Z1885⟩,Z2648⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1320,(R (R (R Z5497 u22 22) u62 62) u126 126),Z1320,Z1320⟩,⟨(R u56 Z2061 56),(R (R Z7343 u16 16) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z164,Z3392,Z164,Z164⟩,⟨Z967,(R Z4988 u124 124),Z967,Z967⟩,⟨(R Z1515 u95 95),(R (R (R Z5750 u62 62) u124 124) u126 126),(R Z1515 u95 95),(R Z1515 u95 95)⟩,(R u45 Z2299 45)⟩,⟨⟨Z331,Z3613,Z331,Z331⟩,⟨Z1125,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1125,Z1125⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6434,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2511 113)⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨Z1218,(R (R Z5361 u62 62) u126 126),Z1218,Z1218⟩,⟨Z1962,(R Z7137 u95 95),Z1962,Z1962⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z695 u16 16),(R Z4796 u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1350,(R Z5548 u124 124),Z1350,Z1350⟩,⟨Z2090,(R Z7390 u16 16),Z2090,Z2090⟩,(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3121 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z813,Z4858,Z813,Z813⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5630 u62 62) u126 126),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2201,(R Z7526 u92 92),Z2201,Z2201⟩⟩,⟨⟨Z191,Z3463,Z191,Z191⟩,⟨Z997,(R Z5048 u124 124),Z997,Z997⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5816 u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u109 Z2327 109)⟩,⟨⟨Z363,Z3680,Z363,Z363⟩,⟨Z1148,(R (R Z5245 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1781,Z6833,Z1781,Z1781⟩,(R u49 Z2532 49)⟩,⟨⟨(R u43 Z522 43),(R Z4410 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1257,(R (R Z5417 u62 62) u126 126),Z1257,Z1257⟩,⟨Z1995,Z7246,Z1995,Z1995⟩,Z2830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3270 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1426,Z5665,Z1426,Z1426⟩,⟨(R u107 Z2230 107),(R Z7697 u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3519,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1022,(R (R Z5088 u22 22) u78 78),Z1022,Z1022⟩,⟨Z1587,(R (R Z5855 u62 62) u126 126),Z1587,Z1587⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨Z387,Z3733,Z387,Z387⟩,⟨Z1164,(R (R Z5290 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1853,(R (R Z6924 u16 16) u95 95),Z1853,Z1853⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z587 u16 16),Z4620,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1305,(R (R Z5461 u22 22) u124 124),Z1305,Z1305⟩,⟨Z2047,(R Z7317 u16 16),Z2047,Z2047⟩,(R u56 Z2853 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z930,(R (R Z4963 u22 22) u124 124),Z930,Z930⟩,⟨Z1468,(R (R Z5715 u62 62) u126 126),Z1468,Z1468⟩,(R u43 Z2249 43)⟩,⟨⟨(R Z295 u78 78),Z3582,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1071,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1071,Z1071⟩,⟨(R u64 Z1638 64),Z6182,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u49 Z2494 49)⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1195 u95 95),Z5327,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1889,(R Z7056 u16 16),Z1889,Z1889⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u45 Z634 45),Z4738,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1324,Z5510,Z1324,Z1324⟩,⟨(R u56 Z2065 56),(R Z7349 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2960⟩⟩,⟨⟨⟨Z172,Z3399,Z172,Z172⟩,⟨Z979,Z4997,Z979,Z979⟩,⟨Z1519,(R Z5765 u124 124),Z1519,Z1519⟩,(R u45 Z2306 45)⟩,⟨⟨Z340,Z3618,Z340,Z340⟩,⟨Z1132,Z5196,Z1132,Z1132⟩,⟨Z1742,Z6594,Z1742,Z1742⟩,(R u113 Z2515 113)⟩,⟨⟨Z485,(R (R Z4044 u62 62) u126 126),Z485,Z485⟩,⟨Z1228,(R Z5379 u124 124),Z1228,Z1228⟩,⟨Z1967,(R Z7173 u16 16),Z1967,Z1967⟩,(R u56 Z2737 56)⟩,⟨⟨(R Z746 u16 16),(R Z4806 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1354 u92 92),(R Z5569 u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2100 u120 120),Z7423,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3037 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29030 ok29030)
