import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 747685508603494414) (lf 57349)) (node (lf 11342766245) (lf 954846689523630104) (lf 7231970451485188653106) (lf 11342766245)) (node (lf 13490512007) (lf 9150449844055423057960) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 1008922873220038740) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110512261243017) (lf 3506559) (lf 1044916484390191124) (lf 110512261243017)) (node (lf 61026049777679) (lf 927825094578389016) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 8855392013067104190508) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 130852622024787) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 878307491728326696) (lf 1071960076145508412) (lf 5704491029)) (node (lf 135802505322663) (lf 900825483422728220) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7379562420672666271798) (lf 5973385241) (lf 5973385241)) (node (lf 136905708339416) (lf 5460866824533992112136) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10551960982613777367054) (lf 1080966176089964602) (lf 7674728330355460833316) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 7084387480700872769566) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714698912) (lf 954868679756578880) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522841) (lf 6936642381429482881036) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 846754799298215950) (lf 7158066364012550996100)) (node (lf 129205167022219) (lf 8264898033328603856920) (lf 1071960072789655608) (lf 129205167022219)) (node (lf 128107132035271) (lf 8855446054063609479208) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579047833768) (lf 1044951121154342920) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42333143932939) (lf 1080971123154092056) (lf 765702107344224292) (lf 42333143932939)) (node (lf 131954281644200) (lf 900806791724777500) (lf 131954281644200) (lf 131954281644200)) (node (lf 132506252353737) (lf 1116992771199516718) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1062972118612672548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 1099005863165591656) (lf 10268893319)) (node (lf 4362543145) (lf 136347495530524) (lf 4362543145) (lf 4362543145)) (node (lf 16711884953) (lf 8265069186607118663734) (lf 16711884953) (lf 16711884953)) (node (lf 15906611389) (lf 936836692550746120) (lf 15906611389) (lf 15906611389))) (node (node (lf 15100813465) (lf 1008911876090257472) (lf 846767993437749286) (lf 15100813465)) (node (lf 34638576082975) (lf 1008893184392658974) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 1008911878103760960) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 6125057699778824273932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 882793497827508244) (lf 11074183301)) (node (lf 59927477723149) (lf 1116976278525034520) (lf 8781532987974186729532) (lf 59927477723149)) (node (lf 15772246155) (lf 7822239236948668891180) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 950373879980359692) (lf 1941613) (lf 1941613))) (node (node (lf 1171597) (lf 123156241842204) (lf 882796797167697958) (lf 1171597)) (node (lf 4094058533) (lf 1116985074618007580) (lf 4094058533) (lf 4094058533)) (node (lf 134704470204565) (lf 1116998268757737518) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 1062972119015325738) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307817394325) (lf 113262784528430) (lf 7674611236765148987428) (lf 119307817394325)) (node (lf 94902964506261946789871642) (lf 6346436652957855711262) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056415) (lf 8855301948771138011194) (lf 2056415) (lf 2056415)) (node (lf 8523620417) (lf 6936723444023752441864) (lf 8523620417) (lf 8523620417))) (node (node (lf 6778363941) (lf 123158389325900) (lf 801734195918815274) (lf 6778363941)) (node (lf 1581121) (lf 6862963506918730334248) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 954873080621727816) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 7010528436916257636364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852209159) (lf 3342703) (lf 747678905762365460) (lf 40133852209159)) (node (lf 12684992653) (lf 7822284261949826400280) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 9150449846254446313516) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 950350790772703252) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936836692953890952) (lf 107212987531294) (lf 855781796473192498) (lf 936836692953890952)) (node (lf 11363716799950966112276) (lf 123151745138716) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2023641) (lf 113258154016814) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 122609505796152) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 927848737836482614) (lf 882795691481956388) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 9150359766565317345310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843421) (lf 9150539925943575281722) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 8707709954294892953608) (lf 3227913) (lf 3227913))) (node (node (lf 819747502366670982) (lf 1080987066810892384) (lf 8707718980185845383210) (lf 819747502366670982)) (node (lf 55531042054213) (lf 92367432826920) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 123153758814284) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 7010609501709550452748) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 936836692953399310) (lf 1204357)) (node (lf 15637749927) (lf 83571339657240) (lf 7674701316454277955634) (lf 15637749927)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 9150666047623862812768) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885804043) (lf 774708756306296856) (lf 8707709960891962720276) (lf 2885804043)) (node (lf 11142328842320922066958) (lf 954846692342661144) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750395977) (lf 9150593961442522431532) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1004396186398179364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954846693886673028) (lf 1080971124227833896) (lf 1098982773421408318) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 1008911876090232860) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 8265006136212335362102) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 6936606350433440595976) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 102265521160250) (lf 9002947946860493013028) (lf 8191075032088930599054)) (node (lf 35738356244527) (lf 9150422816960100646942) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 105561572606016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 9002677717688710758412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 7674692289463813898254) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 1071961172301299768) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 1080956278002286632) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960523) (lf 116009215295500) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887797121271134789636) (lf 92369915805724) (lf 855774099891798052) (lf 9887797121271134789636)) (node (lf 7717969971) (lf 1080950779503951900) (lf 7717969971) (lf 7717969971)) (node (lf 1080987069898670280) (lf 927843783054671918) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 1099000915631702052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546503) (lf 107213927465004) (lf 6567788577942053109796) (lf 10671546503)) (node (lf 8120639529) (lf 1117005965339246620) (lf 8120639529) (lf 8120639529)) (node (lf 1007699) (lf 8855392018564662329398) (lf 1007699) (lf 1007699)) (node (lf 137454792966332) (lf 1098966279136378888) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 1335331) (lf 1116998271643877440) (lf 1062940778772758566) (lf 1335331)) (node (lf 69823216672815) (lf 8265069173412979130398) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 927851479636213832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 6936714439023520940044) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1071944682177413140) (lf 1006706695)) (node (lf 12684992683) (lf 819738700165857304) (lf 8707908141265799938108) (lf 12684992683)) (node (lf 42336231399437) (lf 819749698637578284) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 1071979316256817164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1319055) (lf 136350381572124) (lf 1071947981517602854) (lf 1319055)) (node (lf 7852154917) (lf 837764092583575580) (lf 7852154917) (lf 7852154917)) (node (lf 9003002017000365523092) (lf 1008916274136809518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 950362887414054962) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972865490711134356) (lf 123158389325870) (lf 9002776810074652622884) (lf 972865490711134356)) (node (lf 105016045559987) (lf 8264898036627138740254) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056395) (lf 8855337977568157040698) (lf 2056395) (lf 2056395)) (node (lf 7584096321) (lf 6936741458422261956616) (lf 7584096321) (lf 7584096321))) (node (node (lf 774711505958748292) (lf 954876383787122766) (lf 8781451913285289263146) (lf 774711505958748292)) (node (lf 12953575613) (lf 7822194198753371848744) (lf 12953575613) (lf 12953575613)) (node (lf 15906676901) (lf 9150666034429723279432) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 8781415867995595816972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152082650513412) (lf 3277175) (lf 6936741465019331723284) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 864774699795087384) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 8855337969871575646252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 950367283447365652) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 1062947379332612146) (lf 10403094675)) (node (lf 34638441930803) (lf 864791188308672540) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 116556688949294) (lf 1728663) (lf 1728663)) (node (lf 8121147449) (lf 950367286131720252) (lf 8121147449) (lf 8121147449))) (node (node (lf 837756402512576650) (lf 1080971125167358006) (lf 1071946878650089508) (lf 837756402512576650)) (node (lf 4362575931) (lf 864777994169073694) (lf 4362575931) (lf 4362575931)) (node (lf 1040479) (lf 1008908579568877626) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 8560226073697495678984) (lf 3195149) (lf 3195149))) (node (node (lf 1035927981061849222) (lf 123156242088032) (lf 8707800044979138199594) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 8855256902879259574312) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 8265096221399022469198) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 8707709956493916209164) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 6567779558648170446862) (lf 1204359)) (node (lf 128104447385737) (lf 8264852997332330070040) (lf 9002947954557074407474) (lf 128104447385737)) (node (lf 44535120437257) (lf 1080956277062467624) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 1004380791356112904) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 864774695634100248) (lf 7674728321559367811092) (lf 13624254603)) (node (lf 1417385) (lf 9150666008041444212760) (lf 1417385) (lf 1417385)) (node (lf 12396716465226540220488) (lf 1116987274044571692) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584194641) (lf 122606552809508) (lf 7584194641) (lf 7584194641))) (node (node (lf 116558434312324) (lf 107213659029544) (lf 1071964474192019524) (lf 116558434312324)) (node (lf 3825655833) (lf 109956263641116) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 900819986133090358) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 720654014831771656) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140077751713934) (lf 105564055633984) (lf 9003083054849314373668) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 7822284265248361283614) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 9150512907644345892928) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 87970325921804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8781505941087655018510) (lf 4630618117)) (node (lf 24741897609229) (lf 7822194189957278826520) (lf 1062977062656868408) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 94563100639276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1004396184787566604) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 107214597963804) (lf 1062939682751217700) (lf 43433863667727)) (node (lf 1089973376620322978) (lf 92362064068636) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990867) (lf 1116994970222805038) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 1062965521677123622) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301641) (lf 107214866432046) (lf 8560036937906308562980) (lf 31337759301641)) (node (lf 66524816023577) (lf 1117009263874179100) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007643) (lf 1008906380545622070) (lf 1007643) (lf 1007643)) (node (lf 8523800639) (lf 738665109437841416) (lf 8523800639) (lf 8523800639))) (node (node (lf 417827) (lf 109962102145096) (lf 7674692302657953431590) (lf 417827)) (node (lf 106115691405471) (lf 954849990877544478) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258181) (lf 109959619117128) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 8707601870102859120652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 738671706507608084) (lf 9597689991)) (node (lf 95119232770189) (lf 819738703521300504) (lf 8560226106682844512324) (lf 95119232770189)) (node (lf 59928820162573) (lf 9150422824656682041388) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 1004393985898496014) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155209) (lf 878296495940796446) (lf 882798996190953514) (lf 1155209)) (node (lf 7852236857) (lf 1080958476085461020) (lf 7852236857) (lf 7852236857)) (node (lf 680007) (lf 123151745384494) (lf 680007) (lf 680007)) (node (lf 8523817079) (lf 1044951123972915250) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 136352529055790) (lf 7231925407792333471780) (lf 1269787)) (node (lf 103916399583387) (lf 6715389548831227346974) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1080966172667117626) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 846751500763332616) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 113262784921678) (lf 1062942977796014122) (lf 1026915284114751620)) (node (lf 106115624304800) (lf 774711503340535848) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 1080977167783411788) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 7010564465713276665868) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778631) (lf 3187075) (lf 6936777493816350752788) (lf 10268778631)) (node (lf 34637770743847) (lf 9150485864056349065240) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297862) (lf 1080958476085723180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 122606553661476) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 107212987940894) (lf 114359947362360) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1080963973643681820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 1117024657037197358) (lf 2023623) (lf 2023623)) (node (lf 8121032761) (lf 1071979319478042684) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164998020038606868) (lf 107214598553654) (lf 7674692301558441803812) (lf 10478164998020038606868)) (node (lf 4094124061) (lf 1116979577059917854) (lf 4094124061) (lf 4094124061)) (node (lf 1826975) (lf 900825483691229248) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 6272532573176966791180) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 131952335110256) (lf 846774590507515954) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 8855274917277769089064) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 8855446074954330406990) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 8560226075896518934540) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 6936723447322287325198) (lf 1335435)) (node (lf 32438747504683) (lf 6346436649659320827928) (lf 855787287454646328) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 8265096200508301541416) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063176) (lf 950357387037261832) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624500363) (lf 107212584878104) (lf 8781587009179482718228) (lf 13624500363)) (node (lf 1581225) (lf 774706000279355420) (lf 1581225) (lf 1581225)) (node (lf 14027448521) (lf 927841584031383598) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 1004407181514620964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691241495) (lf 864785697394393132) (lf 1071971071261786192) (lf 3691241495)) (node (lf 66524816023607) (lf 1117002666804314140) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711950553) (lf 1008906378532192310) (lf 16711950553) (lf 16711950553)) (node (lf 16846266557) (lf 765699906710355976) (lf 16846266557) (lf 16846266557))) (node (node (lf 12953329823) (lf 954868685058244672) (lf 8781415882289246978086) (lf 12953329823)) (node (lf 69823350956063) (lf 864777998329970718) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 9150539929242110165056) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 936836692819181580) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 801728704534691860) (lf 13221568645)) (node (lf 59926403964941) (lf 774702707247513624) (lf 9002866895261339729980) (lf 59926403964941)) (node (lf 1663051) (lf 1116987273641312300) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1004406080392364044) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 13086851100) (lf 801732003874881574) (lf 10671480967)) (node (lf 4094107699) (lf 92364077334556) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632900) (lf 927847081589604398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679253) (lf 1004406082405629994) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573028832560988180) (lf 109964249595950) (lf 6567806592340562624548) (lf 10330573028832560988180)) (node (lf 34638710399019) (lf 123153758814236) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 7379562422871689527354) (lf 1810635) (lf 1810635)) (node (lf 8523817057) (lf 8707601867903835865096) (lf 8523817057) (lf 8523817057))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 7231979452087373643814) (lf 1466531)) (node (lf 105565935583414) (lf 9150666011339979096094) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693605) (lf 927851482857455688) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 6936723446222775697420) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 8707601874500905631764) (lf 11208417415)) (node (lf 130303739125901) (lf 837753102030815256) (lf 8781713136357328388164) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 7600923344060025405484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152620) (lf 1071979316391034894) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1319049) (lf 878304192522305566) (lf 1071950180540858410) (lf 1319049)) (node (lf 4093943829) (lf 105557411610652) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038938879508502) (lf 954876376337989678) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 116011093688376) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 864791194952532022) (lf 8781451909986754379812) (lf 3959660571)) (node (lf 138001528610987) (lf 7600833264370896437278) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 9150512904345811009594) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1098953083654176776) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 1080980471888609364) (lf 7674692304856976687146) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 927833887449923624) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1117009263874179148) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 855760899175546892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11342520453) (lf 3383707) (lf 9002812830075578630164) (lf 11342520453)) (node (lf 61027123585067) (lf 1116976278525280280) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092016033906830) (lf 8855364991469339918380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957436268750) (lf 116011631378500) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1946361877) (lf 819747502097350696) (lf 882808891795603516) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 1008908577555300380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 8264979114614571089974) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 1062965523690389572) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302559) (lf 107214866579514) (lf 9002857874867945439268) (lf 1302559)) (node (lf 35738221912093) (lf 8264961087021922041886) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890961569) (lf 8855337980866691924032) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408153) (lf 6051198665889813790732) (lf 3408153) (lf 3408153))) (node (node (lf 31338833158153) (lf 711652306021744664) (lf 1062947375842525234) (lf 31338833158153)) (node (lf 5302198343) (lf 7600923341861002149928) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487820840) (lf 1080977168723214414) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391821) (lf 9003074034455920082956) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 765699907113009166) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1008889885857382424) (lf 8707709977384637136946) (lf 92919941079177)) (node (lf 15503843527) (lf 864783495888109608) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 9150666041026793046100) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793297612932) (lf 105564055560256) (lf 1062930883168108564) (lf 7379454317793297612932)) (node (lf 61027123585039) (lf 8265096191712208519192) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 9150539918246993887276) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211053) (lf 130856044986478) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235091) (lf 900827139132686376) (lf 1098981673909780540) (lf 117108257235091)) (node (lf 855784546461073558) (lf 105558217064476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 864791189114060854) (lf 6510288969) (lf 6510288969)) (node (lf 136905574121688) (lf 720652915320127496) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 86441664369572064459407374) (lf 1080971125435793466) (lf 8560226089090658467876) (lf 86441664369572064459407374)) (node (lf 105565801365676) (lf 7822257243650597011486) (lf 105565801365676) (lf 105565801365676)) (node (lf 1013431976446263456) (lf 1008911876090331200) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3473751) (lf 1044913185855307790) (lf 1089541)) (node (lf 837764100167843978) (lf 8855193843688383250456) (lf 1098981670956531768) (lf 837764100167843978)) (node (lf 128107132035269) (lf 9150593959243499175976) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 1062965519663857672) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42334217805837) (lf 1116999920173121560) (lf 801730904363253796) (lf 42334217805837)) (node (lf 1466419) (lf 86866519113756) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 100064014286894) (lf 15101206729) (lf 15101206729)) (node (lf 16175177961) (lf 1071972720797663268) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282175639) (lf 1080958479508570156) (lf 1071986464424575084) (lf 12282175639)) (node (lf 4362543129) (lf 8456339484) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 8855364996966898057270) (lf 761931) (lf 761931)) (node (lf 137455329968348) (lf 1044923083607834632) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 123708011454617) (lf 1008913531800387648) (lf 855775192826708006) (lf 123708011454617)) (node (lf 69823216705583) (lf 1080950779504328734) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 9150666030031676768320) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 6272631652368769122316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 936836693356052500) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 83571339804696) (lf 8560226102284798001212) (lf 11068532865973856059404)) (node (lf 1053955576127045770) (lf 8264961094718503436332) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722466349) (lf 1004417075508805644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10805698697) (lf 123158389325852) (lf 936839992696242214) (lf 10805698697)) (node (lf 4094058517) (lf 92367432777756) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406084) (lf 105561572507694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 1098994318964588586) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 116559171977262) (lf 8560054952304818077732) (lf 119307280490633)) (node (lf 94905178124558541550665770) (lf 756691601904173086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728715) (lf 9150449853951027707962) (lf 1728715) (lf 1728715)) (node (lf 8121098337) (lf 8560036922513145774088) (lf 8121098337) (lf 8121098337))) (node (node (lf 88255274378863047984037892) (lf 131954482479180) (lf 6936777505910978658346) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 7084324435803647606824) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 8855446071655795523656) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 7674611223571009454092) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 6936723450620822208532) (lf 40133852209157)) (node (lf 15906349229) (lf 8265006119719660945432) (lf 15906349229) (lf 15906349229)) (node (lf 61028331806795) (lf 864785694911365164) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574767) (lf 950352989795991572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 927848736225869854) (lf 882803394237464626) (lf 1204243)) (node (lf 11363716799950563344404) (lf 131948911902748) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1777815) (lf 1008922871206674478) (lf 1777815) (lf 1777815)) (node (lf 1117028513516142774) (lf 127557509644344) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12550660251) (lf 1008906383028650038) (lf 936838887815708708) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 774706005782396958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810645) (lf 954865384040333370) (lf 1810645) (lf 1810645)) (node (lf 3293449) (lf 8781496930589865377800) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981128999074) (lf 1080987068958376032) (lf 8781505956480817807402) (lf 1035927981128999074)) (node (lf 46734412128261) (lf 6863008542915004121128) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 1117024657037197388) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 7231970430594467725324) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1071944681774759950) (lf 1335429)) (node (lf 128104447402121) (lf 6346391613663047041048) (lf 8707718984583891894322) (lf 128104447402121)) (node (lf 44535120453701) (lf 9150485872852442087464) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803301) (lf 1080987064327864416) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 878296495538143256) (lf 9002857866071852417044) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 8855446045267516456984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418185) (lf 1008900882987483180) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 950357388916310052) (lf 7584211025) (lf 7584211025))) (node (node (lf 116558434312338) (lf 1116985077504344104) (lf 936856485370658884) (lf 116558434312338)) (node (lf 1107989974220062870) (lf 1080969471201902620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 8855301946572114755638) (lf 5973286937) (lf 5973286937)) (node (lf 2056435) (lf 7231754255613330292744) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140627843104918) (lf 107214866989114) (lf 8707908128071660404772) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 837756400565698590) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 7822347334334842257472) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 738678309214519308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8560136005003482988558) (lf 4630585349)) (node (lf 1053944578863022218) (lf 6862963498122637312024) (lf 1098982770468175928) (lf 1053944578863022218)) (node (lf 128107132035209) (lf 1116985075021316136) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 950349690724188172) (lf 7449960491) (lf 7449960491))) (node (node (lf 11610988677) (lf 107213658325020) (lf 882795697656070180) (lf 11610988677)) (node (lf 102816619585683) (lf 1116979577059786780) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 954865381221548078) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 950352991003951142) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 100066497314862) (lf 747687701855387684) (lf 12282224791)) (node (lf 8120639513) (lf 113258154016796) (lf 8120639513) (lf 8120639513)) (node (lf 679963) (lf 954863185017077814) (lf 679963) (lf 679963)) (node (lf 1126034063100707004) (lf 6125057697579801018376) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 303139) (lf 1116999922857476160) (lf 1071947978161717286) (lf 303139)) (node (lf 69823216672799) (lf 8265096195010743402526) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1008916274136842312) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7010501415318493364236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1098966279941685268) (lf 2617319431)) (node (lf 11611234445) (lf 8264961083723387158552) (lf 8781695117560772362300) (lf 11611234445)) (node (lf 59928551710733) (lf 7084387488397454164012) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 1098994316951322636) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14027071631) (lf 136352529055772) (lf 1098969579281874982) (lf 14027071631)) (node (lf 7852154901) (lf 864785690750451740) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 1080973869248479278) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 950363986925699122) (lf 16443547861) (lf 16443547861))) (node (node (lf 972861642219094152) (lf 131952334995502) (lf 801730897383931940) (lf 972861642219094152)) (node (lf 105016045559979) (lf 8855193846986918133790) (lf 105016045559979) (lf 105016045559979)) (node (lf 1663131) (lf 9150485882748046737466) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 7231889363602151653384) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284316102818) (lf 1008919579315667022) (lf 9002812842170206535722) (lf 1026915284316102818)) (node (lf 106115691421857) (lf 8264916056523206393896) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 1080973870188331080) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 9002776796880513089548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 7010528441314304147476) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 900803493458673688) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 9150485875051465343020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567834670) (lf 1044951121959649300) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 1098976176351641650) (lf 12013707411)) (node (lf 31339772796967) (lf 900819985864507420) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 1080987063388209198) (lf 1827015) (lf 1827015)) (node (lf 8121131113) (lf 1044951124644003900) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537050976269) (lf 1116992774085738550) (lf 1098968476816965668) (lf 33537050976269)) (node (lf 35738222026797) (lf 900806791724908574) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 9150666026733141884986) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 8781695088973470040072) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 123158389571680) (lf 8707908131370195288106) (lf 1384489)) (node (lf 117111478853765) (lf 819747499614322728) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 8855392031758801862734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 8781496932788888633356) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 738668407972724750) (lf 1335431)) (node (lf 15637749897) (lf 8855148807692109463576) (lf 9003056040948131495986) (lf 15637749897)) (node (lf 57729259970569) (lf 92367433072680) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 950340894362599432) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 864780748853870616) (lf 8707745989688981749780) (lf 10403045515)) (node (lf 1581229) (lf 1080947481909264408) (lf 1581229) (lf 1581229)) (node (lf 12396716473473078755400) (lf 837769590141796398) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584161873) (lf 950362886474530852) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1098986071956291652) (lf 1237015)) (node (lf 8120639543) (lf 927851479636181020) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 8265042165009354391606) (lf 16711885013) (lf 16711885013)) (node (lf 16846250171) (lf 6936615357632695353352) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805829785) (lf 107215269232704) (lf 765703199876530214) (lf 10805829785)) (node (lf 69823350956087) (lf 8265006123018195828766) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 927847084810944576) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 846764700271607820) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 738678309751390228) (lf 9463472261)) (node (lf 59926403964965) (lf 8264916047727113371672) (lf 1099008059235991608) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 954857684640055340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 950357387305697292) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105863866925062) (lf 102265520603164) (lf 1071946882005975076) (lf 9961593105863866925062)) (node (lf 1089971177395601554) (lf 819747494782369820) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 102263037575214) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 950357389318963242) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 105564055535662) (lf 8707610890496253411364) (lf 31337759285257)) (node (lf 66524279021593) (lf 116556688949276) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608356753915930) (lf 9150666024534118629430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523735103) (lf 6936714436824497684488) (lf 8523735103) (lf 8523735103))) (node (node (lf 1351843) (lf 109964249628744) (lf 8560136018197622521894) (lf 1351843)) (node (lf 106115691372703) (lf 8855446048566051340318) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 8265069196502723313736) (lf 7047258149) (lf 7047258149)) (node (lf 3506477) (lf 8781388846397831544844) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 6936714443421567451156) (lf 10134560903)) (node (lf 130303739125925) (lf 7084387477402337886232) (lf 8707800059272789360708) (lf 130303739125925)) (node (lf 59928551661581) (lf 837764097147093036) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177957) (lf 1004396184921784334) (lf 16175177957) (lf 16175177957))) (node (node (lf 1319053) (lf 107212987285534) (lf 936842191719497770) (lf 1319053)) (node (lf 3825508373) (lf 1116987273641295900) (lf 3825508373) (lf 3825508373)) (node (lf 679959) (lf 131948912148526) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 1062965522482430002) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080612379) (lf 10939777070) (lf 7674647265562168016932) (lf 2080612379)) (node (lf 138001394393259) (lf 6862963501421172195358) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321749) (lf 1116994970222952506) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 882780298319167496) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1008922875703066708) (lf 1071950177184972842) (lf 1368103)) (node (lf 565315) (lf 819747494782418984) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1117005965339246668) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 8707664920497642422284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342520455) (lf 3219847) (lf 7010564470111323176980) (lf 11342520455)) (node (lf 25841409253391) (lf 900803496814116888) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 1116987273641558060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913796814) (lf 116009618112550) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220629) (lf 774711505823563816) (lf 127554087092280) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1116992771199516700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 131949851967534) (lf 1630359) (lf 1630359)) (node (lf 113643491687329514818043960) (lf 1098994320172548156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164998020038606860) (lf 864793393975787578) (lf 8560136017098110894116) (lf 10478164998020038606860)) (node (lf 33539064438813) (lf 86869874688030) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 7600959383852160712768) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 6936615359831718608908) (lf 3293455) (lf 3293455))) (node (node (lf 31338833174537) (lf 131954482593904) (lf 855781789896474674) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 837761898123837480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 9150593980134220103758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 8707800028486463782924) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 6936741461720796839950) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 6715371531134182948888) (lf 936852081955274808) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 8855392010868080934952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 116007603994632) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7453250302387237781643) (lf 927848735823216664) (lf 8781695095570539806740) (lf 7453250302387237781643)) (node (lf 16174817449) (lf 86864505847836) (lf 16174817449) (lf 16174817449)) (node (lf 132506252353743) (lf 954863182198259758) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194349) (lf 950373881590972452) (lf 16175194349) (lf 16175194349))) (node (node (lf 3691175943) (lf 864785690951942188) (lf 1098992669026058320) (lf 3691175943)) (node (lf 31339772715033) (lf 109959619084316) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272217) (lf 1080963973643862070) (lf 15101272217) (lf 15101272217)) (node (lf 16443613405) (lf 87970057486344) (lf 16443613405) (lf 16443613405))) (node (node (lf 15100813471) (lf 954870336271843392) (lf 801731996895559718) (lf 15100813471)) (node (lf 34638576148527) (lf 8265042151815214858270) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 954868682575216704) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1044923083876270092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 87970862792724) (lf 10000375941)) (node (lf 33538124849165) (lf 819738698689396760) (lf 7674728343549600366652) (lf 33538124849165)) (node (lf 5302231115) (lf 94566456082476) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 950363984375562252) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 113262784528412) (lf 91270202982438) (lf 13892706439)) (node (lf 3825623077) (lf 927833887449874460) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 954868679756480558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 950367284923760682) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573028832560988168) (lf 10939367470) (lf 765702100364902436) (lf 10330573028832560988168)) (node (lf 67624193466427) (lf 1117024657037197340) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056413) (lf 864793388137316410) (lf 2056413) (lf 2056413)) (node (lf 8523817025) (lf 8781388844198808289288) (lf 8523817025) (lf 8523817025))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 8560226090190170095654) (lf 1351717)) (node (lf 864796144299327646) (lf 1080950780444147742) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852564549) (lf 8265096218100487585864) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 6567806579146423091212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 8781388850795878055956) (lf 13356032135)) (node (lf 12684992677) (lf 7379562404179991855128) (lf 9003074071839315427408) (lf 12684992677)) (node (lf 100344827939109294114947084) (lf 7822284272944942678060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 116009215361044) (lf 1957999) (lf 1957999))) (node (node (lf 14027071625) (lf 864780749256523806) (lf 1098971778305130538) (lf 14027071625)) (node (lf 7852236837) (lf 109955994992668) (lf 7852236837) (lf 7852236837)) (node (lf 1777875) (lf 1008919572671741998) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 116011227922488) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595987) (lf 878307492667850806) (lf 9002812838871671652388) (lf 2080595987)) (node (lf 7010609527555859234970) (lf 7822194193255813709854) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 927843786276061242) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 7231970428395444469768) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 1117009268907638868) (lf 8560136020396645777450) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 954855485616799784) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 116556688949324) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 1044912086343680012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342651529) (lf 3408255) (lf 846758097833099284) (lf 11342651529)) (node (lf 61026049810447) (lf 83571340050456) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 9150512896649229615148) (lf 1712209) (lf 1712209)) (node (lf 131957436235982) (lf 116012436684880) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46731190542357) (lf 878301994170105896) (lf 936852087324147772) (lf 46731190542357)) (node (lf 105015642841255) (lf 1080966172666970140) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 8855274924974350483510) (lf 6510288981) (lf 6510288981)) (node (lf 136905708437736) (lf 1062965524495695952) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960965571011592206) (lf 927848738104918074) (lf 8707718976887310499876) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 8855256897381701435422) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764496) (lf 9150485886046581620800) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424537) (lf 6124985642184786214924) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999397) (lf 774702701744455704) (lf 1071954575231483954) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 7822284270745919422504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1117005965742243918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457357) (lf 6051198666989325418510) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 846764700405825550) (lf 1106053)) (node (lf 128104447402149) (lf 1080947480969052184) (lf 8781496953679609561138) (lf 128104447402149)) (node (lf 13893165191) (lf 900812289551695912) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 1080980467258097748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1098959680723943444) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 8855392002071987912728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434569) (lf 954857687458938924) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 134154579869812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 1008898686447255592) (lf 1062953976402378814) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 927847081589604380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 7600923349557583544374) (lf 8120967257) (lf 8120967257)) (node (lf 2056315) (lf 6051162634893771505672) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282391) (lf 1116994973108994106) (lf 8707800041680603316260) (lf 105014166282391)) (node (lf 1564735) (lf 8264979101420431556638) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1080969471202000960) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 8559955859918876213260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490135) (lf 1098956382189060110) (lf 872488965)) (node (lf 1053944578930204834) (lf 9150341748868272947224) (lf 936853181466918968) (lf 1053944578930204834)) (node (lf 128107668906181) (lf 1008898683964227624) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 1071972718918615048) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 107212585287704) (lf 90170691354660) (lf 9887797112474035109892)) (node (lf 3959873587) (lf 954849988058529820) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 864793387331960878) (lf 16174948553) (lf 16174948553)) (node (lf 16175177937) (lf 1071979317867429924) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 1099008062188847212) (lf 10671546515)) (node (lf 8120705081) (lf 1008919572671741980) (lf 8120705081) (lf 8120705081)) (node (lf 1007709) (lf 927841587252805686) (lf 1007709) (lf 1007709)) (node (lf 137455329968316) (lf 1062937482117349384) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 15101075617) (lf 1080969474624847936) (lf 882796790993584166) (lf 15101075617)) (node (lf 69823216705567) (lf 1116979577060163614) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 1080969472141819968) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 6567779557548658819084) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 1044923084413141012) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 7084369463003828371480) (lf 8707800054874742849596) (lf 11068532865973856010252)) (node (lf 44535388921925) (lf 8855256905078282829868) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429734148749317144652) (lf 1062965519932293132) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171593) (lf 131952334995484) (lf 1044926383753330726) (lf 1171593)) (node (lf 7852236851) (lf 94561087356956) (lf 7852236851) (lf 7852236851)) (node (lf 8117540287063797563540) (lf 927851479636181038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 116010422566962) (lf 16712114405) (lf 16712114405))) (node (node (lf 720660063086346376) (lf 116561319460910) (lf 8707628904894762926116) (lf 720660063086346376)) (node (lf 94905178124558541550665754) (lf 6862945487022662680606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 864793391492759610) (lf 2056403) (lf 2056403)) (node (lf 8121098305) (lf 8707610875103090622472) (lf 8121098305) (lf 8121098305))) (node (node (lf 95119098552453) (lf 136352529055820) (lf 7010564482205951082538) (lf 95119098552453)) (node (lf 4362575929) (lf 7379472340983537303592) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 9150593976835685220424) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 8560054939110678544396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 6567806583544469602324) (lf 40134926082057)) (node (lf 15906218125) (lf 8855301930079440338968) (lf 15906218125) (lf 15906218125)) (node (lf 61028331806735) (lf 900814488574951468) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 116008409301012) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3422724115) (lf 954870333990141982) (lf 936846589766008882) (lf 3422724115)) (node (lf 11363716799950965997588) (lf 136347495284764) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728711) (lf 1080980466318344238) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 129756532932664) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 1044925280483213348) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 819741997224280094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 8855446063959214129210) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217))) (node (node (lf 1035920284480454790) (lf 1117015863829921888) (lf 7674728333653995716650) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 7084369471799921393704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 131949851967564) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 7674692288364302270476) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 6125057700878335901710) (lf 1597573)) (node (lf 11342749833) (lf 6715326495137909162008) (lf 8781505960878864318514) (lf 11342749833)) (node (lf 40136939708425) (lf 900812292907139112) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 1117015861346893920) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 107212584632344) (lf 7674701299961603538964) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9150593950447406153752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 9150666019036560490540) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 1004400584444756004) (lf 7584194665) (lf 7584194665))) (node (node (lf 954846693886673028) (lf 1116999921246863400) (lf 1044942876427747396) (lf 954846693886673028)) (node (lf 4362543159) (lf 1116998268757737500) (lf 4362543159) (lf 4362543159)) (node (lf 8120901657) (lf 9150449851752004452406) (lf 8120901657) (lf 8120901657)) (node (lf 2056427) (lf 7674476113383164837896) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104910) (lf 900825489529700416) (lf 8781695104366632828964) (lf 8191210140627843104910)) (node (lf 69823350956091) (lf 7379562407478526738462) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 8265069192104676802624) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 747685508469276684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 8707709957593427836942) (lf 1409392645)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1044942872669356088) (lf 1417261)) (node (lf 8560262142083443769540) (lf 837764092583591980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 1004392886252634124) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 13086605340) (lf 936838893184614436) (lf 94567463469188)) (node (lf 133603213631667) (lf 86869874556956) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 1008908577555300398) (lf 1745107) (lf 1745107)) (node (lf 8255365235) (lf 1004396186532397094) (lf 8255365235) (lf 8255365235))) (node (node (lf 12282159239) (lf 107214597963822) (lf 6936723459416915230756) (lf 12282159239)) (node (lf 35737953443865) (lf 1008922871206674460) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 8855446061760190873654) (lf 1007691) (lf 1007691)) (node (lf 134156258083004) (lf 6272631650169745866760) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 319523) (lf 105564056043584) (lf 1098969576328593446) (lf 319523)) (node (lf 69823216607263) (lf 8855392005370522796062) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 1080973869248512072) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 7674584201973245181964) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 6272631656766815633428) (lf 2617368583)) (node (lf 15906218155) (lf 8855256894083166552088) (lf 8781713131959281877052) (lf 15906218155)) (node (lf 59928820162629) (lf 8264979109117012951084) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 122606285078542) (lf 16175177963) (lf 16175177963))) (node (node (lf 1712271) (lf 10939777052) (lf 93469226237994) (lf 1712271)) (node (lf 4094107685) (lf 954857684640038940) (lf 4094107685) (lf 4094107685)) (node (lf 974937) (lf 1117002666804314158) (lf 974937) (lf 974937)) (node (lf 1117027414004498644) (lf 1004407182454145074) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 972865490711134344) (lf 131954482479150) (lf 6936777502612443775012) (lf 972865490711134344)) (node (lf 105016045559963) (lf 756691607272882206) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056347) (lf 900822188511789114) (lf 2056347) (lf 2056347)) (node (lf 3195139) (lf 7674611221371986198536) (lf 3195139) (lf 3195139))) (node (node (lf 8412490009117514285188) (lf 1080977173353726030) (lf 846770192461004842) (lf 8412490009117514285188)) (node (lf 12953575585) (lf 8855211866882985787432) (lf 12953575585) (lf 12953575585)) (node (lf 16443547813) (lf 1117002667207360584) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 801717703244398604) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205152083657170950) (lf 3449251) (lf 9002776801278559600660) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 8265042148516679974936) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 900814491930394668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 1062965520469164052) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 1116999920575774750) (lf 103364830920760) (lf 12013723795)) (node (lf 65425170178103) (lf 100060658843676) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023647) (lf 1117015860944044078) (lf 2023647) (lf 2023647)) (node (lf 8121131065) (lf 1062965523153518652) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478020865789331144716) (lf 1116999922186387510) (lf 7010609514903689986084) (lf 10478020865789331144716)) (node (lf 35738222026781) (lf 1008893184392413214) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1080966173606936634) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 720654015100207116) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174565) (lf 1117024659922944112) (lf 8781695107665167712298) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 7084387486198430908456) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 9150539936938691559502) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 8707718963693170966540) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 6936714440123032567822) (lf 1597575)) (node (lf 1044928033423917192) (lf 9150296712871999160344) (lf 9003074055346641010738) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 8855364989270316662824) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 116009215262728) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 8781532965983954173972) (lf 11476787339)) (node (lf 16174817453) (lf 1116976278928293912) (lf 16174817453) (lf 16174817453)) (node (lf 123709085573321) (lf 864791188308672558) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 1004406082002976804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080579607) (lf 878301994438541356) (lf 1044949473497514064) (lf 2080579607)) (node (lf 35737953558569) (lf 1008916274136809500) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 8855337975369133785142) (lf 14564368537) (lf 14564368537)) (node (lf 16846332141) (lf 738678308946083848) (lf 16846332141) (lf 16846332141))) (node (node (lf 106113677910169) (lf 927847087293972544) (lf 6936741474914936373286) (lf 106113677910169)) (node (lf 35738356146207) (lf 8855301933377975222302) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 8265096213702441074752) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 855771899526365196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 747685509006147604) (lf 10000343173)) (node (lf 33538124898317) (lf 8855211858086892765208) (lf 8707718990081450033212) (lf 33538124898317)) (node (lf 8560262142083443769480) (lf 1008900880973807660) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 116007872430092) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 105564055535644) (lf 1098968479770247204) (lf 10671480971)) (node (lf 1089973376418857106) (lf 864783491727163420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 900825483422728238) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 116009885696042) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 107215269134382) (lf 8781397866791225835556) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1080987063388209180) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 1080963974583681078) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 7010501413119470108680) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 927851487487967304) (lf 8707709970787567370278) (lf 1368227)) (node (lf 105015911309471) (lf 9150593953745941037086) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852630117) (lf 8855365006862502707272) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 9002749775282748817420) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 7010501419716539875348) (lf 11208302727)) (node (lf 103915460059277) (lf 8264979098121896673304) (lf 9002947964452679057476) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 7379562415175108132908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 122605076414478) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071629) (lf 819744752982736926) (lf 1044928582776586282) (lf 14027071629)) (node (lf 7852204069) (lf 94566456066076) (lf 7852204069) (lf 7852204069)) (node (lf 581655) (lf 136347495530542) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 1098994319501459506) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378259) (lf 13087260718) (lf 8560090981101837107236) (lf 1946378259)) (node (lf 105015911276715) (lf 7084324430306089467934) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 102263037722682) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 1044909887320424456) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 1008922877850550356) (lf 1098971775351849002) (lf 30239724216359)) (node (lf 581699) (lf 837761893560336424) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1008922871206674508) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 9002812825677532119052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 7674647256766074994708) (lf 110511187370119)) (node (lf 61026049810471) (lf 1008889885857775640) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 94566456328236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957436268774) (lf 14161281080) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46730922074131) (lf 878296496611885096) (lf 129753110380600) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 100064014286876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 136347898544174) (lf 2023575) (lf 2023575)) (node (lf 136905775554793) (lf 1062972120357503038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663780156267462668) (lf 878307492936286266) (lf 8707709969688055742500) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 6863008537417445982238) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 7822320312737077985344) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 8707502790911056789516) (lf 3326223) (lf 3326223))) (node (node (lf 57728185999399) (lf 136350381621368) (lf 936846584397103154) (lf 57728185999399)) (node (lf 1026937276495052932) (lf 7379562412976084877352) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 1008919574685155406) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 8707908114877520871436) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 8781415869095107444750) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 7084306412609045069848) (lf 1044938474622779448) (lf 90068884532267569981440010)) (node (lf 99135754527527676485861384) (lf 9150539916047970631720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 950362884595482632) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 954870333587488792) (lf 8781713109969049321492) (lf 1155085)) (node (lf 1974441) (lf 819741997224149020) (lf 1974441) (lf 1974441)) (node (lf 15101206735) (lf 1008906378532012078) (lf 15101206735) (lf 15101206735)) (node (lf 16175194345) (lf 1004417077119418404) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268893331) (lf 878307491996762156) (lf 1062977066146562152) (lf 10268893331)) (node (lf 66524279136297) (lf 123151745384476) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 1116992771199696950) (lf 16711885001) (lf 16711885001)) (node (lf 16443613373) (lf 846764700003172360) (lf 16443613373) (lf 16443613373))) (node (node (lf 123708011454623) (lf 1008911876090232867) (lf 7010564480006927826982) (lf 123708011454623)) (node (lf 34638576148511) (lf 9150485867354883948574) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 8855446067257749012544) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1062937482385784844) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 846764700808478740) (lf 11074117765)) (node (lf 59927477723173) (lf 1008889885857529880) (lf 8560172059089269456956) (lf 59927477723173)) (node (lf 15772278987) (lf 6863008545114027376684) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1004407179904008204) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 116559171977244) (lf 846768000148668454) (lf 13892837519)) (node (lf 3825623061) (lf 1008898681950502940) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 1008911876090232878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564565) (lf 1044951123436044330) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330573028832560971784) (lf 13086851118) (lf 6936741473815424745508) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 131949851967516) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 7822284280641524072506) (lf 1810587) (lf 1810587)) (node (lf 8523751521) (lf 6272640657369000624136) (lf 8523751521) (lf 8523751521))) (node (node (lf 3020234789) (lf 109964250038344) (lf 8781587019075087368230) (lf 3020234789)) (node (lf 105565935583390) (lf 1116979577463177246) (lf 105565935583390) (lf 105565935583390)) (node (lf 15906709733) (lf 8855392028460266979400) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 765688906225369100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 9002749779680795328532) (lf 7305658333200028598407)) (node (lf 11611185293) (lf 864774696439644184) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939107644646129676) (lf 8265006130714777223212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929871) (lf 122606285127700) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1712265) (lf 878307491057238046) (lf 97867272749106) (lf 1712265)) (node (lf 7852236821) (lf 5100650524) (lf 7852236821) (lf 7852236821)) (node (lf 1827033) (lf 1080977167783411758) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 116011630624824) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959676955) (lf 900827140072210486) (lf 846766893926121508) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 8264916051025648255006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 8265096210403906191418) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 7674692286165279014920) (lf 3178761) (lf 3178761))) (node (node (lf 127005875314855) (lf 116559172321364) (lf 8707709972986590625834) (lf 127005875314855)) (node (lf 1613893) (lf 1008898681950552104) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1080987063388209228) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1062926485121597452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490135177) (lf 3441023) (lf 855765297222058004) (lf 13490135177)) (node (lf 34637770711055) (lf 8265069170114444247064) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 927836089694666796) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 127557510103144) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46730922074117) (lf 837761900606865448) (lf 1044938478381236284) (lf 46730922074117)) (node (lf 105015642841239) (lf 1116994970222805020) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 9150422830154240180278) (lf 5973385289) (lf 5973385289)) (node (lf 136905708437720) (lf 1062977069569114216) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10551960982613777399830) (lf 1008908582051905594) (lf 8781505953182282924068) (lf 10551960982613777399830)) (node (lf 12953559227) (lf 9150404802561591132190) (lf 12953559227) (lf 12953559227)) (node (lf 8302034753247350751392) (lf 900825487046672448) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473689) (lf 6567707499954620760076) (lf 3473689) (lf 3473689))) (node (node (lf 57727112224777) (lf 819738698689249304) (lf 1098976173398360114) (lf 57727112224777)) (node (lf 13893181639) (lf 8265006128515753967656) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 8855446078252865290324) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490125) (lf 7010429358823966933006) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1138821) (lf 3490127) (lf 882793497424855054) (lf 1138821)) (node (lf 11342766217) (lf 1116976278524887064) (lf 9002857882564526833714) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 8265042157312772997160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1117009264277127252) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885787659) (lf 878288798956634136) (lf 7010609506107596963860) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 9150539907251877609496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192783) (lf 8855446056262632734764) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 950352990869733412) (lf 7584211049) (lf 7584211049))) (node (node (lf 83572884127876) (lf 1008913530189774888) (lf 1071961175657136190) (lf 83572884127876)) (node (lf 1107989974220161174) (lf 954868679756480540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 7822284278442500816950) (lf 6510288921) (lf 6510288921)) (node (lf 8523833451) (lf 630578718380752904) (lf 8523833451) (lf 8523833451))) (node (node (lf 105014166282383) (lf 1116999922454822970) (lf 8781587017975575740452) (lf 105014166282383)) (node (lf 35738356244535) (lf 8855274911780210950174) (lf 35738356244535) (lf 35738356244535)) (node (lf 827427) (lf 1116998268757835840) (lf 827427) (lf 827427)) (node (lf 3440925) (lf 8707529812508821061644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 7231970431693979353102) (lf 1409359877)) (node (lf 1053936882281627786) (lf 774702701878804504) (lf 1062953972912341048) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 9150666016837537234984) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 950340894631034892) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 107212987154460) (lf 846766900637040676) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 1008893184392282140) (lf 3691405331) (lf 3691405331)) (node (lf 16175079633) (lf 900822184887795758) (lf 16175079633) (lf 16175079633)) (node (lf 16175145169) (lf 1098994318561935396) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159251) (lf 94568939765804) (lf 6272640672762163413028) (lf 12282159251)) (node (lf 3825541145) (lf 1080977167783411740) (lf 3825541145) (lf 3825541145)) (node (lf 761883) (lf 8265096208204882935862) (lf 761883) (lf 761883)) (node (lf 137455329837244) (lf 1071944681372106760) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1008911880453079192) (lf 1080971125838446656) (lf 1044926379994841126) (lf 1008911880453079192)) (node (lf 34638307647519) (lf 86869874933790) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 1116998269160849472) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 738667308461096972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1062937482922655764) (lf 1105927)) (node (lf 11611234469) (lf 7379517368183718068248) (lf 8781587031169715273788) (lf 11611234469)) (node (lf 59928551710789) (lf 9150404810258172526636) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144620) (lf 1062972117002059788) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14026924169) (lf 131954482479132) (lf 1062940782262845478) (lf 14026924169)) (node (lf 3422855189) (lf 819749693805658140) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406036) (lf 954873077803057198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 122607492333618) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969714099905612644488) (lf 123156241842222) (lf 8781415881189735350308) (lf 7969714099905612644488)) (node (lf 94905178124558541550600218) (lf 7084306415907579953182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 8265042167208377647162) (lf 1728667) (lf 1728667)) (node (lf 8120967233) (lf 8781397851398063046664) (lf 8120967233) (lf 8120967233))) (node (node (lf 125905424130181) (lf 13087260748) (lf 8707664936990316838954) (lf 125905424130181)) (node (lf 1441187619047702584) (lf 774711499985092648) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1008916276150272072) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 8707628891700623392780) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 765693304271880212) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 9150449835259330035736) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 8265042159511796252716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 950362885400789012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 1044932980823097394) (lf 10134659219)) (node (lf 1499191) (lf 8456093724) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 1117009263874179118) (lf 2023635) (lf 2023635)) (node (lf 66528440393785) (lf 134154579509304) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 1062939679261130788) (lf 12550627467)) (node (lf 1548349) (lf 837756396002197534) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 9150593969139103825978) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8707745983091911983112) (lf 3178765) (lf 3178765))) (node (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8560226092389193351210) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 8264961092519480180776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 136347898544204) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8560136003903971360780) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 6272631653468280750094) (lf 1138823)) (node (lf 15637749925) (lf 6862900447727854010392) (lf 9002893911361545863218) (lf 15637749925)) (node (lf 57729796874309) (lf 1008898681950797864) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 1117024657439916144) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 8781505944386189901844) (lf 11476770955)) (node (lf 12953428137) (lf 1008889887871205400) (lf 12953428137) (lf 12953428137)) (node (lf 62128917192777) (lf 1080958477025542188) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 116009483042852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558232961156) (lf 92369916510248) (lf 1062957274937262148) (lf 116558232961156)) (node (lf 3825655849) (lf 105561572507676) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 864791192469504054) (lf 15101272277) (lf 15101272277)) (node (lf 2056379) (lf 8707493781512778776584) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140627843072142) (lf 900827140743299136) (lf 9003074047650059616292) (lf 8191210140627843072142)) (node (lf 35738356211759) (lf 864777994974527518) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 8855365002464456196160) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 765699906978791436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 8781496933888400261134) (lf 2483134469)) (node (lf 33538124898341) (lf 7600833261072361553944) (lf 1098986069003108408) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 864785690750468140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 950352989259120652) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 100066497314844) (lf 1044925284241702948) (lf 1171471)) (node (lf 837769598262853778) (lf 774711497837576220) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 1080966172666970158) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 950362886608748582) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 102265520603182) (lf 7010510435711887654948) (lf 1253401)) (node (lf 66524816023593) (lf 1080980466318344220) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 9150593966940080570422) (lf 614427) (lf 614427)) (node (lf 8523833407) (lf 6567779555349635563528) (lf 8523833407) (lf 8523833407))) (node (node (lf 352291) (lf 107215269642304) (lf 7231970444888118886438) (lf 352291)) (node (lf 106115691405495) (lf 9150539910550412492830) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852597349) (lf 1117002666804346952) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 8560027917512914272268) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 6567779561946705330196) (lf 4765048839)) (node (lf 103915460059301) (lf 9150404799263056248856) (lf 9003074060844199149628) (lf 103915460059301)) (node (lf 44535388872717) (lf 8855274919476792344620) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1004392886386851854) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10805682313) (lf 13087260700) (lf 846770199171924010) (lf 10805682313)) (node (lf 4094107669) (lf 1008900880973791260) (lf 4094107669) (lf 4094107669)) (node (lf 729111) (lf 109959619084334) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 950367285460631602) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711117960) (lf 136350381572142) (lf 7010564478907416199204) (lf 972865490711117960)) (node (lf 103916399648939) (lf 774706000413687838) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956932425629850) (lf 1008908577555447866) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 9002812823478508863496) (lf 3227907) (lf 3227907))) (node (node (lf 1026913085091496068) (lf 1117005970372755534) (lf 1044928579018096682) (lf 1026913085091496068)) (node (lf 12953559201) (lf 9150359772062875484200) (lf 12953559201) (lf 12953559201)) (node (lf 15369543845) (lf 1008919572671742028) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 6936777489418304241676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205152083657170948) (lf 3506553) (lf 801722101290909716) (lf 9740205152083657170948)) (node (lf 8707709974640019669132) (lf 8855337958876459368472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 1008900880974053420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 116009483894820) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 89620801896478) (lf 104464342564920) (lf 12013756563)) (node (lf 34638307680295) (lf 1008906378532012060) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 123153758814254) (lf 1826967) (lf 1826967)) (node (lf 66528306077753) (lf 1062972120223285308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164980977407000588) (lf 100066497904694) (lf 7231970443788607258660) (lf 10478164980977407000588)) (node (lf 4094124077) (lf 1080950779504082974) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 1116994970625966138) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 6051171644292049518604) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 1117024662070427760) (lf 9003074050948594499626) (lf 22542605918217)) (node (lf 954873085387358340) (lf 8264979106917989695528) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454227529) (lf 954876379156611150) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408201) (lf 7674728317161321299980) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 8707601871202370748430) (lf 1204363)) (node (lf 1400875) (lf 711652312464211992) (lf 9003083062545895768114) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 927833890671411240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 950352988990685192) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476885643) (lf 878307490654584856) (lf 8707800032884510294036) (lf 11476885643)) (node (lf 1974445) (lf 756691601501437980) (lf 1974445) (lf 1974445)) (node (lf 132505178595529) (lf 900819985864507438) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 950363985986175012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 864785690750451747) (lf 1062963872007028816) (lf 3691192343)) (node (lf 35737953558553) (lf 1080973869248479260) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272265) (lf 900819989488533558) (lf 15101272265) (lf 15101272265)) (node (lf 16846332093) (lf 747685508200841224) (lf 16846332093) (lf 16846332093))) (node (node (lf 123705863954585) (lf 927848738507571264) (lf 7010528451209908797478) (lf 123705863954585)) (node (lf 69823350956079) (lf 9150449838557864919070) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 8855392024062220468288) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 882793497290637324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 765699907515662356) (lf 11074084997)) (node (lf 59927477723179) (lf 9150359763266782461976) (lf 8781505966376422457404) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 1080958476085477420) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 950362884863918092) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 107215269134364) (lf 765703206855852070) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 900812289282998300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 105558217064494) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 950362886877184042) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 109962102112302) (lf 9002758795676143108132) (lf 10330573011789929414664)) (node (lf 34638710399027) (lf 1117015860944044060) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 1116992771602710582) (lf 1810643) (lf 1810643)) (node (lf 8523817073) (lf 8560027915313891016712) (lf 8523817073) (lf 8523817073))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 8781496947082539794470) (lf 1400995)) (node (lf 864796144299327646) (lf 1008893186406088734) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315693637) (lf 9150512912042392404040) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 747674507715854348) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 7674584206371291693076) (lf 11208351879)) (node (lf 130304812884139) (lf 8855274908481676066840) (lf 8781695121958818873412) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 864785691555921964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 1044957718626762766) (lf 15906676909) (lf 15906676909))) (node (node (lf 1712269) (lf 878301993499017246) (lf 1062942981286101034) (lf 1712269)) (node (lf 7852204053) (lf 100059182383132) (lf 7852204053) (lf 7852204053)) (node (lf 974871) (lf 8456339502) (lf 974871) (lf 974871)) (node (lf 113039213253971786519593014) (lf 1099000916571226162) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1946378251) (lf 837769597188259894) (lf 8707664933691781955620) (lf 1946378251)) (node (lf 105015911211163) (lf 7379472335485979164702) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 8855364999165921312826) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 1062924286098341896) (lf 3350935) (lf 3350935))) (node (node (lf 30239724199943) (lf 1080980469741125716) (lf 7231970447087142141994) (lf 30239724199943)) (node (lf 1614019) (lf 864783491727212584) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1080980466318344268) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 846753699786588172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10268778629) (lf 3359103) (lf 8707664924895688933396) (lf 10268778629)) (node (lf 34637770743823) (lf 1080947480969445400) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125265038) (lf 8265069181109560524844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 116011094507580) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46731190509587) (lf 92369915854888) (lf 134151156957240) (lf 46731190509587)) (node (lf 93696104703966975552176150) (lf 864793387331960860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002143725928598) (lf 7084387493895012302902) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641238745) (lf 950373883738456132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020038557708) (lf 900827140340645946) (lf 8781496945983028166692) (lf 10478164998020038557708)) (node (lf 4362575901) (lf 7084369466302363254814) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 8265042170506912530496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 720657313635139596) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241161) (lf 136352529105016) (lf 1044932977064607794) (lf 57727112241161)) (node (lf 1630279) (lf 864783492532666408) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 9150666037728258162766) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375437) (lf 9003056020057410568204) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 9002812826777043746830) (lf 1597587)) (node (lf 129205167038635) (lf 7822176175558769311768) (lf 1062952873400696888) (lf 129205167038635)) (node (lf 128106595147973) (lf 954855488435683368) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 1004406080123928584) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 24740957888523) (lf 1008913529116033048) (lf 747687708834709540) (lf 24740957888523)) (node (lf 1974465) (lf 864777994168942620) (lf 1974465) (lf 1974465)) (node (lf 16174948559) (lf 1080963973643681838) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 1062965521542905892) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671562903) (lf 1008900885470511148) (lf 1071984265401319528) (lf 10671562903)) (node (lf 66524279136281) (lf 131948912148508) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 100064014467126) (lf 14564270233) (lf 14564270233)) (node (lf 16443482301) (lf 882793497022201864) (lf 16443482301) (lf 16443482301))) (node (node (lf 12953329817) (lf 1008911880586788928) (lf 9002812839971183280166) (lf 12953329817)) (node (lf 69823216705591) (lf 900806795349000222) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 9150593972437638709312) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1071944681640542220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 855771900063236116) (lf 13221601413)) (node (lf 59926403915789) (lf 1080947480969199640) (lf 8707746011679214305340) (lf 59926403915789)) (node (lf 13893197963) (lf 7084369473998944649260) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 950367282910494732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394254614662) (lf 116561319460892) (lf 855775199403425830) (lf 927828394254614662)) (node (lf 7852204083) (lf 1080956277062172700) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726246480931749908) (lf 1080969471201902638) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712114419) (lf 1062965521945559082) (lf 16712114419) (lf 16712114419))) (node (node (lf 84122774184073) (lf 113260637044782) (lf 7010528450110397169700) (lf 84122774184073)) (node (lf 34638576115755) (lf 136347898544156) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827027) (lf 8265006138411358617658) (lf 1827027) (lf 1827027)) (node (lf 8523751489) (lf 747672308692598792) (lf 8523751489) (lf 8523751489))) (node (node (lf 3020201989) (lf 113262784528460) (lf 8781695105466144456742) (lf 3020201989)) (node (lf 105565935550622) (lf 6715389554328785485864) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443580645) (lf 9150539933640156676168) (lf 16443580645) (lf 16443580645)) (node (lf 3522869) (lf 6936741460621285212172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3309935) (lf 6567788569145960087572) (lf 1122313)) (node (lf 15906218149) (lf 7600923333064909127704) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114897932) (lf 8855301941074556616748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856897103) (lf 950349691261059092) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1712289) (lf 900827138461597726) (lf 846774597218435122) (lf 1712289)) (node (lf 7852040213) (lf 113254932529180) (lf 7852040213) (lf 7852040213)) (node (lf 1777863) (lf 1117005965339246638) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 122608700391480) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 107214598144054) (lf 855774093315080228) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 8855211861385427648542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 8855392020763685584954) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 8560136001704948105224) (lf 3211529) (lf 3211529))) (node (node (lf 127005875298439) (lf 116561319805012) (lf 8781496949281563050026) (lf 127005875298439)) (node (lf 46734412161093) (lf 1080956277062221864) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1117015860944044108) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1098955282677432332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490266249) (lf 3473791) (lf 936830091722686484) (lf 13490266249)) (node (lf 61027123585063) (lf 8855364980474223640600) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412365) (lf 8265096202707324796972) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 129756533358700) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 864783498371137576) (lf 1062952876890751036) (lf 5704458261)) (node (lf 105015642742935) (lf 102263037575196) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 837769594705231926) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933528) (lf 1099008065611399276) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399822) (lf 1008913531397734458) (lf 9002866882067200196644) (lf 10551960982613777399822)) (node (lf 12685107373) (lf 819742002056183838) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714764448) (lf 927847081589702720) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490073) (lf 666609714423037964) (lf 3490073) (lf 3490073))) (node (node (lf 57728185999369) (lf 864774695634042904) (lf 7010609522600271380530) (lf 57728185999369)) (node (lf 15503794375) (lf 8855301938875533361192) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 9150593983432754987092) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359055) (lf 738678309348737038) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p36685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6e557937d17864d6c5a086c717920ddc9a953578a0212ac9ab5385907e4e0e42087dca7031b749bfc51d0c221c029bed37f26fa4dd243bc87910ed4dfe0d28bcb26fb1cf414f8bcca6b74df49ad819917854d6e9ad937d8ae24d64479870f0d7e4d3c5e5937d07621d045e1537d82c615c4935835f024a04ac159537b876a04ac9355359a6b24dda9bcc5130abe15fa9bbc6c717914dd65e593738ada4d3a9b8c3fd08694d962b5838b02ba05f29aec2a505c14d661b386b726b24d749b28bcb26de2d040ce934ea6df2abc9b7855b0956054c9a584bd0a0228640d1934ea6df14642ad84ab01e603ec50c81a3029205142c184f500be11ec5e387010bda10ac5e284fd07be12e49b6c41d26d7204c9b4c8750fdd4d96557855b09561adc27d936526cf040425e5365a6b22abc2ad8367102a21b43c3936316824d941b3817102b20df45e0536581e603ec50c93498a424d229b1c81510da1e1c2ad815326c304040b8535d955e156c25583670d6e15c42b68b411796054c27d935d26994d7e4368814a6bb0404557535997a22abc1b38bc326a62d042b88bc317a22abc1b3935d177e0e4c9ac535d86ce2abc5e88bc326a62d041c183b5025649ac1b38aaf17a24d4c9ad8b40a6a70e649a9535b8e82066c5e55359a6a62d049ac8741179521ee43a887aa6b314642ad84ab0d6e4cfc0cb8101061a2864280811726af12f409c9355902621d43bc53538ad2156c25586b702a604040b887850f0e21d44368791102a05f426784bca6a3204c43a8790a69f146499f534d897a4d2e40a886d0f0e05c29a4c195023e05229a3c12302914d1635f86c50b514d0e4208796a68321d43c2533f8ac215fa99ec78f10f21f5a99dc15324de4ce60b893378f1e21e43c15335823e49aa999c4410a9d4afe2b692bea663144c37e532f8a0e15da961c08f25851e7e034879f10e21d722f3c5e90bce13da996c6390ce94a760da85e925394cae2d0859500aa0792994c03b01594c9e420877ea64b16f430d53238b7e186a977c5bd0cb109b613692eea643147437e52fd83724bf298fc51d09ed4c76290814aa63718cc11253198d621bf298bc6a30b7a1784104861a90b706e442d53158c5609ec044821aa627178410492e8a62303ac157c1b9055d4c3e2ed8674856b06e415a530d8abe131a985c095044d4c262ef842ea5df00ec9775307811a02b2982c0eb260700ec083464b8c4e192a980c24b045110062008020a5ff06e42ca859d03d2004415b52fd801e005c0f48597056d4bee28884f6a5f316fc30e52f780861304087529d80b6079a381c04325391bee37d84e10e052136433884ca5eb059c0b280208ed321cc3b452f38c5a19623a5c74b00054bc60b2835e8e9b1d3400152ef815a1c8438c808ca4bb06cc92e4781811e02b23adc13b0e5b1d6c3c047258e4a14ec39652ed80b613da975c5db0c390fd61eb83f484cf06cc01e826703914b0631381af010e114c96052e980ae0792973c5cd039706cc0e552c1a582086a962c1b32589216e07592cc8eaf1d5c42d52e590e21e7a971c1b3008a173c0e748538b6a114c325462f90a619220efc62f0c62153a096c5a90042077c2d480210dc204b418541d18366173435781d100120aca3d4c7a110e61ea23b6c20103664b840e6858b0b1a1db2970c005000e07942ca8226a5bf18cc11352dd8366001c0e852d983664b6296dc1b303a14b6601e81d0a5af0f5c02285cf07e14b561eb80450b9e0fca969c3d7008a173c1fa48598366170c0e547a790e21e9a3b6c1e5001e089a3a9c76d0ea6216432552d1906a1db2967c563098d1f9e43387e6a59b1abc15a52cb836601142e781cca593215c3cdc8670f354b1e31e809904514b162e686af056a00240e852c38c72089a960c6490f4e21c442952bf8abe143c2be52bd835e013413981d8a57721e43c752b98b8e1c8a95bc4d90f2621b441052b58d5e1b32959cd790e6e35f2917d2ab08261bc491752b1809617540ec52af979e17d463552ad9af60c8c53852ab8de21bac7ac52a98b5219c432c52a790ca1fca311c56d0a2e128c2be46218c46162c31052a58ada12b428784f6a54715b428c857e884b15bc944441f884a107c27b4e3b9c7638f427b52a18c76089a31ac6350ce54a7e38987110b5110de0b08020886310dc26f8430a53b0f5c26085cb07e918d631b86350a9d4a6e28f814aa533147c0a64601907217fe43a88128b0b18042c285fea52f156c25d816f252b20544368786a527155c0b7857725231e1443a8838a51f10ec22b528d8e1a16a2945ce35078a38da3acc88108ce1d6440352878a2e15b424a92870a7215ea944c3fd08ed4a1e1fe856d092a11ca33dc639045519e633d85950cf14a1609d92838f1e21e43bb52818a42053293fc15906e20d120a7c63d0a9d05160a784e3028949f61a88097045149ee20883e509260d763f2887310150d6e1ae854d06b549e63138646a4ef0a640e68007044d49d62e9862b0cd949ce2df8618a4e349c457c836b159d49c61b68379189949be2b5815324c949b632886570b5149ae0b1818aa4d313c427080810865499e1e9848f091a0f92932c39124c1498e34486852491293e527832306223432527ca67061a293a930c11902f9023604680910a9d497e2d0858d24bb01040e841c381d60aca0d5c1ab0385) (ReplayFast.packedGroup 6 0x61c3bd52a98d6e1b1c642928981f24d5a3bdcc75022e141c2ab8565124e24a439287270ca6193429b8563190a12ac07d81390eee1de43bd887910ea21b43e0881310760be417884bb265e1b3c15183df08f611fc35a8c6d18fa4aa494453f1860a312461d81d518c628e4196892718ea4fc4094940783c242ea9f8c305189230ec0ea93f0a80b058c493870f023e50141da93e70dba0d7c1b0830b0556501aa02c16318ea064c1828c491876075408f93f18ae2249c0c480bd0172033463e81e108fe430a864d3e927e243243a08b5ca7fb1c949fe86fca59f1b1c96750c9a80a4324a04874119115026387816306c20d7c0dc93e70556501c09586dd0615501e04a805725c24ba42cc8020a1931c3c0b1940506c2085c1af82a3060a1d04621831507261b548648a33022e0bd43e2886d0f6e30d41c9857103aa0a1c142865b0cc619a40578c8718ee06442798aaea80b0c141c283b50e82310c61a83150daa07548648a33022e0be43e088790fae0ddc1e354038a022f32864c1632191500639f8c86a193047c1828c43186a075448f85710326062405e80b9054203340608c7703c2430c7c68669219231bc228869b218d4ffe8da84511f714fc69f4830516aa31849f893ff27ee0c9c51653ff860a0ed41878c3ea7fb194c32693b4a7e331740b1870f27e20d849fe93e7012a04ac36e8919044e1654974830aa7fb0c1462e8c3f27f74fdc51693f9985e1b541d481d527e94fde2b8933583264cd29f8c3050e1e0e141da8c3f185e1b540ea93f527e228b29fac1170a0e0be43e088790eee4fce07c8138a7e3315c18283b5187e30bc0ea8385023e058c2b88193031202bc05e8c5908fe19a436a8569100e0bcc17c82a309aa0d8c236821710120a343ddc7e10f75201e2b487c70f8a2104436880710fa11ac2968734a7d34fa4631874719154fa639d93e8a7df075417c53ed892e10929f5c28b10fe1ee643287b8a7d31ce462e4bd1a50605f25e1c0fb02e10c161828bd08d434e5c09c43058d420c140d28bc2a7cf15c4095816303214f960ac837101f205c29f1c10300414f8636185a8a7bf07941844bc78202156c35d934c860b2f44350856d178d0c0e18184f506092f2e08a93568d431a845e553dd824614540a453db8a7614f41af537b8ae24dea9ecc56d27594f5e03e9298a7ab15b45e253d38bfe21aa9e8c07700e200829e7c15d279b0bd49e5c34527931f0c9e3c8750f954f1625583df09714f0e43c87c0a7630a948f953ad8a3615fa40ec879103a13629bec515098d4d2e2b684a10a2e15ea99fc2c121491f7e3f087dea51b21fc402c86510092f3e2788432979b03ec09c4bc98ada4cfa350c6a1179e1ce45e84bc78d422f3c39b8bcd0ac22f16253858097871a845e7873b17852f06152927e977f178430e4b41811a0082557c49f08ed23ce36e86fc8d431a8494688f3034a2f2a50cc60b272216a247ac37d276123ce5e8873d179a4eb45a0934b0df62abc2ab8bbf14324a345e8856911e623d4308860b0c062f1c5e286fd26fa144c9c88bc90b5203ec385872706ce0df49ca83a517814eb6350819925194dd626a8136978f1b649a586fb0bba2efc50c88f311ea18443058bc50b524df49c846a1a6ea2efc50c8bd1269623cc47a873d0df62f34308860b0c062f149be93910b521b6438586fd0e46144c3508bc907da2f1c9d683df22154e46326870d0e454df6283856327222f22935c57124d5438e0af8020977f4a340cf8bd10ad22abc8718b4102a64d2c29086fd0dba2efc1d584ed24c21e3c43c87830df613d40a4934f01e62f2c2ab817106ce1c94351937ca1c74d2c29086fd0dba1b6437d85dd09da13d49468bd1032a05249e18bc1269e2f2c9be8bbf26961bec47988f50c22182c5e285a90c9a1c34391856303862f241f68bc7054a0f7c87153c389da13d4935c3b124d54c36256930c8f331f843cc53c1a1da440c16a90a6a51b4a345e153bf80fa1872946d34b0df62f4447988f50e821cfc5e58bcd0ac215b428c860b0c0615ec37e86a10db24a3439153bd8f260bd49ddc86d0f894ee641d93b790da1dea9dac6db0db216a29d9c4a70af54ec63878726a75f045c1ce93aaa6b315940ae8577106e21e408a83a126b14eb62468489179a18445e2535ba6b61e3a9d5c5070aca05749c9817ca75300ec083801701594e9e2b284890aed4e9605e8472a74712b426353a1895a130a9cfc841107d4e760ac836d02e14e6e09c939982e24e5e9a08778a72b054c08a933902f94e4e9418138a72315942a984ab155e2f1c07d848907be12ec300932ea71f1584393534ba6962f429c6c10126994e2e07d934d89564d329c4c2a50f2e49fc42087d0a70f14840a4537d8e7a2f329bbc31105e94d6e43c8836a6b31e3c0be53538ae20ecc095818aa68f14849a3534b955e4d649a98a1926b62f040ac86b70d8e2f2425581010a0212f41b8934aa6b3156c9bb5353955e4d6c5e0852106e24d645e186c717924d4c3a08b41179615c40cb933ea6b34d649bb53798ada4de29b7c8410f1605c29b1c161016a06229acd35b17822abc1b881590e1215a49ac86b70ab604049be88410fa24d8c5a0819507a20e141d9927f054a2efa9b1caaf0ab612ac35b936f179613ec9b184bca6df15b49b7537d89561e2c40c883102ea12fc2998449178d)) (q (ReplayFast.packedGroup 6 0x3cc08092cf18b5130e08f819309861d6603e92808987247448c8bd118b2064c08f85710aca148462a941107f2130c36e92810e024d1c37e807100ee180c3638407021e12cc27b44c39896318c2618709187e1b5462b843b185e19a43ac873497a3064c08f8571017a06240af816127a24a025adcb5b18c6317c39b8c6096b7318c182818718c22d6c3e08c5d0ac228b42868c4b02b215a45e28b55284e04541d28bd0978b15b40cd8bc496b731843e087c518b91df62b883fd09324e92263c4ab0975130e1d18c2e830f0c140c38153098e15b42b0877d16b64fbc28c857b2766128c19084c3287a045463a8c6d06ee03e42ae939b8a164e6aa1ec1870efa2d6c26393ef0ac214649d98a3909870e6439f856b146a31c42ae837701f24e521f4c4c307d219629f7c2a1060a1df45ad8187098e15849d9850f27de506451c8c91190a0454a1bc0f90ab650d635d9356a7df131c2b093ef276715b49d95419865e0cb451b53ef898e143c5ad81870efa0e641bb873b0ad628dc64180f90ab64e529b3c54309ed3d1e9a087d890df1d14647477f8e761dfa3f9c5f30bee31a23bfc73f19191df626385610ada061c387830516b628b408a877d18c214642bd84a3094e0c9c62a8c5f0a1617d4a0c8f4727e51df651681530a1a509c3bc877d0efe21d443288410f0a1fcc4378a2d066614349f785612832143c62d8c630ab603ec9b3836702e15066516856d0af611ec251849d18aa3164032934f87f2106a619c56d03424d3a5adc4c70f8b146c3c7c5610ada5062263c18702a61c3c1828b5b0f8a30cca1a8a33065a0454a1b878f10f21ddc3c18bcd09f2140463f84ad0d8e31bc2ae84c6a86f054c2b59436979b2f3409c8c7f287703cca1cc513259d50d661981870f8a0c143a094350a0e28e2a1ac74106ee0c842ab81531472045407c939a9867061c3e28b5b186614840a9856b06ee5074a1a86c7285e31fc267855b02e21e1443a8791286f322c1cc817ca86b1484a0e8377286a23cc6215435a67650ce2ae8c6ea85f1adc3638c7f24c3156c9a64c3396b6498427d8305030e1f1426784cd0a0630ca770c5210df930ce29083210e8230cca1786dd024631b464284ad0d8e158c26186ff18ea108c20f86111dc21234647542f8e823122619c3770642155c1c8933b283603cc9678c32a4c32d6c29081870f8a0c1493086dd285d50c638085df09ed50be2ab815306ee1d04a12c6fd27eb1adc363938d19094986290855702a615ac19083770e823124932933b0f1e03cc0808879259e1f5ca098c32a1931b1c86484ab18b51f160c38b5b060a318c62e873d18be49843e283ad185d4986193830f145a498461f47c598ba1cf462f81530ad61f1461f9261145a0454283817d25064fca930c6dd0a421bf438093f50c2250923e2c1530ad6498436a81190f2621b43e293ad185d50b616582c502e12d6e5ad942d28191d4600188350ea150b6a168c910e822d6aa16c74716b550ae08a8138a6fb12b42b1937c898f158c39384c706ce03cc0b854298ad60eac9304b5b96b63172a13c11506664fcaa12cc552823122462b4b5b8f8231825acc56b074e49825abc4f3028d061e18281870ada1584a088b5516b64d3c28c857b064211ec0d084a7093a128c5058b5f16b22d5c07c83f900ca142c2fa813508363d1e953877c96b7061ca088b610ac2508c5058b55060a0cbc5ad8f469033210440c4b5b8a1a15842b6934b094e2d5c2bd80650a1e2d6c255855b01f604d43bc887510261aec25e54238ada146ca0cc1a10afd3d1e3a28b5e827b15b409e4f3b9ed63cec0f88f468fff21e43ff5411833615842b68bc505414b7e0db92de827b066c9a74135827a133c09a53ef8ac217cc2fb8c5f269631529d6c3a927dd4d9e36885610e6e1c9c62f86b726961bcc2fb8c54a66b15842b681972759061e0c38b5d050b2d543a08b62830f061ca08936706ce0c141909419266a28cca118285060a28cc6458c4307265082a11c385076a322c6219421986a1b5408b941b83aa504c17c93c30fad4cd62b8941b2669507e298852502e150760798101259e31faa0dd419060a4d9c190816306ce0e141da8c8b188630d40ea94130fae21e43da811f0ae2064c0c480af017a0a2c3348c76a8331dec9b3830506ce4fa419087411472312461d850701f2045ca098139282f4edc3ed52cf895a4b3a9f4c1630326148408f93e8a82b12ac27f81010d76156c25e5413871e0f1aa08d367281f502ca06cc890e76322aa05c7470e823242a04c74318bd4d9e3bd9366a7f7064c9bd536798c631741828c3f061e4d9c9fd540789c613d437e54058db6180c37c53f58aae15943638c5b095613ec86486010aed4fc627b86f90c22101a9b3c305187e0c3c63186d502c60e1461781d526ce4fd451653e98ae20624062814ca6cf047c1828c3f185e075418789190ae2064c0c480b9280d432635b86c726ce316a3e0c73918c51ede1f484c2830f4fa48648c9116c6061c3bdc3b5050b4f9c064937a830f318c1828c8b280a28e40b185570e1e31240c3835f06c20a8c10b8c3b022e141c1968565071e075417887c10f8a21e44368777106e1edc09d932f050a0a1c032847b015e196c2328c6d084a31f20c3cc630aae501451c8305065a312408b92a902c615c4387838518761d249f881d5191e) (q (ReplayFast.packedGroup 6 0x21c4417474b90e21d2a36bc8690dad16264228588905f210c2c4482d908e1622299c8330a6520ae4178532905320b42994827906214ca412c8290a65208e415853289b3208c26c4821904e136240fc82109b11fae41284d88eab207c26c43fb8fd60fea001c75500051d3e3a78002a89b17540edc1ad03b5512e08c817d8ad605f2a24c5070aef15942bb544786aa5116a19859d0446510e00b82b4a883047c0c552658ad649923dbc5630f6d509e2909426a823147ca085435834a4f5298ac1af26294c2e0db930aa5d306d497452c3836e4b0a966c1b925994a860db92a08cf706dc33d41cf8366073a1f6c3d707d90fce1eb83f28d6b12c435a527d836e49f2078c4b301e107360d981cc839306cc0e441e7836a079a0f4c1b503d1088e0db82228b0315b42c0457f8ada15fa2bec56d0af915ee2b6857a83cb06d40f241e3836a078a0f0c1b503c1132625684c8898b12b4262444387b6110a1f7c3d707dd0fc61eb83f088e715bc23945838ada160a203c3d9080d08ae0db822aa86706dc1124229836e08a2113c1b7044d11d62b7847488e315bc23844778ade11da23cc56f08f10ade0dc82b6856706e415942b183720ac20e1c1b9038550be0919280831f15c40c741898ae206220c5c571031506362b8818ca7cf0ed49f35313836a4c4a963c1b7258d1db6123876ca84b17b437d54218dfa1beca0286d9143106462b88190a83b0ffc27b541b87fa126421a5413802204329d5c1152755503628e86110df150269b180208f6f12b436587b6a7eb03fca1a53eba81231829efc2d705be45729e9c149029a040c9e853638ae24d8a9d2c3dd085d4e0e1da812b060d1ff642087fca6d34da43fc52838246052a938d36b082d21be9e986f2816b02d405c802090274e6409a478f832e4dea3c2c56b022a05f23bfc55b01f64e723acca3501f632020c3c7590986061c182878f0efe1e14289851910251e1618284c30642130c3c78305030e1d64437836d24e24a0c51c8c8b17921e141e3838b03362d8a3c2c7d910ea1e149f2855d18e94a0ea00873f0ac215b42bd8bc9146a066c2518b5f250631a23c7c4c327061e3c290851b28191e3e9c193a50f1e322a9d2c4c30eb24e0c3c7940090df313c39f8c528eff1dfc4378c90a7131c3438585a8a707130c3ac92718e821d246474759a7121d6429085130986146418281871027147440992708fe321b43f844bb895603ec9ce9295097549c66338c4d18fe28cc41fc065065a5112409c813065a1d0451c4813a74a1d04a244759a712130c0c38305102618449fc8759064220fc6458a33189a49c40ac938318861b7437c86c7283a31fc280942ea7070e349fc942097a316a49a286d90df120fe19086110aae4e940ac836d0e8228e42838bd118920e1c41f4bd18dba4fd437c483f8c22045c95486f90d9e506c61d47cb8ca6504a3acc81327f24e2430884c3030e509c5e88759107e322c9388c43071a4fbc3e58875259f1f641e34bd186420c123acc611274a0db42ab94270e8231245e8933b0eb22d8a5e8c0f302024b3c6424759823e064c3ac4813a712130c0c3830510260c845e8938309864e2418290c90642319c5198065288a31fc96780f3026a1de443a878528664e729c1c4c32712204c182818706422f448648c4c97a34e942ab874118da28e4a248065259e03cca21481389860c141908305030e130c9c4881317a243246454bd1860a061c2619389102620fc1b6838d17a250923cbc79727060f1a5e8c4c3060a061c9c48813107e4cd41c687090326248448f8bd118ee322c08f8305186a19a49f586dd25021c0437e934700e2180c42d93dea7d730d464585690ae20ee4621818f0daa075405793eb0e6920fe6198c4c90270c849d2883f06da204ca12c3bd0706486241fc36d02b2155c1c6838718da312428186dd2849204e409838d071230ea409c81306da155c2b285030e8224a449383c70fba210441f857709062f4463e53a58e82314a9c4c4c3030e0c149c493a4a8334e74a05cf47078d4e269c48517281d1e363f0878ca7135104a059389281a143ca0c94490e7628dc63594471905512651c8c6d190a511e03294458ab603eca21c135272e4e72a20c51b281d50fe43a878527c94a0e2858065022a04ec9419364a87b15845e254138c9a16a2a08c11f032601f40a353f98ac24d2a9d2c4c32816130c864940ca713314439d8c5296b70c54a0948138e8231b2261cb5b102631742b685610a3215ec251830518aa130c0c38c4b2712157462b5389945a01949f2832701f21e1c9db8134a65f1464864c5612765204e182818716b6130c409881598be1cf463148139896318c51681590e124e2461f88150a26147462d8c55282203ec25585070aae15949979293106e20e443c88751052204c29984bb0892315a40ac6dd0a0e155c9f2832701f21e143c3887510da1de440a81352192019437c861118a94e26516831b27f1130e5ad8c6309864e229a6c55b09fa4d32261c4c30e7a317a43dc87b0f95130e5ad84c3271330cc62e44c38aae2d6c29081871896056463184c316aa4e2462a8611094a01f421a84f106e24e9437c86b70d8e316c27d934ca713155c29081590a064e2461f86dd0dfa1adc3638c5b06e24e949a65389874a1c240ac93892851509e36e8700a7df1c241cf8bc0a74b) (ReplayFast.packedGroup 6 0x4a9c20d4c2f887a19bc2384b5582c60642516c017020d1b9e9b584b88bdf0ff423944c3a80a4e24393440d87f211a2030c06108f630fc9f98c57187e018423d8a2d03362d5456581150aba130c2b093f926023154630857b0a16143c62d80fb081a17ba261cc57187e2b2c516819b16aa045403084c318be122c2408c5518b2145c03f941b0c2e318428680f9185e1b9a980c5190af530fe261829d187d49c601f80aca1cb04540a9817a987f4c0462e80610986439462f861318ae122423f8c55187e316288dd33702f54396247848718aa3164821c07f0a3a185ca0d4c3f80fe1474a0d4467a51a119a48cc3df098e1154356c7fb102d018e2ac90e480c30184356806318ae128c62a84a718be127462c8a2d0a16246463085f1187e0fe4565855d208643961ef9271098d438e4138880a087316c625c50f1791247620b936908a92466356806126e51f0607481888d5b31743e086ac8dcf0cac09c46ad945a3174283806300c2130c48c891d18964d6441d93b70d5a017c0398079018e04dc089811516aa4d8c87181888d5b317462586e718b61ab46304c638312058c1dc46e798c22b2c2ab8a2d0a0e4d6441c85ff098612f426386b707ba4a5c3738c54989728b461fc0f91595018e031856100c21604031ca2d18c6018c1958c6080c70184631806318b630fc82185130ac61b1c9d0911b0086041c15f80eb21c930fe5168c63065603cc0318c5b28723182098c5cb07e1018e62e8a2d0a0e4e2c0318c630aa615dc41c85ff2635018e62e8c610262018a433c3df2121018e9c58553145a141c03084c31e4215dc03f8839107631542ff87f1276e12f409b86b709aa018a098d38b18ba154c516850718c6018402f81310aee20dc41c92bb26822b2c4338b55062228b461f937b1895219e0a9886702f6027405780e0a7e715842c053d38cca11b29c6c5190b054e2e07f8a2ca1e310ec2344c6380c243c209dc12501e10186516806118c20cac09d482d8c821c9209dc13b159628b40308c610a1a4e340cd84a3094e12745aa8c5718aa317c62c811508760fe407c81390eee1ffc233866118c51d462ae80fb28060f7c0ad46e787be315a36bc751105904ee516806118c20cac3738acb0dae0184630819b16aa28b408a850d185e04ea373ca2d00c2318462e832b145a2b2c958883b276e1b5c07c81348daf2b2c0308c6127a6066c5aa938b081b28b408a81530ad61434255855b01f630bca0193eb18aa1b5c3c287910f3217fc26384bd081a1b9c41053eb8ac24f7e28b857a985f054c3bb92bb185d4f4e516806118c20cac9c6d38d18b6158c2568a2d159631749588839268220dc3ff8557034e4f4c26a8117187e4f7c625d3e518954f7e2b881630e1e4f9c2a780af017a10e42348c58a7a728b45658c5d256220ec9db806118c214349f953ad8b820fc29cac68108cd4e365168acb18ba4ac441c85ff00c25054630538b98b64dd62af850f0af54d66a24855518ad4c6e37684bca6034fac62e52e1808a173c96d52c18876119a958c5572891246e36385130df64e849d1860f0b11018603086ad8a26130c36389170df6183ca1c85630d59245e30b86fa8d5b16249d0465d89e21c022c4c04307e1036e2b193a081431b1c37d4061959628b462d85010ab603ec03080a101b6315c2c4857718ba066c2518b5518aa04542f7c3df026e056e9aa84c6814301845658a2d18b603ec2ad85010986315c32e807f18aa0f7c263881710364a9c39693750831018ea12841a80c32b2c5168c5b01f6156c28084ab0dca246c48b805f18ae19742c4857718ba066c25184a7093a2d5462a8c5f18b215ac0a9811500c2018c1ef83f9087621a426380a11022205c40d92bb0ffe1f5440e92a70e5a119c3568417280617bc0ad458998ae28b462d80fb0ab6140426188390bfe131c25e858907be1adc62a92978a3a185c21984f10dfd19765658a2d01f6156c28084c30cba131c40885ff257620e42bb8c5d03362d540a98115185f05f436bcc2f075a318a32ec3dd07be197462a465f8cc2119a32ec6170861162662d8a2d07ba03fc26342ed8b820fb20adc65f0cc219742c486d7105a0bb43a8815b0f094a4e1fe842c8987130c565527b806a00e4262527787fa10ba557c5c50b8e1be4278842c8fef115423387ff0fed28663018a1890f314549e943e9895a0fa243ac3d324f521ce2ad938c90e315ac9ca486d8ab64e2a434c4ab252d219e2b2929290cb0a4c93b48618daa4eb242ec50726b1215611c92c090a30b749ef48478ade2aba422c1b52635210e0db931a908306dc980483583ee4ac23f0c1b725c108960da822482ff15ac0bf41d9835a076210dc1af043508760d7821c87cb0f4c1f243e787a60f9a234c56708d112f625584bc897312ac25c44bf895612fa0c1c56b030505ee2b5817a830315ac0c047358ad21cd2237c56708dd11b62b3846c88cf159c233446b8ace11aa3e9c7e10fa51efe3f087be904f210441347eb90821faa3c5c8410f151d3e433874e8ec3219c3b0474d90e61d323f2c8730fc9209643988548ff721943fd47b190ca1ec240fc86d103d208e43a88228ff321d43fc47d590f220923e4c8790f911ed643c87b487f71f541fd48338faa2182418c7d510a1203e3ea880e8fd31f543f44773906a1dca3b1c8350ec51b5e42e86d6905f)))) (q (q (ReplayFast.packedGroup 6 0x186226cc03b007e1312233c66907f210ec2338734816b54dc05a4437900a136205ac0b500f354dc0c7818d025210da039c07900e60082a73c03d29cd4db69b69402aa77058c0c640bb880a02ec23955398b3a1b32a82c07f2a095446a9c9511058e0b0c8535539a072437c16c90a2aa6f057c092818aaa6b0b1417a413b82be04eaa16c4fb0aae1e4495d93410bfe20dc0b784c7089e15da9aed42d05e9206625e881926b954ce39e8a90aa1b50540808371054a5432a98c5fb2a5f01a4a96c763109d54ae07c85570d431a849f25529887611aaa93c7390e862a4aa92ca8f0e6e2a2a9cac6550e51197e245843b07f2197a48cc48b08764e5448c539381f614040a99392a8a7514c4085523893a1602a90c6692015547e6f7866519d1547628b84a30869546e3f895198dd6105a20dc56707f2106a437c4ff10de12f2944c55b022e4a22a8bc1530f09545632a8724aa27167432c54d1a9a2060aa88d03d058240ca9c9c1192726512aa87c4bd2a1b2064170550b8f361daaa84c39b04324712a83c83708761ffc23555058c2a12942185413800a504aa81c04116cf173496d4b6596ce2d941d683a316e92d965b283a519252d9ea80839f07562d9aa80c3a707360ea45c554ff873a4382a7ec7371ad12f2e2a98bcaa7570e949d554fb822a4e4c3c254f980860fd2a7bc5590876018c3468918a9eb2a1439b8a888853156425e44218852108427b54f38bbe177427b54f18aa612f29aec36f26b953be27d850109fa29b2a76cc6f271153ae2ac845b0d5a12f2637c5bf18dd53a63a18bbaa9cf172413592daa9cb02f40c454e3822e04e2a70c3df098d53760038226a9b3126c2c0425984b24b7a726c0b11c99533e17c82810e69531e10f85a8903320643de5201a0e212dc90054bb822e4f26152839f0daa4fbc9e482f490bb0ff424b84348223018442e811129751ba6374881ea9770a7c64054ab81f25312088c061034a0442a54c11526d21e4c37693b72805044642e806102220a7c51a54a38f161f429abd35b295d0446a4a935682170444004810aa93f1bec309949ea92b0a7c0305453a57652329abd3572946205442e8061190e52ec0cc8c87292a311407d855b16be0454a6e81150dba1bec37e84e30a3a31a4a298c4f26d21e443c992bb298d5256a5d9495291a06645af5495822e03ec2ad87910f264aec2ff93b7106e131c25e9403026e15dc35b831b08221bec182861718d14ebe41e846ca6af018442e829f191d4d4628e86110859217603081a510b94aa63ea878298cf13f448c4bcd82fa4d4425e485d90ba31fc39e8c8490bb2174a5594a719112176a51881500c206645e6855b0cfe319c2ad873d14722d8c08a885d29b64aa242ec6dd0ab619fc37d86fd09c61474a298c6d18a6123c42e8c3a979b06645e64c6f8b7a1c925e6c55b179a1adc6378a33188603eca4a94ce98df1cf451c873d0ab603eca4a9357062231225e6c55b275e28cc5ae8c4301f652540a994d90f221e4c2ff93b7098e2f3409b831b18de0c129d7c73d14721beca5480fb275d537e2478c6ca75f31245b18c5305324ebc18d8304a95319fc387837d11ea1c946248b630a7a16f40a9865918ea18cc2468361295e0e14a544c6794662d7407d811518ce537635b935729b70c9ca6ac2990609319e08a80fb19161b742ad86fb0dfa138c28e8c6728a631349b487910f2617fc9db84c7179a04dc63794d4a8a70df41d78725061616f414c8bbe98df514c63383df18dd5366a148c8aa9af18e411354d580ca0c12a69c6a50af5534662d846ca99f0c449ab54cd8a7215eaa51d4a300c20a7c56854cba96e1c92a61d4c31471532615e8344a98f17fc9db8837026e131c20894aea98b0c4409c54c38e7228daa60cc390e7230eaa5fc08f044d52f6569873915a952ee39c8c8ca9730bd49e18776a96f1a8c37d54b580720fd2a59c3db0a9d52c6058817aa95f154c2bb54ad89be11c2a51c061034a528aa55c7430e7a3242a54c8372576512aa53c737191552960ae83a102fd528e56794a18e7a2b52a4fc3270609527695d9368a93718b42d454998c2e1c02a4bc52f08b5514e02f813328a64a5a9b4c15d26d1525608b811503322d4240ac8151462141c63f48158a0213ec5194061902a018428d8bc900c2068440a5493a7464e8439181052923171c1f8548f8da60c4c379548d82a650a2a45c15302f9522620384f6a90f156494786ad0971521695d817ea907172c1f654818ca60fc2a3fc4f1086951f6091814ca8f70ff42385479a6c621e2a3bc52d08b551d60a98170a8e710ec3ea547189ea0522a37c3f9258151b6290946b8c261c02a34c0bb004120be37790f48c5f20bc3175467a6b615daa32c07b02892b2e03d814c855b0ab435a460f8c1e16a240ac8151596518e14e8186a8c3129421a545f89ea053241ec8051079517608f814ca8b3516425e545b898e51662ff88390aed515e26a846898bb184421a843109e21c0ca064815902a3172a2ac39d02ba512aa29c3dd098d514628b84a10b05513e2b08622a84b4d040b7538b8e1e1ca29b6d3b925614dae1ef855926da131a9b4c3a50f094d6601f83f0a637184c37d52a78ff61e22630d31b0269317e008810698b720143ca4c5981fe4d5a62bc7290e4e153c2e286310cb1315632e8432987f4d5409a441b89b2) (ReplayFast.packedGroup 6 0x5654490562187b60f6418186dd060e138c4f587010cc24c4cb10562b8cfe19d2aacc2a52ab148364bf917d12920e8c4f5517da45245f415d920cac53007c15a800d2c4e19fc4a4867513d6198c8fdd1fb2c5245a41609220ac530aec15c9176ac4b0b9c00a828f120e079c4a4830f03aa466a902c37d07a227ac33f801f002a0ebc4a4867503d2259415986632c4a47ee8ac91fb059a4812b13d2db051e073ab12c9eb0cfe252433a86632c4a0ae41609168ac4b488417591b6ac471d0c39b89eaac4311e44e5561f93260f7c4cd561d938e26f41ef89de9083023c420561b8662552221fc0b7087e11ca48cc3f90aba142c1ef80fb098e018c40887ff12314a4e24b9292ac33157c262434389820fca1a0c3430a620d02307c6090c1d585e280886cac2b15bc2b6857116ba31dc0588c34ac270254a6b5611807e583e2e383f4ac1726bc4d187391355581e6cd8d950e723662a80cc4f0e7a314a71cc2311c712dce6a28d3f0e72350a5b2c57116ca2dccb039501074233fa727ce4f2c1633b4b06c73719d5582e39c873d19e1582639e8c369d4b178410085c3039a00140f24e499c9208ec75256078ae22dcca808b6516fd57ae6d386691b21396605886691cb1391eaf58e391c5a08f47234865836e1724319886484b3023c12c4835837206dc1b141ad835a20d2b02c595044d580e0db82290b3e0082b00c74113a155fe01e957eabff16340e655fd811e088a77aca950e822a32760c5c31d4300f40e644eb89d63a6271dc05501c113ae27584ed09de137477a8e3a9c633a8471882331c8d3a86118823f1d813a267168e8904723a82afdc5e103c557e63a38ad2abef1d0461155f58b7e187aaf9c15d0f0957c62e18211006e0732af5d5eb047e08ec77755ef80d21d8c3ce55ed8b2a1962af5ce9504823a8277ac23f1de93ab65848b0d0e722c3a42ac5b710a9395e59e8b350e722cea72accbd19861ce46604e538bca078a727ccf519e61d0c6774e1183d6395472781fb03f2395caf18e109ca3394414082751ca53946728827b1d5957a602b81e0ab8b18943244b738ae22d945b995c5194549d62329274abcf01540f255e580aa0782af1c0552bc317840f24c178ade2f645f0856f182d2f66331866117b1577e2b78c2917be19a460a4c178cca305aaeec04900d1576e2818d74abb30e641c9838d16e9305e3318c16abaf079400a85a8abab2af43a08ac2aba70e9460155d1871a2d32ae1c04b2b85573e2f281e4ab9b012c0ed55cb8ade19e2ae4c5d30bf5571e02682812b8557161ce8cb296872f545f083a51685570e2eb81d896cb15c45b2467b812a19eaae0c1530aae05baadfc837295f13eca5755bd8e822d22addc44d180956e65fe8bf908fe2fdaadbc5fb2b6b20c43d255b38bca4ba2ad8c5210e010bce16782d322f10bc617984d705e156be01481aaab5b18cc126930aab5700bc0d555a980d2569e3f48764ab13562483782d92295562616182c120a152ee18894baa3f30fe4241846888d71994243846aa0ff1abc1595057a0ae41fc8b182c723e941d6ac48dad0906374282bd05720ea0b4c8a9505785760af482b42fd85fa0b4c15e915685fb459c16391f881db03b417e82b29b5312346d455a5890212146d54da9890e123c6d4558988fe12246da405380a604fcac455a38a26158c36393a0ab4319c42018470812703a40498020a6b7132c26a857726b605f2acfc12b076606640c7559d8a2a01dc0828146ab3700e42e0842707e1566631985c904a619628d1c251007a02b2898c2532aa53d0e0ea83a923453cde7a19165226207cc79b4f43ab3207b40fc8f42ab333d540f791a6ab2f259444f88c325122752acac96512fe54244a455938ac60fd2ac8c00b003202b2ac7c5c70b961c92ac6cb170be62adaac5cabf0be22ada957c74315dd1fce18287f3255e3232ac4c035010555c6ab8917104623f92ab8c235045e3eb28a2d1d91f8608ec8a04fc79f8e45147df82331f51451611c95709f8f3fa48ba823123b93ec67d88235047645127d8cfc7045e3ec2ac3c3c10526067c088558584724912ac1c0c101ae11caac0c01b001a02b2abfc5c90399191634685ad0c89516627d9458aafb1bc47eb535789f64d5aabdc37110e555e634d8658aaef0aec8e648b386f622caabac1a31791559e35d9566aae73e3c1178f8aaae308fc89e556f807a07228cbc1d5073608648cb556da8ce05ea7dbd12b2352539c7db556b8596418295cc5630d964ae49d05569a68205b2ab3d4150202559640d87bf05c9558e18781d52175558687782bb2151557e10681c89fa718e4a194fbb9f76557c11982311fa5557e8ab82391f493eee8e39139047e3eeaa95c11726df141ca9547bd85c24dbc3de555d802e043aaadc1bd2ab30c3c8a55557aaae55648ad82d7209d556616a82d320f1555e8fe906f05be452aaaac2d51fa947deaaa92130dda47daaaac6f10dd647f25e3c4ff178d554e2e481ca8a4f00ec08741778aba028c0ba416d82da149c0bb55518ac6194c3658722aa9f11ac2918576aa9b185442e554b8082011426242f78b1a19da0d8c1ad03620bdaa12d4250f2155262868138aa874e84aa193a2aa8f49b43945545a7464e8407595438086041aaa0c53b0a7a0d82094c4f3025211cca9fc43f0041064623b847509e6152c0c8553d8b2a)) (q (ReplayFast.packedGroup 6 0x35d2a68c3a10cca53429e9c3f927a54a1608a928502f55b4e0de915c82e73d1c0b955ff8aba028c0b94251807a023c12895ff044d5b461de830689730f7c25c946f88fa51bab67d6cf1b5a17dc60856cf8be617c460256cd866253eaa42d4850fad498627f86bb02a604041bb9260a1e311fc87856cb86522ffa25cd6a509715b261ef84b89a930f7c6a444b989fe156425c56c78dc250729d2c47b274949ee93d814aad8b171c1f656c389364dd2b60d23b08a63f92986c50f261910061ec8400ad7f126c63e56bd87ba1162b5dc64108b15ae64118790ad6f127495f56b5887622c2b59c1ad00961e7ab58c399072a33bab57c6cb27455ab61ca83911939109624c8424ad5712040589476ad531204058818318b651dab53c07f08695a9640288169057201441556a3ad4634fc1cc8d68ad470e2c1d28da0ad43488c16c916aab1356248ae91f1058e41eab4fc5990b461b8cb3446198b22166430c563f8b320f642cf83db2c7d5a761069682ad37048c185569986160c0c36f82b4ad2f207c4145695ab1e0fb2b49c041039d5a462e295a4ad1f0104b3c568d81d60ad2b45c5930b421962b44c1e103c601642f35513813208aa291c58f2a25117e319822888b31164291845ead0f5a1c1d2839d1a615a1e6b483ab19f14eb621193acad0b12742215681ad0243d2b41c5cd04ba3a82b40d04702663c92b3fc219048559f615d9076acf713742a756798b924b6aa34c0b728d159de9af8828aceb17340e75673ace60e941d68cacace735a41d08ceeace30e84af9566f92ce25a4010566d87fa10faa9cc58d2a7159ae10c834687d314441f455df87220e2c67f55d9abb2577c5c554778cca54a224ac517092a4dc292dcc5b08d1494e92d9097096e494a9fac52528ed471e2ac93f48673023c0104337866e4784905833d24690cde19c91dd066e471a19cc33f0672480ab34c3d9095e13daac6d66908fe2c4aac5d58d0bee562ab34c47d09122c92b33d3250b7a57b2b32c4db09d2051aab2d565085103c608e80f0a8e31384a385663aaa6072c2e68722ac9306e40da830896af137c5ab557180fa5924ab855df8716577a45fc435085e22f62e083f4916312ac2ac88228dcf22f445f802080df22c4457802080db1b9c20b400180da0004037566182462b2a46bc8d511ae0082b2fc4990bdd597624e857d09be138c23996298a960622a70c55929c1577e1c3838d16fd575e0da95d6a957045ca55536b89fa4daa031c4fd00c52abe2de8aae8da7143436955a58c6658a260bcc172bbd41d66d49074a8eb121cad254598aa65162179c2d705e50fee2ab947487ab0f541fd43438b960d0a8d1c08f2345557e01b955eacb702541114845849a2112b2cc24d10851e1607f85070aa612f440892bb0f09516e27d855328b54bee08f92faac33143cb0c55758a3655d2b2bc56126011ede28887b6aa7f11dc23a84052a7d59560d18c4aa5f7065493547f7895a4bea379c43b0fed1b4e369831f0de5594e0b18188aca3064c08f814d26c64f42b27c43b23f1593623c84a8ac971ce44f95233a466592c16882db22cd592e90f924f05aa45d2919d233231e0b3492756498b32164430f963b0c35591e03d861cac87143c2af93a0a31b0f6c2cf83d90b321274b21513587ae0f642cc85910a2e128c216842f00fe186a79dd18d1e7607dc0fe9134ac8b13f428489da827f04fc27b56438cea11c2b20d557210a0aec82e563f8cea11e2b1ec20d039946fe2a68728a31b3dac8df81ef231958ee2529632aae30f5c1ec851f08654516ab89144ac73084c2cc8591053e4efaa4ed49d102158de0dd8fc7047a3ec21abc3570a9d2f362ad8bccac6b1c3c2a749b588f64d444d9c9b308fe12244da49b3937e120c4d9563387ae0f64b18c07d0a3e10bab01d6030e8e58b63a089f6ac0726ac39c89aea6a30f5c1ec93509d83083c760486d90da1cf43a485a92c4626bcb01962cac5f148425783d90dba048c27b562d8e7a19fc1eb800d003e27dc46795a30aae277c08781012c5a51643458675209158b6b16837d207a0b4481d562d801a007c15a898b06e240e481e82c907024b6c8195621823e4e1ab01c5a9135e0f5c4fb88cf2b46277cb019620ac570dc40ac8170ac4352bc41c93410aae0404a2c8199033e23c4452811528ea0b449b65603891a271aacad2b125224f929abc0ff01f222fa900c2d1057e4802902d35702f92f360808153179921b62d4886d2c0541be1bb959490db16a4902962313ce007c0cf889f2c4225fc15a886d12ca0a94188906f2c4b0f5cad1506f913e003400f89d5021a03fc837486d8b52481400f9621056a25fcb1189e7033e1b7444f83d7001a007cad189d5021a1404461837102b2589443683cb0d6e0c1c27186fcac4b03fc1b8815920e241ec15f9616ac4316a4b1189e7240a067c44f83c10cfe0f5c4f595a306fa275428080ff2c420ebcb1285512a82230c4e096290e4a1adc25e881b0f1a0a4c088837b014605b2b14c24d0cb158961be870f0e520a4c32c5621913e275407f8501003e25941598117062204e43bb92bb12ca0df44619597291a1adc47488f507624f6a902c5a9240a580e4d1873f13d55656080855b267548361a482b4a40b16a4b1189e7001a007c00d80152c4e48144bf82b52c520f24b15920d2c42259415296252c06) (q (ReplayFast.packedGroup 6 0x56aabdfc6dd060d5ef69a3942f006a043abddc2092bc15df6bbe818eaf73043c0a557b78dba048c77095b128da0c2c183860303ca5ed600892cc907b12342bb482382b20dccb3544d1907a15da237c7910f2a208c40284d108dd060e2b583f90162060c23357b380b60792b52c38f078e4cf4b5257b18e4e1bec37e85dd271101d6090807525315ebe08b831f02715eb6387837f0e511a8607c83230d415eae186879728955ea627484db02955e9e2de86faaf4b43b4bd290a5047a08bc11d90f5219a09647c857a5af4e40ec0b58f91007a5e9414c81ccaf4f010496d97a58b1a172487a823704824334a5f8f90ae0f0db4b8357a3af4640f488182d721d95e8ebd1903b05a2412abd1c2cf05ba43dabd0c44d08220f92bcfc51b0b055e761168658af331a14bcc579b9ffe42a413b90a0af33119424855f988ca1ccc67053259bf6364c3a38df4a40f363c6f887411bf1218643097892f161d0c39b8da0a2f31a8c9924c6398c60efa891d1790d161a448915179a2321a0c88b4fc7a2f23f1c90382db058241e28bcd5f92f3245e4165914caf330b0c16e915aabf3413c82982c520b9481e7e390710592422a7e3c2df05b20b1c9034fb1abf22b3a7d1cfc71f62090411b8fa2ab8b1a14ae2579781124c543d5c0b30ee61eaabcac39910e1538e18b94e2af27066ca2756a58162060608c8180a7bf128c9ef44018a3e10040108075085d11a697f96a508d15e4608f814d2ca2031e063978f82be0622bc6d03b262243729adc1a327b130fe61f92fea56f127495b525b81620e540bf935b24b502e6090819301720622325c2330c95382621e847890c32184704873f0e923832704ce090e82383abc5d7891b4a1ce46ce57898e761d143a38e0a90c321846cf5787976a2ecc39b8bb6af0b03a40b452a7ac46278a88dc1532236570222dc45b254e05d2ab6c1530a0a155cab65783af06309c611873d18555e0ebc18c250e6e3082bc1c7390e8630a2bc0c19b0c455dfe2d884130002569ead383e4aefb1484028c14d0292014401a8092aef700dc8c9c5c3039d3ede8d09193046e08bc11a8fb6aef312cc256810eaeef1abc15853e18ac655449f08722aeeb01240128068aee716b42ea84150d1e17eabb8c5b1035a0f943f287a0a9535054080881b0f1a05b2a4ec5010ab652a4a4e9704aedf530461a51fdaede456c90382cd23f95dbebb791790576488abb7c2b9058245aabb6c3af2e955dae1b78219238555660de9558aed300e42e586c707e95d9e0ea828aae4b1b6c36c85a9268a5c92bb2c00f03c9589e01b9626aec74144165916aaec342d481984b7215552262f39488aebf0f041928a4eaebb1b5417c463b8c7650cabadc0f910e15d6608f819525315d5e2b3855528e553860748106a56f02f4a70819b0a7214f4239852989e606220c1c5310a524adc0c1528d830205fc26a84d70a5e14c4237928d0e695d5601285ad08a65d4e20983e4aea341ec84282db20a15d3e1be87250a421bf437d86db18de067c27a945f0d46084c9eb861cae9b158c36388f4ae971484091942f268e1b74a1388f310b6084caf18308aaf70564abd4c37986e1cdc61d5749894e4e32ba3c63d044d5d1607d94faae87067cb30574181f621c2b9fcd9b0e7a365ab9ecd0f0e7a342ab9dc9592cbb048c36e9648abbf0c341e355d98c22509aaa7c7491c09544e3ca954f100a132c2365477890251daa78d5df2bb153860cd965c955f1474557416589f653c2078c16501e118562528614855b1b7c15652ff89fa538297ec63d2a250bee17d835525fa4bfc11553f1a80a4fc2a7bc48529ed524e2b1949288cf11f42334129824a04a262ec51d18b91d46280875090eb00ac43a491989022462b9cc6070df153261b794c8ae6f144c36388f28cbb137c32e57358bca4cb2b99c391073234aab98c60b0dfd5cbe18891c6ae5b03fca2c572b8c221bea778c6db0e0139267248ef0ae53181c380572786920c2ab90c0b12e4121866d3873d1b450c6e18d8860aa6754cc54a57159bf61cf46fb5183ae2a460c6bc5715891e5c52b92c60b0df55c8e08a8180acdb0cac1898a448c1b1264b3646058c1a1812b90c395030133de1d08cf68c0b18142d454b3895e52cab8fc1232da15c762c885a30d9903c615580f0ae370454b0d57198fca212ab8bd5ad06c1553e3ca92bb100a20dcaa756f98806211a8e3c0ff179546ee08a832b238d460e24796f89ed33da48c181ef23755c562438d72968313a40908b40ae27100c27b571186f605dab87c36706fe05dc030570d874e054ca25570b86fe0182b84c8bf008610ba948d29107f5517e270945eae0f0dcc030570581f612f2a1bc115065650dab81c37b00c15c06005801d020d5bfe1b995feadfb11244584511a746132428892d6adf7123c2468d70adf3120c6c756f786560ca450e56f597fa1ce460156f38466433ab78c041021d5bbe1ef89c08687010c1a14aed87be2bb2b76c8330f495bae262813127455ba602081c8aa4302fc33e80b12a41558eb449562adcf04641c88180abbf0e64aef53d58ac24f52b72c15301f253eab71c6c305595b8607f8b32adbf563c1fa56dd808259d2b6dc3792bfd5a9e3c6817688330fe423e8418a9a312141fc80b129a1185627884e10c2a5a9ab6cc3ad19695b5e205881ca4fb18cc93e56d58912) (ReplayFast.packedGroup 6 0x44c28397e30312066494bd7e71a15438e57885572fbe29342558565303634d4bf38d0b252e044c26b811516f606649358c9f19f6056438490e32fc14a5ec0b8d1526be059457885572fbe293428384c707ba1adca01813700be5ffcbef8a4d252e0c9c5f4581b8876346ac0cc3a31045605e9af9815a5fe346ac09c2931889604640887ff28dd4a8e0d292a2b01f0c9c9b7580d8ab65c12c05c19d24d6138cc0258098ab603ec0b758078c2e5f72c02c19d1791600e3348734b0030ddc57852a98ad2156c25581590efe1c2495457ff8dda34cabfec5630a9d5fe669a87392e9a34cabf7c51b0ac215ec36395a3287204149d686faafbf446c69a97ef18665f7abfbd2bb29155fbe88d97ef1a695fd608f81932ca55f7e3a08d2cae9f0684bcf511b9a165fd403ac0751a1634d488d93410bfe5f7cbfb8cfb15e25d34ba78d290d6e5fe2bfbcaf10aae5fdc1498c4506e605c40799439020234a2bacc6db0db249b288dcd3515e2155c41c87391a665ff45bd8791033e5ffc2bb980122364f5cbac5801870a0e941e8837d19f55ffe57884cf09f6522c69483a52e9a33eabfecd3512ce25a408f81950312057cbef85212ca101d603a8d0aaff70eb40bf57f982020592bfbcaf102a605645bd92fb19f55fa601b814480eb34d403a97df8e7234ca03ac075033e02bc4b389690a425f7c5bd811f0f820522befc19f15e2155cbef8577295e140c6948d150d8e501c9eb57df95e2054c69a883725765f7c0bf407588f601d4baccd150912346a88dcaf10226501c35b86c7179a34a203ac19f015e34d4578851f00fa5fa469993d7028a5d6403a811309e604740798b7b223610d421781530c2e010c0bd966f0f220a4c64f843f268231149658d230cf20fec11d86692165031e08f819326c6031c9e857f5aaea34b2bf9c4fb10e55fc69b997ef8e7634cabf6c51d0c395fae08e9386afd31ce469a57e78e8234d2bf1caf10aae152c3be8d232fc615dcbf2c47f1a355f8e0b18cfb106e21dc64f8d352fc30e8c33487090e695f7e1d68c9eafbb147421a57dbafb60e841d18b4cafb72d141d68bf2afa72f7c5f883a31851024e049812100a15f460dc81b506055e9613f873317c15d4e2d89752a3cb0764ada85f89e9b47942098f4caea31954bd656d3891252baa6dc665051530fe19680fb00ca30fa652ca0b15322d4c1428b5c96a706946254285850a2d4c6528b6096a7536cb9b974d16c62d44a5d8b52a9b70f0407c812f02160444a6d903a994b1ce45b14c378576485261ac4b105692da63f4876500cd2d3e6528b69073a32525a0c33f04e20bbc6494ac5823a2d02513cc35158a2d3c5134c318ac215ea5a7c1a1186d2b1661a8ac52da6018461b819b169e5d442ae8c30aea30ddc07c979518755b4e0d28c3698731d140304c37a7aa4dcc61b8c38ad4315849ec560d8a360684b3045dda8de140c2aa84d087e71774a79841f07e6144c310531f8c3a186c36e931ea4c7583493192430d024912b06d24724961a3c92654c981a603040c451798a0204540a981012eb653ec1688bcc868b144c2b197b0852b02f4acf410d870a0f341e4810d068a32b41d883af19de2db464e86d502320a5461a828f17ba2b84a46879327760c3c17a90ed05820b0c85296dd20750a561a28cad075e32741d88b6d19de0a54676810d0d8e338c570815306f63d4ea46933726c10d1614a8ced021a0f241e6838522f232741d9976d16da33bc51e815d0e1258341478c351ea643b4af98791278e0d14a6482bb2a06429ab06c29519da0f348bc8c9d2eda28f408683c9052630d47a98c3517ba1b140e583272da545e619a829519da04341e482e70d7e0ac4152829917ba0c3c8f8837115c11f0608f814d2ca203143e04295ac1a0f241e68cef0e6e33ac14a917918695a3e0fc81f32259488e2ed862d10d947de8d881ed22e145e6bd28ae090a35d4442896a0821b0f241e6810d22f233b41e483cd2fa65f6c51e832b0e4a097c61a85f32d1e5f448fb9223059641eabedc72504be5a3caaf8144afa70f248fe97d3058a0b44becc2db229545e68bc829318695f5616291fc821b0434bd157d387925f5cbe951798df60f2411697d10be645e4be997d5021a5f5ebeb82bf05aa4532bebd15d059247c2beac3c9299241eabe9c3c922f2422c8fe810d821a5f3a8bcc2f310a2488a2f9c20f10b104360868c352fa245e2086c10d19da165c2c783cd051e0a545ee8ceb0c3617cc19490f2afa30dec5705179821a45e4676960d86522f7414d960d19dd45e61e483cd21d93d4e1b98ae0821b1abc35886fd0a3a3b8451e86fb0b2e163c7a9810d041e072c14a861c9ea70c9c8bc410d8d621abc9988ce31dc228f407f86fb0b2e0f24ba880eb021a00d47a9917985322f727a9c12f03d645e437e93310a3a338c0868cc9008601947a983df19a145e68bc8724af9f03ac0e183af0569589e0a2934728e24e1cad88ee1023a16fc83f96272b1153261e694c9147a05149a39471193a56c4187821317b953261e483cd070a0c9c1888bdd193a0a3c1d983af186a2db46778cad06de1c240ae9369207a1e449e394c8af9b56b439257cb8cde51ea9b0c55b26c15f260cb979eaf8f1484a4c533b86ee155c99d57c5804e16bc20984b707ce5c66b8c85fcaf87096caaf57c1869e0ad2ad5c5b9047e))))) (q (q (q (ReplayFast.packedGroup 6 0x8b413382791f2a0f241508e3b1f1a17541398f6d018a3c0c01587a49c773c447b6827b1f3e179434f8e3b03c93c462f683dd018a033478184311f323c447c8427984e209e413b8f8d1f3e56cc7b64f1781c617b41ee80e504723c947c580d101ae34a478a90ad08623c460ff95ba8f4b07dc81b41af84724332071c0e504723c940718023005606bc7c580d11e2906be78b85d503d616dc11c822d041a2d9c78d8f111e524af4377949881c71e942ea80e504723c9411690db01c6080485d8f8d007a2d9c86582d7057e4b6481a90b90b1e03ac0e1810f020e1454a3e40e39e4a039411c87a52002175478b8049011207ac2db81af1f1634a407187e3af421d2e06b90ac81c70f4c3f187e90e961d94071806b025e04cc9819032a003443c2ea90008f4b1e9486880e504724494800c2011f1a030480051259e4a1e940728239221f3e2c0608ffe8f4b07ac3d280e51e4a4af4887884f0ec6577478b510f83d616dc34685fa9e2f436c78b82011e29436e103820d213d1e962db87a12fca1e92868c1eb21b63e3c07282391e4a434286dc1eb01ca08e47928273206e4346788820d219b03447c54f119e0603047885037809654bc02585b70bf6190cad49752905b039411b8f250c825f8c699882d03d6083410782011e3a43f485e8f8f04e603048024f8f8baa104c01585b72ee206b432195b6905f20c42fd482d8c823c9441697e287cf08b40e440e5a19a3c948508641045a0f9c07290db0392010416b9036905b08b4ab78d3287cf3c94850864101ca20b40f5910f21a216dc41784091e4a4284320822d01ca17ccbe1820121b6435478c90b70dde175494b85fd2f8a3e3c4259037007a0f9a887cf252142438e11692e0905f3c9485091250c823c94850910f24d607ac10790d50b5a080485b85d51e32104c1ee90cd045a039486d90e30dde010441785fd1f1e212c1f3c7e507cd49ae79290a1045a5ba479290a1045a4b9c93550e3a1c640da1f3c02b08260f9c25a810f002e4ca2892d2d721a1443e79290a1200708b4aaf4f25846608fc7c78f2501a23c62792c233047e3e3c2dc8641037600a48878f251a5207e406b90d30822400a5dfc209177d400e06080d72006434c02495a92f41443e119823f1f1e017c320910f206e0d0cb0d9124ab9b1c3c3914343807e13041a1810f0216047494c510f83760b4c6944f25afbe42aa694d0a504664332072c22d25ce540c2e68b6725b207ac0118045006e5f9c79285f304025fe486b9047221e34a488e9681218e06bc04383d30baa012c035875d25ca1d2cae680e505ce074487457f9847240dc86890d5219a42dc20997550266012cbf8c7e90eca01aabf3c1eb045a3ddc7ce8f971e0617cc10085b71f363e347c884130baa012c099806b0ebe1d94bf2c7e510620f9432185fa9a6734cc7c98f8f046e3e72bf1d0a1216208dc8535125a1b608cc89257dfa21e08cc86856f3afbe08f4b7957dfa1ae08bc87f52ef8d464bbabe6c5d523c93c9679282391e315c6611681caac7b00dcb1e566b804a113cba9561b85aa4332ae0d5c1214208ec86755c1846a08c485355418bfa54b4035482f845a540c92e85ab0b9220baa4cd5b50bf920be11685f3004a010441781c903d6080494b8239223a34a486385d5009654bc2fe5297a1ae435486890b72eaa104c2ea9718a4d740dc86d90e385ae4332694d11d0826443a417c22d1a5220ba69ad0d5046a43f2417d25d0b8617244174d29845a08e486d925d0b8634a2417d125105e4472699cd3321ae08d487f4d33848208e48674d2d9a5a43dc37891209a5b1bb437590f29a53433437790d49a4701ec9404d159646345453d87470f8a378268acd15174e054c28680f92d9a0e5466b4d159a4650f468a4d238e8e378268dc19b26f534563a28de49a170dacb354cfbabee30aa62ac51d18a9327e28e86dd2931315e98986fa97d3604497f4b7b8ab603ec1c5836d10e111a621d846895e30de41e34a4d81f6131a4b4c56328721b1cad18723008652424b3d7df149a2bc407c89671a5a15844b48d0b034a4a8c9ef8c4b0b0234cc68a8d2908f6127468d8d2307f2018c2fb829917d125a669a8af12fbe29344b48b7b1a361574c00979492d3259c696819b2fe1259e94b8c571a525f7c5268af112ce25a4871878325761f24bfc8cfb1a6a1c249b4873916f634cc0cc94392b46010c05a8385193e208cc0950e3afbe293457885572c36315cbfc8d2898af5f7c526850715e2155c62b8779276e4d042ff883b098e4ac48718b7b2b82113c68d50e398ae1de42ff81650d6e5f9c685819921c633ec47a837d0762058c0c697cd2a81438e578855718ae1de49a0815902e20dccc094c57afbe2934578855721c61e1c62b8113022a2decbf38d0b033249acb0dd3e519f5315ebef8a4d15e2438c41d92b118ae5f946914c57a1c620ec62b8d152da6346a62bc56f2fbe2934578940321c65f8c5bd80bd0efa14e42a185490a96315c685961b065a34cc8218be898af06640c682930792315abf1c3fd0ade5f7c5268af110764ac423d87870f26054c0bd83fb2fce02bc1b38d0b08e60a4c29c85430a92152c62b50e3afbe29342838af10aae4d7c0b284c707ba438c69197e3280604dc02f98151a2a0ff424c842f0a3a5ffabf1d7e3302a3452bf1d7df149a04545bd80bd09ae) (ReplayFast.packedGroup 6 0x245451c888b1112433463889fb1456282c0ac93ef21a228c248ac7ab06fa0a1448a8ad5158f314c514c3112a5524563d5828506220df41e490ef07520e7c61647e98e72443ca5d8c508f570a1417383d1279a0a7c3f48c710f561cf41888c45070a5d341d88c8116be4e4c56847ab87a20e143d58311122a5d341d88c8516c64e4c56a491586220b9c43e95008fd30a7c9e683d1050a322c64387e9144d21f6152978c8fd328cc3f48311022e1b541c2866310fa0bd41528c4d2e9a0ec463f8b5d252e2b3a43eca33070a1f1c9dd932710fa1cd43848c4d2e9a0ec440a942b16b9244eb048c3a850b0a1448a8913188e55bc624873d12ce282c62083c1022228a42838ac916a24794566837d158e042c61e949f2af52b361e8829b29960ec418290372eee0c9c54cd0dd267e43b2142d56f15922b341428a98959b0f041d9812b159a0444abc9537031e5a6498980572b6e079414d8f1f2f7e4b3437d55b78b2e1b84adac2b5060d2b3625a8accaadf2b246218b5d191655bc2b195b52b6e31341d18a26ab6f0ecc38793e706fa058cb8b8728ab6b28ccab7973719120cac1d9819921dd55be5678a3301f20ecc64583c10222042cabc8c4d144e0e8c81f4ac99592310c56783c1279a5cdc0888a3318fe322cabc8c4d074a0dc462753cd853e3c7a564cac92add3296652910e98d30e94bad4ac995922b3614f8f1f2e6e321439e8c8095930f0425a8553022255e414f8f1f2a0231c46348367159a2b240b286b711e614749e694df2b2a2b529e6c5530e7a0e949e64c7194721cf451a4c6987a20e14abc950102ba0454af992050f2217fcada86b711e61474a6f873d18d2122463854dfa9be323aadac55309f65c14a50d4a115a1527e35b949e9593204440d92bb0f1a0fec56a93691591527ea4f903aaaf30df41d783d0aadf312439e829f12cd282e2b185130d8e5082142c2851415543635d83132a1954be0809458aa370c8c81d4acd896a2b32a61c31121b952f62ab815328ce2d62a53c317294d200ea8d8802a94f045ca4cc77f290b4e5ca0153cf833e2b2a9e6d74115a14f2eb478f40a3eb0a9418791f4a773168c4368924a70b010c1f7536b83425d2295ed4512696157c088529782a61404ba2526b830e2b3a8f2c0f301fe50e462051258a3a184442e51218a0e52aa261d5a30d8e158cac784c2a2274f2c178510fa97a2b3a873d34328a901e60f195e903c216640028078988f311c62150dba7de05641b890d18fa21e2c9b050cda98628ca865c06501f64daa860cc750e6e31c285ccc6d0e6e31a2855cc850e6e320281bd55325ce1c92803cb630e722d72800d485078d3e5e2ab80f902b20dc44094f95834a548a627c55b2e81311651a8c4f18893e3e36a811907220da43848f8d854a4f3a7b6c7450e7e3242794cc8d0e76323a623cc470e723122792cc8b1466310c56794bb18993c865198acf0a1a329278fcf1f1922322439e8c8c9e3f3c7c3a194a69e3f321c39c8c8e994b03e46528f1b82a653ea78bc4a726e93c463348be89e070f1c9c294ae9ce3502c9b04e3b899a4f32566c0ff01f22b32696d3b929c534a62aa8576989f313ca5d8ad096d31574bad482d83be1c8a3f4c0f301fe50e463f47e3890652ba3d5c0f301fe50e4642474b8092104c034952d0b0919b631695788a9b32fc1a1cceb0e8233ca072c4752bf10226239867c80cf3c9407282390cda3e2c03390ab007e1904bf1808907920304bcd80d7215a1a442a683432b261c7c2e08d2d053e1bec67843438e46034414f834315c640cc0a280f9147d153606b90ad0d2203041e490a906fa15340c6829f195e2dbc1d28cf281133c9407282390cda3e2c03390ab1a521904bf1822d007e39c4737862701820e0c7ff80d101ae0cd43878f15215a012404490b30f56158cac9871f015a16ac2e090b51a5a005c85786910e96043c84f9033004e1f8a3d5c03f260d087634786ef082a07fc2c24089811209ec23287ab04391f8e3f187e9105a01a485787650d1e1bbc4188584905b1a7410482a08fd3102420a90af0b821a745df47e383d607fc150869d215d1d2e2ea81f5009a09cc8f2466d80ce039411c866d21c63e5c3a580d722151d2e11682391f2e3b04886803d16ce444c2da868f0182099cbe1900704023c7c8608415035d19b603380e5046e19041168d3321f2173c96c41af8baa07dc2fd95b52579038e34285d708ca02cc33688330ee9019e0d780e301ca08e4792882d1f1634a48578067206604cc3f1909f26263ffc3a58049005616dc2088b692f411f8e819813304723e2c01585b7009607cc06b90ad08225fc4bd040679e4a20b407282391f1606bc11680c11ffe012401593a9025e1f8c3f4876501ae019c20890ac8fc700ac2db87e2905b06bc02f80e3105a039411c822d0f4a3e6c01e8b671c7649742c7826704023c0c87990e7057e4482781c0eb03865a34083834928be5a6a71dc22d007a2d9c89090f305ae41123d2c22d0be506be07180e5047208b40d787a51e063b0479147a5845a57c40688f9a835f3c9478a8f25035e039213cc5152741038e79280e504721e940718413081e09e47c547a581c6103c209882d01ca08e4be18f0304f3034406b8f2081c7038c41680e51e2e08e4116827904ce0724be181cb000a3c0c2c581e51f1a07dc7c742798472)) (q (ReplayFast.packedGroup 6 0x129c9ba8c850ab603ec526881b0e5a5254b8d943d16c515fe076873b00c21cdc0d1812f07f2102437280930ac2248423d857f15a220540d28c4b0eb242ac03182990fe515fe076873b2929068e0768093034628e439d873700c22b3c51a41a38f8a024a088c0ed0126044462581a3012604449ba8c4b094e03b40498c8f034a30e20d1c73b1591044608880ed0126146c0d183df190a1cec2b0857e8347024c0768ad303462b1c0304ad3ad42024a088c0ed0126044464290ab0e760184567c561286904461ef8acf022220549ea8092959f03b4563c73b1a2928de07d855b0a1228dc9a786f10dd604d49aa9704946f1fbc3fa85ff0e5a318240ad0c101db03b4049819b01da024c99a80ed102a024c51b8f6d0ac22f146464a3781da205451b80931896320c5638c8d0ac2188c63592b718f631cc48c8ad2958f03b440a8a370126312c6418c910ae64af46358c73144e4adc5698c7b01f63c4248dc19b2e91119e36a83a908cd205609e809281db2b1c40a80ed16ba2b3c5af457f80c2024c2bf935b022103b65ae80ed102a024c1e0873f0ac230cc9ef8ad1146a28c40c3891b19012d76997809296a30c8c07f942a8b9714649a584a10c224dfc2af86fb09e2172a567c73f01d92b3624d965681db03b40304ac781262d845638c8326ea2b342538c8c959b024c5638c831896324439f8ac9834a0182563cc7319222b1c6468093096a1cfc0309575022215843118c6b124228dc5698919093a31ea563cc910126129cba78ad3146e5254518c55b01f60e64bca83c5252d24a61ca9296924f04543a84923aa962d9a490c09326ea04442c0491fa34e408c13991ce9227156c5e1487da52e0f14627481595aa205463a45cb885a5f742e594b490f74bb4a44406d89fa0f7c23e83f900d920560499657102a129c647481581da024cb2b8561030e30cc24e84a3147231f463689191236321230ac3172511177e0a99616850b010c9d640ed81260f049b99575105a0442049c28501da14842ef8ee1280e1b7436d86151252249c6248093033e4f3c9c393d7060a0c3c40a80f306fa21f462948158df64ff4637861c812718542ef887b01da024c03081870e924c6c647461581da0a142ef8ee10db61b74a0386fb10f6148404987410e7a01840cf93cf27ae247c88d861d0b8231bcad1837d1902436ca8045df81da1b1430a85df0b32167c494891f2771185604989270e7a247c49145df90f6185407686bf050a4d1436d95b10c1e061c2ef85db0c0e14843d586c50126196440a847b20ea537c23889130a7215241be8728902b21ec07686c70d6e024c40a952f1909205643d861501da0a149a285210f561b1c35b80930e7a54bc640417d82a60fec99b817c8c2b165404986150e82018440a837d053e244a48fc91f0125244e049873d01da1b1c35b887b1902540427d957a902b0a14049874100c2067c39e80ed0d8e21ec14f83d119025db414c81012236244c0f1830525ce0c3c40a81d5159a418230ac0ed0d8e1adc43d8093190a04040b285ff107231d430a8c8f091a516230ac87b01da024c142829f030e51b430a96d318d921ee43d809315aa247e3a0949490f7528404942c18a424dfc30884f10df610b4bb4843481db3c7ca07949481272b1c142819f158e28c46218c8b01260e141cf83d106fa3132049cac7050a2b2478f8acf0a42321c5188c431916248448f80ed06fa313415287c70cb61a0c3308c770ade0b04988887b0e3a1c8477086fb09ce13c436d86d928be16f42d4803503be024c704487b8792482a160cac9190e322c5188c43158e0a1478f8acf01da0df462687c70d060a94a1c947118fe3b8408097770e3a41da076cac91e3e2b1c518828507a20b045669471270e3b8435f80ec85832b1c5188c4305820c3ca6a47c78daa1c249f787c390f61cd2160cac70f860a145648f1f159e322c5188c430daa589c1608c4d054a0dc48f842c1a5f62d7408c82f521da0b1416090f72a0642923e1cac7050a2b3c5188c4319161f0c3e393c726864fbc62692fb291a2d72566d7cf13f61b647704ac9853e2b1e64580610e7e321c14e926a829f053c1b24a31850a28c4563819f2af12b1e6458ac7050928c61428c8b14622b1e030940f0e7e509c643861324d5082e10595e294630a140cf829f2e963c7a515c12306120ebc42d49fb8d5e070a48ac53b0c7d222686281fb213d20560ea830f1e8644ac8cd83c9058246823f4c1232bce05323d5c6db0c061c021b0c4f524d20204381929a86374e5c09b42e1822e0c6a142c28500c2503c1b088150f56322c5198c7f0e7e321c567818701f64c6c35b980d0216206c19183772af640ec3df9289189a069c1708c4305461b749c147ab850a01843a08749191e518c56a4361a81e568c1eb83610e821d244938a0b191d0d86a0795a307ae247c6458a0b28010a161e082850f56044425685630fd21c3c1be974d0e523c7c866864d06c25dbc4448915074e32241888f2086c315c41d881630a9e0d8404c8226922b0f043d581110fd25d3414290cd062253042838889074e3292444d00716c11fa61e087ab02220a14444882d219a443c3f48ac6905b158c25695a30d8e50e437d933107ae1704021970109da1b6c36c94e10b524e244164889850a0b9c79247ab850a0b9c3d5837d1e4a1eac1be8367050a) (q (ReplayFast.packedGroup 6 0x230c51889ce96bf12949a84b5d87ae568c4ef49cf87ae273a4e8c9eb12e204ac4a049cfab462752373c3d7001a007c00d80152b461b9a4e6c0651ea9272e18b949893930a941c391f2932f0f5c006801f020e58624bdc15312c34e64a1549418dba312244dc70f113522ee28986dd2cd11e163c289971176273439f89d091771e144cb88bb2c02272a45dc785132e4cbc4e7873b13a1226e2b8816329651e163c289cf13a225ec3c289cf13a222ec4b0889a91771e144e788bb13a204bc4a089bf86fa1c3c1eb800d0b46007c2c88727020e5864366497b8ac225024b0d57512831ce44e548bb87ae003400f88bb13922d7c5ed89ca9177007c2d182b5117625ea471d5572c820af4163916a91771e1425a971d139e1aec006801f0b2222ec087810106e241e4842908b05760e0496d905c8f0b26fc4b087850246226c62388e313a258944e488bb0ab645e41d689408f0b26fc4b086dd0f0a30e44bd4785937e25843c284dd11e61adcb1289c90dba31244e584fb2af622ea3c2d625139226fc4b086dd1892272c27d8c4711c631045ae89d107ae168c00f962f113603fc61c897b056a05741d297bf29f61e141e5920098730ebc61c830a989315b428c96689873166400a8c38988f26fc61d896098834dcc4e58b5f93a20a7c39e89cc96bb5894006893684230844bbd49bf937e272c5ae957511352d76b1289c9137e272c45d855b0a320b9cc0288e316ba45e24dfc9d12c4a310444d89c90ae626fc5af8837257622ec86d948d11c64bec4bd49bf936a273424689be9883272427d857301fe045c1888139276e20ec6208b5e988b5bccbf14c418e7a26d44e64c3d8746423a61dc599002a1b7409583b3061630e614c81e48eb306643ac4c2d82a650b4a464bc58dba2f125edd6192caa041a5e2c571025659a25b1c5a30b4e16442cf859910d92d8623d963313652d7e4e494af13952d764e883ab12c115062a2854109ed2b5e29a853729e5191e31285b90c8e4b24ad74ad58c664c2a569cfa71f7a08cc7ee4ad18a7a46fa564c06721e92b1e6c98665198529062ab9594947735a41c48cee946b53b43944a2f89da139c31e822306a2153a513c25b25cd252e2e285a8928720cc3d640e38c4a038a49fc73d15c524ee02081cc92571d0c67a47ed822e53123aac37117820404a0f46e39a6a3e6a261d625098510de416810a818f031c371843719de4adcc02943d19c2145c2878cf3199e33a466b891915cd10de37183b1086e32b406383b3144e327221bc199289e312c95b8569018e0ecc9b99805287a158427c858108f610dc4b38cf119ba33946658cd3022e1b5425583f907be1d5440e85ff0fda5464b6444378ad21cdc6508ccd19aa337c67381170daa0fe432f84ab086d031e37180c70332290c51e9373287a290439b8a3e8dc7031c3718a430e7a0a7c51f46e38dc60ec4495893f053e24ea261c513098524fe08b8cb306224dba49dc73d297632ba495c29f15c61cf457348f7905a042c18880f920751b8e0cc83b319461cf44b3873919420ec464980c71476141c496892b14162b5c64d810b01f255ec81d86b7064e4c6c5e940c7818e12d408f81990dc623dc2909387029a01dc3e08937803e043a47bc3b111ee32cc65887392aea32b247bc3b311ee328c65095750e72327247bc0c7023e066447b8cf527ae3334572810127de1f349af92ff19a923de063950d15ce031ca86873912751b8e4a9894b003a002c06384b5023e0664203c10f270d031e063840719d21b8c290873919cd1b8e2038943128a0ec465583b3193624dc08f8199279e0524bc88bdb262247d2203c9370332047c9b183b1076615c428a93cf02920534988840710f224ac49788f701ba47d2203c3d72b465a7a063c199018e101c625944f198d101e0638199023e4f5c66440c78332047c9b180c7128e252443c8ce2818f10242b883b30332047c28d893f256e053403880c70b3616944a18407254a4de4371493f928a4de4b4f40c78332047c28d814d018e5d3a49dd57515c124de5648199023e4d8c9eb893b145e24dc43c8ac7146a0ec41d9893f090632646548cd921b62b7a49fc3b10766325c6538cc721b62b6a49bc937090624fa49dc47b023e06649eb92b7017a06242a5815f08e6137c1ec9651126e251c244893a95932b2495b810c9593047c0cc93d7158e332466d847d19a12b1e23d97c8946b333c670848319dd28be49c84831281289ea5d8ae09297253c39c8737128e50f44a5492985fa420a490d0ed207a04cc78e4815823e348a3acc3b106fa0f420d1c6dd034515fe36e946a882f045c152937683471464a354111aac24382076c11f0772062a049c09301da068c39d8061159e024c2b0811101da4f7c85c41a38126158408893df18d9044607684170e762b5404980ed0dca105c7b68f2902221cec63e96c3190a068c1988573256e2d8c4948a26882f024c56484168347044407680930ac215fc51c81a30e7624822bfc0ed0dca024c28d935b0af601847b6873b2d7e3ca220bc0930ac2024c2c084a701da105c39b80930222127463c44178126044424e8c7c834703b40498a39145e1cdc24d8a348223068c08883f901da1424049857f15aa1d6464787450be212140308417034a1fbc62585ff190a31d43f9c0fb25fd1d662bf8ad50346044407685090126) (ReplayFast.packedGroup 6 0x182445c15d29a121fe33f806d10fe26aa443c67f00da26ac2f8887f931e44d4b1143cb935604de39b89ae80df0f5c9ba961f1fdd01b603781370f0a01b437388a513d6233caca8483090e26f45af89f2856f238caab82bf05925d8a036c06f026e01b41eb859f0b46169c2cc8591056e268c44b88b710da269c4da8b5f2b460f2c4c747b9906e31021e5c99b01f6587ca2d42b787961ee415b8137053e207c61d892c87970f2c09b859f0b46169c2cc859110da0a7ca5d88c68f730f2c15b9369257620dc09b859f0b46169c2cc85910dce2524283857710da26d44a643cb856e01bc44642b780de1e142cf85990cd219f41e5888711ae02bc61d866907460cd42d1801f056e223c36a97e110fe1ee4445859f066a006c115828d11a2472246bc59f066a006c11585a3003e166400a959f056e223c0f4888b23924664468c2eb23a5221e2cc859f0cfa0cd400d822b00de1e1400a8887017e02c480e888b84320a4c44543cb8b32167c33e801b0f0a19a41d1806f002a235c05f88fb07960f3481843cb8b3e0cd400d822b0162229c46891e307960dc48ef48d18432234247dc66911ae167c19a801b0456436480582190162234614988d091af066433483d7001a007cad1810926ae4122455c86d13e52266ad1810e905321b4463481f8b3e168c2d385990b2221b447547eb81261fa6b1b8fa28d9f13b437e4407a3fa044cbec97d6822747f416897d680df148409b806d066a1e1400d80151132067c5ed86e7103e101c36787eb00de259cb178bc511d6253405f8e4c80df0e140cf800d003e006c2cc80152c761fa44ae806f0a06120c4148113023e235c440d467291520a60cf83d7001a4e1cad189368fd70a7c2d1801f12ce048c36e95b48d9f1484ba18c3900e9101e5ed878500da04dc44c840705320b9c2cc801503ce0cd42cf801b053e0a4c484822b129a465c492441b85a64372203c78500da04dc44c8bdb080e0a7c3f14407826e1e140368899080e05644a089d11051101e40f8385026e1e1403688990dce2f6c20387090836017c25a800d003e043c27d84ab033e1e149c39471022656c436785ed0fd6272a414c335003e168c17382b7001a16444558293039a5564049441b896a067c006801f08351b3e47d9204880f12d409b878500da22640cf800d003e101c20dc10f0289101e3c2806d026e226440f807d137a12d4367819f0bda003400f841b0226101a367c19f001a007cad8810f28e1106e241805f09f612ac20d86cf2c7256c240fc1370f0a01b444c8bdb053e278a3f5c6d507f2159c20d87eb103e220441484630e691fa629086dd268e1fa451588f298731484a3684f5279d1b9e37388c30ab6273a5edc13716c5272e0cf81452c4201f446f46e78aae154c373494182ba056445348b1833e0f5c00685990b22568c49b946528e205149df95b09133167c2d185a70b32164445889a307ae568c4cd84ab116e0564481899311325d5a481c9a3090656fc4cd48b1931e58ec43689a6826f30cc09b489d8daa1cd209bc06d0f0a0f5c09b95a30ac2595c350889713364f7c25388b7131e24644d348998e1226ba350c1a526e5134e46789df13e624644de413780da4dcc0d2899280db0f5c09b84d31206057403686a11132223cad18941113a044c9b283690f224d049b08884913330cc03646a18f0a04dc269890300da30cc0ae856707ae568c44e88a528aa1c243c896b5113101b626989030d4204dc3c2889f139627ac4e78709087605742b3859f0b46169c2cc85910ab222c43c8886d24ca278c4b286dd284e58ec77085ed136e1adc03649cb8d422702413c86d13c5134e35081370f0a2f6c61c89cb13d61c242b8962f12ca159c4618159138210ec2ae93ef061a1f449e484d3104d30e644f891b11412f6e09b8bdb0e7e22925edc59f0b46169c2cc8591139621b24e8c1931029272e0cb937292071a8409b88e9110e4dac45dc8eb0e7e23c2350c6a111761d0447848bb91760cd41c5815d0e821d2447d8b5d001a168c00f8591240a52bc08c883912e217fc4f9962f0dba51b477082b5039e244435b832102ca3b1c1638e9091f71e1423d8483136a58cc4dc48bb826e1d0445246a18ae204dc3a0874916ba27cc46788a5136a58bca578971106e20e41c387c926821d5209bcbdb13a215c409b8113099e045c4e586a112ca2f1445d851d13aa26dc2ad96ef09751a865ed89d11396168c2d385910b3e1664436874116ba1dfc9a08839295e26d44f94137826e1b9c09b8bdb13a2273c28385570d411f8e1eb95a313b104de2d185a70b22167c2cc878517b62744436850111f62f1428e89cb06da0564b0b877f01f6156ca4c86b70f0e4d0425d832d276e20e437d81371206184c4f187e31371240e4838903082252ba4e5c8c30e82233a47dc501096a168c2d385910b3e16645ed89d110da003400f801b002a272c47d88c300de0c5c4da94af10764edc9ab813891f70db40ac961729321adc18b832d263623ea4e8c12f0a322f144cb891b1872311c4e889cb918e272c4b349d18ae61cfc46789cb13a1311e4ec873f13bd30e628c8bc50ae6045c4b3873f13a11286250935097b72f6c61c8b5d16f6233a620c47f1a5130e64788bdb8e821cfc51888e9265e23aa518c73f025e2f6c28c8997187228c486489d8987343244634bdb8e82)))) (q (q (ReplayFast.packedGroup 6 0x158444d45dd8a5605a403687850b3e16642ee813d12fe268c0b192fb076206649a9889f13d625944a4867d0cd20ea418892288bbb05a440f9373103e1e1403681690a56177431a859f0b3200544bf937b12ca252433e81e90cd2230c413889f102a241c18a81d52355207e0b4852b0c6a066c0c9889f1186207c4b28827862e045c4e7859f0b46169c2cc85910ea226dc5af8826903f066c29588c30326227c3c281690bba0f5c006859f003e16645e285130a3a041c4a4867d136e03e4334892d212918d631a819b138118d69b989c08bbb14ac0b4813d13d514ae0b4878507ae003400f852b0ae218d423f881f11be23b44558b5f0bba4dec5e293e72c5e144c08380cb114a58749ab90908bbb155423f8b5f137a140c2cc801512e207a42ee81930aee229448188ce8bbb155423f8b5f137a140c4aa859f003617742bb88370ffe593c13d8281216e0a5c113490381f234b2455c5730b3e168c2d385990b2222aa476c5730b3e168c2d385990b2222ac470c29f135d237e036898a903f1e140b4852b0c6a01b440f85730b3e168c2d385990b2221b44c18b5f12ee1ee43348930903f05a429586350f0a237c3a08669103d237e3a087850eb2168c2d385910ae6167c2cc886d07ae269cad18b5f131e51bc3ff8902903f1d6449a4635938e01b44bc87850b3e16643a089930cfa24f4334819907624dec883893d0752257a295c5730b3e168c2d385990b2214ac31a886d138518d62958785103e18d44f9847f11d62532469c07d253514ae0b4878516be26cc46f852b11e219a4469452b8f0a05a45af89b30ace0a7c47088ed131e264c4d7895b07f2140c08c83ab0daa310441b92bb103a14aca2548ed82d22d7c4d98741138e26f44b885550a0615dc41b92bb24de233a470c8e10a0e04544768741138e310441b92bb2e422552470c8e111db26bc475893491c31b745af83d70e822294ad1962f28da587448883211dbd237e46f88e10bba271c475893c91c32d7c4de88eb1271237e5af88e10bba237a3dcc50328de1ffc3dc48eb816219a41d695132519235e3a08934903f15cc40f48a389ea51b23c7c0b12ff519de334910688d703eca71416982d2271403689870f0a11ac4f3856d0a36228c4dd847d0cee23b408f86e98f1e5a7a33bc1a10f0a01b44c389510dd2167c00d8599002a05e405f9009094e27bc33b88d6914758ec89a487f894e5e7a235c8cb00da261c0b488a311da054c00d80150f0a01b44c389c502d2254445180bf11da15545b085730dd210ec92d89ab033e4024235887f053e12a2235c9510b3200544b681e916b2316c23548a3a5f623aa374c0af01625fd447641698f0a271421d806d130e166400a88a30dd2279c23f88cb256220dc95d87ff02d2254443388ed26f625b40f4846b015e54ec1d888ebac5a26aa235c3d723f211ac4dd89ef094a541486181d51219219e08a8153296105a645189c50f0a1ba44f3847f11964ac441b92bb02d20664476811502a605ec058895082d3228c4e2878500da261c37489e708fe232c958883b276e20dc3ff81a712a205a4890896c82d34f9c05781692a511ba646589c50dd227bc433847d11d5219e78b84a710ce23ae9fc89ba90cf228c1eb800d003e276c08480fb10cd1ba645189c50cfe44d44dd8919132e276a30cc669075240c20b4c66913ed01b62cf85a30b4e16642c8806d0c32272c4f7886d0f0a01b430c89cb13de1ba40b488ed13ee19842cf85990ce660140ce85171376312c4ed83d722220f7c4e2416980da18640b488ca8c6b167c2d185a70b3216442b9886c82d301b430c89cb13de167c2d185a70b321644436801b003e05e419a81690dd201b430c89cb13de1e1400684af0b3215b4aba89970ac2228c4ed81090c6a27dc07d8661034a412230cc9cb11d618624dcc557178523ae2b9859f0b46169c2cc859110da592a30cc9cb0dd201b43c289cd2aea28ac45088c707ae003400f89970ac204244ec89f3293a23ac0ce85810c4611ec30c89b901f641048228413146d28ae39b88cf132e1cdc006801f0212158445289df01f606943118619137a17c482249cda54e272e14f86e8917311fc45c4937a6a624da4dac73911d12506622809291af1994805487f8a3e5984ab846e990fe235c37489410e761d1c9fc89ea92bb064c08f93d692831ba443f873b0e8a27ca43fc06d10fe235c03686e927f227dc39f89ee925b5bbc4ea48e396c627bc3a389e291af01b446b86e911c624b249bc11f2d3d24b64f789018e7627ca471c6e900da238c39f89f691c71d1437448d78dd201b446b88e31202249646589098e76233a480c4a72e9e4dd4b2289251212240439d88a492031cec48089de924b271c39d89c49203157448049098aba591445189db12030f7c25d48fb8caa024a471c6e900da26ec39d89bc91af01b4374887f11a31d1c443c73b13d521feb0189e68dd31ba4480806d135600342cc8591002a21fc4d187c5112e0ccc443898f0c3e020c2fb89cc910f4fe489a487f80da580a374c06d0dd2225c3e2960a8dd321fc4d3806d0dd250f4b0546e990fe269c036878511ba0f5ca82898f07f226ac2b3960b022a14342539375116e266c25580fb126a59c41d087930dd23c6a43fc8870cfe01b419a87850b3e006c2cc887f0812186449a822b0cee19948f682190522) (q (ReplayFast.packedGroup 6 0x25b24bbd3251bce11fc706497581be15ea4b8c53709b6534a4a4c9491d6925b625884af0b7a526a4b2c0392c1d257e2a285370e51255627484db01a2034c0a649518826302a4a4c2cd05a60b5415d8eb71cc63b0c759894d1c5e12c44a4968c929b00ecbbc494986fe1c74049823f1d7d251625884b3241924f625683ee8923399c0998e1c87cb136cb3d435d87ca0d7424847e7889a1f9a49cc4652b8e1e8c3b980b2926f0b5461b485190a2362249ac4531ded24c62c5858d0ce924062288ef891cb0bcc1a482b691af13f49e248ad8a7211c2428cd151bcd0bce42888ad05e6414c16a908a880f101cbeb91fc880f5f5420348ad90a20bcc16682d120b91ea631582752b861ea410d435786b20d5a071c04d01c51e1610387848fcf240420887e7101a5e62071c281010a038a446cfeb22ee08fc9264169911a05a44a8488d9262252400688e5111a24f424b893908f60f5cad1894507be516c08088ac911b2554498894911ae24d4498894911ca0f5c49e816912a2568c9a8894512720f7c885945b033e223407d88ac82d324c40b48948926b23944aa8931129224f4244893926a21ce44a8493191ca24c4566800c926323944aa89510ac250d439d893491cb23945b1894c925b09ecbcb4911a9e22d3a486c55b22f12426015977e91630fe445847c7873e1f1a483c30d1f1d240e2808a4c920316dcbd0464b8b72192a478c501301923b621e97ca8e231584a6c46df8e221b7a474d63f001923968c6800c91bf0974760425784ae49f2135c26b2afd026604c974691b34ba42ca930a91a300349f8412dafa204b245dc37d2e1d22e628696cc916313f4a7b48ab8a2a524a453c5732b1922962ac8c669143141ca1546df8dbe5b8a44fc3252ded226e2b09394911f03cc0be48878db61784ad848818aae220243fc11f2b3a02d2413c11902f90ab638882ac8fc704cc035478580aa573a374c6e92a1656aa374c02f08a2029a350c1bd1e6219ce8b281f7225518d6177914a82c3596c0b046199efe3e2415f8f7c8bbb16e4ad74161831a0584111441b858e106a295c12b2d310d7e88290e921ae2d04863431f8e8234aa0bfc07b263905460d0887e821314840ca945c80db0dc4152839d02ba0464188975b1e36149471d401581620e540bf400d82a200543c2806d001a230c0b488cf117223aa006c06d021200340a880150f0a0a7c4d189930a0a10ec23f8c41106e1ffc18f80b112690c7ea2b956c80df0a7c4d1406d8212003403687850ac24fe433e80932b0250d425388b71326263c051847d00dd042600a8151001a0424484856127f2129ca1193750e7634544de88a513be045419887508213234400a400d801a00540848197ac96278a084c197001b0c7c03680150b3e1664339835f0a56003439b88ce801b158403680150f0a4f642b086e5001a007c4cb8109137e26bc44b899b0cc203ec824452b8ac21b944d39575137d0ec639f88ce86bf00541af8900863f0c7c00a8901063e0d7e3a28014863f0c7c00a8137826e269a18fc015063e1ce400a831f0e8627ca18fc35f063e06944f5435f834a278a18fc737002905a639c895480db00540368169063e25d20b4c01500da05a44bf8739131505a65678168832f588c00a416980da260c00a87371315054600a806d02a205a40cb897f13160d7c4ba819d27aa1cdc4c1435f80da065c00a831f8e76262a0cbc169032e14ac0a88015063e268c3bd889f0662134c4ea86bb2b2d0c7e00a8169032e14ac44f815109a6230c4ea80fb0bba259418f811702c61c3c1d8837d06be0a8c4f586d10a1a5ebc3bb93c305ea0ea44a445dd83324dea295c63502a1065e0a88571002a1b9408f81970a56146c374452b82a2065c97d8169002a221c4d1419782a205a4036897f00da262c00a81970e7625d20cbc5710a36065c37289370a7a4d6a0b4c16902a1134e2b1889a82d300543729603002a1ce403687591315054600a8151136a23c20a8c06d11b2158400a86e502a25c74a11899682a3209c0a888a70e1e15841eb96430e4e23941b38bc6802b14ac0b486a10bba00540b4852b11ba4cbc45d40158a56158400a44a1834a513a00ac4a1002a05a429585190f0a15ec269899b2846129c2518897134e22dc4c789191325134eb128168894305a4951852a83475eb404940158fc605a4295856d0c3258bc3c28015138e2294b2b84a3132e19fc26940158ada58bc1eb800d002a22944f984a10346271c4de8911010611f403284a726ea58747b247e382d214ac2b686192c5e0e6439f932f0fc6228446389c30aba45e2413c56d07b612bc2b096348c3305a4295800d003e006c00a8619104e59bc39f8970904f25c49b58a31111d207e0a9817e8dcf024c33ec5612ea118660b48619115a0f5cad1906f128918663c280b107821b9c00a85990036177405f87850b3e19f41df8619119d1b9e3c280b107220f0400a85990036177405f81690f0a0f5c006859f003e568c087867d077e18647fe810116b914ae29589eb0a56207c4d185dd02d2273c373829f11611b9e47488c30dce227c8bc88e9075a252240fc81f0a56177447487850b3e006c2cc80152a42252240fc52b1186177447483c102d21e142cf801b0b3200540d3881f12ca58bc4a480bf0cfa396240fc52b0bba23a40b4906f139d20560de8faa8c6b) (ReplayFast.packedGroup 6 0x2f5610886fa85b30b6487690a705a640f216ccbd5214a0b6481d4bd5859a0b3c81942dba7822f5416d82d121492f5687b82cd21692f4e3c5816c978b2f14bd192cd001259d25e2c0412d1a163c0e74bc386264ec25e0d21922da2f0416a82d32472216c8434bc1a43245b415d91fe96ef0e041e84b6b82160ada5b1d5370256063c5b0c52b2b6e4ba25a1d7db16852d3e5a78bd317aa0e7c5f04b4f969e0e8c1cd8bea969f2f8c1d48bf28c5f16d43174b41832a047cbbe9440959f17fc47849c98e922afa4b6cee1034d244628f941a8d630ac4bbb86b11dc11f8e43d830882e705cc1e3436986ee0da457e47a9861a27223d3d78d214a0b2487b4167844e0264a1981670a9d1ba611f86e88f3713d427080df01ba05323b7d4f112221dbc1cd83a717011dbe67b8b768ed71dac3b7913f04723eaa3b7c23f04663f023b5cfed22f608c48f0476795660cbc579476195a608e411f913a811b0234994464b8ac65aba307c60f0df518aeb218589261916e61bb810103574d840c5d29525fd02a6054839707322daa054cccf072a2e7a011c4f70046062a04ac5b303fa06aa011c095019213dc06680c5095a4b4c325800b004602a470a8e7b1cde114473f95ad0fc601ac989896d010e39cc74181ef0f5102a625692d30151008e06484f7012a12b49698023015339bc118823f00d656b473f402381920334062864b0086008c25692d30c5656b43b088570ed602a47378e7b1cfe396c2dc816b2b8a39dc74182492c251d8631580c9019a03143258023095a4b4c3cd87611c2a1dbc1f6858b0b1a4c2c14892e90ecd1dbe25692d3086a4c4c3b3ce730ece39ba325c4ad117e24f2315c0c5019212b4969806b019a18ac3254767809607bc03481ab081216ac1f6464b810e38547378e7f004a029c3b787570c9518ae04384ad25a6583cb6287e30016008c204931312da029c3b587670ec21e9c739821b1c4a3a8c02581ef00d1086e3158275043526c611882351d25025606480cd09ee025473d442f8b1657b204ac4f7012a062c0668537018a10bc064857d1362385473c8411089e36b46b887491b5526c627b8095031603342a18537018a10bc064857d05320a4c70a8e790822113c6d689b1180a31946d58da9016e11c4a6b95b300ce39cc73f81f712da39f20c5c0c1019238a204ac0c909ee030471484f7012a0314066842f031614dc14f80c90afa1e8c5678e151cf2104405f4acf8192033473d418b8182033429b829f019215f406286a31c5239ec73c844f017e10442078e20817f35c46d587411b61025627b96690a820a5c14e92cb018203344da80bf0fc602540358acf047208c474f40bf8a8612c4256869d0d46170404a83ed07ea18fc0058604812b12b406685430a6e0a5c06485472c260254b2d930b08e216341fa8005017e062c1a58728959f3914715823301252b3635f86b4949b0094b594a37820250b2518ccbd16da338c64e906f15c128b60338f9d21ae08c48584a2b8b86083c30e461b8b86083c30d479f8a3a10ba0d6d1e91fe608c48c24027809606b420a80270f3d09a62e4826924b9287e3c184cf2fed277e0028c5e93b70e6c0ea911292ff25fc7a049cd83fa429a4e5c1dd0615271e08080f914c127160038a2c938702e4a0449bf8a2626fc36486f8938303fc58349b389c626cca0349bf8b8216fc9d049bd81e64a424c3c39d130e2f024ddc32b2a9126de0cf812327ad26d614b8092936716fc380497f92fe46ca179c6ff04220bca4d7c041232522e607c88b8932f1c04ad88519034d1336139827b236d105ea5584cd082d262e3e487d6930f439c3e8497f83fa44b24a8c4b3186924d629088f28f471e8c49a8efa92930e3c1c98cf2921339b477f84b71df124062a28728895f06dc25884af0c6617242d4424f849e024a3f1c4ad09ca136cb0796c5007210d23d1c44f12011e8625692d28407080caf3475d84d2024a2fec4531211076e2a285370e4d074625684b32de101ae4a48e87096212cc035825b1d6e3ad40e882b505723aca0e8c97f1c2e252474381d104023aac025820f1d7a01ac0f5825d1c5e009412f8ebf04b6151c2a284b1095a12cc1b182b305ce51343d087a30fca1d8cbaa80691d76102496a41d192923a1c035825f04b6151429b872b1d6a2524743806b04b63adcb6e82cf1cc501ae4a48e8700d64b9c4bf8e1712923a1c03595031cc6009c0f58201041e3aac75a8ebd009617542fe8ebb08261f8c3ae92e503b60b9c17581d11d6517f64a492e11d0d01ae4bf89491d0e12b4761898712a207ac100820f1d563ad475e85af0dde4b4c75e85d51c2e012c75d802b082617f4424884f25ca1d8c0ed831100d525464a48e8700823b0c70b84e509ce136c96581cd1d763ad42e18ebd0dfe10cc37781ff12a1261e75a897f1c2e398c01389491d0e12b427484db0266052c4c381eb0402083c7558ebd009617542d786ef2f8a3aec96a84092a81261e4bf8e170266252474384ad25963aec25b8a1f03e607fc7558ea51d7925fe4a48e87041a25fcb7489491d0e08344bf96dd0a8a14dc12d825f0e5525fe4a48e87006e08344bf825b04be59d44c1c5450a6e1caa4bfce631d6a2524743820d095a139c26d963d2be24b2c2c585cd1d7a3aec76186ff096e1bbc60e81f52bce3aaa4bcc5b303e217542fd496d8bb6))) (q (ReplayFast.packedGroup 6 0x215639f8dda8d6b4cf457846a18e6e37620d7c1af0d4245cc1208fae8d4308f411f8fe6835f3fd48c5823b249104a60f88f3e81574dec5b14033853a1ad409480ab006606ba202c6712df106be0cc80bd093e4adc06c80d3052e1a6c351955308ea4fb4423809909be13c4202840303ca215403091450e0206bc03086a11d052156aa980930e0228943508e7f1d691ad60948033017a127c35a80d3052e1a742f9847501321faa41ac0fb18151fa64e389c113fd1bae7c09089047241a235ac1290066127c06986a9052e0a74a6b8527812640dc3f44129806602f424f852902520a5c34d94d70a4e25022a5d3450e49149eaaf803d01c106be44f92ad1b0e12246cf418da39a09cc8104129806602f4667849f025206bc279812b195215242a5818d106a0a7c1dc41af893e02f466781290312152c65484f1031e0a7c0d740ab817a333c24f8193023e06240c7854b195202ac094829f0a9632a427881afac92318a055c0772b3a03842938b56806702f414f81af052e3a4c08f80bd053e06bc14b8e9309ea138c294869d0e0202f40d7829f052e3a4c2798ca90a9214e4294869b053a1c8c24f80bd199e0a7c48281af02520014294867103ca00cc9bd812b259a0624184854b09e232a2019ce87015600cc01b82970d36535c35a40ab81c202ac133869b178906be14f8905017a333c0c9891f27ce03640698297053a1c3c64e86710cde1a6c34e94d7035e598c39193451d0e1ad63b08092835f1c3c05e8ccf27c2042c9f38e53256e19fc29c871f19521bec27984f11d0e2d541a486b50b5216ac049876125c21bec6398855035e3ad43758eb703ee3c1c11c8f569d6f55ac8cd46eb9eb207dc8d641afa5561bac81291ad245e06ba64ec0bd093e0a74667819108ea4fb442383490a7210f426f84f10806327475195cd2bea1aa275acc2b2bee3002751d3452841286e7518323061a286a751cbe506222872729ce53253a211a48fc29f1d6521569168fdb123e21549184a25913e0c8c1908a2499f739fc67d4ad395a61d1c3a08cf495a733bc39d8cec920b06dc0d981b9053e02f495b8ad303265c040698eb327ce0a5c14e8093056e1c743b0890506423a8a759c29707053aae3a0874713e93a8e4ac83111125241647f890f0e822412569c00b053e02f424f857115a603841308e9309d213cc65485390a924c1a569c5290366002c009829f017a0a5c14e869b1d2613d4095811f01064dfc7438bc48ec31d848e88ad30462459a749d653070514a605e849f08ea211c2a58528825302f401081292c5202ea743c89f149d3a0eb7a8c009cff1d1c39d8c249cfb00242934e738a7a0d8a737c6532b464ed4021940d2921398eb3c8b670e493966002800f0159393602585d52a6138ee38783628e9700ac3a54ccf87b6333a717c3d907b611c4006416f814605ba712d68716f22e141cf8bb69c430a94a614e178e1e18ea696d613013211ca216c965085934a69da870099ef53740e64ce186fa4e2a46bc55911ad337e2b1870b0d861c9a667c3d919520032666ca0923762cca5d4c153022a2ea2647cce3075a38025d4d485301105bea8b81530f224d0407c816e96db323cb398b6d07462eda237cccd199e2ea46718e011aba37545d58de90cd2219c2b4870902b21574058843b08dd2ea625588f10ab6204495d951717522e845c28bb719bb159c21d81590e121f52667caf9165a2c945538b3902ba4da43848791163a159cb5a4ccd947a2a0c53e8a7514aa280c5088a8f0956156c2b380b10876056438496b9103d2206244888099931524ad093889937042cb808c9a998f0b5c85a4caf8526024a655c4ad2ff9327638e8719193932a624f847280db03e40364ca7801600740874ca58202505494a9710993b1ad43e54c9ba7124f820a1c5210f564d14b928ee0827f050cbbc813e9933088ca19800f002e16542ce81e5056a0c0a64bc011000a043a649c52111e6048c9a3885b2f7d323eb398b84991b145463c4c87ad320c2c075947099074ed437e4c7d89160f7c22c4c7b8446596c04b818898f3158c491d2e1124513262b184c898ef040407c8a8898e731cc83391d505964702639cc7320da0af48e54c7385ae0afc8324c71a866088c2c692dc9247248c9d04c6d98da3a9418192c518d531b636e86fb0e024b1427197be98d71b74a03830a8d2f18b434b930e98cf313415b4c65acfa24a2630d4e91779317e39e8b3a98a7148435b88f298a353cc30f4c1d81f23072626c0072ab931260479328988f0afc7454c3b806a041a301c1232f7d002600b80090159163e3019344845316342c79443045130e610c83a320d530de915907d05be457a61ac0ff183b0c9c8284c0b87be1224a2d4c0585620abc2ce801704512f2e1938bca97b7412c38e9046978b43d4852809300ce08fc9618f9095331784af38a9891132f1444490ba978b2f1487981ed215d2f160f881f521492dde08a850711012a66091942f25321882147cb7715320ebc1e4828f05b70b0c16d8bdb2f46002483f42db85865f3c4fd858f2d260b6a54ccb7707920a3c1618a9905b6216c16c4a99978a0b0e1618a9921be301416682d121465b748754a9985760afc15c82bd2206429cb6e903c858743b486e8a9905860b1481d96dd21ed301686e90df059e40e25f1c73d12cd2f6ebd1967505b1) (q (ReplayFast.packedGroup 6 0x2d2075c11f0a421b749a397bd12ba12cc07587e29c07314c4b34ded9ad22a3c6e3883f184937ae37e92f90e01342e0a9850106ee342a235c50108d51d4608b83170ea1376e1fe96309bb30dfca8a4d619ac2377a6e2c159061a0ddc7384dbf83260c348764d61a5fe131c6b08dc49b7710ec23f925a9ac30f7428f807d093249da67ec79126825b6c6ef4cb187f211f40314ca1994233f41c78cb09abf16e453c4d0b96a24e5c9b04ce796e20e245c44485890a3762672c5ff25fd323e0d38c8e99b3156ca019355120532861c483871941327629c863e991f12d40858c1c94db29545368a7502b216e2640c30d1495316e25a810b0782069c60e8a0d02020c3481d4c1d81f6546a5f1c377143f054c9b08a1f10e52ebe2a38188950f46cc34691b493af4e747a38b5a93770dfc15048b982b20db41c3882ba6c24d043ec95de8d6b41bc52542e185c22a1c4dd8ce710562ebc1ca87f5153215849d984f917050b864dd89d7105626ec170874719c62eac0a9839511710b864dd882b0fea0cc475d82e10e762ec433e8c1d072a1ad404942e185c22f8c39d88b9176120ae3fa8075105650f45aa8dfe905726ec41587f48323127c05e8190905750f43a3882a97c70e241cb8d62937701d46cc8be300ea29845c881151976366c1d695170f264edc3f489ba97c701d4b03943d0fe92e0e19196e496b3581c54c873b16aa380254ccdff11171d0470347f58fea222c701873b1c0927661bc809293af1cec544488b8fea222c39f8e0691171d143fa482b8e7638023fac0751b2e366439b8d9a8f5f121488c431f863e349a3adcd1b19c50e6e415847285b75aac62d886684871d6c3fa4075853e01d20b7c43d0c7d01d603a8b2f02de55d47608b2c80eb05bc03a837d033e090c1e8829905b5090e0b7819f2af201d614f816f0736090caba8dfd1d6e05bc4eb89d91682031c9a48109006a0f04aba8dfd032a247c03a85210ae22744bbc956318350e6e0b786a12aea090c6af8dfd1d6e2a641cd424382de55d412187af0e7a35723d7c16f2aea090c39e8ce30cc61ebc54c87c71a4d1ebeaba873d0e6e37fa121cd63048638121cdcebd0f224d0478382931901090e0b795750d4233a4700848d1d6e2a641498d2b190a067605183730c86086412187af0f661f243fe93f5073505be14f819d165e05bc2b0819d2546342a0cec29f033920ae05792bb21c906760ce816f301605bc2b08be302de1a842b081a5289e3e5495193f308f620ac6b08c9d111651bc67288090f32219c5ac482b90562e0c6f5866319b1222e5d88e0519d23c9462d8dd883070eb40c1482baa3e38120cec16f111650f40b7888b033a4dcc4158c8f1abd20ae0b7888b033a4dcc2b0862310563582672cce50e6e339a6b0cdbb1b7920ae350819d26e64adc64e843b0ace19e40ac93f30aba35846df8709170651bc740882a9b7f3814674866501ae3e7a6b0c0a3195d222e14f888b1ac205ba6ddcdc10e6e36fa6b0c56125463e5464ecec71bd9222e0b785611116357c9518c8f9ac21cdc6b1488b82de15844458be3a5463b7a445c6a102de15840d292a3289e222c5ac93690f224d047838cae91172ec46e08e05022a222c6744b838cd219846724b59975a1cdc5d742e182a605645c1416f9d8605bc7498a8282df0a7c6ed87590d4205bc64e8c8f17c6054c75b85071d6a2d64a5e87930912123423f93bb1b7a38146f582e12086306a647cddb06fa1a841d78f1f2af2042c05180f906f6034c7c0416f8d422eac6fe816f1c02349ca46879327764edc1d58ef71bfe04540a98ce32d520b846f48c19208636ec28594aa82df2eac6ed837d0d4215741d78c8f02de3c7a792cce910ce37ba78fd58707a1376e6ed8ec3965a2ccc39e829f165d376e7618f1f053e376c6af4f1f9d863c7c749c29f1d253c7e7618f1f1e4a3cfc14f8a2917c53cfe0cc891e9e4b3b0c350829f0aba32741b88a4118d212347024ec38d42157478f8a831aba3c946ae8e010e123b0a792cf2517553ca629c85490e4d3c9654186a10aba3804790d369287e1e4278fcf1f053e3ada78fcdff1c021cdc14f8dfc9e0f0564b7f4efb818e2d0277bc7371c013b7ea7a8a869d8f37ac39b8dee9d8752ec9f28d270f0604ac1d987c92f7e338c15183a324fd342e59987371661262e4c58d0a9d831cf45994c578612315c00881e49d7f16840104a998a4223cc35f8a98992701f4b234a998dba509c0918521033e5d0c9c38c9315325f3c1844ebd92ce51545d64be397c634aa75dc73b19d13ade75b87430e7a381a75bce050e72380a75acce90e7a3392749ca890e7a2a12743c31715e10e6e1cd8822863f0c7c6834e7f8e822cca6edc73d1ac5376605893d29baf1d045d84c578a421eaca368c569bab170c2e686fe98af0794af380052f71271e62b89c69b0311e40064c9d975a1cf45d84b55993a1d045aa4c9d9b321ce46cd4c6381f20c8c83e4c578e825cfa60ec115072a522a5e2c1bd18392d8e9cb83fa96ab366c3a38e06938f553c6cd491f82560ecc36e830b2f7e4d4c0af818f259a315a42ac2db07a11a863508dd5123e36046ed829f138d1a8642a8d810d420a7c6eb46a190aa36046ed856125461a824e3c73d1bad2706308891180fa244248fc7411bb5241621e847490ab21546eb8905265e3762482c73b1bb5) (ReplayFast.packedGroup 6 0x2e6c27e84bd10361f7c5ad8a308583376437d81870c222e84051804f1735035614e95bc819f04d40018343186611ac36e893526fe1adc16081530c1613ec1bb80d51269030e03880c3019e01dc9e892f50442110404d460b9b8e04041bb934c85830b045db446b86ee3a04160815308d641bc9b08beb19464d041908f1f259d11ae0a984fb01aa4c6a160c101174e302c5cf84a5058105fe03d928282af228c0bf41358686000c305932f0c2a055c09a874108d504d609a81570c2a4cbc35541578c2a04d40a9932f16f6055c52c46159a1604d699781350fc60f049978c8e826b4cbc50b8615026a2dea30acb8b142e529c5bf460b8686000c25a83c10c2a4cbc0d3810b0d6a1b749bf8821073220fc35b931b1bb21bec42c860b07da5d8416a88e5186d20fe1cc8be290434cbc25a810b0782069c60e87e38e82284235acc5b073221f4355c7410d69185635586dd26fe18540a98d0b1d69185635586dd26fe18543f146ab90421aac2b98c5a8c2b12d41e086132636042c08086b70c2a1b744cb903b07860f1481f903d06fe0d2c5ed80670125185630a88219a1641bc5284615942e18545bf47e3942e2d345d38c3f173d1aae5db8b7f0b963a4a001c6ab00051d463a88cff0712328a3edc30d06422f9a3a8c38f070e32ca234c3f908fa11a2355c4b507824fa4222c193023e14840a4945d194e01dc087801f0889199e11f8f928c1b08c40b6444581d61f8a1eac95302d20082000c5852a5a0002001c3431236000a027c18b02d9000e1a1804f07aa1d04001844508d71b749bf8a6c888b000c1ea8a5521b6292a1f1c36d28310f560018a59151e05640abc36d09f603540ac972b1d69035635b88728007000c3a0800301aa04d61bb850101f612d408583d50d6e23c4b0b881b0bfe056439688391aaa055c62083230c2214746ad813500be21721eac6dd01f60f0498d940d02ae0f546058c0d052e0e0c0c39037037a414a1eacc13107e36c20abcd551816353206ac5010ab60ddc06a8159294e12ecb0b8d1f07be1adcb958d1681ab03ec67f8c751aa9000e0ab837700061adc478881b0fbe252419183c68007000c25a810b07aa195436e850101f6156ca06931b07c611ac95484bb088e111422483dd208e494c06a8f8688d7351c61f8bee87ab0ddc36e80fb0ab60f041c1809307aa1e1c9af88f10d6e503439286532636072c1f1905325fe06f460343e39a9e36ac41f8c0e87ab4e740b680a31a9d000e1bb85010ab6000c68c8cf902b24aa425d85b908760f746898d210363184428e92928007529c0018d4e82af35a40ac836d294e585c69886b70dba22e2027c3430c1a013c3a0877b14ea292c1c98c8106ee040425a810b18c628cc0aac0a302da4d043ec8af0809f0d0c30687410ef60d0c306837701f61f6c0018323009e1adc478881b0f1a05b405182971885013e28080fb0ab6376462180a302da1e1c9db935f026a131c97f805f07ba344c308851d179e5032001c50101f615a42ad84ab0c2a045c23583170daa0e4c3a88cd90eee1de4396882107a616ec1f193c310ee4d0417a975d036205c4a0f86ab009e17640ab81550e6a000c36b866707a91f6e68c89bb19a118363ed8a8f0ef613ec1bb8101096a042c2ad8a51061a29ec6058a732e561adca2c950f08fe0a8c3068a808fb71dec1bb89e10a02040425a810b0ab61f6c6058c751a2e0c8cb9586b72e5a543c23f82a31a4a183609d860d006531d608b846b062e33649b68779089e55a23edcd1f020212d4085846b276e1f6c66b8317071e3a1c6318c7493c31dec4f04c6386fe41ea4f0c1011a62185423586b70ef217fc6f092ff2e56371a4a4c397071a32b245cd40d263637b21a1c3430eff595c06f9372868722e41a189490e820d0c45c8949072e1dfc1bb89e11c0e2eca4f0c4b518c6278c4f080ea98c725244b38c6321b63592631c96712920c3436a8377072e0f1c41587d70a6221dc39a86691be2314e05e97f48eff22e4545877f1a162eca3bfc8b915160d0c4a48397096a042c1bb83231376259c4f88d6528161dfa4f8c3b518c526ee1bb83971ded25264a48ec11d7525264f889f3096a314c075837712ce25246e28d6d12ce0f040c989d12fea30a4af481d5137642f2629c3770202382c549832318a6259c3bd8d6d0efe0e24a054c5388d6045c3bc936d19b24d040b6844f1bc90d0e1a188b99d8622e4792873f0e922edc7408377072a314c50f48b99d863d0c39f874906ee35a451d815911721b749b093410fb20f1c1908ee1284e309435b86172af613f46e348b99ad222e469840eb823e15c429081932ca203ac0af94e49e871cfc7928ec30e924fec698838f06ee577c3eb87b513a25fd461280af017a0754a6d8df49e4b1cfc7924f1f872a0e3c5bf4ec39d863c7c39f87491a162eda761c73f1d853cfe70283089e4b1d246774f1f9e3e1cfc761874906ee35a451d877f0646502a78fc73f1d861d246778ec706ee0e3c77bc46b1dbf505caef4ec78ef634c2761c749151d3b067058bbb09f6054c1bb906f1c0621ca75ec3932bbd3aee5498d0b17753ade30b83612f8d2dee5bd8a8e9d6b29ec2dc8a729d27285c5d38751173d3a065db906f1a6139c6090807102992dee5db8b7b1ad1381e8378e03143d381627b85e72f651f8e08f852128ba4e1c03b8ca70772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c2228dd706ee34ac937933b257603cc3eb8157183e2d6c67444458aae375cb998741088a2a223f1cbab1a4e0ddc3efc1530eb70e44bd5475180061d443ad47a9864622823a8d7370ea11d6e00180150ea250e4079875b0e821d244b3933b17751e9ea3484248eb750e41e0875b0f4e0eec3d4873f12ce241c6b247a9a62234c43d48d688f4f5ab40a986c70ac61c3c39383670f4e5eac4b347a7ad5a1cfcbd58d308ea30f044e387508eb72ecc39f8bb68ea337f439f8e008d93003424f8e2e8d6b144c3649730881b11f4206444586ee5d6a221c321078d107e1fe879e871b1a9c37d4387a976259a18bc7c927dd0a2e2ae86a081cf40841409220802b04f400a405f8336312a00ac0150006017c1458741070e50e4ad183d701e61b1c18f857101ce047c4e8819325c64d8c2dc83170f4d039e1c394392b460f5c36385630a2612b42b895432e02292c00880e70dba1cfc545940d11a226fc4b4849f19910e1e18f82e707260f044168193061a0ee4877431f89a6107a18bc879064223e2145c003002a017c097882c80bf0f04145831f00be1d044ea89d301d62a0a02fc74100be35741c680f906461a842ae83e285171d04145805f150635744e8815906da1c2460c830d054a276c671428b8e82017ca5d8d5c80bf0a2c02f87411a4e4fec541405f8e8204bc085828b1a4e017c3ad428b86ee0c5c3a083931506274462997f5183237a40578ce316b6075433487d70f6a0a2a18bc377025e042c18b83930d421d0407c815518c631fa02fc39713e1005609e800316ba0e1c02f84ad0a261b1ca1c95a30086107c00a882c883f50e4ad180430ac612b4357801d08865c0202fc3c10d42107c6b1805f088a2a2202fc3c1138e0c8c5208f97091211fc02f8dc1224a37ba20fc9dd16ba058c20f89d1032603acbfa8c530172307c0f08d2b19d237bc0ea847f019a430a20fca890a0e0c8c085837718ee107ca71877b1a55107e3bc934102da028c6318c84870f2d742b88e0113d2378436394390aba03cc3578d6906da4e749a087d9070e27440c9893510fe1f6c1c283c6870f37842ae943901e64e743c393b70f064f0cad180430d8e158c28984ad151e550c1c380e71a621b7437c89bf083e0fc2357d4390d8e158c256857102c61c3c05a87270e460dfc0ef8e6f07d1110e08f819326c615c40b1870f18a602e42a78ebf088519f608f8417832651e21c3c387082d16e6b2e962f10f112ee0af954287c30114218434388e6003200ac9d1032624d400a40b58e1e25a200ac57107820ee43a89689016a42fc4b7895303aa243a001c0150f8a000a067c82329463c1a001c0150ac24f7c00180cf14e21abc50a81531abd033e00a856127be000c35786b506861cfc2b9855b096a0f0407d85011a162ee45ce84a7019e0b041de8b8906da12ec19185b907c2042c40988752119033e35780031a161ad439f8bb901f6005433e89d9019e024a35ac6af00062ef46858a948d5f005495b97930d5e50f400a800307824cd435a873f1ad637dc6f18a9108764aa235ace0f152a21446fd89191b991abe00a8615833615845e4858109c60334b2940cf973a033c5d245678e7e259a06ac56728e5005606a874100060f0400a80d51ace2184384855b02024e743c187c9071a33b441189b481ab000c00a855b078238346b784fb02024e743c3934126be20e4263857707ba11ec06a8bbd1a162a5442889771816376c6e640d5800600546b78cf51c1a0e246e28d3702560f042ad8101273a4d0441c886109f615dc06a8a9503264d8c4bb80bd2f1e00ca06ac3890ab6040419183e2802b00543a080d5002a13ec30a80030ab60f045de810106ee054c1ca83fb10e621843c3878926821adc9af87b10fb220e46ec8851098e15dc64880a3089a2bc416a824481ab0ddc00a87410006035435793fb1a6d1abe06a8c5300060f0418680150c2a0e3c4bb8f0281ab000c54a80d50d571dec69b40d58006005408080d4802b1854001855b1c1a04041bb83970d562ed40a98d0b26c22a343c1878725764d7c00a948b1be6133c6b046ab8ef6000c706861506ee34bc4dd8a8d0d56024c1bf8dbf1a5d1aae00186151c1a26ec546830d0daa0e5c1bb8af110561f5c29888770e6a19a46298df28c2b18543a0800319d918560018cf48c170e4c1cc8b7c86870e5c1cc8b708583054c0ac8b88826b054c4f289e7103e00540578df3093e10142d4866f1209035663a8de680070d0c09a936b0005033e051804e8007033c09a800306860b043a080d50732054c25a83c106ee41bc50f93610d6e1e0c49a92bb0f9221dc67c948b103e1c2426b83470e6a09ec51842c1819e0d0c00181350e8203541cc815302020ddc8378a1f26c21adc3c19341126a376495d87d918863464a4580a30b72133c4348d1307ba1844a0692690fb60f1a06ac74101aa0b0449a86b70dba4dfc1e086152b7a048c30582a32da1185636e85210c265c7c37f86af2d1a05fa160c0d50e822e1486d8b7881ab12d406a81eb05821b749bf89350d6e11ac15187410c17156c5cd810106ee0c8427e950e88d714843d581230dba315a160c2c101a91106278860a85831d040f5855b07822de4080837705821adc22095b109e211ac27e8b9b0c1701f425297dc88d70ddc080855b097a206c3ef8ebc88832de425a83c10c22) (ReplayFast.packedGroup 6 0x6ee130809281731f6c00a80b90cde1fd40a882e08173000c05c87450ac2508c0dd80030fb6005417086bb09fe55ec5c5943d1ad906ee00187db002a0b8427f855b02021aec1bb83252a1e0a8cab381bb021652a483d908506fe1c74049823f1251222e05186e682ab05543ca47db8fb6157ca11487f8ff611623edc0030e8a017c1bb887f01f2000c78b873b000614341988bbb1a2a054c3ed4805900a4b0243fcf1700061d1439d8a9288874a8422148799c5e54fa42ec3c114491f9e9bd891e8dd300ac3f34689810a1ba20b9c68902e520fe0fb9772905709546244095805202523d4c6d915991b7e27a89b28d57156c481466fa4c2000a325c075160d185624b88ec8c171d1c00140158dca00522b3c39d1f190fce2c583f2868b1b1c1a24443945e089a1b6c4ef15890da62de922284db25341364347929228ea03cc1b500f105ce13d927482ab201420640b98e76000a019c0f32c55000e0018015006602e4170851b179202e4001801500660684170413995221cfc54a40b98066312c0d080331896066c05c801506d2055205cc03326ea00cc3e280b90782005452780330c2a129c251817306da0e449378793276e04e439f8a911b920d1c2858f1a86db2ef439f8bb882e7159c69b4139952a373408a80f90a1604e2078c10301e102e601980150006158405c942305c102e61bb80b906da05560b9801519ea005454a8155064600541e387d72576545c5de436d82e600546f3801502e633d405c8a950066005419180f908860e241b644438aba00cc00a83e306db346c6b74173817205cc1bb873f00663c5c00a8de317722a442ae9795068f03e4548417380be00ca0aac395177902e63e2803382e60db40aa8443023e064c9b18515002a02e442e882b020600cc0068347130a21e21a3c44302aa064c08f885d26c614544158103006600341a3801502aa253c43c4347802a055422183470a2a20ac05c8193023e21749b18103006600341b48acb002a20ac07985572ca225ac4eb890a8887005405c836905820d1c65087411a6e5eac5de436d800600543d44347802a000c4458155068e064c0919363002a0f04b018eab10f10d1e05c8015068e005405c883f02aa0da416085150aae21741e0836d0e8227dc4fa88b91bf605fc079817102fa4d0426788390aee110c615807b2a9a373424488508887155c19083e282ff12b428a812311ca127c2b785632746192c0bf86c30f9616a433788ed18a21aa21b6c0150e822ef21a3c7411add05ce05c8155002a000c6ff8d6702b20db4676838902e6182c5da8e0d068e1f5c3c186ab0886308a355cd6702b2145403d928301e621fc0b843478e120e2495d87c910ee4d94a52834709ae09ec39a460b824627944f3841682e702e400a8d671a5e05cc5da89071c1905ce0aa8003002a37fc4f289e70cf904d608f94788173217435580150ac65d4404983770c162b4c05c85570e822ef40a983951bce028c0b98321053a30aa05cc85d0d56005405c85632ea2024c569870f2aa21b7c3058bb52d6204d40a98cfc82df19bc10f816e91cb15bc3709712917333d46dd8de68c1705549fd80b99172005405c860b0e8234bc5da837711c902e60aa86ab0a2a00542b8811f02c6064c9b1882b2d3e02e4ace810300423aac4f248b982aa1aac42e801511722ef469b83910ac65d44049837911cb49bc95d87d72bbd22e628a8571023e058c0c9936310565a7c05c959d13ea4f8a206c43b08191ea61e08b548d57000c00a8a9882ab005477a81550e8222e20aac155002a38345de837701f21ea20aac0151dea00541bb832301f222e42ab874102aa35bc9ce93410fb22b4c1c483c682ab005445c874101f20c8c1bb800305c2158c42e975101262b4c00a86ab02aa379a355c38f0d5522e600a8ad31172359c00a8e0d002a0c8c1cb870911a2322414b885c91a305644c58af09173005456980f906460ddc00182e10ac62174ba88093002a38341cb81551bbd228e1bf809290ff15746ef487d8522024a42ec0150782218242dc3d907b6360241fc38b19cd20ae08f81930291208691091cd04f64082409d5b72bcd030e36394390ac64e443878e6f0e450056061932f00291f8e9c4889a8fb715744b047518d8e24d2220d29f029e16a200ac0c3002a5fbc22046b583425ada220c82d002b030c00a80031866158414593df0882054c35a8a851b7a045407c832306ee4e6a35ac3770e7e054c5448dc1022a03e4191939a88832eb439f8bb0818700543a880c30a26158c36394392b464e44a0283d70086110436e89350d6a5034a408c9a888350e407984410fb61d0499d896f08891f6e22084450e8223ba222d5a307ae282a220d4392b461b1c1e0882d26361f6c97184452d5a11041dd93110f7b48ac8af82c923e511ae88490a905924382220c6c70e1e22ac308844128191116ad183d711ce282a061c751002a000c061874106ee11143f186dd26fe1ef406186a10aae370428184890aee26f423547e38f7a030c3a08377151231dc3d4cb630f511ef66eb80c3888a1b741e089cf1756274c1bb81531c020e643f18a83024624d4a368c190642030c235885b2da111ae0918521268e0aae06c814a818724d435b81430dba51b4091852108d60a8c15597bd0d4215743de80f30186052a3f1c37705165d6a222c7e30e82)) (q (ReplayFast.packedGroup 6 0x2edc65b8a2f018a303a5dbcbb70d5127ce31b8b2313e62c0a5dbca332b362edc9ff8c7503de45d42288fa898eb3d842288f0898c703246994527852e25042934c5b9b12360c39c8d86983b43f40fb8f1c93eb00dcb3a494198b6092c4a489410182035c06980d1179e24a404c858d08ea3a8460e8bdf184230544fa847f1821316e0698c5b052626f262dc0d101a625045cd825d183a312262bcbff00062afa628cd9d00062cd25f0cbe117be1cf45ee4c4993d2000c5ff8bfd0e7a300a4a0c9410496252406b80d30d52237c047932905b125064a096830e49310e65e800315c125060698297128130fe02c931e986f3d247b082391e11282e9018fcf047e453231bca3b181e0374acd8a0b0c6d308e6118c368923124476c4c37a4921a0c9254c238d0e1a349264c1f8c6e1a448ba91b503da487a31bd1f7243517be2ed86790cea24c431b85ef25d52ede5db8f5c983b42f478e81ef214d178e2f18472983309cc8ee4c0f981e4f2c8d04c0f981e07bcb47915c981f3ccc0f68f5097c72f8c922868d24852f8e348869324912f3e5e792470d0649125e7c68b0d2249325adc65d300d28ee51d8b5b243a07b48b94bb7a2e207bc8d84bb5a48246bc140902693eb27d48d84bb1a492476c11c8fe695e72ec491e84151eb5282e505923f14162bca5d8c40f08223d7a0c6c18d23412eb67d481f11fcd2eae2d685b322e92a165429248973b0a5c5cdc0d313792e2678982731e912e0e5be914d057a414a5bec2bb05a641c25adcb5b14752dee069880293ef27dc9224b6396c645cc79981ff22b92d8e5b181f903f63d7a5bccbd717c21d045ee4b71913e21741938a6696c748740fe8f5096bb492c8ed827b20552d6e0fa81f122b92d5667d8e8294931fac7dc49d59fd63efc13d8f72932f29244cb89d523692c1e26683c781920f1a519ca0b248a28cc7f44af3889e3fa2536d23f1fc608e48eb49979492265c0fb924908a63f9a4bfca6d12fd2bc6925828120552b4e54c8acd879a199a565d02d1ee608fc80a4ac59fc608fc8b74a99a2da48d454ac23f1fc12a4606f8666951707840f1800f2c0928be3f58a2f047e4934140902c951328948da4a85a2e608cc8ed4a6d94da07c40fb8f32950709ec8164a8184f64402538cf491ec609ec7894a6da2e63d7c0f791b2949348f47ad81f7235d0f1e1e390bc947746cc89681fb234128ce227923e946303243334a2fa2ee0a0480a4a259f7208fc89647eb9fd60a047b9426f84de1faa50fd245142b45c411f8fe494175b04228844d1fc524b698985e12bce40b47b0804908ca24b2266c4cd236e465413d9018899b282c2668275205d282e8ef8281203527de8ec823322e127d69238281205127ce3a08b1c93e317542fc49eb92ce4abc57949e9abaa2ad24f3cae115ce1d0456c49e59d5a27864f087470e822cfa4f0cb3713bb1cec59c49db9612276639e8b0e93af176c9964083801e001c04149d588a63ee2360c6c12661274e39b8ae6937721b44dd49cf95a639524e5c39f07562e1a4dec803012519ee0078226811319ec31c92fd011126ee4d389f30e82278a4d9d60313d6268c39d89e683b3175c0ec45678232159a4bbcb0b12ee2cea211d2d308464dd24cbcf091ec2114c7ad498ba68a4ed438084df0bd5261639c8b3c92ef1cec59e496b8a321c024b4cef31dd212dc733496188120fc2323d02f0c8e40b24a9c8430e1e059a4a7c2470c7233da4a4c639125102ce02480b2855b4c5c2f08209036a16f431988452bae57ec9a282ac9253092ca5f46998d324bca48fc5c904be58f248dc5c726b1243e5c696d91af9242e6848cbd03aa2ff2483c50116a124166c18d9507be35da481d6ad1b420eac68448f991d219843318ade91df51d46d9848b1b9d182e47786630c1523be6fa866519dd23b659d8661165123a659e8ae70cca2caa473cb2307be2c6a468c51d11e522e60018d871b4635ec48c8d9090ff019c823480380ce43fa3efcfd722ba08c48e64667a1fe199c85347d99fae457411f921e8cdf414c844823f1f01182e3308cda89ff06f419482e487c706f4122438f90fe1e221c4d1750576480a1bccd7907be36121bbd1771fd608c48ef405180a2063a1a3d33921c90cc6b4c95b703c9075e0ac81aa817302e43318661197102e66c78669197d00561c280148007182c00180b902f25ac41bc40158dc2272a001c60b0172000c39d8cef06ee075c04980030e76005419880b9068e35a407c83e30a4a0e221bbc0030e7602e467780030e760ddc00a850d01722edc07c8ec729c60e3c76f4389871223421e3d10104ea433a1bcc003002a143405c873b17062eda0ebc003017213fa00ac60b00061cec00a417fabd2394a00ac3770172000cbc481d70fbe0de414e80b9184a000c19780b913d627a40a98cef2d6240041e380b10fb237d49a087451c1600543378e00802b000c00a817f01e605c42ae8d148fbf0de405c87df1a611f6e03e946086f302e41bc8bb68cd75d44049437980061cec1bc4417801a02f466788e886f3182c1bc41d983b25bb433543798172000cbc487db03ae0a7400180b9184a0cbc4f589e906f2047c0de9567082e38023edc60b0fb512e625c880328dd1f6e05c8003191613fe14b978883af000c39d860b01722a3a08dc1d702360be2145ca4707be2922130c55b0515) (q (ReplayFast.packedGroup 6 0x2a645e7866f02660a0c51f41d9852e19fc00081c90eda236404987e10c8e19ec0ec86a901ae0a7c252828f159606bc1f885fd158919ee2f2976529ad191e2c5858d0cf607922fec413017e114c7d481fd0a9b2d54372874a851f1db406b80dd169507660e4800111b21f84049876d0d4e57840078227254216340ec8e591596223450a86e901ce2b120ecc0010392082c049876d0bfa2d2a0e5c1a721fd072600081d904de080437581cb051e191c92481c903b24774000826f0402308c2a68f61052622044e4454da49a0a4c0628a830a99072614b81c8910307fc90f41c9800207641378201110217940e4488181260764000826f04024b2c536828f23ba2204924924d0d520a7c06e84a5019a3d84816841304f632d40018ada9103080434e86a7249a4914752822d12590a3e000828f03b209bc10086eb8bca07940028a90851f00040ec826f040222044a086eb1846072c14989c90526308c147826f0402250c0ff8821019a4b8c3f54943999e2d724a0c00103b209bc10089411846250c149828f159a323c538494384de024c6428203ac7a162c10149419102076413786eb0001220600081d904de0a5c0498ea50d52037c40141cb83b200041378201039607260f280050391072e137858b03951bae0da85e10b864c4c42d861b146a4e2464e854a8c8f00040ec826f04025784002919283b3191c0ec80010dd61e145ce80d701a62f8c4408291137922064e482a104ba21264408f1c8dd70764375884901a2308c4e480c101a60a842a6825d14e222064e690fc8fb3250c0b946eb83b2035c35441d983b2191e5bd8cae83b3000410485e12bce076406b80d318ed07660ec8001041217f43ec86470d3a2722323c09311be000498986eb0c8e40523ecc8df01a6429c0fc90ec8dd7034c1478a81219d17f60698f1c851f0a5c64441d9800208241168e592bc1039eac987288037140c4404001951200048d991b5051e07ac00d8fb90522024c512820d1e821c948d0950320c604cc2fe92e1235d006e64d8001951200045f180df18390006000828f0522024c54481eb0dd6006c06280cd0192584cb2d866721fa323c87f804b0b5a07640128e4d082a104c970923a80370a3c00086eb053a0a6464481b705222a240f587d9041a039c924902d1ec2487c14086f1249a17543a5863929ae1bec91f801b0b9a265c69440e7851e2a2414e82990522000437587d9041a039ca6b80071cc5039e644828f03d62bc452480e7183e16b401286f11c9a175420484130df62ed436392d48fb3024c0f581af145e1f62375c29d0182034c4a48c8120090006147829101262a240008be301ae2502000c28f0522024c14c829d151207ac644884904de08346318000831b4764ac28fe48003024c5d8826f1712063437885d50df6540c37581330002104c9708a6c90930a445cd45d592ee000c6d141d98b5a17547f58fd72afa07642fc8ca110920bac972944c999f032487e4ca19f9e0d547f04c1f9ebe3c4c7a88f630b5a013437882812f9928be0498acb009a2eac2ea86f12f9a17e460f8a2f10922a647e992e506aa51341758a0a990b3c2411c8f4895130a3c1078c850522024c5448c9b81a642f2642c28f10fa0a3c1078c9b190a0a7414c8ca1195b032487f4ca184de32844eb8bcf1947037c87f4ca19912275c5174c9b990a324606990fe990b0a3c642887c991f032478e4c8995c6000c65f4c85851e0a741078c8504de322434189d711193226107826f053a275c6444c8ba2ba08fc7eb4c89841e28c41078a2f17e132166428c891292035c5e74c89851e083c642869101ae27da642c0c1051e083c642894901a63112642c28f053a3204069900499032fc414080d322012fc614c854c96973ccc11f8f0884ff30840018bff0e4a2b4436386b700ea30a408081651022206c3e4878d07f62d2c0cc875926a62fc49f7896683b31894399827f03b131fe14f8b54975b58f42e68724959b00dc548d6750e49250606f8d328a4f07cc90f428f8a4e0a4c81b85270526024c4a08a910a4e0a4c1474a33975a3ee2147d037051d24866f18ddd0e72379231bc73319e50a3e0498941051e2a64544826f159a178c31b888c851f149c1e6828f124127ce85390bd03da43b2490c527079a1c94566894113e64b2c2e696dd146658f40a2892114ee29ec39e8a7493e725044f985268bc7026433c932d2c26178a60fc27f04fa2234b098aca8c6f5e94399827f0c6e335a566c29f0a4d27ce5668092932f144c28e92d48a4f307c29389410e4a17344f9903725c6073c123803718fe037c0668996983b43f434690fe939327240018bfe950f000c50249979892320433c849925d6265c63a8c1d150d320626689e793ce15340018cc30e7a32f263fca330fd61bdc63a8bcf0cf249dc9754c77a1f61a4487f4c759bca36143a08ddc8fd72f8c51987ea983f250429387250d6e27cc3638c1f1392000c5fe8bf717f62ffc246952e93932ad44e48abc983f303c31b80dd183e1fae3f58b1e93e7149c43047eb80063612293c5270fd6091c81b47eb93e61c94293894116aa27a4363800317f6040414b8b7901262a243378bf70e0631340518a3329ae03343f549f3928227ca5dbccb703aa340a4f9cc77052e024c4f9800318ea2eda63bc6a701ba25fa63ac69d12fe03643334bb79512) (ReplayFast.packedGroup 6 0x1bec3808b630d6e14745f08b5d0bf2213a213c1b50bc216f4af086a30c3a4c5c02d879f068a5842101c29f16f1039e00080e703b218b426682970de2024c35181c9084e273c5aa8b630406579caf28845080a4f9c4f2866f00063dcc7f3957d172e02c46c844278002039c32681d90c5a133414b86f101261a94351885b039206d42619725117e1bec380937f080a1c6c38a948309b613740b39145084e03641e3442796c62bcc21395b88de3554c00044cd853e039a126cda500062cf2073c62d10b607640e4800101ce2184624827f0542279c126825f0ca220842668b5d03f60ab61569176899b06d42f0861d0a3a17f2073c62d03b2072400082930126039c98b97831c9e080c432884515162d8c06c957884072d7441081ff03f629c41018377055b405413d913c81cf0a4c316885b0392000407381b50c660ab496f8099012e1f7a073c1c903b20a4c81b81b50c5a216c000827f068a024c37886dd0a9a0ddc42580e70df6509c38085350d6e1474343884f01b21332427cb6317c230246108a23183629c420a972c90973a5471c8eb88de30a4c0ec81c90002197621781e28c5b000434d8001039216162f2862c83b30724104858501ae24b40008259053a0a644f38b5d0bf220843788291040e06d421785d516ba29c41a181eb000209fc32e8b5b117e4d647048763111a07622fcc5f90d0e491a3b1c76324811f7e13f86fb276a1c6c42587008ec7409c13d91d68b0b0a7414c892d13ce216c14880930392081c104820103d6000449e8a710fbe0ddc29a89d50de21a1c46084090b0a213c3b197751283406c1189014918300040e48209053a0a64148892d10b624f446085c70b125b14a1c8860927b10bc0da8633117e2182460c29100020a742178299125a024c0e48207041208040da87df06ee14d437886870baa216c45f865d0c623824460888d22891fae3f58f08925b072414e85e5000218b631686748c4b1894244847f1ae523be00189e091c735f439c8d7a9183315432e964c917f4d1437d43db87b62302446d0751b86377423e8df090f7367c0018b368d2f1d0459e45fda68a320a0e4c6970bfa00040e4862d0cea0a44217484b8e2a0f92412d2431eba104c91d47819b5223ba34bc5fd0002072431687810d2d1fae7a482311e651a5e34b85fd039200043f585c904be19b23f5ca3b18911a5e000869703911e06149842f0ce917f6000869b0391109e6068741180d0f6e001899e87b30494bc7434387b20f6c1a142538c66254a0e4c1c9000256b442d82530bfa18cc0db8781053221942138a3b2f051e060e480012b5a216c12985fd0c6606dc430842784fe109a1f9cc5b10a21cec3a08dde84a700040e483f304a6172496e92de87e7000432985fd039218cc0db86a51c5e0fcc213c98b0df50fcead68655012618cc1f9829b1252273c3378a4887e70a7c32a809316aa25fc068866f1465014e21380390c3a24f402983f28e970ebca1945fd80020724319824d25dd07262fe8299039218dc00046eb84be17ca2fec00103921bac2fe46f780061cfc3a48b388dd7097c14e95528d9321b447189a68d275494546466f93ca191600180a318b518de12f95528c4b35dc23e8d8c8393072414e82990bfb2c1c4f345f98d261a2c925454d80d626c471b427f8b8a5e9a0e4c27f03920a7c5838be08a6b45cc7f3823123b5133606883c7ab823e4a13fcc0f01b227ca125d5272a65072612581c9078e279a0e4c27f03920a3e00189e884ff092c00086a3018a25fc1e38bd6849713344f38b79039300043518a3a835f170c05dc0e72bf5003e3a59004800300040e480bb2e6a02ec000800f041207243b68c2305222fc4049824b111a28c4565828315320bec50581af22ea0aec90f41af800207243b6800f0522024c1048c2301760a64628824b146206bc5d5888d0ba61c9435b809917e2081c0f58c8b1696189437885d50bf2197442588250d8e19144e38c5109f6223456584790e96481c2328669290e028c59e424b8002003c1048c2301760a6462880d301ae43f406081c90522026423a809d0e4a1adc10381eb10c25e2c90386c70cba5f7473e89c718ea41d4a3294ef290e3d740ecc74b205102ee14e800f800207240079735001e00040e4876d03b245d47768eef01760a4c545864701ce4924611921f0de207ec613827f157d039e2f095e100b630fa05dc00f03b23bb477780010542092c2f095e12bf6016c02c85fc801f00040e4800f052e19ea007c67f000207243b681d922ea0a7c14b88d90fc2191c816800f24921aa406e84a51ec20fc40fe854d247d003e00081c9052e2a2c04c88d90d920a7c0ec8eed1dde082c35395e10176003c02c8e59044603849f381a701ce184436e852110f5039e00081c92bc2003c95080110bc2191c3f081b50c3e039c20041d9800207240ec973503b20a3c29a824b98460a4c4e480010392092c3b68b632bce03742c588610e4a1b1ca5a87ea8a6b0a3c0ec8001036a1784989820b2bc257ec42d800500b6016414988610dba1c946378a350d8e1bdc5df85350a6e108445f45fd98de4c7a147c1d9000207243b688d901260a841478c230bfa2b2c4468ad3050618da2fec00103921f843c0428f8c8e2a2c150809311b21db410595e1177e003c4db8223075e0f4406980df13be2b2c4468b4b1916)))) (q (q (ReplayFast.packedGroup 6 0x29ea14ac1990ae60ecc9bd82950fce19e44bb897f1c9e216c33b8df9148211fc49046778e720e8c33b971492ff1cf43a197151ade121c520497783321f9c12549538daa0ea4c0149438ae631d449ec73d1b1124b668787391a1923b6533873914d114be001852e897311f425c45f98cfe17e2102cc7f2f0506be10281ae911b07ac5b847db8e1260621bfc00306fd0c6623e83188de35d7c37847818f022232389c2cd16f9108e21192d682df1c4c0b7451f8a3e1f6a3b1c0750ec51b0636c86c09137013c44d47a98e161ea2237cb6d08dd1f060c987c08fc7013c3f145b9824616e2075d65d01d507de0fb8e4c827f00d409f414f8e26053a461c6db286122ee00188ba8d5f134c35748c183ee2932013c1f7004d0c56001831490cb1d0c6b7485b9ada1ce46b5484b8e7e2ce2411c7b10f11207e39e8b98902f1cf42468d888a5f205c53441719b261ce46c840cf8e1205642ab83a33032033c3e8878b02e250ec297469780061d2434b419d891a067240bc73d0cbd014608f805128811f7e461800313451f0e684800315dd1d9e556800317311cc61cf86d50e12198c3e146f39726000c553465f950e299232ed363082e4f42311c4fb2bb5177eb6a86a08a5f1a840ac89b88a17054c9b09337103d12e61ef84fd07f212e218cc3df0ab21bca18ac767062a0c6456044578aba028c22b44ff822a142c0a9855d0ad210ec1fc96970a661cc43cc951688571bec37e842b28bd0d1e0a98346899b0404788445da66e523222dc56127bd115e321845a870f000c53283871a81106640b881b0ff61e3422b852f02e9013e3bf804e86ff0c8c18689fc83570cb403281aa86f303cca1c96e0858303cca1c87e88487520c17686fa8357142c121841882b7142c0ad404f86ce133402781ab094206945a9807504c212ac1bc856106fa0e049f98f95012611ec051810106fe0f7c97f881710361fec3c6928f05825c421bfcdcd1b6e352c2b4843b02b21c24b5385328583056416092b71ab10de626681ab16a6098403a804f06ce379c2b0837d2aea0a7c7ca810b1aa6230453c8de31ba60404a5d86611a3a19e466a83b3187906ae02784cd00060d9c6c38da70ac2508c9ef8a671af606ac6cc93751896129c24e819b0baa36445cb865f02a6200440493410f3257fc9b4806106fe350a0d5c00327be35eca118a671b0e03ec00181ab256e36440e48be8835706ac0a98b96809f13341b38561009e0df41c083cf17924fcc0498c4b0c4613e423d807504c2505408086bb102e1feca1a837901463294297815929d6115c3218d4886f301d408086bb282a206c3df84ff06f21cdc14c8c1286f301d408086bb282a206c3df84ff05323042027c561099a000c1b3942327be013c17093751896129c0cd83790aba117439b884914d22e6428487de88bb1574001836714ca2e54286865d01f225ea1bcc8510e6e3612027c56127be508c266800306ce177c0278d7d14d203ec1bc8da51232364c95b8b99109611721bcc003287a2e640a981aa809f156c255856127be508c0018737009e29941bc86ab102250dc5ca92b711da2192027c56127be508c0018367287a208c42d81ab009e054c0ac80a32e162e0242dc4b500061fa2411c00314b650dc38d45df8006214452e87371b0a50f42ef8b8e8f871f0c41147df81f20cac4bd44cd8fbe133209cc13914cd1bce1fc86f2899b2cfc590856128464f7c503885b16a60a7c7ca8b3101fe133242dc5612846281c9ef8b190a162c3439f85d5287a2aac78b8b3102b7156407f83df02b62d423efc7df06ce0e042b09575079e2f249f980930c46312c27c847b00ea4f547ca885b16462c6c5048b3d16565b84458485b8d761cdc42d8b17164e28141ef843b290e03fc19588a5047e559242dc737163d1f7e42d856128461f7c496873b10a23334556492d9606192c54f91bb13fd23b60cd8bc909c64d8c2b085811896058c38783e52d0a54e431887228fbf3c5c3ef485ba87a1f7e3ef885a9183379c53c8ba518d2354a45fc50d01f20cac78d48658e6e350466e8d8e90b72c3c39b8b0a904b048c18445df904a177a427c2e11661212e37685de909335f439b8d7a8637054c08a831a904b1bb421348218e7e2cfa3efc73b0e8a2cf218dc501122603ec18d47639722000c552471b971a000c550465d8cba2992378d66d149d19761958da28c5b1634a9e45f981722b1a2c2cb472ba62fb2266cb3f16422c6459488ed17d111765348b99084f04540a9855b01f64e64a0143998a5a4fd49d2845c8727000c1cc839315390ab63348a7e84cb0e6454d420385c2192a0ecc27b05023cf20e4d5eb1981025658c8065140d003e20a95ef0129000600780c503b2003c00095ad0392195413241c9840607640e4800f26260ab4064884918910ab60ec800f000256b414882658126030406483c684070a7c0e4800f05324ba40008293085d07660e48001040218da073caf31049003e0e4800103b2039c13580d701a20d0c12c842704ca1a6c14f800f139e0ab45ae8a7103fa2d52007c6e504ca000434d81c903b2039c06b80d10686109c12c80d304d606d42619611109219fc1018b5d14e2003c3b14265800207240ec80e701ae03441a1842704d609945b1978284cb00040e481d901ce09942c280d701a20d0c213825904d61974a1386dd2e6e) (ReplayFast.packedGroup 6 0xc3c14c8b4c818f3b8437d940728be0844691955b169902d627d801f142e55ec5148a410d6e2dfc24788f30a3a2e7a019d67119e5007e05a801f006601e40658003018e00340a140b5803e00cc03c80cb0006031c00180cb00f2007c05a80eb1b4e14140848d9b02e2505435d97f527f620442ff80af1a1e1ffc435948f0bda3624878840d07ee147c6be4143935a19f2084c0b500f215cc43040b5803e00cc03c80cb0006042405a81632b4650e42698043020626b40a141098196148400f811f006601e400180eb018e366cbfa819327f627446c981091a1e330c601810103aa06a46be81471b4a121c0c441a9815e364c2348d888313369433c85f9019a46f2075c01f006601e405ac0031a89007e01980790196000c39c873d003e06244ae80b512e603ac6a04189ac0626a433e401f8196257400f414780fa0524a08401f8ae6032c03c8033003e1ce40018189028e238c62981c90f7205c20a3c573019601e4019801f0312000c0a38c53131a266449984cd1329062603c80030e72361c03c80031322051a00fc00312e6007a0afc1011815051e00180cb00f200cc2b9801f18a6051c07993f7070a5fd405780a113a2058c311938502be1a846838d8b1aea177c65d8bfb08ce103436a8669100e0c3c0ea85311002202417893410f760a8c45d828d042e38ea0afc0cb27ee0e144e880a12fea57a40578c5300f2000c0af8189035219a420f8be909060fe45fb846d10121eecbb3431d9bb2024a0d4cd731afe2fe41ef830f03aa46920c4ccb9196a11a465b415f9a0a340464a8f111a05007e001801f16e505262528c5c828f148408f81932fea03140a34143823e064c4e140c798a63512019c0790006031c01989a901db1ce44d640338196000c06380792e7615cc152837100ee08b40ac8557135a1cf438493ef0f8e26943e687d10fa619549af878b01da00cca1c40ed8006220c0d481b50372155c2b28999194e12ac27d810102ca131c299905f20ee05d435c84490c52175c31740eb8ac61b1cad1939107ae050a063c57300f201dc14b857300f2218419a801f019501de19a83832e0e0002028c19301d9007e05085210326047ca2e814900ee007c1dc8050803f007c1eb88988143047c0c993630ae216e4b1780ea80f30a7c14c840b00f2259c06580a125f6065408f8573040a0c7caf2829318f6024c062818f0312031c1e4815f03aa19747db831d13d90c7e1498573014214ac10240798532032c05092fb0ae601e41c0831e80f3032c0ca811f00f203140c781890792057c568968b0cb901e6050840b01964bec0ca8573028a5ba439e807907920004295830506e62fca295c0cb032a0514b74840b023e053428a80a112ba18842954079832a051408f892b25f64c444ae8621031e01e405e80cd0cf241d42978b4f17d630ac5e18bf28a5f3cec7b486650bea36e2295c52f021e0044295452f800a14ae0f08888821315c4af48baf2d1102860658521023e15c49a48109006a5de4461841701424d2429087c08143164c6538c930141109636d941c8817102c06540ab832a0ecc97d95370a561454a3e82070155102e0ca83b3053202aa1d1c9670e7a1d0c69b431f80020b861b8819d90b61cf44324199acfe393a0b6c51d177d032e2b9800301960664205819d0a0e03e41d1831f0de224b4a55877926820b842b1975100c20dec322816c85c3155c28394ab276e20eca2487792682045c07c857300060b849448cd907e61adc2278dd92e0605b218fc0cb033206741d185070aae000c18f852f29564edc41d94490b76266c35089990bbe3104b9584251b1516ee2ab850729564edc41d94490ef24d043bb8311022e0e8c07c85730aca000c255928919b21adc6ec972b00c20dec0b680a31b1202fc36a96d68a5f032c0cc840b033a0e8c18f80f90006256c4ac8d071a06302c680972b0d6e516423f84251a0906760cc80cb0006224c44b88ed058206740618a6114ba302c52d972b0d6e516423f8a5f084b02f420286152689102e3bd840a883f15cc6be80bf196a19a462086252a0d0e8e2b983a2881715cc0cc80cb07470a5c1c3c00300c20e0c17ac37b0001067600185730332032c52983711d6600020ccc29f019706740cc8003083e03e46d2857310c2141c2ab856513ce032c212973d070e1ddc3bc93b7022e1b5418883a9063e4f0c43b93410bfe20ec17a89c70d5623c4a2482c5095616ec0b6941f103a00c4227895308160d72065c1990ae60674001841f01f2369443083a3063e4f9c9bd810b019602f433c80b91b1e426423f8c74874715cc43086dd0256000c6d285711a8229041d18943091235e43be83fd0a3a4d9a1d1c55727ca1e0c43b8a410ae6279c1d1870910c2000c05c91830e6a327c26b980f1891107e0cc80030ae621840ce85070e7a03e440b92b1148220ec6a293b7063e107c08593e726f6032c05e86790bf24262212d4ab12cd107e00194ab1a1d0a5624c841e833b14bc0ccc295033a1d642128967033228a442d4199852a06743ac842512ce066447b44258e7a141c2ab8425295628a49db883b289212346aa442599fe29042468d1e833b0a543ac819d1526259c51f8a5727de1f1c3e6865b0cd2092c9af8a7f017a1094537882d00ea040497f8a76833b0a543ac85730e7a290c52c8a5106e200041c08a39033a)) (q (ReplayFast.packedGroup 6 0x34ea2cbc3d72b1e0d120c7c12b0766063a2b6c1f513e114be09188d289ef360c0018b1c860b350c0018afc852323fc00188a883bb06dca63406180c226dc0ee806107fe165c2cc85950b36181428f41dd895a145409180612d8e15b43a8886081570dc469f406180c20a4414c829d03ba01ecb068c8d042a182443040618246145425688e50dc2165c2b1852f00c213dc14980ab2aea067c0b6829f28fa4f7406280d1060a0c24be7830a860b19e42f383051c92305c3058e1119d637c40588bb2860b0c14b0a8e1089ef158c3a8942309ee21822a0c37b06de0dd457b44f78ac6508c3a88061052e1ae2030c25500c1098e131912704f64032131c28104ea403a12ac37d079e0f2433b40618ea2013c2b1852f0246145425688e50b2a098ca7985db0bc2188414b86a700c22d5435e8255018223bc4e783f3037a3944312918684c7158c0c382630bca048c28a87772dd5098e13184f726fa1c743a8804f0e261ac227bc12304c617a43bb42638dc21d442b1852f0246061c28a84ad0a8213dc3bd82790e46098ca4082a08ef7013c38e8861052e1aa406b86bc8eef1b842cb830b06120d24b46474f968e000c54b471381ba037c5ab425584aa52fa322cbd700062ac20c3c1230ac61912030c061030e3ec235ec56d0126279435dc3f316aa028c0de8e2c8d7303ac4f246b18d52218232ace311d1118be19083251581081e56c8b0f075a2a7a0b6c57302da0a7c358837d079e03f41c080330a2a4f74a3e81030c5e0f2410386548c5f0f3c1be83c90c5d1ac614f816d0ae61ac40198381033e03f2358c29f052615ccb9b83af81d60e02170c2e11ede090480b42e1847a08ec7ba4189831208f411d8f9c83133e2c12090b082db05b414980930ae60b841b383cf075e0a7c0c49737006601d4085841f01fe21fc82395fd18e23ddc11f9032875f0a7c14983af05c205b41b38189079231b21d7c641053e05b417083cf06ce15cc0c49737006601d4085841f01fe2f6c05ac0b5207506262b983810772007c2ab80f9033a21c40c442e18ae6000414f816d0526024c2b982e12e6e00cc349836f02fb1cf457f416d8eb205f41be83af0ae61ac4b9b829f00ea0a640b683a1083e03fc1d186b717951ac60be8573053e0e02349c36f15f519f6103862e8cef048c9ee8515020639c4198465d8592429232ac123102618ba322c5150c890f1eae09573078d1916082927a8c5f048c64383028c5333943c84307858a52e44504127aa86551409383068893112457a839d1559185652a975b170918062ff934130125bf435545df82a65094a8b45d7891617d486545bb94fa02c451e45b98f4e003424c8e2e8573562438982cf0572413a2b3c86d0066278a26bc5910b32169c2cf88288743135c556419d9c9e120c5b683a103390ab61568a3e8acb274c57142e187020b841b8846682db1bec63588f318de05b2299d3892a8d14be28a92e32a9659d413c452b93fa007c52540799a6201e457a450b951e01e450441e3910e078a07ed5792e9503d607e80f50e9d14163048ef089af2a9c39e8aa8884b147421244d38db61474b9444cd992e052a215c5210855118e5778b3915f22a9c1878462890f194493693b52e71120e0c4978688db0674233c4671ac911a650783ab14b1119ea7e8d6688c71c2436a856688930e941cf8a9c883f280c502873d1411102e239847508064cb21dcc24b0d250e8e5618abf0e7a2af21c0c381167e317c59b4381868e2ce439b8b34868f1d0c4c2431faa8a4bc4aa1431ba1460af4852418983123182075c0eb00010a3677097590e49084639e8b8a83530b44a9a403382fa00ca0c4c7390e7a2ee20bec37d0ae600040b8c37b195d051eb69860111ad00ce14f803282875b744fa814481d70dec04940cf86e205f2063c0d1028900ce03a801f0066067408080cf1ada2e1c063819f2e960a4c4b38093139604641bd817c818f007c5c380750216295c48680c71396259a067c0750202007c39e8b8b019e067cba5829319fe024c08c837b02fa0e9c65940cf803e1cf45c580750216296408a80c719fe0c445d48cd926da113c6aa40c780ea24341c284fb0aae15cc063800107a20decac340c7921a0e140a9810106ce0e041e7887312f631b405ac2d5206500ce03a84fb0aae056405a80c7019e04041b8957b2c562f1c35b87831c1e4aeca2a8967126a00cc54940cf818e02d40ac84ab0aae159438483a50e72033c17081012c56142c0be8783268202bc26b88770faa20e439a8439295e196c231847b08ea37da067c0b509f6033cabd90db1c05033e06380b50aae15cc08083711e4258ac000878307021f2404987db147d031e05a8159003e15cc5dd810106e21ce40008bb907020f3c04980c72e96259c9f787d10f165c445d140c786e2007c50980cf16dd02d62ab85730e7a1d0c05a80c7020258ac3c19341257620e4a2a94af0746123c6e689b71c9e59c412540c7816a1cf427d8557018e0404abd962b0d6e1e0c9a08935280e4aec41c9455295e123c0cf93d71a2d031e05a873d09f6155c08083712af658ac35b86bd0f061e1c9a092bb26be20e4a2a84c7295e123c063897b06360d1c193802b009256a493340c794a2234453940b58e861cf427d801f0aae15cc5de810106e200041c083cf012602d4ba58b7f0d620a9406386b71032) (q (ReplayFast.packedGroup 6 0x1be38e813700de013c14983810be61bea0dac4ed0dfa0e02037c1b5026e0df4149852302da0ac438e8721009e2dac03782b7189a5e141c0827f1dc2196427384ed03bd06d614987210e3a1c64049821111560fa4319937d01e606e40bc82ef095a04dc1be852302da0ac4036824b15f6259c152839d079247148a782310369092e0b6848d0e7a2bfc1e7804f07922bd42248381054a10ac9044211852604dc1be852302da0ac41e7804f04221d0c41689eb140e388457e421182da2bec4b38e21140906e609b804f03722aa4037882d070106e60dc8137009e568c1c041b9826e0a4c2e38659037201bc02783a0837318c438e87210e321cf4556804f0ae20e046558513097504de0b6806d0526024c38e872106fa19041b380a30066007c09b8967091a06e45ba8159148228349be827901e60f741c797108373028c2aa81532bfe1e249a087fb107211642bb83dd09f2036a09bc2930e421c7401982ef003e01b404980a306fa148c0b682b1079e19041b38137091a0f240dc81532bfe11ac3c38789073a4edc3fd912108b211a41ee827883731c7401981b901e603e49be9439049506e6149837d0e3a01b4291816d05621c8401982ef026e123400f8093014619040dc815914521cf4b888a170f1209e43fd96bc83730a4c1be871d00da148c0b682b10e4200cc1778137003e08420dacfd11d9a02348394137803e0f3c1b38137070a0adc07981b5104e2e1a0dac01f0526024c0ac82a52e221e0c95d87c928aa0d0410c8b6e826f007c0198293012606d41528a29026e53fc079937d142506d600f8d6d139611aa09bc01f02b20a94b8894ff0f060c5c5dd406d85260f3c1be8523009e04dc1e481b905ce0ac40368ddd1aa2007c15294ff174501b61e483cf0e3a0d9c1388033003e1cf45d38d5500da06d2177c2690a2109c60278d4f1bc20a94a5d87c70e6e0e7c53a868b1bbe482477080dd28bd06e614983c90e3a10bc02781b904e234646f087371bbe23cc13f86fb280e31ac26d84dd09be082498f427182da1cf468f41b99bba05b44b341b5803e2e9c53d8119073a223c9be4137963e013c09b8b1c825b013c9c740ed801a10949a2401d80ce445a00cc12d0027004c19f8959003200744cc89ad116a040400f88db185a264200ec01d002604b445a8019003e236c19f895901da26a40d981b90d8e0cdc22e89ac803b004c09688b50032007c46d833f12b203b44d48573003a002c0da81b9020e0b040d3827120720bbc81a433f802604b407689a9003215cc0d9801d001606e4b2e88930a0e22d408382c1003e155c46d81a72a2240e48198367057625ea076c013025a03b400c4337a6fa03cc1fd8367080d04b600c8741025909c60098893116a09c445f89a885ef1a941374271802622d400e800b020e224c4869439133104b600188cc80330064027856104e204b40d981b905730ae45c14271809e06cc2b081b92b1204b6a11970080330f6c009c01304e20df4027897d001a013c14980930b4a16840db801d001600642c981b9079204b44b182a52a12251a009c271079e0df40d981b902da004c4ab88af003e23541e4896f074a0442009c27106fa0a4c04983c905ee004c47e898905361cf44c040138526024c1e481b7003a002c00c81b900260a94a848337073e0f5219bc3c9079e06cc0dc811085ef06cc0da81b9037a0c3c8af8635225509c613883cd03720a641614271853e06dc0dc835b0526024c17b88b3036e06e41ad8981131216842cd8675125e09c433191de84e306dc0dc835b130226242d081b50b3619d44978663246e09c48db42f78526024c0db81b303720dbc17b833f229a08ccb458336867f0bdc149809306de06dc0dc835b03660cfc5e042f78526024c1b781b7036606e48e195772279065e2c582f6832b0a640f041698476450a09bc73d164501e61518e3a80df15cc0ca83810ae605b4037800d25f64d24988811f0526024c03c8aff119a0a945a08efb18f60f24bb5406f8e7a0d1c0b68b3b001a4bec149811f118a31ec57d80931df608649a4852112ce0a9498891c1061e4f3c55f400d80de167c2d185a70b321644006813710da27bc14f8342826f003426b8342801b05a426b8169001a0f2c09b41698b3e168c2d385990b2221b41d88196801b05a4b61800c868701bc46580031355006e08c801a82d305a41a183b1853e0ec21a1c169001a126c2b093f91862146c1e58417001a126c1a180af286a159c45b89931336263c46e90e501f618a21e5c06f000624921d8c06f136505a62c8859900de169c2d1859f02d221b426b83b100060f2a26bc00d07af15847ca416982d200344f18561118e000c7ca89a682d301bc2cf85a30b4e16642c8857310da179c01988c680df17a4037816907ae168cad184d68bd305a403785e882d3003424e965680df003424f965702d2105c304867700de1af414f89a311ba22dc1d681150d611af630488e080df1824470860900de182435e829f112d1af633b8609001a05a420b856f2c5e0a7c46e88b712b60eb408c86b18036264a33bc60916be0a7c4c74609878218243a087de8c13000c4674567912e000c44243b1876222da26bc56709ad18161e78a2c8acf167c2d185a70b3216442b345e98b3e168c2d385990b2226ea2f3c59f0b46169c2cc85910d91179669e8d3907be) (ReplayFast.packedGroup 6 0x2174600422984522ad41878ae884530c841868ab2844708247478ee705923b12104c209188e3a9a104c2bb05aa3b520dcc1b91fbe0b247e641b9857655520b9d3311dc2042a0a0c4dd0d9d039607291d50576472a072c2d505924702059c2970126039405987610d4a458c0dc822281cb035c06080e4816705048b38297053e08240b9915f0166458c06f90a4816702cc111d01301924292104c0932bfa0e0c7d3824122b905ce049834b22ba09047d380d101ae030404792c31e62458c80991690dd249c48b041418d4a56b4072d163202642940dc817322d20394141915f050244ac14b829d15160c0417f8e8f1d220bec79f80af01260a7c0698fa7044645741209167108a08249f38573034e0504ac4422386960e0a104c0d91e6206e40b9916901ca0a0c8af828122560a5c14e8a8b06020bfc7478e9105f63cfc26f846508f602bc04c8475053e1a8c422916506ae4f9c20a85791b66147c0d341b9852e024c89d80e504f645a434d82090ec1039607290a482e70a5c049869b12923f4c8b38fa7048202cc8ae834b22bd039614b8093053a0a7c33f80d301b23e9c798802501ca02640b9869d0d3619ec8b29167225610542d681f682e702bc23d916908ea119465c800315bd03967d3808522761d84351869b22ca45a423281b902e502ce14e829701ca02cc85240e584ee08a489d40b381a63e9c04280d91e620a5c049829d01ca02cc23291690d3a1a6c8b28761082a19ec460912a81cb036479880d3052e024c3b88775109a20cc072913b0ec21a8c34d822281cb0a5c057847b013209140729168848b0a7414b869d0d3619ec8b29167107e44aa114c27d050644ac33d9168844745940b99168815302a4487421984ba4b2a104c0d3214906e642f8773016506d612e82011d4106768a3823b1f9106560b09659078d06268c2823b1fe505860c4866680db0f3c048806d06fa0a4c0498c7100cd01b61be83cf01220a4c0b092e700da4b141e48201060631c41af418f882623020b0c3cf012201b40b0804f05265f0c2f981452d021bec1dc41618526024414c96e881230df40b0808b00da013c1498093001239641e782b5259a0abc35987230ac639f41e480d1053205141989407012105860458293288a058205dc2090175058603682930c0a024a077c0ef209904de09b914881df416411c8f78811701b4149809301de022c3024137a31e08e47da4135826a0b1c16982fd0466470209acc650466419c15d90648117022c15b83cf079201b4077804f0526024c14c80c101ae034482b814501221b1c03a8135037a0e8c019810117de309461c8bdc826b01d40a2813501fe5a0461a90550d225f4a09ac075083e00cc0808a3d209a415413b8ffa812308141c08bc50771022e00683cf079203bc00c804f0526024c9d48e7d265200ec72c81350a2a022c04885630532034412a8195029a517c279836d2b061c5c33c8ee1033a0814727917d037a098a077c293079203bc04983cf037a058414c8b43022103be1e480ef05264b1c03680930e3e1c5c0c78299044632640038097036a04dc2a741b5aef23a3c72f82bd1d15066674d8e9d0a9d063e14995fc826f2d9427540ef852601b407785631c2e1c8a077c293056e3134111406fa2a6462415f916280db0a4c1be87190e421c7403686332b32095c963845f0cb20f9411492b918cd01b6037806d05260f3c38e837d0c82013c0778137126a063c0cc82b707020914233419987920a4c1e780ef026e063c38e8093126a148c1be806d009e0ad4b46800926fa051403a83810cfa04040519783037a3de209bc37d0526148c15880ef00de01b41e780930e3a1c8438c804f031e0adc1e481b5033204dc0278e25043206e4a0380a30701066600682930e3a03bc1be852305620f3c0c783c9056e03cc037806d0c8200640278b41070206642334219809e0d9c71281b90146118c1c08d23157906e67e88fd905763eaa0dac4dd0ae213bc0da8e25029a028c0688e3c831f09a4bf49678826f253404640ef831e03bc09b806f00da0a4c38e837d085e013c1088b6d0371084637d827f2fda23ca0dcc04f06ce08620c7c29301de554c09b806f00da024c38e837d0a46013c1588e25056e084408593a90792028c41688152f0503be09b806f00da0a4c38e872106fa148c00c804f06ce063c4a882b5056203bc5b681b904330e042418b69077106e6006860f11e613740ef418f80de0a4c049871d06fa013c0dc8af915c208646398269031e0e020dcc04f06fa04dc037829301262db4036871d0e4219041b380a30aba06e430a818f056e091607981998526024c05181988423013c5538af914062bbc152839d06220f248f94137853204da0dcd4e704d20bbc03a81010c3106660ac97110f121ec4027836705260664049418f886e0ada09bc2930a460df40c782b1026d063e1e7818f076604aca9b8b60826f01b414980930a460df40379553026e028c320804f06ce06e452a8bef01f206f41228bd30f6506e603682930126148c1be806f2aa604dc05185710e421c64320804f02b2084415281b90a16309407c81bd209e3a2c0468fa48423028c02783670a562f9c07c81bd2e22208c12241b9809e0d9c9f794bb0f9e28843d883e2826f0f3c1498093009e2be459c8381157a1f9c0de82b115de0a941cf83c9229d))))) (q (q (q (ReplayFast.packedGroup 6 0x2320b3c22d02cd135e1168c78801308b400444bb845a3012250c22d2bf9121e11688d8888708b42214483845a5ba2236c22d10b111ae1168ad488d308b481b4467845a4bca231c22d0cd9117e116963c88bb08b49734459845a4b6222ac22d2cb502661168098889308b45b344419136024a215c22d2cf110961168842883b08b4291441b845a599a20bc22d1d4910061168fd287d308b4b0943d7845a535a1eac22d2aa50f361169502879708b4a2343c9845a49721dcc22d26150ece1169328876308b496143af845a4b2a1d2c22d0fc10896116822481fb03f404943a38ca2024a1cfc22d24bd097e12f8092838b0714049439d845a4b6a12dc25b0125097612e8092848f091c049421f843e024a124c2490125073611681cc854308b415043838c9e024a056c22d0159089e11682268703195c049436d845a0e0a006d427126a134c2df86bf00190d7e3858715068d0c5e16486fc8173157c287804f28721b1cad18cdf017204b439280430e1a524418b83e8830704acb6340b9809e563c365964280bf0d5c1498183049a0db405c8b9500be0d7a05cc36d172a4adcbc98d8f1af2361409e85d5017212e21b6c0030e762aa409e85d4830709341b6818306be12ac61985612cae197c9ef849d0702000c4868d791b0a363c39784fe87032c2c58f815b162d0db60c1835f0baa158439d9423161650dc53241838abe4dd4a1193df093a197c08a836d0baa1cec368850d1b0a35e46c78183197d0db62af93df06b50d7e59780031b2d0d6e02786c72b46563c315435781220a4e628829301262cd41bd829700010d1e32b8316868b0dd4aef434387161e5c9b243418526024c14f809106f60e0219fc29301260004236837307010ce614b8293206d0cde421863b0e450cc60de831b80ce42c2169cac900ce42c4169887e81cb039489c9149057e44ea18cc23103710036006853283bb00340ee4317801a121a146c00d05190c0e0068bd0860300342fe40c3801a030a17fc00d0fc50bf6006844085f700342a542ef801a163a173c00d1d450b7e0068cc8859300349da42c7801a1f2a039c00d00e50ac60069468855b0034bd842a5801a0d1213bc00d0f81098e006840083d70034b2841e1801a4bd20cfc00d271105360068a18821b00349a24107801a4a7a07ec00d24d9025600685a8804300340104091834a013c01d8299053e02441eb84a1012a03f4083814d021a36d460a8065033e18846fb85f71ebe03749f9419f853e0694027829301264e3406b80dd1ba2028c784410d834a4dcc086414d834a4dcc149809301220dcc5a9807500760a7c1eb809501fa041c07d84a10ab60a640868db51bf237dc60a8d570bee158419986d111ea1adc437410d81222d4c03a803b053e0f5c04a80fd020e03ec2508299021a19a46e58c291c1e17dc6588de4821b332c6788bdf0bee32c46694107855a2a4a07ec09509420a7c1eb8679012206949b98299053e1884149809316a6069402793f32d2a035c06e911f22223c9c7cf8413014636b204ac4a1053e0f5c33c809105322d4c0d2804f26e64fccb4a80d701ba02549b986210526024c88f91111e4e3e7c20980a32d9e36ba04ac6210d0e43f434386210526024c7cd8683047634d488e9131215d02460d2810d029a128407e829f05322d4c03a81a5007619e49b993f30c42041c06e819f0122198c39b80951ed5024659d8b17163e0244593419f8aca2b920a6c0fd05320a7c55f8ab10cc6128455b8b5300ea069414980931572190c18c8abb021b12749f940fd89422d4c03a803b1412140414f8b3d05322b0c0d2829301262c6c03285f51646239c2ac848b0c8610743f787f10ff2218c22a86950872196c474849d01d752b42c140918cd212e201dc299053e00ec0cf9575012203ac5f380fd2f0503ae01d957501222f7455e803b2aea0a7c6108293012630943988bef06fa03aa048c29f012200cc01d957507450246aba829f021a0a4c646829301260dec0488000821b00ecaba829f074500ee1498093054a0ac40cf85211ce20514a1781eb03c2053408e945f05be0a5c607803b09e60a7c21785232aea070c36f94071bd60f440de80eb0cda5694381879f23f6033424c826311d224fc086403b858e09dc01d82c90482459c89981f31e710b1e11e82c71eae07b47a242c783f207bc8d44277801a0bbc16381f322ce09dc11b82e722750b1e0069133048208dc16382e7224d0bbe0068f39048208dc1638f2d05cf06dc19c42df9baa24ea164c2c7047a3c3c0fc8fdc858f3c147d081f31f4d0ad626d84e902990ac614b829f2aea0a4c1d742af855e462c11791ea855f08f411b91428313062450f42a581a20a5c0cf829301260a945d68160854b003414b829f05265a2c291842f054a18c44a58f28854b0a7c48f80dd2e9e067c14b83d1018a01f406882a50b8a0abcb2c8355080d0abe14b80dd2e9e031403e80d1053e0a4c04991450f0224c423a42a58526024c33695a508ea1e048a24189831208f41208fac852f0a7c036410783d6562c59d85f51631036e083810b0086036a141c30f0652343213bc23d04823e9a138ca1b061e0c841938a4484af2e3c0018aa284ab324c0a5811d024641fa05ac0b504aa0b4c6634255a1ee0b7c852424b8496106c18d424ba07240ec15d9032816b02d48254245913e) (ReplayFast.packedGroup 6 0x9b41e790ea84db044c15b831906da1c3c13687230ac61442136c2b704da044a18cc2bb05aa082408981f3063208fc8e592150c661c6439081668447088c16a82bb1dad088e75482bf1d1907ce0dc835e81b70adc203822303e616f439080cb009e00644308093028205cc3d4836909c20b2431981df04da0394074831901b60d74345879b00dd07ce37d840703c7013c4304143a1f63e6411d90ac822321f40f1814308b25ddc657811083c7096c43e84592eee32bc29080cb136a037c06c81e3076e1dbc04981f3244e1a4491241f3809e07cc15d919d03da31220f9c3571e6a07cc62444c59d963b6c15d8e9688b321f445186bf0d8e509c09186dd0a42131422c814a898b048c65780712bc20ef41854459ad1a325caf0882487235b744fa814a871741fc4fd97ea86f31d043b342798a2a09e42c493a286cb53e4b62896525350d7e7d282bf1f690d768ac82bf23210c1e20780310b62113c1ae41838ae2060a12ac2bb05aa484a065c8fb019507c6322825503ae000c5a38be517ee2fd41d3801a83af2a5c0408ab4821343dc32e90dc81971d7400c804f195e0e0438e88a307460c1c43082c926623b8437e851d06be013c4308367019607c427b8109161235dc6ca82c103ad0d7e027896d06bd04463b783bb02210d86083836486bf05cc05a430d809e1f0c0f8830d0006298ca5d8da0861b013c4258b08860f23ec049429381022c2212ac04f169202045fe415d809e2e840408d82811706ec03389290b1a11640dd806704960d3c2504081860e022c040815d07160cd40bc80030782013c1de87410d2e23bcbdb8a090a0e0c8c1bc94fa8353000c317408b8116020419a825502f2000c1e0804f0f861b7459c83bd0352048c301830b061a1cfc149430d8dba24d4a13946d2f6a57820d4c081066a05e41e083bd009e0e2c0018a03034e0c8c877408b8116000c02789dc8117000c0278b3681030d7c0d4808b060e0c3436e812306861484a1380030782013c0848081114615fc20b8abd06420d160de80b2861b022c18381a900061d043a38345126a1adc34b830d2bb22ccc58d814702bd0d160018b3e86875c9c184430784aa013c1e087c300061d0457a41a9860e000c0278af88117013c04581a901160c1e001874115fd022e0458307061b00640278697018623ba183c08b0032013c08488ef01860a4a045c08b02f2000c1e0804f034e280c596810b064603fc81d408b84aa000c3a08af500061d04599855309f61d24504808b0646471c48380ff0d6e1de42ff84c70006013c47788e70dba503212ac30d04aa0d9c3a083070232000c1a188a315fd0c1e2628367061a09543a0830706be0e4400180190e92024c061836115ce5a941a28b2b0fba4e7c59196d313822c6a262c2550e820d7c00185910a0e13143a48553120e03fcb9787790d6e17fc263808b2e56239a2c8c2550e82135e0018a08898b09543a4836101160d7c183801901850d8612a800302610d7e02788ee86af3a5c74c9689225d095612a8003009e2ce2183c3c106d909561e0804f18861b54186811907220d9c75e875b0fae14c495d93c310ee533cb73424d944e1e9437d41f19a7e06a60018af8830f0dfc4ff831115d1053e0a781668197024c065869713b10426001884a8157000c08480ab000105962d8841303ed057e0018741164504c673f864a8127024c01d808a824f185cbe383610df5022e049835702da259c0938a05022e022c03a8b3d0daa15cc18880ff02620df43ac800115520eac183972e826332bc349806d0001022e049835702da049c46285731cae1b042898caf2872568cba684d70386022c2cb4127812632bc1bd809306ae15cc000806d012709340498b0b01023504384837102b2017c2b9855702122e544c38f2110c2259c53289350ea21adcbf98d968103024c585824d0e1e02044b386d500be04245ca8153023250a41d587390f221e4c6d193412776049c6cb84fb179a06a49b041278ac650e436380f30e4e0d9c4134081812609341af809316160204532805f0212049c5ca8385121a20b46cb41278dba024c5858081049a04245ca81310ac61b1c2898126826329945858d97121a0eb465f408181262c2c091808102621adc0b286c70dba1484a1386030d8a365c02f830b020204244438b9504aa057c65f4081810204c602f8935012604c412640818102024c12686c506bd04c639c8da28103024c09886b7076a2e5465f808102be1b1c0b2c8610ae6017a0afc0931616054c1268d9700be15cc0b29459102211ec43092bb0a421e3c6c28d8f02be35e403e83fd2e1102060498b0b0102365c02f852f1b0a057c6bc40818262048c28a85632872061c03084c50296368c0408bff2d96073c99195e720c241440f890808263048c58580f30202365c28a82ab27b90206040813086bf368c39c805e812709343a0805e801b0034049433786be024a116c22d066d163e1168e1683bb07740494579845a248a2b3c22d0d710d1e1a3809280ef08b403b428d851a024a1c3c22d070d159611685e28abf08b433d4559845a191a129c22d04a5152e116874a8a6708b4545452b845a3232291c22d0d3105be0b7809285ff0bfc049451f845a4b7a28dc22d260d14461168e7c8a1708b4ac844ff845a3962279c22d1a5913be1168c98885f08b4217408d845a)) (q (ReplayFast.packedGroup 6 0x9fc7728ed30516096c0f682bf079a3bfa145c27f1da63b94256822f25aa3be41af84e709d23bb4145806b0eda0c2475882eb05860a6c5768aea85873b9412383cd057e0ce2145ceed1da63b94256822f25aa3be42a38545042e0b0c19e8363195e0f142f2427f86be0a2c100876d00d6257c12d8483144e08e413f428b83a20a2cbe1820d13ea260a145c35f0516096c4af428baf52139c2748309095a08bc96a87a505163b7471a8e1b1cca3b8c229841301fe29aa145c28b06220ddc1b48e3286ef0af41758e6086d312b411792d51d9e38647688453082629aa145c4ad045e4b541b4837701fe0af41458ece86ef12b411792d51cd239ac7098453082634421b4c4ad045e4b5471f8e2701fe0a2a1afc1b30a8e151401e8369129a0dfc1af808b06c61db404780c100b90d7e4a6837f2f52237c256822f25aa139c2748ef91dca39b476989091dfa388c2e68413026606d4184835f1d610da64a6837700d6097401e84ad045e4b541b4844912110da612e808b046e0da21bfd00304b90dde12e803d03661db4047884108aa163422f805c8117034c045436991be12b411792d509ce13a476c89691dd23b2477585cd2d3a06d4bd48e1d09220c24757841306bf0bac52342c385863bb411c8e368683438c12d43399c96090477f422f8f4208ba161c237046a391214dce451dda05ac736427f9c4e392c1658e32845f139426d822f08661e9412d825f12bd08be2a28537123e0834be189f50e5508b6b4e872a838f01d453080031401071625681c7008a01040e280750a7612b425884e709b61b341078700838b01040e282b5095a385473a8e5b026608b41678e76845b0db43f4800301020dfc9bd89f883e708bc715416d87ae08ec8074017802e0f3c116816d195e0a7c14c80df0672024c1db833f0d1645120d2c1a5000106e60f981b91f4d08b600b81a5045a18cc13f8caf053e5e72116c017079e0a6a108d14b1d1a00c200bccaf042218cc116979d00da566420e801707a10a6e1a08000802f1714319836906be005c159829b11ea158c6268fc685371094657422d842232bc14d871d0e420df4116429b84220a6c1e8965906aa0b0a108c29f04210cfe0ce837684230844152c299067108460368caf02da0f1a0cec19d046a08bc7d9416d995e00ec2858297053e10bc2c8816d01220cfc13f82a50782119c06b829901a6030423a82112af21f9c35b846e867f0a7c2c88091052e034cabc833e8b230a5c14c80d310a915fe0ff8f048adb16ec508445188a243f22a9d17b1fda08ec91a454b80ce5a0229dce791cb612dc7424535a1a643ec11790ac8a4b42bc7cd823b21f9017627484e50966017228ac9f709e713cc11b823d228113ce8f4822f2309130e7f9823523d1125e4a083d688ef172402081cc88a334d486a8f9b045e09ac85743c387863f1412091ea878708dc11a8ff482d314d40b482350785101e7768e4504763a7a1ebcf711ede08bc7b943c3845e3eba1e0c6311e521714bce43b79262119a1cbc04f0ac20e5a157c2af15090e669b9944f0c4105a60b48fc486bf18cc1af42e185c22b2a1cbc58f0e5106c678c822f1e2900e60d88611092e14749b8803909865b7a1cac49b18610c962ca859d06490e0e97f86ad18f9087639f832f012501ce9b183d900e5081e10e820680a300ec0284165805605921b4c54b195d05be1c1816e86bf089c657435d8a4a0e621abc8f901250cbe997832e82ab02c40aa432f865e000ca1e873b15550cbe39d8003065e4fe458c432f8006054450384a726ea213c0ad8b2082ab0554b91432d8a32013c0968725280a1c2c1634325858e0c660cf8728820f041c9998094850b14ec739426dacee131a132cd7300062c4a12acd7b00062c6202ec05d00410916197832d140d0876001821d04ca2b9a10ec3c1072a0e5c3b34089811213cc373421b88ee11d426f94cc8413007c55a41ed9da60af4736414f961a007c6cf411380062b72072c1012c0d036e0b1836c814f0c941898d09003e2ba2018c1ed006203648514053911a0912018c1ed1e5e044c02782970062036ca5b86a3053a08140ff9154806307b485180d303e6044c14b803106da014c03782b722ae3eec228834b014e453c2b18c4d07ae0f0c8ac87331b11029e018811306da1c3c104834b010f0d440a7405383da037c8514031822600c40dd81f2806307b408980cb22ae00c48aa805322b21a041ab405383da456c01891550dde044c065826d01ca455c2da80530cfe1a7c037808724f1014e0298092810f215c426821d0ada3cbc3c2912880a707b401891550226032c34691568063086c33f81ed0226032c8ab825504da039404382b7050a029c01280311e5e454410985c100a50a160f681130196455c12a826d01ca189c8ad85b50ea5086e0f681130196455c13680e5010e189c142821b22b21a740494255856e114c12a4285a2b616d415b87ad0eae1924429825484374c5410d9011262644a2136c249022509562289151050a01ba0f6c11305aa0aec136831906ba07b412491ca83db07cc08980cb126e0aec16a82b704aa3d3c062901f01ba4844344868503da485c3c2919e84ab021c065893703f217743ce92d1005e0aec16a80a708a61144907921100864eb4346825486bb09b41abc9b501250c6613681bb022509b608982bb05aa) (q (ReplayFast.packedGroup 6 0x5433f800d1b2a568ca1c80430ac61b1c28984ad07b61edc11780d5070a5a8c387831f0e46538445181df2f3903562ae943901e61b1c28988710bbe0d9c051872519be0d1a031c0150cfe0824001800d1b2a568ca1c804307b6040c0318127093224442dc82b10bdd018e1048003001a365400a85632b461b1c13c85c10df500361048003002a08b4117825f1b42298c06a86b70d8a04040068d8d027e35dc24592ff10224aec031948d0f85018e08080031aee13f435b94270bda018c26a8cbd075a2f3209fc56f020212d41fe82690dba14bca7c813f052909a60018da10ab61f0ca4687910bfe01f425f83dd0529003612f82090006035408086b7045a298c6d0822f02a605e423088b10cc212046bb81c5001a09a43e141c5890210ec1bd8456801b005433f82090d8a0f6c29084d30602000c35f84590002003407e83711a7e077433c81c484d304641d5948d179a1e54265880481ab000c116820904be298c6d0822f002a24d43e180d5099609a46c6866109024b044048799291909a6001822d0412097c53180d509fa35dc00a89350f860464481867f0ab63684080807d0daa054c093948d052a31243c8879307ba0c3c9a085ff27764d7425f40d58006082412f8da1045a298c00a89350f86514c00a8209045e097c001822d14c603546d089350f861b5408c89030ab6040425e92ff098e35dc1ee807d052a363433087c71a7e228c00082d1058a4ef4a4640d58006368449a87c30daa0464290855b0956054c2b580a30c86040497f84c72e2235dc1ee87830f1220743fd807d07ee0d743cf80d50932363212fc22f045a19fc1048003002a123427d873d295e29a441c85ff04be24d4b9e94bd13cd097e35b8101085109460a98f52845b08b4117c209000624f427b422d8a0203ec0a9822d0f221e4c9a085ff276e244c47882d1285508b607d81530ad6000c00a9517070a08b49a085ff0c02244cc0492ff11e21c1419d872f06ce028c35b8d45135a35f439387250a3a4f6c98c8346845b545c280855b0412000c41c883d1b420eb465e42098efe00520fac003058104e67b086831ec5005600a867f10c2013c0fa80031b4e15841048139045e190439287290d6e1c3c6a18251045a3642128c003256e12745cb937526d2080c5678790845f005433f8209027221840fa80030ac24f7c424822d1b224adc24e8b9726ea15ec10184df01f6361c24592ff114a204421c839a845b118400a867f041204e40fa800310c215849ef8d8711721fd4625819b172e0b6c66042098cfe1f1443041f5802a208458680158e6e1b9433f88610e8a00542f8845b1af9005633f86e510c215849ef87370dca21443a28b0f0cfe218402785611092122c0fa82091b365a541ef80152a46508c0cd849d14d22e6492a86ed124d00560fa86e50cfe21842b095230e8a1cdc1048d9b0dca212442886b711ae17fc435881125760f7c33f8861009e5a540fa848b161e1584a11819b093a29a45cc857b24a21b4ca8b84e30c4249cc00a8d0e841307d4372867f10c207fe24e937483eb1b943a288490e6e2c3c428855d0cfe21842b08d9303ea1fd46259423033629a45cc82db198507d61fc843b0a12122c1ef84b90d0624720f6c0d701a616020f1c4470d55076e01b83e083a31b744b541cda0fe01720e3c003065e2b0a0e2c539122906d62a981b5048208f47d541b5952a45b2099c315050630041898be481ef08245fe40c38032030c1b640a583ea07fc795409ba28208e47d6408b81ae034c9f9405d85725622016c02d0ed2029400180f7112a22443a64023895a017403a85450a6e022c011809b2f8608b204dc02301a6008c4a6809b056a008c12e808b00ba12b414e82510a96071a04dc023045e150c272853709b6026c2be95830f0239ea04dc0d7004714dc011804f01162402011c4ad045e4b5402e808b0266150c350809b0a7e139427384e909b612a40118479036a176c51541b5845e12b496a808b00ba04cc27384db0e022182099c4ad0d42026c27384db0d4e1c045ac85450a6e013c394409b8f4638fc722844d1c81022e02e84ad09ce136c12f891f011604cc351897100021c0404d829d08ee44c4bd4806b040608d4945409b82661a8c27384e50d3617240d984b1036a026a099c91f0266097c2e48637073a071429b84db12e904ce430825f09ce136c0e8408b84be139c26d804f0e3a1e9437f88610c6e080412f87a5036612c427284e7026501760d984b109ca139c045825f0c6e1e94100805d02671a6c04dc5eb058d017602e808b123e18dc2e4825f073a07141e784e709b61e9438e86ff03c50176045891f01365ea402e81cd03b638a472d8e151cee39d40b58133078a27fa0edc01701150736a73808a80bb022c12f85c908c6022c12f805d000e00f428f809b0116097c2e484ad045e4b5425884e709b601ac0e686cd03a31e9438041cd92d208d471f827f1c4d0176045891f04be17240d984e509ce073410782010bd612bc06480d300b9026e04d808a80bb151c2a1805c8137097c1e6826903b5022e25684b32de2022a02ec09b00b9022e4af81d103da12b411792d5096212cc27384e904b6022cbe08945056601ac1858239040238fc713845d04ff12dc72541d183da12b411792d5096212cc27384e903a2242496682b312be0d0c1008a2683db) (ReplayFast.packedGroup 6 0x144018406f8dee01dc4ed4063a80e148403180d5126a3b8437d86d9021a070c4d7810880c71bec06a8521126a3b84a0386d9021a26bc0e186db09e20a5c00c804f00c6024c0a68611018614e464b81e7071a09dc0648ca903e206f41a2806f019e0c8431280ed226d0436155947081ab00ec08b815701aa013c98d86fb280e024c1099281079e018a06ac10d0d8e03a464b810f008200d406a946d00d9045e02780aa81ab035436e86f503d20852086c10d0c2601b6049806d009e018a086ceb70e3e1b1c2908717022e1b1438e80d500320434027870109ce13b42a7863d087a0a74254878110fa0f2404d41ad876211d20d1d21f21120af4901419f83c20d820c1c04f05261bca0becf4b04723c2a0bcc1651e01029679b81fb014905de38d8081160105d64e2852b1899058e2c280812ba22d1209bc09115f20a7c0be8afa824f27fc00f8a62814f013c477814f0656029c9fd88ed14c5032e09b80cb046208fc8f740318776049c3b780cf00620aec8bf40c781a6031a05ec0bd0c31042608480cf216a0aec1118030816b013c0d380b4827f2cc40018d98824f0eec3b787bc8237052c06c9386822f14440dd410395d2075456c40fd9b0e000c59040ed976e2fda067c2d5057e084205ec0bd1faa0af47ef40bd85ae0b2c7e6409b835a02f411f809a81973f2c1198ff8817b3eb47f982331f85025636586c300c20252055c09300c71bdc031873d001a2c3a04fcbfd00062af2043c34f09760f2c277407986960d3c04340639612003600a80030412003403186f31b4201dc35b86c71b2a156c080807906f60e1c055809f0dba04ac9f383b5193e0c2c0578d77197a4e0c0e984fd0cc60a8c25e881110361ed43df878d05121834171409f8156082403b80630006005403c86c71b2a1adc4d0899d1b42003437987c3197a198c04f89d114c5027e1d486d506f604042ad84ab0ad2140447881170622543c408881b054e0aa49e18877103a1efc3c6811b05f21cd42ec82e50a621c1c0e081bf02ea027c36b40ab80f219fc150407980c60824001867f002a01dc3638d950202156c36286bf001a1bcc1ed8da1019e032c1d180fd01560b240b18cbd0cc602f408f80d5189201e41da8887061501e606a8cbd0d8a0f6c16486c71b2a1adc3e183a912160c3c03c8811097e241430395b080f31ed49e1828705e2085c03c40d58a42141205ec0030412018c06780cb00ee19fc00686f3002a02ac65e822f0d8e365408086b714c61404478881110361ffc39680bc819f018c10480030cfe005403b86c71b2a040435b800d0de6033c531850111e2204440d87ff0e5a03540558cbd045e02f605e87ed0f8502f69f380af017a51dc6c640d58412000c031801500ee1b1c6ca86b7019e298c478881b0f1a156c45193e51a7d033e0318209002a003437980a1001a082403186f3023e005429080030cfe01dc3638d95020215c41ed8da1019e02ac65e866301aa314c33c40d5834614e43878ad101aa1a340768e3b0c7e27ec17d8ad7213503b629b86c50d8e1afc10f81dd01da2b5ca41890524ad035629b86c7213a27ec381828524b2087c0768904819f1f0c00180d480ef082403180031b42005403b80cf126a1f0c081872501ab228c69f80d50f8d040e1ed80cb0519033e03b80030412018c1ed801502060e8c1c082c9019e4c846bb40cf8412000c03180150cfe003437983db00ee049c6ca81030c8208bc53180fb019e3684452891925fe14b46c68811017a21dc09f8d3f27ce32f43e186630752227209fc0cb066a02aa081c2090006018c00a800d0de60f6c03b81271b2a040c531850101f608bc2ae80cf1b4215a439288a3021634fc0ac8709027e05dc4828243212504fe2558453089609b2093c4ad0a26568c2b194390d5e049c02183f1027e032c18687230306067a09fc725066e1c9a081c00300c608245318077045e033c1ed8da1001a1bcc00a84b501f6040c28e813f02ee0e8c1c0831682ef14742b887251146042c1868e6d212e1b7409584210df104fe07d84ab0aba15a400186410e4a0d9c4518d3f02b21c240ba87830f0e1f549af81e28207000c031820914c601dc117867f1aee175c43e8c4880ef082417a82090006018c33f83db001a1bcc00a80771a7e1abc6ca822f0146190c067836702020e0c6bb81030f660f8c48b8c488207028c2ae878b0ffa525c0bb40d58cc632f2067c47b001a082403186f30cfe000c00a822f091612046bb8d8d0efa14e42a48f29087a1c8c0658aaf2f39018e0068003003e207a006c67f0006005400680630aae271c39e85130d8e568c2b19439135a03cc0678a690a0e03542bb848d045d035641c934107f60d9cac782ac819f19fc00a800d00c6271ca1c80f32b460f742b186c70e7a054c0bc80030ea25cf408c822f091a03543b780cf1a89035638787270e46228c45d864101460e3a031c00d02a6082400180151b4236543638563287203cc0318d8d0cc203543a887c30f8e34fc38787271146071411740d5800608240318d8d002a00346ca943901e6158c363851307b6054c5318103045e035421d8481070a5a8c387831f11460d9c22b4103802a049cad185892871018e00a8209000600346ca95a32872010c031810307e2049e2b195a30a2626fcac792b90dba1c3c1864103800608240318a630ade)))) (q (q (ReplayFast.packedGroup 6 0x493c2df80cb038e172c5fa40cf80224dd400040cb8022487c91992b50711031e00890fe818702d492240bd802202d62538000814b4afc05240a781b243fa052c0110396026e00880910001025600890fc811b0a7406888df075e10c203ccb0d06e20c12036c01102c1019e0088407047a0904715406180220002029c0111889013e0088d32806f0044392403181624a12008c2970022096c08b829d2e32162c1f3800503ca0d041338483144e19fc3d297c3099200c401b80bd1f063dec0bc8f84806f013c01880e480230044657804f006e02aa00dc0a5003500de00889b480373cdc00d81291e61006e0fe8672802300dc03c829700a61d84008806d053a006a008c29706da004414b8061006e01e402980a70ec1018601b807900a61d8432a82970032013c1b38067002202341b6870f053a04cc0d489e516aa273c0de83291b3e2e5c6d38153075a28b43b580df06920d3404d8fbb0aea0afc15e8873019603bcb03871f095a1b2c3618cab098203c4082809500c2041c131843d0c4a0fca046c04f00ce004414b886080cf00dc03c8053052e013c0d38a2c80a70a5c1b6805300ce0a5c06d808d00f200dc02794c90182034c095953b006202ac1a486f1026a02ca046d303024a5322033c053052e01e401b804f034e019c18d8ac9011a0aec98290e880a70a5c03c8037009e004443080d3053a0cc45aa401b8036014a046c03705a501e600b80b5052e0a8403c82970d460d14061407980f2004414b801b803609c203cc079052e0344029813301a6031c4aa947d06da13743878721011901e614b82a10d4a1a8c14b80c3068a06f41908329064e033c03c801101d2036405e857f1f5d01e603c805281d3013c008813302461c74390865327ae0fcc13c88e306ca366424483df2301033e0278d9f0022298a061c04f16aa01e638e86fa80df1f6498a4037849201bc067836d0e3a00da037c0c300de033c061835306a2026403c84490b9a001c113859d00621b3438f83e50af101e604c80cf01860d4c1a8871f00620f9403c808f125254e426c80ac80f3030c06780310e3e02641a98351009e03b465580792a72089c62680e901cb279447780e481db030c1a58031009e15c4275820710c20a7435d40e99c4e39b411f8e5e819f0df4061c29706d901be1be8037806200dc127806f073e05d4113406f806e093c03780bd809e19ba037c037069e468c05e403791460d3c15b804f10560fcc4f280a3037100c602780ab053a004402780ab006e01bc09380f7064e00c2037c04f01560044001806f016a27a4191803180620d144da40b5809e033a037c00314061d04504406382622cb201bc0ed009e02d406180110216069c07488a3037a00dc0c1806f0fd240cc971826707aa41047bb904708a6018a01bc01102160d9c01b81f5207503b605a80c30022042c0278367013e1d3c0eb806f006e2fec2138a1c81d302d40618011009e0d9c074809f0e9e075c0b1855700de5d6c50e40e9816a004407681f5002202d4085804f034e030c00d80e881db060c03787e913fe2c3c54f832727562bda061c0c3030600440768c9f02ee04243f4864b18162c0a084c06f030503b60c180110216013c0d3818700de0b0481d40c3809e00440d380c3015503a63b783bb207d02d6008882c806f00dc05a40c38022000c98d887d06da030c160871d0e3e1c5c0858e5b1cba01e443f40cf853a02aa05ac271019e02d400d80d4816b000c05a40d5834e0b62067c00d265e024a01bc019006e09c436e80cf0a3207440068dd508da024c3d582fe819f00dc138801b000100de29080cf09ea37540e78037028a00440d08000819f14840a5839117a902d6093832701ed003e014800e81431384a3f4087809e158418c40818d4a4dd203bc04f0ae6017c33c833f0bf2000c1ab4071860a0dcc1b58b0c80a3189400188a6806b06342618241046e3f0a00dc011009e00d406483cf034e4f9c00d4035806a00c40088437049500d6027803526f60a5c00dc36d003500d601886dd002200d40b98297016900d614b804f015600c400889b50186021c38e810b05a500c6126825a8023035414b80310d8e14840088123284e1b7402880ed068600d408d4011802200c429089fb20fe047408d4051802200c40508193071500d664b95e0802300ec290801902120044076805103d603a409d401b936a02aa008c8a300621b1c0088511018d0046018803b0d7e1b1438e871f0d8e035422e81090a42006408b87ab05ce00441a8834b04424fdc01a82fd0886006c275403589ce131400dd37f0102033c00d80768023148406a803b0062117438e81170f561b143638109002200643b08fbb04520af415d800301de09dc1df876b033e0ba401a814900363402008c0310a42004409080710296325c97b95a2821300c406a85210dba509c09183090bc2579caf086c7099903b6018836d0221020604083930ecd033e5878ae907562a7a03bc00306ce1c6c6ba8d0104a235f200dc0cf04c20db400d8076819f000c1b386a104ae340c1288d888037000c0518489019e1d8c6838d9b0756006a067c36702020f7c20c92fe80ef000c0278b931b2a05740a98101031622ea037c08106f1018e0af8b028063035414b89350a42006402781411dc21beca0386d9021a26bc0e18063114601bc049814d0a7a) (q (ReplayFast.packedGroup 6 0x4f4a1e80468267000410440ed800203540018c0281ab000455a821d158502ce07684530135007e000801e811f0004559800317c90176000829d026602ca029c0010116034406080d300a6023c25083b3028a01741aa953b01a9042e06f802a805b0004b7d848d091e00b207fc8fb01b502ae227816b098d0246b5d803680eb000c58a403b800202aa00bc14705ba302a000c2a5002e0002019ce270476397a000c29f012632bc00080d301ae014c4a49122800302440008ce10aa200ec14f8caf0066107c2b18075006e1adc07f810b0eb20e8408a8061017a14e4049829900da316406480df059a0c9c2b2840b20b62f645614033812232bc05e800119c2158c03a85390eb20a7c049803b006601b406480df02ae159420581290ada182c348810b01f64272073c4e902cd004600880e681ab004406a416580220bda0b1c011186d04e60088138806b004401a4161802207320afc01102d105760088524828700440a14039802200e20abc01105c1053600881b4829700443f5414980220c920a0c01108a104ee00886e2826f0044157413580221452098c0110acd04a60088188824f00440ca41258022303a091c01105e904860088802823b0044179411b80222b4208bc01108d104460089262821f0044724405d80220172086c0112d2904260088e46820f0044ac741058022451207ac0111fcd03ce008872681e300447f140ef8022409a076c0111eb503a600891d681cb004487c40db80221ca2067c0111ec5032e0088fea818f004481740c3802245da05ec01104dd02ee0088f32816b004470e40a78022387a052c011248502860088f5e81370044784408780223d72042c011203101be00890bc80d700447a0406980223c7202fc0112055016e00891de80b3004480d405780223c4a02ac0111ea10006008800100aa05c409b4055802200041b78cae803f35dc00f8b00809b069c015404b8006007c6c6404980220f5c24b8235002205b2023c015012501160498209015501060088534805f0044035854d046a07ca015c011078d00a60018244804f005402f40259352000c464400f813251ea002c011004a40b40238fe9004e45d401492490b6600ac0438f61018e037c92284152eea1d944188005249a498cae44005802200140438f61018e00ac0149249004e45d4012902d0092037c922800f008e1594137402b802200a4924802722ea07f402240298022009c8ba802b1ec200a40fc921e805300440148025008e009c0158f610b8248fc2d58fe922ea00bc816804b0822113cad3977480570044020802b24990106008802501ba00a410980d9000a065c0009287271a1882015c0110052170491f80471fd20374922844f041646d4012902d000a0a043458cd2805300440228011004a40b47778eed000a02ec8da802722ea011c7f4808503de00a4926802b009500a60088027000a011c4eb826e804f00440028eed1dde009c2e181af005246d2013c011004e42240209249009a00a48da8201039d01360088025205a021c7b08057008e3fa42e7923f08265dd43af87e52cd6012a014c0690022009c014402b809a0a0449c40278022015c0028027040200ac02a80dd0f0a498c04d8c5680ab004401382010eda00ac92491dd008e3fa402b8025205a00147778f61018e069406f82a1248a01bc20a924d2eea573c3af805900b61f94b358055247d009e008804b002246d4013806990fa01a2013c011236a021c7b08025008e11ec07081a501e640b400282a1041e492401381a304e60a0413e91dd249a48d41aa8400810f004405340698022026c02b8025205a00141508645048e306202bc011008a004402b92490056149c8da402b8b8606cc015405780222202025cca32489011e0088c90805717840088087000100a61e49088804b00446564005802200ac0258f61000a48fc01280bd248a104414f97bb086200a40608fe9089e35c4016c003162100a6008802b053a0094ae7924d03ca1654002804b017a5eec21892491ec248fc92284110cfe40b42028465060e33147f4827b12524772012c011016a00444da829f00963d84002923f248a10440158057205a011c1e9867f0002033c0a88573282613fc8448fe9089e0214350849310ea2034405858701ea00b2002c01100963d84015829d0cfe00140129249136a086406080d722ea40b4922802903fa16cc024841500d21d9441885fb0ba213fc0f24055a5ae4b4c05087f6804b02f4002803f0b820152002c011005602f401292490b825eec0028055819e0fd2012c01100560a74012902d136a0ebc243826e804b00440258f61248a10547f4802500560a7433f8049136a0ebc8ba826f03fa16cc2af8069249a1d942e9882e80970044015829d0cfe015406c80d1136a03143c297bb01ba0794af2932b1fd240b49269249248a162c232845f04de0e94112937b060e48fc1f883f500fa0292015c011236a00ac022c0a71ec100ae008852700220a7401580450812012c91f80cb2492105406140cb817a033c176404b80221044061402b802200ac014923f25c645d2022c01100960a7433f80690eca20c4065924902ca25e40fb923f22ea16bc0229675249d032e008804b00d21d94407867f017a491400085730926032c211923f089e237c7f440cb8022000404d80bd019e0a748ba921f05aa) (ReplayFast.packedGroup 6 0x30e02180610ac2036a040c0cb047e030a021d0e30b8e0204bce817b01ca0624049816f00860faca1c801f0c5a00942f8815e82df05e40b794908217042c082417b8b8e0204ad240e58b8e05ec1f6408181020394b62418982f6246a040c08100c1040608080031649061e9f58060826704cc049400f87d2003a0c1c4a300c105f6217861c82f705bc0bcc56100c105be9ef806081cb4fe4030409580d2025420980e482870a74047413180c200ec1ba89b4822702bc244816e815f044c05740eb8bee0092008c4310022007a05bc0d1018a037406c887d0002050c04c840b0f0102b695f92d2812302b41d7809101ae03440698431003e02dc0758411221903ae04880d701a6445205bc09101a2034c79140ad84ba024607a809101ea5b747c282cf1fb502467fb82d11fb50226209801e80f32cac001813080530094014833301fd013606c93d4808f0134338804709360e5426f8088809b126c026853908ea03240268539093603aa026c49b008e013404c89b4809b11c423a84df019215f2023c04700f202f40698710808f158402381b300f2126c01b84410b9a0b7a023c047016e013401e80ac809b011c048807909360a7406280c9075e12542be801f09be013461783b8809b004401a83c3081e10540be8f668003000402640278002009a022c0010089040e000810280ef000403b400d8002003200ac001002905de000825682eb000427b41738002081a0b8c0010a8105be0008c4282db00043b3416b80020b020b4c0010bf1059600089e482b300043f44157800222d20a7c0010541052600081a6828f00046c4413f800235fa09ec001160904c60008d92825b000465c41198002297a080c0011b1903fe0008a5c81fb000453440fb80022c2207cc00115d103de0008b0281db00044ff40d580022c3a05fc001077902be0008cb68157000456c40a980022a7a04fc001077d011e24d80790af6137c0238472812302449a585c309364c04202829d0c3d024624d80c90b0101e624d869b043603242c1858109be22b203ac5610dce0524115403982ca041200cc4a50c22147400c844500721934329830307fe10b421a40398002006401c89b5094a4fe4308829d0d52045c030812316122c14581847f0252252427940718a0615549d340478a72152406d4025804a23bc012800301a900960008071004a2e5c0a784a7008d00960008025017e3304058807108f62c3403a86650baa129c25280a9003e027c2ab850309a2103203ac001004a02fc66080b1161a054c038847b00ea02a425184a7003e175424288090f321e3c6d3407582a6155ca89817b099e13549d7857680e3000401280bf1982369c03880a9029e2e5c475847f013d01c60008025039202fc2b08071172e066ca1e97810baa19e43d7801e80e300042b080251b4e02fc6608b0d02a61e3c3c885ff2e9e4dd49ef8a67027e007c3f9809e804b0004012849d00ea2c340388b9702a615acba78a67013e01e43c885ff0c0223c438286b7025901e60008b0d1982545c1d68da6804b000403a807900e22e5c58680a90076018424f8025003e027ca5788390ff2302c0a383df02d61adc0484075800204fc00080ab14ce1ad458680af00ea0c12057c37100c102ae000807900e22e5c6608b0d1b4e0eb45bb81ff015101e6000807908f601c45cb8cc1161a5d3c9ba8a67027e03ec280855b1b4e0eb4a8b8c4f0bbe027c3c885ff015501e603c801f0152122404f4079800211ec0388b97004a116c01d407180024adc0a74025804a4fe40544025800215cc6608b0d1b4e018404f8025027e01c43878079026223ea03cc15301b614e4b2f80af146e5fea038c00100f100960008061004a158c03a87b700e20b7c07f40d5843a2cfa05fc0011652000c6c840a9800221ea04fc00101f901d6000803b0ac604c433540518002011a025c00100962c1200fc05101aa007a028c01f043a03b400fc00100a2296c3e2801e80a30004028801f160201d46ba8c4b26ea35c40cd84a7093a1c6c6bc82db013d01d6000801f00ea1c3c09686b7160223c440892bb017e35ec09e80a8817f0004580801f00ea1c3c09686b711e2204495d80bf01531c6c0549516817f000400f943d256501d60008d3900022c040ac801f131a0dc403a8d752c2e2f1c35b8d7b065a00346bc407580022c0407c801f06b6312c6b8825503361574286832b12f61c6a028c0011969007e000807511c600ec0008b0100a2340400f871b196a000403a970d0f224f1c9a083a7023226342228d750c461d540918bcd1a721adc18e4051800200ec03a8b01003e1c6c0a9898d015211146ba805114b6545c07d942d017d01460008b0100ea00ec4c684450c4635d449a94270d6e0bbcabd8123020234e46b8816f00a25162076c0750e8203560018b1a80eb000403a8d76813f0004132408f81aa0004147800101aa00ec0768a1d01ee2d1c55a809f0522300c5aa844517f604045fb8c0b185a2fd4aec808e81db0354102800101aa2ad404f829101da2fdc01d844500722fec41a8bf481db000406a95b90002035404f80f7168e2ad45fc92b1106e4aec433864481ab000406a80030ac203b4a118a1c81db000406a800317ee15840768145168e054c0998bff27f2129c98093b317ea30049ba84f917f603ec1ef949d10d2222c5f641458002))) (q (ReplayFast.packedGroup 6 0x2407b401d888a02e200dc00511f5004620483ec8007051c0018b22801f135c07e400d8946007a004c00d000300040494005800200240028027001e007401a400f8012001406b80df009d0026007842b0f4a00240ed80df0012513c00b4009801e438c48f87a529ce00140048027003e00b409984a8801f00140048029002e07b403b4005800a00a42c7825901b5001600d95990052163c00d8021000a026428f8097000e18cc049800f0012009c00880df0046059c65580052ef20dd4b3281590065008e087837502d1004628f80970b1e02640148199002208ec72182528043026428f809707ca18ccad6814f036e037406c820d00fe01ec2be80b70ae2039c039401b8052163c06d400f804e00a44a484010c72572c38781670046003c094806701ba0012007c009032e5692004c0290ade00242c78021001e0374002801b0c72059c011803f00cd006e00780cd0012163c04c856f005211e42728030801f0024010814f004e00ac06480c52b5a003c002812925ae083c00d8241222d00ae04c840a8043026406080d70359002601580d709fe03042b780290012142c0178023007a008443c851b087e1c342018674805f00ac06b80d3004e0102015c14f004e00ac107810a805700ac24e80168057024c0a78027020a083401583fd2a3a005a015c02b003e17c40129657002d00b6002802b003608d47a6402b814a3fc411a91e6804f0004017847b012600b40159657004d00c612980da805f005c23d93ea8057007c016848b02e900a62b08016803b034c00e401b9fde3c347f884310111006610e8017800200ea008ce4104760662000c001136a00441ba8060800326d4008801b00c200041bd80a8800326d4008806106f60044000829d011e006c07d81570156040c07c80f7074e027c06a8739002e00940588445003204f4325801f021a05fc1ef91b8802f1ce40c080252576006441b8071003d004602384a702a2006c78b829d011e00444da4001853a023c00d89b50002054478b84a7008e00469ea877f18624fe406c80d3004a13e400f810d0022000c1978d15155a2ccc4738079141204540d54011840600440b980ed015203dc09e8155015500460088177005203fc09f8153015e0194018401181460f7c7858fef00ca11f408c40018002048c4da4001853a005c31b80170d46006c000802b029100064da801b002e1a8c00880010a3e1a94235829d011e0384017808327020592017d42700fa009400f85f702b90006000802ba84e0592008c0170d4a1a8c34d829d136a034c06880c104d609640028041002205040d893ed082a007a00bc9b5002e014c4da829d01ae0274047968311be023404886fb0099005e4da801701b2400c0364017803605cc4da8005005602f40a681090132059405f8359023632ac031813101f603dc00c8017003d00ae4da829d005d006e01589b5053a006c017c45d006d00ae01581930085006e14e802b011e036406489b50d4600bc212913127ce14cc00d402f853a18dc351869b136a00ac06c80050336034c0648571053a01240ce802f02be00e4232804503224fb44238185003e137c2788113082a38140ec40458202012c3a08078805726d414e805500ae1a6c35186a50a52011401580d101820046002808f0362010400881fd028100467ff90b32142119413d80108057011402a802b13690136075801e808b015c3528055136a11ac12c80e1009a011202bc9b500aa01b402989b480ab26d414e8116808b031406889b500aa047c0224055aca6049a022c6a5136a0a740218045018a0f640478c3b037a0154b29817100c1015602180c507b2138c27a812b00ba058408e404581c256b40154043936a0a7406c808f000a0dec1ba80ed064e0d1201fd69101e5004656f800302590016002808b00c100160228005002202f41cb8060802300fc0084005807e001402180118d4a1a8c0084043800a00fc02180810021010e0028055008600fc078809501ea104c0c1801e80ab001402a804300b6016404a803f00860154002805b00b2017c02b851d1862018202bc05700c1017e10785c902f9016601f80110b920334077805f010a5694291818f00b209d4063405b808600142e48055007e01ac043801101be01a4291806f01360a04139805a8137230409d4069807e01a40084087800a021c04ac5c9041e060c0be4087800a020610780612cae106a035d599000b0014030406981be0252002c3970009015e10786210c36128c28b9308800b0184021803f000a015c034820f00d6020406f8398810300fc021800500ae00d42088187003d01ae00285b70cfe1a9c01a844d00c215cc43a4069807e01a4008405781e208e407440558eda015402b806981be048202bc03f082e004202ac201007e053c20b86a50021010e021814b02c600fc02a86eb0021010e02180a7016a05e4129405581be01a2021c09b000a08fc05d876d00d600fc05980610086083c2e1894f019e04e402a8093094e050c0a880870052038cba480c900ad010e030803f000a0044050868d094e024a01fc0610102129c9ba8081053a010c01f808f075e02f409283a50ab20fd201fc4a7007e034ca2892bf07dd02060218093010200fc06b80d300c24afc05688bd000a04444a481350d1e04da040d0e30126010c00280bd01861c3c20086830101) (q (ReplayFast.packedGroup 3 0x5b4ad180030055003e0a280168003005c2b09423001e0002001c00102b6000a008c0190001003600880008013000400b96570035000601180170002009c0d0801e8003000c0978013002e0054b2b801d005212740068001001205ac5f4401f804200b2001c003003d00b69b98024801f0064007400182d20002010c7370001000e000873f0005005600a800080370094008c7450001002e0068016800f005c0068017000e041c4b040078016001c0838011003a0142003c5610036041c4b08011000e002c287807500410026004813c8057002459940298012192a013c00901d9008e00480d48043552c26c80bc803f) (ReplayFast.packedGroup 0 0x4800b0022005c000800f000a00340129657000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36685 : (runProg 6 (evenMask 217) (s36685,get4 s36685 0) p36685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h87 h88 h90 h92 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R Z7054 u16 16),(R u1 Z3 1)⟩,⟨(R u88 Z1016 88),(R Z4915 u78 78),Z7698,(R u88 Z1016 88)⟩,⟨(R u107 Z1819 107),Z5379,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,(R Z5856 u127 127),Z2654,Z2654⟩⟩,⟨⟨Z187,Z3885,(R Z7252 u92 92),Z187⟩,⟨Z1167,(R Z5041 u127 127),Z1167,Z1167⟩,⟨Z2052,Z5495,Z2052,Z2052⟩,⟨Z2841,(R Z6281 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u26 Z478 26),Z4276,(R Z7367 u16 16),(R u26 Z478 26)⟩,⟨Z1404,(R Z5148 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2246 43),Z5663,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6714,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4538,Z7468,(R Z749 u16 16)⟩,⟨(R u126 Z1560 126),Z5258,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R Z2485 u128 128),(R Z5762 u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3439,Z6908,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7128 u92 92),(R u65 Z34 65)⟩,⟨Z1088,Z4947,(R Z7738 u92 92),Z1088⟩,⟨Z1869,Z5408,Z1869,Z1869⟩,⟨Z2679,Z6010,Z2679,Z2679⟩⟩,⟨⟨Z256,Z4108,(R Z7294 u16 16),Z256⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5064 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2092,(R Z5529 u87 87),Z2092,Z2092⟩,⟨Z2878,Z6336,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z547 107),Z4352,(R Z7390 u16 16),(R u107 Z547 107)⟩,⟨(R u26 Z1424 26),(R (R Z5169 u78 78) u102 102),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2278 107),Z5688,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3204 126),(R Z6773 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u72 Z821 72),Z4571,(R Z7522 u92 92),(R u72 Z821 72)⟩,⟨Z1586,(R Z5287 u102 102),Z1586,Z1586⟩,⟨(R u113 Z2517 113),(R Z5782 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z6932,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7181 u16 16),(R u65 Z69 65)⟩,⟨Z1115,(R Z4976 u87 87),Z7779,Z1115⟩,⟨(R u109 Z1936 109),Z5448,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,Z6078,Z2734,Z2734⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4170 u78 78),(R Z7313 u16 16),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u26 Z1312 26),(R Z5085 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2201,(R Z5548 u87 87),Z2201,Z2201⟩,⟨Z2975,Z6436,Z2975,Z2975⟩⟩,⟨⟨Z604,(R Z4396 u87 87),Z7417,Z604⟩,⟨Z1487,Z5193,Z1487,Z1487⟩,⟨(R u109 Z2320 109),Z5713,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3274 64),Z6797,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u26 Z901 26),(R Z4632 u102 102),(R Z7578 u92 92),(R u26 Z901 26)⟩,⟨Z1625,Z5316,Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R Z5806 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,Z6963,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z150,Z3825,(R Z7205 u92 92),Z150⟩,⟨(R u88 Z1135 88),Z5015,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1996,Z5470,Z1996,Z1996⟩,⟨Z2795,Z6178,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z401 72),(R Z4224 u102 102),(R Z7345 u16 16),(R u72 Z401 72)⟩,⟨(R u26 Z1330 26),(R (R Z5110 u78 78) u87 87),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2229 107),(R (R Z5571 u87 87) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R Z6548 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4488,(R Z7446 u92 92),(R u109 Z659 109)⟩,⟨Z1516,Z5219,Z1516,Z1516⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5740,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3353,Z6852,Z3353,Z3353⟩⟩,⟨⟨(R Z983 u87 87),Z4694,Z7608,(R Z983 u87 87)⟩,⟨Z1745,(R (R Z5339 u87 87) u127 127),Z1745,Z1745⟩,⟨(R u113 Z2605 113),(R (R Z5831 u102 102) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z7001,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7062 u16 16),(R u65 Z21 65)⟩,⟨(R u88 Z1022 88),(R (R Z4920 u78 78) u127 127),Z7706,(R u88 Z1022 88)⟩,⟨Z1837,Z5386,Z1837,Z1837⟩,⟨Z2663,Z5863,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z206 1),Z4062,Z7261,(R u1 Z206 1)⟩,⟨(R Z1171 u24 24),(R Z5046 u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2060,Z5500,Z2060,Z2060⟩,⟨Z2846,Z6300,Z2846,Z2846⟩⟩,⟨⟨(R Z507 u78 78),Z4300,(R Z7375 u16 16),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),(R Z5152 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),Z5667,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),Z6722,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z772,(R Z4550 u127 127),Z7477,Z772⟩,⟨Z1574,Z5265,Z1574,Z1574⟩,⟨(R u49 Z2505 49),(R (R Z5767 u102 102) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z6915,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7139,(R u1 Z38 1)⟩,⟨Z1093,Z4954,(R Z7745 u92 92),Z1093⟩,⟨Z1880,(R Z5414 u127 127),Z1880,Z1880⟩,⟨(R u49 Z2693 49),(R Z6038 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4126 u78 78),(R Z7299 u16 16),(R Z273 u8 8)⟩,⟨(R u26 Z1258 26),(R Z5069 u78 78),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z2096 u102 102),(R Z5535 u87 87),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2887 u128 128),Z6344,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4368 u127 127),Z7400,(R u107 Z556 107)⟩,⟨(R u26 Z1428 26),(R Z5175 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2307 45),Z5694,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z6777 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z830,Z4578,(R Z7527 u92 92),Z830⟩,⟨Z1590,Z5293,Z1590,Z1590⟩,⟨(R u113 Z2521 113),(R Z5789 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,Z6937,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R Z7185 u16 16),(R u1 Z89 1)⟩,⟨(R u88 Z1123 88),(R Z4994 u102 102),Z7787,(R u88 Z1123 88)⟩,⟨Z1950,(R Z5453 u127 127),Z1950,Z1950⟩,⟨Z2757,Z6092,Z2757,Z2757⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z4178 u78 78),(R Z7317 u16 16),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u26 Z1316 26),(R Z5091 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2206,(R Z5554 u87 87),Z2206,Z2206⟩,⟨Z2986,Z6498,Z2986,Z2986⟩⟩,⟨⟨(R Z614 u92 92),(R Z4404 u87 87),Z7421,(R Z614 u92 92)⟩,⟨Z1493,Z5203,Z1493,Z1493⟩,⟨(R u109 Z2325 109),Z5721,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3284 64),Z6809,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z930 u90 90),Z4652,Z7585,(R Z930 u90 90)⟩,⟨(R u88 Z1653 88),Z5321,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2555 113),Z5811,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z6968,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3855,Z7218,(R Z164 u8 8)⟩,⟨Z1139,(R Z5020 u127 127),Z1139,Z1139⟩,⟨Z2018,Z5477,Z2018,Z2018⟩,⟨Z2807,Z6206,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R Z7349 u16 16),(R u65 Z437 65)⟩,⟨Z1361,(R Z5128 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2234 107),(R (R Z5576 u87 87) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3059 64),Z6574,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4500,(R Z7450 u92 92),(R Z665 u78 78)⟩,⟨(R u26 Z1520 26),(R Z5225 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5746 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩,⟨⟨(R Z988 u87 87),(R Z4706 u127 127),Z7619,(R Z988 u87 87)⟩,⟨Z1771,Z5359,Z1771,Z1771⟩,⟨(R u113 Z2617 113),Z5838,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,Z7005,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z7071,(R u65 Z25 65)⟩,⟨Z1031,Z4932,Z7721,Z1031⟩,⟨Z1850,(R Z5393 u102 102),Z1850,Z1850⟩,⟨Z2671,Z5960,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z4081,Z7272,(R u65 Z227 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5051,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2072 u8 8),(R Z5507 u127 127),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u64 Z2854 64),(R Z6312 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4312 u127 127),(R Z7380 u16 16),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1416 26),(R (R Z5157 u78 78) u102 102),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2270 107),(R Z5672 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),(R Z6732 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z776,(R Z4558 u102 102),Z7486,Z776⟩,⟨Z1578,Z5271,Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z5771,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R Z6922 u16 16) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7149,(R u1 Z42 1)⟩,⟨Z1101,Z4960,(R Z7759 u92 92),Z1101⟩,⟨Z1886,(R (R Z5423 u87 87) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2713 113),Z6052,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,(R Z4144 u78 78),(R Z7303 u16 16),Z320⟩,⟨(R Z1302 u90 90),(R (R Z5074 u78 78) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5539 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),Z6386,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z573,(R Z4380 u87 87),Z7406,Z573⟩,⟨Z1432,(R Z5180 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2311 45),(R Z5701 u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3218 64),(R Z6783 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4590 u102 102),Z7533,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,(R Z5302 u127 127),Z1601,Z1601⟩,⟨(R u49 Z2525 49),(R (R Z5795 u102 102) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z6942,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7192 u92 92),(R u65 Z115 65)⟩,⟨Z1127,(R Z5001 u127 127),Z7818,Z1127⟩,⟨Z1959,Z5461,Z1959,Z1959⟩,⟨(R u126 Z2769 126),Z6116,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4196,(R Z7325 u16 16),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u26 Z1320 26),(R Z5098 u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2216 43),(R (R Z5561 u87 87) u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3005 43),Z6514,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,(R Z4412 u87 87),Z7437,Z618⟩,⟨Z1500,Z5210,Z1500,Z1500⟩,⟨Z2329,(R Z5728 u102 102),Z2329,Z2329⟩,⟨Z3325,(R Z6839 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z934 u90 90),(R Z4672 u127 127),(R Z7593 u92 92),(R Z934 u90 90)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5326 u127 127),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2575,(R Z5819 u102 102),Z2575,Z2575⟩,⟨Z3595,Z6984,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3866,Z7239,(R u72 Z172 72)⟩,⟨Z1159,Z5026,Z1159,Z1159⟩,⟨Z2043,(R Z5484 u102 102),Z2043,Z2043⟩,⟨Z2819,(R Z6236 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z455,(R Z4252 u127 127),(R (R Z7356 u16 16) u92 92),Z455⟩,⟨Z1381,(R Z5134 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R Z5581 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3070 64),Z6592,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4512 u127 127),Z7455,(R Z694 u16 16)⟩,⟨(R u26 Z1525 26),(R Z5232 u87 87),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5753 u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨Z993,(R Z4718 u127 127),(R Z7688 u92 92),Z993⟩,⟨(R Z1780 u102 102),Z5369,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2645,Z5843,Z2645,Z2645⟩,⟨Z3654,Z7022,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,Z7086,(R u65 Z29 65)⟩,⟨Z1044,Z4937,(R Z7733 u92 92),Z1044⟩,⟨Z1859,Z5403,Z1859,Z1859⟩,⟨Z2675,Z5986,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z239 65),(R Z4092 u102 102),Z7280,(R u65 Z239 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5058 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u72 Z2082 72),(R Z5525 u87 87),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2869,Z6320,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z531 43),Z4330,(R Z7385 u16 16),(R u43 Z531 43)⟩,⟨Z1420,(R Z5162 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2274 107),(R Z5682 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3193 126),(R Z6766 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u72 Z811 72),Z4566,Z7498,(R u72 Z811 72)⟩,⟨Z1582,(R Z5276 u127 127),Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z5776,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z6926 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7177 u16 16),(R u65 Z65 65)⟩,⟨Z1105,(R Z4965 u127 127),Z7774,Z1105⟩,⟨Z1890,(R Z5428 u87 87),Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z6068,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4160 u78 78) u102 102),(R Z7309 u16 16),(R u72 Z331 72)⟩,⟨(R u26 Z1308 26),(R (R Z5080 u78 78) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2176,(R Z5544 u87 87),Z2176,Z2176⟩,⟨(R u26 Z2956 26),Z6416,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4388 u87 87),Z7412,(R Z588 u16 16)⟩,⟨Z1468,(R (R Z5186 u78 78) u127 127),Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z5708,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3270 64),Z6789,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,Z7539,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5307,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),(R Z5801 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z6950,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7198,(R u65 Z128 65)⟩,⟨Z1131,(R Z5011 u127 127),Z7827,Z1131⟩,⟨Z1966,Z5466,Z1966,Z1966⟩,⟨(R Z2783 u102 102),Z6160,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4212,(R Z7329 u16 16),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u26 Z1324 26),(R (R Z5105 u78 78) u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2225 43),(R Z5566 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),(R Z6534 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z628 45),Z4474,Z7441,(R u45 Z628 45)⟩,⟨Z1507,Z5215,Z1507,Z1507⟩,⟨(R u45 Z2334 45),Z5735,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,(R Z6846 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z959,Z4680,Z7599,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5333 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2591 49),(R Z5825 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,(R Z6993 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3881,Z7246,(R u72 Z179 72)⟩,⟨Z1163,(R Z5033 u102 102),Z1163,Z1163⟩,⟨Z2048,Z5490,Z2048,Z2048⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6266 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4266,(R Z7363 u16 16),(R u26 Z471 26)⟩,⟨Z1385,(R Z5143 u78 78),Z1385,Z1385⟩,⟨Z2242,Z5658,Z2242,Z2242⟩,⟨(R Z3099 u128 128),Z6638,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z724,(R Z4524 u102 102),Z7459,Z724⟩,⟨Z1533,Z5253,Z1533,Z1533⟩,⟨Z2474,Z5757,Z2474,Z2474⟩,⟨Z3433,Z6902,Z3433,Z3433⟩⟩,⟨⟨Z1003,(R Z4904 u78 78),(R Z7693 u92 92),Z1003⟩,⟨(R u43 Z1789 43),Z5375,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2650,(R Z5849 u127 127),Z2650,Z2650⟩,⟨Z3672,Z7032,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7055 u16 16),(R u1 Z18 1)⟩,⟨Z1018,(R Z4916 u78 78),Z7701,Z1018⟩,⟨(R u107 Z1827 107),(R Z5381 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,Z5857,Z2659,Z2659⟩⟩,⟨⟨Z191,Z3935,(R Z7253 u92 92),Z191⟩,⟨Z1168,Z5042,Z1168,Z1168⟩,⟨Z2054,Z5496,Z2054,Z2054⟩,⟨(R u64 Z2842 64),(R Z6282 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z489,Z4280,(R Z7368 u16 16),Z489⟩,⟨(R Z1407 u92 92),(R (R Z5149 u78 78) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),(R Z5664 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6715 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z750,Z4540,Z7474,Z750⟩,⟨(R (R Z1566 u78 78) u90 90),Z5262,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R Z2486 u128 128),(R Z5763 u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3451,Z6910,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R Z7132 u92 92),Z35⟩,⟨(R Z1089 u87 87),Z4948,(R Z7739 u92 92),(R Z1089 u87 87)⟩,⟨Z1875,Z5409,Z1875,Z1875⟩,⟨Z2680,Z6014,Z2680,Z2680⟩⟩,⟨⟨Z267,Z4112,(R Z7296 u16 16),Z267⟩,⟨Z1254,(R (R Z5065 u78 78) u102 102),Z1254,Z1254⟩,⟨(R u72 Z2093 72),(R (R Z5531 u87 87) u127 127),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u88 Z2879 88),Z6338,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u107 Z548 107),Z4354,(R Z7392 u16 16),(R u107 Z548 107)⟩,⟨(R u26 Z1425 26),(R (R (R Z5171 u78 78) u102 102) u127 127),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2299 45),Z5689,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z6774 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z822,Z4572,(R Z7523 u92 92),Z822⟩,⟨Z1587,(R Z5288 u102 102),Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z5783,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z6933,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7182 u16 16),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),(R (R Z4978 u87 87) u127 127),Z7782,(R Z1119 u24 24)⟩,⟨(R Z1939 u102 102),Z5449,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2750,Z6080,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z384 72),(R Z4172 u78 78),(R Z7314 u16 16),(R u72 Z384 72)⟩,⟨(R u26 Z1313 26),(R (R Z5087 u78 78) u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2202,(R (R Z5550 u87 87) u127 127),Z2202,Z2202⟩,⟨(R u126 Z2978 126),Z6442,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z606,(R Z4398 u87 87),Z7418,Z606⟩,⟨Z1488,(R Z5194 u87 87),Z1488,Z1488⟩,⟨(R u109 Z2322 109),Z5714,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3281 64),Z6801,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z906,(R Z4636 u102 102),Z7579,Z906⟩,⟨(R u64 Z1632 64),Z5317,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2552 113),Z5807,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,Z6965,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z156,Z3828,Z7206,Z156⟩,⟨(R u88 Z1136 88),Z5016,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1999,(R Z5472 u127 127),Z1999,Z1999⟩,⟨Z2796,Z6182,Z2796,Z2796⟩⟩,⟨⟨Z406,Z4228,(R Z7346 u16 16),Z406⟩,⟨(R u26 Z1332 26),(R (R Z5111 u78 78) u87 87),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2230 107),(R Z5572 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3047 u127 127),(R Z6550 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4494,(R Z7447 u92 92),(R u109 Z660 109)⟩,⟨Z1517,(R Z5221 u127 127),Z1517,Z1517⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5742 u127 127),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3357,Z6853,Z3357,Z3357⟩⟩,⟨⟨(R Z984 u87 87),Z4696,Z7609,(R Z984 u87 87)⟩,⟨Z1749,Z5352,Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R Z5832 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,Z7002,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7065 u16 16),(R u65 Z22 65)⟩,⟨Z1025,Z4922,Z7708,Z1025⟩,⟨Z1838,Z5387,Z1838,Z1838⟩,⟨Z2665,(R Z5865 u127 127),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z4064,Z7263,(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z5047,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2061,(R Z5502 u127 127),Z2061,Z2061⟩,⟨(R u64 Z2848 64),Z6306,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4302,(R Z7377 u16 16),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1411 u92 92),(R Z5153 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),Z5668,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6724,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z773,(R Z4552 u127 127),Z7479,Z773⟩,⟨Z1575,(R Z5267 u127 127),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z5768,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z6917 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7140,(R u1 Z39 1)⟩,⟨(R Z1094 u87 87),Z4955,(R Z7746 u92 92),(R Z1094 u87 87)⟩,⟨Z1882,(R Z5416 u127 127),Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6042,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4128 u78 78),(R Z7300 u16 16),(R u72 Z285 72)⟩,⟨Z1292,(R Z5070 u78 78),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5536 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z6350,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4374 u87 87),(R Z7401 u92 92),(R u107 Z557 107)⟩,⟨(R u26 Z1429 26),(R (R Z5177 u78 78) u127 127),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2308 45),(R Z5697 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 Z3209 126),Z6779,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4580,(R Z7528 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,Z5298,Z1591,Z1591⟩,⟨Z2522,(R Z5791 u102 102),Z2522,Z2522⟩,⟨Z3524,Z6938,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7186 u16 16),(R u1 Z91 1)⟩,⟨(R u88 Z1124 88),Z4997,Z7788,(R u88 Z1124 88)⟩,⟨Z1953,Z5454,Z1953,Z1953⟩,⟨(R Z2759 u62 62),Z6094,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u72 Z388 72),(R Z4180 u78 78),(R Z7318 u16 16),(R u72 Z388 72)⟩,⟨(R u26 Z1317 26),(R Z5092 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),(R Z5555 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2989 126),Z6502,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4406 u87 87),(R Z7434 u92 92),(R Z615 u92 92)⟩,⟨Z1494,Z5204,Z1494,Z1494⟩,⟨(R u109 Z2326 109),Z5722,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨(R Z931 u90 90),Z4656,Z7586,(R Z931 u90 90)⟩,⟨Z1654,Z5322,Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R Z5813 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,Z6969,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,Z3859,Z7219,Z165⟩,⟨Z1140,(R Z5021 u102 102),Z1140,Z1140⟩,⟨Z2020,Z5478,Z2020,Z2020⟩,⟨Z2809,Z6214,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R Z7351 u16 16),(R u65 Z440 65)⟩,⟨Z1362,(R Z5129 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2235 107),(R Z5577 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3063 64),Z6582,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z688,Z4502,(R Z7451 u92 92),Z688⟩,⟨Z1521,(R Z5226 u87 87),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5747,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,Z6875,Z3375,Z3375⟩⟩,⟨⟨Z989,(R Z4708 u127 127),Z7623,Z989⟩,⟨Z1772,(R Z5362 u127 127),Z1772,Z1772⟩,⟨Z2626,Z5839,Z2626,Z2626⟩,⟨Z3651,Z7006,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7072 u92 92),(R u65 Z26 65)⟩,⟨(R u88 Z1034 88),Z4933,Z7725,(R u88 Z1034 88)⟩,⟨Z1853,(R (R Z5396 u102 102) u127 127),Z1853,Z1853⟩,⟨Z2672,Z5962,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z231 65),Z4082,Z7274,(R u65 Z231 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5053 u127 127),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2075 u8 8),(R Z5521 u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R u64 Z2857 64),Z6314,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z512,Z4322,(R Z7381 u16 16),Z512⟩,⟨(R u26 Z1417 26),(R Z5158 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2271 107),Z5675,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3151 109),Z6739,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u72 Z808 72),(R Z4560 u102 102),(R Z7491 u92 92),(R u72 Z808 72)⟩,⟨Z1579,Z5272,Z1579,Z1579⟩,⟨(R u113 Z2510 113),(R Z5773 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z6923 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z7173 u16 16),(R u65 Z62 65)⟩,⟨Z1102,Z4961,(R Z7764 u92 92),Z1102⟩,⟨Z1887,(R Z5425 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6058,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4146 u78 78),(R Z7304 u16 16),(R Z323 u8 8)⟩,⟨(R Z1304 u90 90),(R Z5076 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5541 u87 87) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z6406,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,(R Z4382 u87 87),Z7407,Z579⟩,⟨Z1433,(R (R Z5182 u78 78) u127 127),Z1433,Z1433⟩,⟨(R u45 Z2312 45),Z5702,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3220 64),Z6784,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u102 102),Z7534,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,Z5303,Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z5797,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3533,Z6943,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7193,(R u65 Z116 65)⟩,⟨Z1128,Z5002,Z7819,Z1128⟩,⟨Z1962,(R Z5463 u127 127),Z1962,Z1962⟩,⟨(R u126 Z2771 126),Z6120,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z4200 u87 87),(R Z7326 u16 16),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u26 Z1321 26),(R Z5099 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2218 43),(R (R Z5562 u87 87) u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),Z6518,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4418 u87 87) u127 127),Z7438,(R u45 Z622 45)⟩,⟨Z1501,Z5211,Z1501,Z1501⟩,⟨(R u45 Z2330 45),(R Z5729 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,(R Z6841 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z936,Z4674,(R Z7594 u92 92),Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5328 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5820 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,Z6988,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3868,Z7240,(R u72 Z173 72)⟩,⟨Z1160,(R Z5028 u127 127),Z1160,Z1160⟩,⟨Z2044,(R Z5485 u102 102),Z2044,Z2044⟩,⟨(R Z2834 u127 127),(R Z6238 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z459,Z4254,(R (R Z7357 u16 16) u92 92),Z459⟩,⟨Z1382,(R Z5135 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2239 107),(R (R Z5583 u87 87) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3076,Z6594,Z3076,Z3076⟩⟩,⟨⟨(R Z695 u16 16),Z4514,Z7456,(R Z695 u16 16)⟩,⟨Z1527,(R (R Z5234 u87 87) u127 127),Z1527,Z1527⟩,⟨Z2435,Z5754,Z2435,Z2435⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨Z997,(R Z4720 u127 127),(R Z7689 u92 92),Z997⟩,⟨Z1781,(R Z5372 u127 127),Z1781,Z1781⟩,⟨Z2646,Z5844,Z2646,Z2646⟩,⟨Z3656,Z7023,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,Z7098,(R u65 Z30 65)⟩,⟨Z1065,Z4940,(R Z7735 u92 92),Z1065⟩,⟨Z1862,Z5404,Z1862,Z1862⟩,⟨Z2676,(R Z5990 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z244,Z4096,Z7284,Z244⟩,⟨(R u88 Z1245 88),(R (R Z5059 u78 78) u87 87),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2083,(R Z5526 u87 87),Z2083,Z2083⟩,⟨(R u88 Z2870 88),Z6326,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u43 Z532 43),Z4331,(R Z7386 u16 16),(R u43 Z532 43)⟩,⟨Z1421,(R (R Z5164 u78 78) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2275 107),(R Z5683 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3201 126),(R (R Z6769 u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u72 Z812 72),Z4568,(R Z7512 u92 92),(R u72 Z812 72)⟩,⟨Z1583,Z5280,Z1583,Z1583⟩,⟨(R u113 Z2514 113),(R Z5778 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z6927 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R (R Z7178 u16 16) u92 92),(R u65 Z66 65)⟩,⟨Z1112,(R Z4967 u87 87),Z7776,Z1112⟩,⟨(R u45 Z1892 45),(R (R Z5430 u87 87) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z6070,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4164 u78 78),(R (R Z7310 u16 16) u92 92),(R u72 Z333 72)⟩,⟨(R u26 Z1309 26),(R Z5081 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,(R Z5545 u87 87),Z2177,Z2177⟩,⟨(R u26 Z2962 26),Z6422,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4390 u87 87) u102 102),(R Z7413 u92 92),(R Z590 u16 16)⟩,⟨Z1470,(R Z5187 u78 78),Z1470,Z1470⟩,⟨(R u109 Z2316 109),(R Z5709 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3271 64),Z6790,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z883,Z4612,Z7552,Z883⟩,⟨(R Z1621 u127 127),(R Z5309 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2530 49),Z5802,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,Z6960,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,Z7199,(R u65 Z130 65)⟩,⟨(R u88 Z1132 88),Z5012,Z7838,(R u88 Z1132 88)⟩,⟨Z1967,Z5467,Z1967,Z1967⟩,⟨Z2787,(R Z6170 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z397 72),Z4214,(R Z7330 u16 16),(R u72 Z397 72)⟩,⟨(R u26 Z1325 26),(R (R Z5106 u78 78) u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2226 107),(R Z5567 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),(R Z6538 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4476,Z7442,(R u45 Z631 45)⟩,⟨Z1513,Z5216,Z1513,Z1513⟩,⟨(R u45 Z2336 45),(R Z5737 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,Z6849,Z3339,Z3339⟩⟩,⟨⟨Z960,Z4684,Z7600,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5334 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z5827 u102 102) u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R Z6996 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3882,(R Z7248 u92 92),(R u72 Z184 72)⟩,⟨Z1164,(R (R Z5035 u102 102) u127 127),Z1164,Z1164⟩,⟨Z2049,Z5491,Z2049,Z2049⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6270 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z472,Z4268,(R Z7364 u16 16),Z472⟩,⟨Z1397,(R Z5144 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2243 43),Z5659,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6658,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4528,Z7464,(R Z746 u16 16)⟩,⟨(R u26 Z1536 26),Z5254,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R Z2482 u128 128),Z5758,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3434,Z6903,Z3434,Z3434⟩⟩,⟨⟨Z1004,(R Z4906 u78 78),(R Z7694 u92 92),Z1004⟩,⟨Z1807,Z5376,Z1807,Z1807⟩,⟨Z2651,(R Z5851 u127 127),Z2651,Z2651⟩,⟨Z3675,Z7038,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7059 u16 16),(R u65 Z19 65)⟩,⟨Z1019,(R Z4917 u78 78),Z7702,Z1019⟩,⟨(R u107 Z1828 107),(R Z5382 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,(R Z5859 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R Z7255 u92 92),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z5043,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2055,(R Z5498 u127 127),Z2055,Z2055⟩,⟨Z2843,(R Z6286 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z500,Z4294,(R Z7373 u16 16),Z500⟩,⟨(R Z1408 u92 92),(R Z5150 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2248 43),Z5665,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3105,Z6716,Z3105,Z3105⟩⟩,⟨⟨Z756,Z4542,Z7475,Z756⟩,⟨Z1572,Z5263,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z5764 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z6912,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z7135 u92 92),(R u1 Z36 1)⟩,⟨(R Z1090 u87 87),Z4949,(R Z7742 u92 92),(R Z1090 u87 87)⟩,⟨Z1877,(R Z5411 u127 127),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6018,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4120 u127 127),(R (R Z7297 u16 16) u92 92),(R Z269 u8 8)⟩,⟨(R u26 Z1255 26),(R Z5067 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u72 Z2094 72),(R Z5532 u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u88 Z2882 88),Z6340,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u107 Z551 107),Z4356,(R Z7393 u16 16),(R u107 Z551 107)⟩,⟨(R u26 Z1426 26),(R Z5173 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2300 45),(R Z5692 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z6775 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u72 Z823 72),Z4574,(R Z7524 u92 92),(R u72 Z823 72)⟩,⟨Z1588,(R Z5289 u102 102),Z1588,Z1588⟩,⟨(R u113 Z2519 113),(R Z5785 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z6935,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R Z7183 u16 16),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z4992,Z7783,(R Z1121 u24 24)⟩,⟨Z1944,Z5450,Z1944,Z1944⟩,⟨(R Z2755 u62 62),Z6086,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4174 u78 78),(R Z7315 u16 16),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u26 Z1314 26),(R (R Z5088 u78 78) u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2203,(R Z5552 u87 87),Z2203,Z2203⟩,⟨(R u126 Z2983 126),(R Z6494 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4400 u87 87),Z7419,(R Z612 u92 92)⟩,⟨Z1489,Z5197,Z1489,Z1489⟩,⟨(R u109 Z2323 109),(R Z5716 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3282 64),Z6802,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z921,(R Z4640 u102 102),Z7580,Z921⟩,⟨(R u64 Z1638 64),Z5318,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2553 113),Z5808,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,Z6966,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3830,Z7216,Z161⟩,⟨(R u88 Z1137 88),Z5017,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2006,(R Z5473 u102 102),Z2006,Z2006⟩,⟨Z2797,(R Z6194 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R Z7347 u16 16),(R u1 Z414 1)⟩,⟨(R u26 Z1333 26),(R (R Z5112 u78 78) u87 87),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2232 107),(R Z5573 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,(R Z6554 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z663 109),Z4496,(R Z7448 u92 92),(R u109 Z663 109)⟩,⟨Z1518,(R Z5223 u87 87),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5743,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩,⟨⟨(R Z985 u87 87),Z4698,Z7612,(R Z985 u87 87)⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z5834 u102 102) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7003,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,Z7068,(R u65 Z23 65)⟩,⟨(R u88 Z1027 88),Z4925,Z7709,(R u88 Z1027 88)⟩,⟨Z1841,(R Z5389 u127 127),Z1841,Z1841⟩,⟨Z2666,(R Z5867 u127 127),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),(R Z4068 u87 87),Z7266,(R u65 Z225 65)⟩,⟨Z1174,Z5048,Z1174,Z1174⟩,⟨Z2063,Z5503,Z2063,Z2063⟩,⟨(R u64 Z2851 64),Z6308,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4304,(R Z7378 u16 16),(R Z509 u90 90)⟩,⟨(R u26 Z1414 26),(R Z5154 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2252 43),Z5669,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6725,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z774,Z4554,Z7480,Z774⟩,⟨Z1576,Z5268,Z1576,Z1576⟩,⟨(R u113 Z2507 113),Z5769,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R Z6918 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7141,(R u1 Z40 1)⟩,⟨Z1095,Z4956,(R Z7749 u92 92),Z1095⟩,⟨Z1884,(R Z5420 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z6044,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4136 u78 78) u87 87),(R Z7301 u16 16),(R (R Z298 u78 78) u102 102)⟩,⟨Z1293,(R (R Z5072 u78 78) u127 127),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5537 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2904 49),Z6352,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4376 u87 87),Z7402,(R u107 Z558 107)⟩,⟨Z1430,(R Z5178 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2309 45),Z5698,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6780,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4586 u127 127),(R Z7529 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1592,Z5299,Z1592,Z1592⟩,⟨(R u49 Z2523 49),(R Z5792 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,Z6940,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,Z7189,(R u1 Z100 1)⟩,⟨(R u88 Z1125 88),Z4998,Z7791,(R u88 Z1125 88)⟩,⟨Z1955,Z5459,Z1955,Z1955⟩,⟨(R u126 Z2762 126),(R Z6108 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4186 u78 78) u127 127),(R (R Z7322 u16 16) u92 92),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u26 Z1318 26),(R Z5096 u78 78),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2213 43),(R Z5556 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2996 u90 90),Z6504,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4408 u87 87),Z7435,(R Z616 u92 92)⟩,⟨Z1495,(R Z5207 u127 127),Z1495,Z1495⟩,⟨(R u109 Z2327 109),(R Z5724 u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩,⟨⟨Z932,Z4660,(R Z7588 u92 92),Z932⟩,⟨(R u88 Z1659 88),Z5323,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2557 113),(R Z5815 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3593,(R Z6982 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3861,Z7225,(R Z166 u8 8)⟩,⟨Z1141,Z5024,Z1141,Z1141⟩,⟨Z2021,(R Z5480 u127 127),Z2021,Z2021⟩,⟨Z2810,Z6218,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),Z4244,(R (R Z7353 u16 16) u92 92),(R u65 Z446 65)⟩,⟨Z1367,(R (R Z5130 u78 78) u102 102),Z1367,Z1367⟩,⟨(R u107 Z2236 107),(R Z5578 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3065 64),Z6586,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4504,Z7453,(R Z692 u16 16)⟩,⟨Z1522,(R Z5230 u87 87),Z1522,Z1522⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5749 u127 127),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3378,(R Z6885 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z991,Z4710,Z7624,Z991⟩,⟨(R Z1778 u102 102),Z5363,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2628,Z5840,Z2628,Z2628⟩,⟨Z3652,Z7012,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7073,(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),Z4934,Z7728,(R Z1039 u92 92)⟩,⟨Z1856,Z5399,Z1856,Z1856⟩,⟨Z2673,(R Z5966 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z4083,Z7275,(R u65 Z232 65)⟩,⟨(R u88 Z1242 88),(R Z5055 u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2080,(R Z5522 u87 87),Z2080,Z2080⟩,⟨(R Z2863 u24 24),Z6316,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u43 Z519 43),Z4324,(R Z7383 u16 16),(R u43 Z519 43)⟩,⟨Z1418,(R Z5160 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2272 107),Z5676,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3189 126),(R Z6764 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z809,Z4562,Z7492,Z809⟩,⟨Z1580,Z5273,Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z5774,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z6924 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7174 u16 16),(R u65 Z63 65)⟩,⟨Z1103,Z4962,Z7772,Z1103⟩,⟨Z1888,(R Z5426 u87 87),Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z6062 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4150 u78 78),(R Z7305 u16 16),(R u72 Z328 72)⟩,⟨(R Z1305 u90 90),(R Z5078 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R Z5542 u87 87),Z2155,Z2155⟩,⟨Z2942,(R Z6410 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z586 u16 16),(R Z4384 u87 87),Z7408,(R Z586 u16 16)⟩,⟨Z1466,(R Z5183 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2313 109),(R Z5704 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,Z6785,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4596,Z7535,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5304,Z1610,Z1610⟩,⟨(R u49 Z2527 49),Z5798,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,Z6944,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,Z7194,(R u65 Z117 65)⟩,⟨Z1129,Z5007,Z7821,Z1129⟩,⟨Z1964,Z5464,Z1964,Z1964⟩,⟨(R u126 Z2775 126),(R Z6132 u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u72 Z394 72),Z4206,(R Z7327 u16 16),(R u72 Z394 72)⟩,⟨(R u26 Z1322 26),(R (R Z5101 u78 78) u127 127),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2223 43),(R (R Z5563 u87 87) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z6526,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4420 u87 87) u127 127),Z7439,(R u45 Z625 45)⟩,⟨Z1503,Z5212,Z1503,Z1503⟩,⟨(R u45 Z2331 45),(R (R Z5731 u102 102) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,(R Z6843 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z941,Z4676,(R Z7595 u92 92),Z941⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5329 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5823 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,Z6990,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z176,Z3875,Z7242,Z176⟩,⟨Z1161,(R Z5031 u102 102),Z1161,Z1161⟩,⟨Z2046,(R (R Z5487 u102 102) u127 127),Z2046,Z2046⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z6254 u16 16) u92 92),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z463,Z4256,(R (R Z7358 u16 16) u92 92),Z463⟩,⟨Z1383,(R (R Z5137 u78 78) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R (R Z5585 u87 87) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3080,Z6616,Z3080,Z3080⟩⟩,⟨⟨Z696,Z4516,Z7457,Z696⟩,⟨(R u26 Z1530 26),Z5247,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u64 Z2452 64),Z5755,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3390,Z6897,Z3390,Z3390⟩⟩,⟨⟨Z998,(R Z4726 u127 127),(R Z7691 u92 92),Z998⟩,⟨(R Z1782 u102 102),Z5373,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2647,(R Z5846 u127 127),Z2647,Z2647⟩,⟨Z3660,Z7027,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,Z7104,(R u65 Z31 65)⟩,⟨Z1068,Z4942,(R Z7736 u92 92),Z1068⟩,⟨Z1863,Z5405,Z1863,Z1863⟩,⟨Z2677,Z5994,Z2677,Z2677⟩⟩,⟨⟨Z247,Z4100,Z7287,Z247⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5061 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u72 Z2084 72),(R Z5527 u87 87),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u88 Z2873 88),Z6328,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 Z542 107),Z4332,(R Z7388 u16 16),(R u107 Z542 107)⟩,⟨Z1422,(R (R Z5167 u78 78) u102 102),Z1422,Z1422⟩,⟨(R u107 Z2276 107),(R Z5684 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3202 126),(R Z6770 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z813,Z4569,Z7514,Z813⟩,⟨Z1584,Z5282,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z5779,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z6928 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7179 u16 16),(R u65 Z67 65)⟩,⟨Z1113,(R Z4974 u87 87),Z7777,Z1113⟩,⟨(R u109 Z1930 109),Z5443,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z6072,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4166 u78 78),(R Z7311 u16 16),(R u72 Z335 72)⟩,⟨(R u26 Z1310 26),(R Z5083 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2178,(R Z5546 u87 87),Z2178,Z2178⟩,⟨(R u26 Z2966 26),Z6430,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4392 u87 87) u102 102),Z7414,(R Z591 u16 16)⟩,⟨Z1471,(R (R Z5189 u78 78) u127 127),Z1471,Z1471⟩,⟨(R u109 Z2317 109),Z5711,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3272 64),Z6793,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4620 u127 127),Z7554,(R u26 Z894 26)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5311 u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2549 113),Z5803,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3569,(R Z6961 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z7200,Z139⟩,⟨(R u88 Z1133 88),(R Z5013 u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1968,Z5468,Z1968,Z1968⟩,⟨Z2790,(R Z6172 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4216,(R (R Z7343 u16 16) u92 92),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u26 Z1326 26),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2227 107),(R Z5568 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),(R Z6542 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4480,(R Z7444 u92 92),(R u45 Z634 45)⟩,⟨Z1514,Z5217,Z1514,Z1514⟩,⟨(R u45 Z2338 45),Z5738,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩,⟨⟨Z971,(R Z4690 u127 127),Z7601,Z971⟩,⟨Z1731,(R Z5335 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z5828 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z6997 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3883,(R Z7249 u92 92),(R u72 Z185 72)⟩,⟨Z1165,Z5037,Z1165,Z1165⟩,⟨Z2050,(R Z5493 u127 127),Z2050,Z2050⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6274 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z474,Z4270,(R Z7365 u16 16),Z474⟩,⟨Z1398,(R Z5145 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2244 43),Z5660,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6674,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4534,Z7465,(R Z747 u16 16)⟩,⟨(R u126 Z1549 126),Z5255,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨Z2483,(R Z5760 u127 127),Z2483,Z2483⟩,⟨Z3436,Z6906,Z3436,Z3436⟩⟩,⟨⟨Z1005,(R Z4909 u78 78),(R Z7695 u92 92),Z1005⟩,⟨(R u107 Z1815 107),Z5377,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,Z5853,Z2652,Z2652⟩,⟨Z3677,Z7045,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R Z7061 u16 16),(R u65 Z20 65)⟩,⟨(R u88 Z1021 88),(R Z4918 u78 78),Z7703,(R u88 Z1021 88)⟩,⟨Z1833,Z5385,Z1833,Z1833⟩,⟨Z2662,(R Z5861 u127 127),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z200 1),Z4056,Z7257,(R u1 Z200 1)⟩,⟨(R Z1170 u24 24),Z5044,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2057,Z5499,Z2057,Z2057⟩,⟨(R u64 Z2845 64),Z6298,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4296,(R Z7374 u16 16),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1409 u92 92),(R Z5151 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),Z5666,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3119 45),(R Z6721 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z758,Z4544,Z7476,Z758⟩,⟨Z1573,Z5264,Z1573,Z1573⟩,⟨(R u49 Z2494 49),(R Z5765 u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3454,Z6913,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,Z7138,(R u1 Z37 1)⟩,⟨(R Z1091 u87 87),(R Z4952 u87 87),(R Z7744 u92 92),(R Z1091 u87 87)⟩,⟨Z1879,Z5412,Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6034,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4124 u78 78),(R Z7298 u16 16),(R Z270 u8 8)⟩,⟨(R u26 Z1257 26),(R Z5068 u78 78),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u72 Z2095 72),(R Z5533 u87 87),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u88 Z2885 88),Z6342,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4366 u127 127),Z7398,(R u107 Z554 107)⟩,⟨(R u26 Z1427 26),(R Z5174 u78 78),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2301 45),Z5693,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z6776 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4576,(R Z7526 u92 92),(R Z826 u78 78)⟩,⟨Z1589,(R (R Z5291 u102 102) u127 127),Z1589,Z1589⟩,⟨(R u113 Z2520 113),(R Z5787 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3517,(R Z6936 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7184 u16 16),Z88⟩,⟨(R u88 Z1122 88),Z4993,Z7784,(R u88 Z1122 88)⟩,⟨Z1949,Z5451,Z1949,Z1949⟩,⟨(R Z2756 u62 62),Z6088,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4176 u78 78),(R Z7316 u16 16),(R u72 Z386 72)⟩,⟨(R u26 Z1315 26),(R Z5090 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2204,(R Z5553 u87 87),Z2204,Z2204⟩,⟨(R u126 Z2984 126),(R Z6496 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z613,(R Z4402 u87 87),Z7420,Z613⟩,⟨Z1490,Z5198,Z1490,Z1490⟩,⟨(R u109 Z2324 109),Z5720,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3283 64),Z6803,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z925,(R (R Z4648 u102 102) u127 127),Z7584,Z925⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5319 u102 102),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2554 113),(R Z5810 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3578,Z6967,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z7217 u92 92),(R Z163 u8 8)⟩,⟨Z1138,Z5018,Z1138,Z1138⟩,⟨Z2017,Z5476,Z2017,Z2017⟩,⟨Z2801,Z6198,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R Z7348 u16 16),(R u65 Z434 65)⟩,⟨Z1360,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z5574 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3056,(R Z6562 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u109 Z664 109),Z4498,(R Z7449 u92 92),(R u109 Z664 109)⟩,⟨Z1519,(R Z5224 u87 87),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5744,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨Z986,Z4700,Z7618,Z986⟩,⟨Z1755,Z5358,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R (R Z5836 u102 102) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7004,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,Z7069,(R u65 Z24 65)⟩,⟨(R u88 Z1028 88),Z4926,Z7716,(R u88 Z1028 88)⟩,⟨Z1849,(R Z5392 u102 102),Z1849,Z1849⟩,⟨Z2669,(R Z5870 u127 127),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z226 65),Z4076,Z7269,(R u65 Z226 65)⟩,⟨(R u88 Z1238 88),(R Z5050 u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2066,(R Z5505 u127 127),Z2066,Z2066⟩,⟨Z2852,(R Z6310 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4310 u127 127),(R Z7379 u16 16),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1415 26),(R (R Z5156 u78 78) u127 127),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2269 107),(R Z5671 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6727,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z775,Z4556,Z7484,Z775⟩,⟨Z1577,(R Z5269 u102 102),Z1577,Z1577⟩,⟨(R u113 Z2508 113),Z5770,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z6919 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,Z7142,(R u1 Z41 1)⟩,⟨Z1100,Z4959,(R Z7752 u92 92),Z1100⟩,⟨Z1885,(R Z5421 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6050,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,(R Z4142 u78 78),(R Z7302 u16 16),Z300⟩,⟨(R Z1301 u90 90),(R Z5073 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5538 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),Z6366,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R Z4378 u87 87),Z7403,Z565⟩,⟨Z1431,(R Z5179 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2310 45),Z5699,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3215 64),Z6782,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4588 u127 127),Z7532,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,Z5300,Z1599,Z1599⟩,⟨(R u49 Z2524 49),(R Z5793 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,Z6941,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7191,(R u1 Z104 1)⟩,⟨Z1126,Z4999,Z7792,Z1126⟩,⟨Z1956,Z5460,Z1956,Z1956⟩,⟨Z2764,Z6112,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4188 u78 78) u127 127),(R Z7323 u16 16),(R u72 Z390 72)⟩,⟨(R u26 Z1319 26),(R Z5097 u78 78),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2214 43),(R (R Z5558 u87 87) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,Z6506,Z2999,Z2999⟩⟩,⟨⟨(R Z617 u92 92),(R Z4410 u87 87),Z7436,(R Z617 u92 92)⟩,⟨Z1497,(R Z5208 u87 87),Z1497,Z1497⟩,⟨(R u109 Z2328 109),(R Z5727 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,Z6837,Z3321,Z3321⟩⟩,⟨⟨(R Z933 u90 90),Z4664,(R Z7592 u92 92),(R Z933 u90 90)⟩,⟨(R u88 Z1665 88),Z5324,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2558 113),(R Z5818 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3594,Z6983,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3863,(R Z7238 u92 92),(R Z167 u8 8)⟩,⟨Z1146,Z5025,Z1146,Z1146⟩,⟨Z2022,(R Z5483 u102 102),Z2022,Z2022⟩,⟨Z2816,(R Z6234 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z449 65),(R Z4250 u127 127),(R (R Z7354 u16 16) u92 92),(R u65 Z449 65)⟩,⟨Z1371,(R Z5133 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R (R Z5580 u87 87) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3067,Z6588,Z3067,Z3067⟩⟩,⟨⟨(R Z693 u16 16),(R Z4510 u127 127),Z7454,(R Z693 u16 16)⟩,⟨(R u26 Z1524 26),(R Z5231 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5751 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3380,Z6886,Z3380,Z3380⟩⟩,⟨⟨Z992,Z4712,Z7628,Z992⟩,⟨(R Z1779 u102 102),Z5368,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2640,(R Z5842 u127 127),Z2640,Z2640⟩,⟨Z3653,Z7016,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,Z7078,(R u65 Z28 65)⟩,⟨Z1042,(R Z4936 u127 127),Z7730,Z1042⟩,⟨Z1858,(R Z5402 u127 127),Z1858,Z1858⟩,⟨Z2674,Z5978,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z237 65),Z4084,Z7279,(R u65 Z237 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5057 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2081,(R Z5523 u87 87),Z2081,Z2081⟩,⟨Z2867,Z6318,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z522 43),Z4329,(R Z7384 u16 16),(R u43 Z522 43)⟩,⟨Z1419,(R Z5161 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2273 107),(R Z5679 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3191 126),(R Z6765 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z810,Z4564,Z7493,Z810⟩,⟨Z1581,Z5274,Z1581,Z1581⟩,⟨(R u113 Z2512 113),Z5775,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z6925 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7175 u16 16),(R u65 Z64 65)⟩,⟨Z1104,Z4963,Z7773,Z1104⟩,⟨Z1889,(R Z5427 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z6066,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4152 u78 78),(R Z7307 u16 16),(R u72 Z330 72)⟩,⟨Z1306,(R Z5079 u78 78),Z1306,Z1306⟩,⟨Z2175,(R (R Z5543 u87 87) u102 102),Z2175,Z2175⟩,⟨Z2946,Z6414,Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),(R Z4386 u87 87),Z7409,(R Z587 u16 16)⟩,⟨Z1467,(R Z5184 u78 78),Z1467,Z1467⟩,⟨(R u109 Z2314 109),(R Z5706 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3269 64),Z6788,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,Z7536,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1619 u87 87),(R Z5306 u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2528 49),Z5799,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3539,(R Z6949 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7196,(R u65 Z126 65)⟩,⟨Z1130,Z5008,Z7824,Z1130⟩,⟨Z1965,(R Z5465 u102 102),Z1965,Z1965⟩,⟨(R u126 Z2778 126),Z6152,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4208,(R Z7328 u16 16),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u26 Z1323 26),(R (R Z5103 u78 78) u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2224 43),(R (R (R Z5565 u87 87) u102 102) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3021,Z6528,Z3021,Z3021⟩⟩,⟨⟨(R u45 Z627 45),Z4470,Z7440,(R u45 Z627 45)⟩,⟨Z1506,Z5213,Z1506,Z1506⟩,⟨(R u45 Z2333 45),Z5734,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R Z6844 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z953,Z4678,Z7598,Z953⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5330 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5824 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R Z6992 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3880,Z7244,(R u72 Z178 72)⟩,⟨Z1162,(R Z5032 u102 102),Z1162,Z1162⟩,⟨Z2047,Z5489,Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R Z6258 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z466,(R Z4258 u87 87),(R (R Z7360 u16 16) u92 92),Z466⟩,⟨Z1384,(R Z5138 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2241 107),Z5653,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,Z6630,Z3092,Z3092⟩⟩,⟨⟨(R Z697 u16 16),Z4520,Z7458,(R Z697 u16 16)⟩,⟨(R u26 Z1531 26),Z5248,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R Z2457 u16 16),Z5756,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3432,(R Z6901 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z999,(R Z4728 u127 127),(R Z7692 u92 92),Z999⟩,⟨Z1784,(R Z5374 u102 102),Z1784,Z1784⟩,⟨Z2648,Z5847,Z2648,Z2648⟩,⟨Z3671,Z7029,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,Z7126,(R u65 Z32 65)⟩,⟨Z1077,Z4946,(R Z7737 u92 92),Z1077⟩,⟨Z1866,(R Z5407 u127 127),Z1866,Z1866⟩,⟨Z2678,Z5996,Z2678,Z2678⟩⟩,⟨⟨Z255,Z4104,(R Z7293 u16 16),Z255⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5063 u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u72 Z2085 72),(R Z5528 u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u88 Z2876 88),Z6334,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u107 Z545 107),Z4350,(R Z7389 u16 16),(R u107 Z545 107)⟩,⟨Z1423,(R (R Z5168 u78 78) u102 102),Z1423,Z1423⟩,⟨(R u107 Z2277 107),(R (R Z5686 u102 102) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3203 126),(R Z6772 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u72 Z820 72),Z4570,Z7520,(R u72 Z820 72)⟩,⟨Z1585,(R Z5284 u127 127),Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z5780,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z6929 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7180 u16 16),(R u65 Z68 65)⟩,⟨Z1114,(R Z4975 u87 87),Z7778,Z1114⟩,⟨(R u109 Z1931 109),Z5444,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,Z6074,Z2731,Z2731⟩⟩,⟨⟨(R Z352 u87 87),(R Z4168 u78 78),(R Z7312 u16 16),(R Z352 u87 87)⟩,⟨(R u26 Z1311 26),(R Z5084 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2180,(R Z5547 u87 87),Z2180,Z2180⟩,⟨(R u126 Z2973 126),Z6434,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z593,(R Z4394 u87 87),Z7415,Z593⟩,⟨Z1477,(R (R Z5191 u78 78) u127 127),Z1477,Z1477⟩,⟨(R u109 Z2318 109),Z5712,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3273 64),(R Z6796 u92 92),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u26 Z900 26),(R Z4624 u102 102),Z7558,(R u26 Z900 26)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5315,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2550 113),Z5804,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3570,Z6962,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z7204,Z141⟩,⟨(R u88 Z1134 88),Z5014,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1969,Z5469,Z1969,Z1969⟩,⟨Z2793,Z6174,Z2793,Z2793⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4220,(R Z7344 u16 16),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u26 Z1327 26),(R (R Z5108 u78 78) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2228 107),(R Z5569 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z6544 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4484 u102 102),(R Z7445 u92 92),(R u109 Z657 109)⟩,⟨Z1515,Z5218,Z1515,Z1515⟩,⟨(R u109 Z2356 109),Z5739,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,Z6851,Z3352,Z3352⟩⟩,⟨⟨Z982,(R Z4692 u127 127),Z7602,Z982⟩,⟨Z1742,(R Z5336 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z5829 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z6999 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3884,(R Z7251 u92 92),(R u72 Z186 72)⟩,⟨Z1166,Z5038,Z1166,Z1166⟩,⟨Z2051,Z5494,Z2051,Z2051⟩,⟨Z2840,(R Z6278 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u26 Z475 26),Z4274,(R Z7366 u16 16),(R u26 Z475 26)⟩,⟨Z1403,(R (R Z5147 u78 78) u127 127),Z1403,Z1403⟩,⟨(R u43 Z2245 43),(R Z5662 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3102 u92 92),Z6694,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z748 u16 16),Z4536,Z7466,(R Z748 u16 16)⟩,⟨(R u126 Z1554 126),(R Z5257 u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R Z2484 u128 128),(R Z5761 u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3437,(R Z6907 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z1009,(R Z4911 u78 78),Z7697,Z1009⟩,⟨(R u107 Z1818 107),Z5378,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,Z5854,Z2653,Z2653⟩,⟨Z3680,(R Z7053 u16 16),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36685 ok36685)
