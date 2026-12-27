import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s38251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419314385) (lf 1098971778305130538) (lf 57349)) (node (lf 106113677861009) (lf 3178857) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064487979) (lf 92369177608216) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 8855446078252865290324) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432583) (lf 141303956283625) (lf 1153025969217847332) (lf 84122371432583)) (node (lf 101716168335525) (lf 94568940027934) (lf 101716168335525) (lf 101716168335525)) (node (lf 869299194036617376) (lf 11544018974) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600517712) (lf 122607358967856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124955783) (lf 3326211) (lf 1071961172301299772) (lf 113810124955783)) (node (lf 16040583335) (lf 13691543628) (lf 16040583335) (lf 16040583335)) (node (lf 128107668906121) (lf 9298275998224501112872) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1004410480989077554) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282224791) (lf 3277113) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 918834389206007862) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 123157516910646) (lf 114912858284177) (lf 114912858284177)) (node (lf 13429788191944845590604) (lf 7010501413119470108680) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 1597575) (lf 16577880243) (lf 936849888300892216) (lf 1597575)) (node (lf 10773348921001831055364) (lf 3482023) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 138001260109995) (lf 7527091320773662916632) (lf 138001260109995) (lf 138001260109995)) (node (lf 9150593986187708924056) (lf 122606285029384) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 7379454317793767399558) (lf 16980599027) (lf 8707664936990316838954) (lf 7379454317793767399558)) (node (lf 128105521225897) (lf 1116985077504344104) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 8855392005370522796062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 122606552842276) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14027071633) (lf 3227925) (lf 140753326932028) (lf 14027071633)) (node (lf 11879686313) (lf 819738704729260056) (lf 11879686313) (lf 11879686313)) (node (lf 59928551710789) (lf 1080969475228827712) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 122609505796156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 918839886764146752) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906933904) (lf 8265069188806141919290) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9298240007368016167084) (lf 936823494652952584) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 13221568645) (lf 139104933028069) (lf 1071961175657136190) (lf 13221568645)) (node (lf 12282306727) (lf 3219847) (lf 12282306727) (lf 12282306727)) (node (lf 34638576148511) (lf 105563317338136) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 1071979315988381704) (lf 1826971) (lf 1826971))) (node (node (lf 11611021451) (lf 141304224719085) (lf 8560226095687728234544) (lf 11611021451)) (node (lf 129205167038635) (lf 837769597188259894) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181639) (lf 7084369471799921393704) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1004417077253636134) (lf 1876069) (lf 1876069))) (node (node (lf 46730922074117) (lf 3227941) (lf 1153051262549065832) (lf 46730922074117)) (node (lf 132503030800529) (lf 900806796556959774) (lf 132503030800529) (lf 132503030800529)) (node (lf 15906611405) (lf 1117009267364134996) (lf 15906611405) (lf 15906611405)) (node (lf 136904835670185) (lf 1099000917376532542) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12550660251) (lf 3457357) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 1080976070419546188) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 113262583201856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796814) (lf 1153049057083326472) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 10134560903) (lf 16712130743) (lf 140753864228980) (lf 10134560903)) (node (lf 26940786663433) (lf 136349106503715) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356228145) (lf 9150593950447406153752) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980386013) (lf 140752454795278) (lf 16980386013) (lf 16980386013))) (node (node (lf 43432789794823) (lf 1157563659344281824) (lf 1098979471933276216) (lf 43432789794823)) (node (lf 12819243179) (lf 12483584058) (lf 12819243179) (lf 12819243179)) (node (lf 57729796874249) (lf 7822320299542938452008) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 140752455024682) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295408773) (lf 3178801) (lf 14295408773) (lf 14295408773)) (node (lf 12416606373) (lf 1008898685172187176) (lf 12416606373) (lf 12416606373)) (node (lf 1712209) (lf 102266795671606) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 140753327874156) (lf 15906726091) (lf 15906726091))) (node (node (lf 8191210140627843104910) (lf 3359067) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 136902151184567) (lf 16107307120) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777815) (lf 123158724870216) (lf 1777815) (lf 1777815)) (node (lf 132507192107241) (lf 140747420958740) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 90119) (lf 9445818464107210014928) (lf 882802294725836848) (lf 90119)) (node (lf 8265006124671624741008) (lf 3342697) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638576115755) (lf 900814493675225112) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 9298276022413756923988) (lf 5973286937) (lf 5973286937))) (node (node (lf 110512261111943) (lf 141303956054201) (lf 1153051257985663012) (lf 110512261111943)) (node (lf 97318121824393) (lf 1080971123556745246) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933327044768) (lf 9297978755151535980574) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 14966587452) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9731956873) (lf 3383707) (lf 1062957271447273532) (lf 9731956873)) (node (lf 1071961176731369638) (lf 13826023502) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8560262138234951729288) (lf 864791195556511798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 122607895019576) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301653) (lf 3195197) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508519) (lf 1135007171320184886) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 7527136375461634375738) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873069) (lf 6494001586253917896712) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1597587) (lf 68727597867123) (lf 1098979474886524984) (lf 1597587)) (node (lf 125905692598437) (lf 3228021) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126004372998013082) (lf 8855256894083166552088) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761883) (lf 1004399483054063624) (lf 761883) (lf 761883))) (node (node (lf 5033287691) (lf 16846250171) (lf 1098971775351881770) (lf 5033287691)) (node (lf 8560118009301034123428) (lf 13087604776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111478853765) (lf 9298167906335885885470) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559497) (lf 3408153) (lf 8560172060188781084734) (lf 114910844559497)) (node (lf 12953460905) (lf 927825095786348568) (lf 12953460905) (lf 12953460905)) (node (lf 12249052440094493458500) (lf 954873083708735560) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803303) (lf 130856849883196) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7969822190145161576584) (lf 3260741) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505322675) (lf 1116998270368809024) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 116560715481146) (lf 1745107) (lf 1745107)) (node (lf 9298240007367613317292) (lf 8560145008904202862600) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 11074183301) (lf 16712114389) (lf 1044942876427747396) (lf 11074183301)) (node (lf 127005875314855) (lf 3441021) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405471) (lf 9150485864056349065240) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1004392886386851854) (lf 1663131) (lf 1663131))) (node (node (lf 13758734475) (lf 1139548161054703836) (lf 828760191998033970) (lf 13758734475)) (node (lf 97318390292645) (lf 12214255651) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165191) (lf 100066832859176) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1099000915765919782) (lf 7047258149) (lf 7047258149))) (node (node (lf 1243039678052057092) (lf 3162407) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11289668611578869858322) (lf 1008893187614048286) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929465414) (lf 1135030262943416416) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 1099000917779185732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1319061) (lf 3440975) (lf 1319061) (lf 1319061)) (node (lf 66524279136281) (lf 1008919575893114958) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002017000365523092) (lf 138551351017536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946225) (lf 828740400788733966) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 11208351879) (lf 2039929) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 57727112241161) (lf 1179683) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702576) (lf 9298275989428408090648) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810645) (lf 1004399483859370004) (lf 1810645) (lf 1810645))) (node (node (lf 9961593097067773902854) (lf 1157561459784024256) (lf 8560172056890246201400) (lf 9961593097067773902854)) (node (lf 11879637135) (lf 954870336271843392) (lf 11879637135) (lf 11879637135)) (node (lf 99135754527527676485861384) (lf 7822338313941447966760) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 1004407182319927344) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080579607) (lf 3162419) (lf 2080579607) (lf 2080579607)) (node (lf 16443138213) (lf 11275468840) (lf 16443138213) (lf 16443138213)) (node (lf 53331750412361) (lf 7822320307239519846454) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 7674512142180183867400) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805829777) (lf 3318163) (lf 10805829777) (lf 10805829777)) (node (lf 12953526441) (lf 774706007527112728) (lf 12953526441) (lf 12953526441)) (node (lf 1827015) (lf 9298086866831360507980) (lf 1827015) (lf 1827015)) (node (lf 141303419363561) (lf 792723705108496420) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 1106053) (lf 9445818464106941382832) (lf 140749300826160) (lf 1106053)) (node (lf 417827) (lf 3309933) (lf 417827) (lf 417827)) (node (lf 67623924949035) (lf 1008900884732313624) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885013) (lf 9298276029010826690656) (lf 16711885013) (lf 16711885013))) (node (node (lf 92919001391241) (lf 9445854497302812229816) (lf 1153018272770555942) (lf 92919001391241)) (node (lf 128104447402121) (lf 819747502097350696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 105563719991326) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 130856850292846) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 88520417992841) (lf 3293449) (lf 1062963868517138492) (lf 88520417992841)) (node (lf 1071961176328683662) (lf 15033983072) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5302231115) (lf 1116992774689718326) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 1044957721445335096) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84628054252196339615170568) (lf 3162431) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 918836588229263418) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 7527172404258653405242) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823917) (lf 1153012773199069192) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 2483101701) (lf 13724936103172250681444) (lf 127554087092284) (lf 2483101701)) (node (lf 15369347237) (lf 3252619) (lf 15369347237) (lf 15369347237)) (node (lf 1423205656265465914) (lf 7379535382582227583000) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 614427) (lf 1004407179635572744) (lf 614427) (lf 614427))) (node (node (lf 1269899) (lf 14020088513050675347548) (lf 828759092486406192) (lf 1269899)) (node (lf 1342104577679573002) (lf 112161730093132) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 7822338331541218279556) (lf 9298275992726942973982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 140752454975524) (lf 1892547) (lf 1892547))) (node (node (lf 1812111379) (lf 3522841) (lf 1153051259730493502) (lf 1812111379)) (node (lf 16174817457) (lf 1116976280136253464) (lf 16174817457) (lf 16174817457)) (node (lf 12249124504285802504260) (lf 954875282731991116) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 128108608430249) (lf 17181597756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080595979) (lf 3375433) (lf 2080595979) (lf 2080595979)) (node (lf 7010591510958326464662) (lf 954873081829687368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 131953878499386) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995278) (lf 9002893888271801679880) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1006706695) (lf 9298276040563618513108) (lf 1044949473497514064) (lf 1006706695)) (node (lf 127005875298439) (lf 89620802043934) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325111) (lf 8855355973274968883224) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 1004403881503293454) (lf 6510321749) (lf 6510321749))) (node (node (lf 1679505) (lf 141304224751809) (lf 8707718984583891894322) (lf 1679505)) (node (lf 130303739125925) (lf 864793393975787578) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 7600896320263237877800) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 122606955495466) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220755) (lf 3309863) (lf 1220755) (lf 1220755)) (node (lf 12550856883) (lf 10604380190) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967751) (lf 16107536496) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 140752455336016) (lf 7449976939) (lf 7449976939))) (node (node (lf 10551960965571011592206) (lf 3424597) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524279021593) (lf 1008922874427998292) (lf 66524279021593) (lf 66524279021593)) (node (lf 974919) (lf 9150503904843137646664) (lf 974919) (lf 974919)) (node (lf 62129722695761) (lf 1062937482922655764) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 7305658333200028598407) (lf 13872496543863466033208) (lf 1153018272636338212) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 94568939978776) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389089) (lf 7379454321087469649950) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 1004407180440879124) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365063) (lf 3195139) (lf 8560226100085774745656) (lf 87420906365063)) (node (lf 16040468623) (lf 12886237248) (lf 16040468623) (lf 16040468623)) (node (lf 128106595147913) (lf 8265069178910537269288) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1044957720908464176) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691241495) (lf 3309875) (lf 3691241495) (lf 3691241495)) (node (lf 16443187349) (lf 116559776448596) (lf 16443187349) (lf 16443187349)) (node (lf 62127843418185) (lf 7822338321638029361206) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 87970057519112) (lf 1941613) (lf 1941613))) (node (node (lf 106113677910161) (lf 3473761) (lf 106113677910161) (lf 106113677910161)) (node (lf 16711622825) (lf 86871619387416) (lf 16711622825) (lf 16711622825)) (node (lf 1630359) (lf 9298167931624653324364) (lf 1630359) (lf 1630359)) (node (lf 141303419363505) (lf 1062939682751217700) (lf 141303419363505) (lf 141303419363505))))) (node (node (node (node (lf 1597573) (lf 7852679219) (lf 140749435043890) (lf 1597573)) (node (lf 1466531) (lf 3285391) (lf 1466531) (lf 1466531)) (node (lf 138001528610995) (lf 11543969816) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272217) (lf 138554572243056) (lf 15101272217) (lf 15101272217))) (node (node (lf 6198790635083801870468) (lf 2056315) (lf 140748628918310) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 918826693899681832) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 112160789856286) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1004396186398179364) (lf 942181) (lf 942181))) (node (node (lf 10805715081) (lf 3244303) (lf 1071984262045827132) (lf 10805715081)) (node (lf 1369155863667154984) (lf 16912769148) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 13893197963) (lf 918836590108311610) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 140752455139384) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 101715631349909) (lf 3440961) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091763) (lf 1116994971833925690) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906966728) (lf 7822338323837052616762) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104127590605) (lf 1153018270757289992) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 4630814725) (lf 16712114419) (lf 882809991307231294) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 3449251) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1564735) (lf 8855274908481676066840) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 936823495659749384) (lf 2056413) (lf 2056413))) (node (node (lf 13624270987) (lf 14020088509751603462204) (lf 936845484885508144) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 131954482970736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 1080958479844114472) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283))) (node (node (lf 12013756563) (lf 3490079) (lf 1153049061915164752) (lf 12013756563)) (node (lf 132503030833321) (lf 94568604368926) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832771277) (lf 1080977171810222158) (lf 14832771277) (lf 14832771277)) (node (lf 128108474212521) (lf 1004417078864248894) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269899) (lf 3539273) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 1135017066924834888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 8265060184905422045248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058063) (lf 8781587002582412951560) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 4764852231) (lf 7986896951) (lf 140753058922600) (lf 4764852231)) (node (lf 31338833174565) (lf 112161125957708) (lf 31338833174565) (lf 31338833174565)) (node (lf 864796144299327646) (lf 8265096191712208519192) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369941) (lf 1004417075643023374) (lf 8389369941) (lf 8389369941))) (node (node (lf 13758734469) (lf 141303956250849) (lf 882806686598266936) (lf 13758734469)) (node (lf 15906250925) (lf 1080966172666970147) (lf 15906250925) (lf 15906250925)) (node (lf 44535120437257) (lf 102265856147496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1044957720505810986) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295441557) (lf 3244331) (lf 14295441557) (lf 14295441557)) (node (lf 16308986035) (lf 900812294115098664) (lf 16308986035) (lf 16308986035)) (node (lf 8191291231262545068174) (lf 7527109351664846848054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960491) (lf 140753058463827) (lf 7449960491) (lf 7449960491))) (node (node (lf 88521357582479) (lf 3359063) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416639129) (lf 1135030261064368224) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 8265096218100487585864) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510992464) (lf 828743699323617300) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 9740205152082650513412) (lf 136905775554793) (lf 855774093315112996) (lf 9740205152082650513412)) (node (lf 57728186064937) (lf 10200834072) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115288670369) (lf 92369580261406) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843423) (lf 140752454844436) (lf 1843423) (lf 1843423))) (node (node (lf 13892722831) (lf 3260675) (lf 1153049060304551992) (lf 13892722831)) (node (lf 12819193999) (lf 1008916280780783688) (lf 12819193999) (lf 12819193999)) (node (lf 128106595131529) (lf 116559507521576) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 140752455073840) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282175639) (lf 3424567) (lf 12282175639) (lf 12282175639)) (node (lf 134152768077972) (lf 1409168) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085573325) (lf 113261912113206) (lf 123709085573325) (lf 123709085573325)) (node (lf 68726792429645) (lf 1062937482117349384) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 15100813465) (lf 3162467) (lf 15100813465) (lf 15100813465)) (node (lf 9150449853405433495704) (lf 7822176175558769311768) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6510288981) (lf 136353133035596) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856689) (lf 91270203015206) (lf 132507057856689) (lf 132507057856689)))))) (node (node (node (node (node (lf 90117) (lf 141303419314353) (lf 828759099197292592) (lf 90117)) (node (lf 123705863905425) (lf 3211625) (lf 123705863905425) (lf 123705863905425)) (node (lf 33539064487963) (lf 819749700382408728) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120967257) (lf 9150593983432754987092) (lf 8120967257) (lf 8120967257))) (node (node (lf 92918464454791) (lf 136905641238713) (lf 1153029267752779812) (lf 92918464454791)) (node (lf 92919941079177) (lf 900809546275553310) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231119024) (lf 6863008537417445982238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 122607493185586) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13892706439) (lf 3350935) (lf 1098982770468175932) (lf 13892706439)) (node (lf 16040386703) (lf 13691805772) (lf 16040386703) (lf 16040386703)) (node (lf 8560262142083443769540) (lf 136350717116456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1044957721042681906) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282159239) (lf 3359035) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 954863186225037366) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353743) (lf 131953610063926) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429788193594314358860) (lf 7674584199774221926408) (lf 13429788193594314358860) (lf 13429788193594314358860)))) (node (node (node (lf 1204363) (lf 16846315699) (lf 1044936279357980728) (lf 1204363)) (node (lf 10773348921001831055364) (lf 3506545) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 855786745484361882) (lf 7600878297068635340824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761939) (lf 1004392885984198664) (lf 761939) (lf 761939))) (node (node (lf 7379454317793767399556) (lf 16980599019) (lf 828755793951522858) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 1134999476013858856) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 9298113863140357341214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1004407181514620964) (lf 1892581) (lf 1892581))) (node (node (lf 14027202705) (lf 3277077) (lf 1099009158747635772) (lf 14027202705)) (node (lf 12953460909) (lf 837753103238774808) (lf 12953460909) (lf 12953460909)) (node (lf 59928820162629) (lf 1116998272247857216) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 127558314950716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7969714099905612644488) (lf 3178821) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802102669479) (lf 954868683783176256) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855446076609772716176) (lf 113262180548666) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8855504637150434525356) (lf 1062924286098374664) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1220741) (lf 139104933028053) (lf 1098982773421408318) (lf 1220741)) (node (lf 11342766215) (lf 3375485) (lf 11342766215) (lf 11342766215)) (node (lf 1432179870104240182) (lf 7822320290746845429784) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 2056403) (lf 1099000913752653832) (lf 2056403) (lf 2056403))) (node (node (lf 13758505099) (lf 1153060609606975724) (lf 1153049059767681072) (lf 13758505099)) (node (lf 12550758539) (lf 927841589735833654) (lf 12550758539) (lf 12550758539)) (node (lf 15503794375) (lf 8264961092519480180776) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 1044957720237375526) (lf 7315726437) (lf 7315726437))) (node (node (lf 1243006692703223812) (lf 3260709) (lf 1153055660864077932) (lf 1243006692703223812)) (node (lf 132504104607889) (lf 918821195066474526) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898132676) (lf 1135023665873649748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063176) (lf 140752455188542) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12550627475) (lf 3490125) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023607) (lf 1117004867438575692) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 116561118134336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11208302727) (lf 16577880247) (lf 6494001601647080685604) (lf 11208302727)) (node (lf 57727649128487) (lf 136350381768824) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738222010417) (lf 123155503644696) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843421) (lf 122606285127700) (lf 1843421) (lf 1843421))) (node (node (lf 1215988393071165446) (lf 1157563659344281792) (lf 140749836877880) (lf 1215988393071165446)) (node (lf 11879669903) (lf 12482797626) (lf 11879669903) (lf 11879669903)) (node (lf 99135754527527676485877828) (lf 8265042157312772997160) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1004400585250062384) (lf 15906676901) (lf 15906676901))) (node (node (lf 1745045) (lf 3211569) (lf 1745045) (lf 1745045)) (node (lf 12416606357) (lf 1080956279210246184) (lf 12416606357) (lf 12416606357)) (node (lf 44535523156041) (lf 7822284278442500816950) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 140753462091886) (lf 15906726059) (lf 15906726059))) (node (node (lf 8191210140627843072142) (lf 3391835) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 101717107875993) (lf 1135043455203901560) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728711) (lf 9298239987019668127816) (lf 1728711) (lf 1728711)) (node (lf 141303419363565) (lf 8707800032884510294036) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 155655) (lf 9445818464107210014896) (lf 936845490254381104) (lf 155655)) (node (lf 303139) (lf 3178861) (lf 303139) (lf 303139)) (node (lf 34638576050203) (lf 918828892184739864) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 136353669906516) (lf 8120901657) (lf 8120901657))) (node (node (lf 84122371432581) (lf 136904835801273) (lf 1153055656032239652) (lf 84122371432581)) (node (lf 128104984289447) (lf 10603749406) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027619828400288) (lf 100066161770526) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005191888) (lf 122608298491966) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10805715087) (lf 3178761) (lf 1098986069003108412) (lf 10805715087)) (node (lf 1071953479747289230) (lf 1080987066810892384) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8560262142083443769480) (lf 918834391085056054) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1004407182856798264) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 3244349) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 12214992950) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579145) (lf 7822284280641524072506) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639757) (lf 7010510420318724866056) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 7158066364012550996100) (lf 68727597867109) (lf 140749837697080) (lf 7158066364012550996100)) (node (lf 11342749829) (lf 3277173) (lf 11342749829) (lf 11342749829)) (node (lf 1126002723126591642) (lf 9150404799263056248856) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 1004400582565707784) (lf 680011) (lf 680011))) (node (node (lf 2885902347) (lf 1135045111048913082) (lf 140748897353770) (lf 2885902347)) (node (lf 8560081976655523119240) (lf 107214598930486) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 123155906297886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131))) (node (node (lf 7674638256168252850312) (lf 3424537) (lf 8560226103384309628990) (lf 7674638256168252850312)) (node (lf 11879653521) (lf 954846693550620696) (lf 11879653521) (lf 11879653521)) (node (lf 12249124497688531386436) (lf 1080973873275338824) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 134154579509308) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7969822190145161560200) (lf 3293509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 100617327796375) (lf 12886081600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 8855446063959214129210) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1153025967338799112) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221666949) (lf 16980549861) (lf 1062957274937262148) (lf 13221666949)) (node (lf 12282290311) (lf 3506557) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 109961363914776) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 1004393985898496014) (lf 2056347) (lf 2056347))) (node (node (lf 1187973) (lf 1153060609204256988) (lf 8707691962986127622194) (lf 1187973)) (node (lf 11879686315) (lf 12215148598) (lf 11879686315) (lf 11879686315)) (node (lf 15503777927) (lf 7084387486198430908456) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 140752454991910) (lf 7852630117) (lf 7852630117))) (node (node (lf 1243039678253408260) (lf 3211559) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11289920815357227327522) (lf 1080950781652107294) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100948774286038799349235726) (lf 15033794656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 140752455237700) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1810593) (lf 3457359) (lf 1810593) (lf 1810593)) (node (lf 35737953443865) (lf 1080977169931173966) (lf 35737953443865) (lf 35737953443865)) (node (lf 974937) (lf 7600977402648716738632) (lf 974937) (lf 974937)) (node (lf 62129856913489) (lf 1062927584633257998) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13355835527) (lf 66528306077753) (lf 1153012775078117412) (lf 13355835527)) (node (lf 31339370061861) (lf 1335440) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187619047669808) (lf 136349643374616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 1004403881905946644) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365067) (lf 9482761497348356702400) (lf 8707746009480191049784) (lf 87420906365067)) (node (lf 16040468647) (lf 1080969474624847936) (lf 16040468647) (lf 16040468647)) (node (lf 128106595147973) (lf 8265060171711282511912) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 950367285326413872) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 3195187) (lf 3691192343) (lf 3691192343)) (node (lf 16443138197) (lf 109962706681928) (lf 16443138197) (lf 16443138197)) (node (lf 62127843434569) (lf 9150485880549023481910) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250155) (lf 738678308946083848) (lf 16846250155) (lf 16846250155))) (node (node (lf 12953329823) (lf 3375457) (lf 12953329823) (lf 12953329823)) (node (lf 12953526425) (lf 8264852997332330070040) (lf 12953526425) (lf 12953526425)) (node (lf 2023647) (lf 8265096220299510841420) (lf 2023647) (lf 2023647)) (node (lf 132507192074449) (lf 828752502127525924) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 1138821) (lf 9445818463007429755056) (lf 97867272781874) (lf 1138821)) (node (lf 1351843) (lf 3342701) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550665754) (lf 1080958478770372632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 136354475212896) (lf 14564368537) (lf 14564368537))) (node (node (lf 110511187435657) (lf 9187586568371679461560) (lf 828753594928267302) (lf 110511187435657)) (node (lf 101716705222821) (lf 878301994170105896) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 7600959365160463040542) (lf 1630403) (lf 1630403)) (node (lf 9445746397715736690848) (lf 17181179987) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 97316511015049) (lf 3326217) (lf 1071971067906097212) (lf 97316511015049)) (node (lf 1450033) (lf 16107462768) (lf 1450033) (lf 1450033)) (node (lf 5167996939) (lf 12215222326) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755017) (lf 1062972119954849848) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10330573028832560988168) (lf 3350935) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855638) (lf 954865385248292922) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 8265042167208377647162) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104396091597) (lf 7674611221371986198536) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 4630585349) (lf 13724936101522781798484) (lf 129753110380604) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 3375481) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1423205656265465914) (lf 7527109335172172431384) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007643) (lf 1004410478170505224) (lf 1007643) (lf 1007643))) (node (node (lf 1400971) (lf 14020088513050675347516) (lf 7010591507102250238000) (lf 1400971)) (node (lf 1342130966965346338) (lf 112163273670732) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8412634141899923931268) (lf 136350046027806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1004396186532397094) (lf 1892515) (lf 1892515))) (node (node (lf 3422724115) (lf 3359007) (lf 8560226106682844512324) (lf 3422724115)) (node (lf 16174686353) (lf 1134990678645768216) (lf 16174686353) (lf 16174686353)) (node (lf 13758980293) (lf 1008918478260535372) (lf 13758980293) (lf 13758980293)) (node (lf 132506789388489) (lf 17180647484) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3959676955) (lf 3408201) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651925158) (lf 1008916277358231624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 136351925076026) (lf 51132995510293) (lf 51132995510293)) (node (lf 1648379043718709326) (lf 1153029265873731592) (lf 1648379043718709326) (lf 1648379043718709326)))) (node (node (node (lf 2617319431) (lf 8121147507) (lf 1098992669026058320) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 92369916657704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309471) (lf 9298077831044803428376) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 122605076447246) (lf 6510321741) (lf 6510321741))) (node (node (lf 13758734481) (lf 141304224686305) (lf 8707908135768241799218) (lf 13758734481)) (node (lf 15906218155) (lf 918836589504331834) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874311) (lf 7822257249148155150376) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 1004407181917274154) (lf 7852564517) (lf 7852564517))) (node (node (lf 14295408787) (lf 3326247) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 819747500822282280) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967695) (lf 16644407416) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255283307) (lf 1062977070374420584) (lf 8255283307) (lf 8255283307))) (node (node (lf 10551960982613777399830) (lf 3473749) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511308769138242404392) (lf 14228258900) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 581655) (lf 9298077857433082495048) (lf 581655) (lf 581655)) (node (lf 62129722695729) (lf 1098966279941685268) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1122313) (lf 113643491687329514818043960) (lf 8560118002699601379364) (lf 1122313)) (node (lf 57728185999397) (lf 107213927677976) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744825) (lf 7822176178857304195102) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719))) (node (node (lf 9731956871) (lf 3219847) (lf 8707800052675719594040) (lf 9731956871)) (node (lf 12819194023) (lf 13087801408) (lf 12819194023) (lf 12819194023)) (node (lf 128107132035269) (lf 113260972589096) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1062972119417978928) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893331) (lf 3326259) (lf 10268893331) (lf 10268893331)) (node (lf 16443023509) (lf 123156846215264) (lf 16443023509) (lf 16443023509)) (node (lf 62128917192781) (lf 8265060179407863906358) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478797) (lf 855771899257929736) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 123708011454623) (lf 3490145) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711622809) (lf 6715371531134182948888) (lf 16711622809) (lf 16711622809)) (node (lf 2023575) (lf 123158993305676) (lf 2023575) (lf 2023575)) (node (lf 132507191877809) (lf 1098968479770247204) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1138823) (lf 16577896691) (lf 101165807665208) (lf 1138823)) (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 6863008534118911098904) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 138555109113976) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379382255801213173892) (lf 8389615731) (lf 8560145025396877279270) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 954855490918711336) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734143692805) (lf 7822347315643144585246) (lf 46734143692805) (lf 46734143692805)) (node (lf 876647) (lf 1004399484933111844) (lf 876647) (lf 876647))) (node (node (lf 11879456905) (lf 3293455) (lf 140753058463804) (lf 11879456905)) (node (lf 167133284016168) (lf 16913031292) (lf 167133284016168) (lf 167133284016168)) (node (lf 8634004080183119200394) (lf 1008908582655885370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 122608297689148) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 101715094446217) (lf 3473729) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 1135009370343440442) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265082710607389065360) (lf 8265060181606887161914) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104127590573) (lf 7674647250169005228040) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1122437) (lf 139104664576213) (lf 936853186835775550) (lf 1122437)) (node (lf 10847144904496058220550) (lf 3506553) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356244535) (lf 102264782405656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 1004417075240370184) (lf 1810587) (lf 1810587))) (node (node (lf 11476885643) (lf 141304224768245) (lf 1062946276330930224) (lf 11476885643)) (node (lf 12550774955) (lf 138551552737404) (lf 12550774955) (lf 12550774955)) (node (lf 5302198343) (lf 1116987276863143976) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 122606687060006) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3522847) (lf 9003074071839315427408) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 819742003264143390) (lf 132504104607917) (lf 132504104607917)) (node (lf 15906513101) (lf 13825835086) (lf 15906513101) (lf 15906513101)) (node (lf 136905372803273) (lf 1044957721847988286) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1532059) (lf 3375437) (lf 1532059) (lf 1532059)) (node (lf 9076653868811560468630) (lf 13422952520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 8855355995265201438784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194343) (lf 9002947931467330224136) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2617434119) (lf 7986798647) (lf 1099008062188847212) (lf 2617434119)) (node (lf 22542605918217) (lf 123158389719136) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 8855392002071987912728) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1044957718626762766) (lf 8389369933) (lf 8389369933))) (node (node (lf 1679533) (lf 141303956250817) (lf 1044936275599523896) (lf 1679533)) (node (lf 15906218149) (lf 1080966172667043898) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745221) (lf 7822284270745919422504) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1062972119015325738) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268876933) (lf 3260715) (lf 10268876933) (lf 10268876933)) (node (lf 16308920467) (lf 918826692624613416) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125297806) (lf 7822257256844736544822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7181262891) (lf 140753059438696) (lf 7181262891) (lf 7181262891))) (node (node (lf 105014166282383) (lf 3424599) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622839) (lf 15033565280) (lf 16711622839) (lf 16711622839)) (node (lf 1827033) (lf 116561655005256) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992432) (lf 8707691946493453205524) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 79791760605869319544422404) (lf 141303956300009) (lf 1062939679261163556) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 10939990040) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 819749700785061918) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 122606553661476) (lf 1827023) (lf 1827023))) (node (node (lf 10671480971) (lf 3285391) (lf 1153051259327840312) (lf 10671480971)) (node (lf 16040583339) (lf 1117002669690388552) (lf 16040583339) (lf 16040583339)) (node (lf 128107668971721) (lf 9150593959243499175976) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 1004403883919212594) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546515) (lf 3506487) (lf 10671546515) (lf 10671546515)) (node (lf 134152365310100) (lf 837769595913191478) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178595533) (lf 8265096208204882935862) (lf 132505178595533) (lf 132505178595533)) (node (lf 13429788193594314408036) (lf 140748226887688) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12953329809) (lf 3228003) (lf 12953329809) (lf 12953329809)) (node (lf 1531963) (lf 8264898033328603856920) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 138552156323916) (lf 5973385289) (lf 5973385289)) (node (lf 141303419347153) (lf 855775199403425830) (lf 141303419347153) (lf 141303419347153)))))) (node (node (node (node (node (lf 155653) (lf 132506789224625) (lf 96767761154096) (lf 155653)) (node (lf 123708011454617) (lf 3228009) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064422427) (lf 837764098891923480) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288921) (lf 123159530176596) (lf 6510288921) (lf 6510288921))) (node (node (lf 92919001325703) (lf 141303956185305) (lf 8707908128071660404772) (lf 92919001325703)) (node (lf 128104447402149) (lf 900827138461597726) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231119008) (lf 7527091324072197799966) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457348696) (lf 116010826072120) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13892837519) (lf 3449251) (lf 140750239547452) (lf 13892837519)) (node (lf 16040583311) (lf 1008919579315667022) (lf 16040583311) (lf 16040583311)) (node (lf 7969930299079227113608) (lf 138549740404776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1071979318806954034) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 1008906381753581622) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573265) (lf 136351656640566) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091627) (lf 8560027915313891016712) (lf 139104396091627) (lf 139104396091627)))) (node (node (node (lf 1335435) (lf 9224480056519836713138) (lf 1062950677867495480) (lf 1335435)) (node (lf 1315106069256880132) (lf 3178869) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1126004372998078634) (lf 7822239225953552613400) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 1004393985495842824) (lf 761931) (lf 761931))) (node (node (lf 1138699) (lf 16980598971) (lf 8707691958588081111082) (lf 1138699)) (node (lf 128105521160329) (lf 1135014319756378152) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 116558836432926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1004410480049553444) (lf 1925349) (lf 1925349))) (node (node (lf 97317584773257) (lf 3293461) (lf 140753461166140) (lf 97317584773257)) (node (lf 11879686289) (lf 900803498022076440) (lf 11879686289) (lf 11879686289)) (node (lf 59929625468997) (lf 12886310976) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487591464) (lf 129756532932668) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7969822190145161576596) (lf 3195205) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642841255) (lf 1008911879311720512) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 8265096210403906191418) (lf 696403) (lf 696403)) (node (lf 9298240007368015970476) (lf 140746615652360) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 1351813) (lf 16980582645) (lf 140750240350270) (lf 1351813)) (node (lf 15503532199) (lf 3391869) (lf 15503532199) (lf 15503532199)) (node (lf 106115691405495) (lf 8265042148516679974936) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 140752454746120) (lf 1728667) (lf 1728667))) (node (node (lf 1417355) (lf 1153060609606975708) (lf 1153051258790969392) (lf 1417355)) (node (lf 15772115115) (lf 1080963977066709046) (lf 15772115115) (lf 15772115115)) (node (lf 13490512007) (lf 9150404808059149271080) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 1062972118746890278) (lf 7852597349) (lf 7852597349))) (node (node (lf 1243039678253408274) (lf 3309861) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 8855301943827363070096) (lf 927828394321231902) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1695823) (lf 14228488276) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 950373883738456132) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12550627467) (lf 3539277) (lf 12550627467) (lf 12550627467)) (node (lf 31339772715033) (lf 1135019265948090444) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 123158187999296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 855771899660582926) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13355786375) (lf 16577781943) (lf 6789149506826970382372) (lf 13355786375)) (node (lf 31338833174537) (lf 136349106503747) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 9298239960631389061144) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 1004393986301149204) (lf 14832804045) (lf 14832804045))) (node (node (lf 1216014781350232070) (lf 1157563659344150720) (lf 8707718987882426777656) (lf 1216014781350232070)) (node (lf 16040468651) (lf 13087752250) (lf 16040468651) (lf 16040468651)) (node (lf 99135164195684672269221896) (lf 9298059825442386935848) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 1004403883784994864) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408773) (lf 3244337) (lf 14295408773) (lf 14295408773)) (node (lf 16443187379) (lf 1116985076229275688) (lf 16443187379) (lf 16443187379)) (node (lf 53331750412365) (lf 9150449851752004452406) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846282987) (lf 140753864745076) (lf 16846282987) (lf 16846282987))) (node (node (lf 8191210140077751713934) (lf 3440987) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136901614297257) (lf 16644178040) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023635) (lf 131954818023496) (lf 2023635) (lf 2023635)) (node (lf 132507192107217) (lf 1153051256911921172) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 155659) (lf 8892402629997261095088) (lf 1044931881311469616) (lf 155659)) (node (lf 319523) (lf 3195245) (lf 319523) (lf 319523)) (node (lf 67624193450027) (lf 927836091439497240) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272277) (lf 138552693194836) (lf 15101272277) (lf 15101272277))) (node (node (lf 92919001325701) (lf 9445854497302812360920) (lf 6789194543922755797030) (lf 92919001325701)) (node (lf 101716168335497) (lf 13087522846) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 102265185058846) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 122609506451536) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11879456911) (lf 3211529) (lf 140750642249788) (lf 11879456911)) (node (lf 1071961176731369614) (lf 1080987068958376032) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8560262142083443753096) (lf 1008906383632629814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1004410481391730744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573011789929414664) (lf 3277117) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307581975) (lf 864793392700719162) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353741) (lf 9298023806540972556346) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 7674593206973476683784) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 1089541) (lf 68727597867093) (lf 104464342564924) (lf 1089541)) (node (lf 15369314469) (lf 3309941) (lf 15369314469) (lf 15369314469)) (node (lf 68723839311931) (lf 9297978751853001097240) (lf 68723839311931) (lf 68723839311931)) (node (lf 679963) (lf 1004403881100640264) (lf 679963) (lf 679963))) (node (node (lf 5033517067) (lf 2072701) (lf 8707718980185845383210) (lf 5033517067)) (node (lf 8560118009301034123400) (lf 107215270019136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907840311429) (lf 9298239963929923944478) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 1071979317867429924) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3473689) (lf 1153049060707205182) (lf 1204243)) (node (lf 16174686377) (lf 1008889889079164952) (lf 16174686377) (lf 16174686377)) (node (lf 12249124504285802504266) (lf 1117002670294368328) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789404841) (lf 134155384815676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 918844284810657864) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 9150593969139103825978) (lf 1990867) (lf 1990867)) (node (lf 62129856897103) (lf 7674728314962298044424) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 13221798021) (lf 16980549845) (lf 1098986071956291652) (lf 13221798021)) (node (lf 15503646887) (lf 3539325) (lf 15503646887) (lf 15503646887)) (node (lf 106115691372703) (lf 7822338305145354944536) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 1004396184921784334) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11611021445) (lf 141304224751857) (lf 1062947375842558002) (lf 11611021445)) (node (lf 130304007577771) (lf 12214362166) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 7379535391378320605224) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1004399485335765034) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268876947) (lf 3227943) (lf 10268876947) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 1116979578671136798) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967755) (lf 1117024660526923888) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052578913616040) (lf 1062972121565462608) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 120957017735316) (lf 3375445) (lf 120957017735316) (lf 120957017735316)) (node (lf 66524816023593) (lf 1117005966950203470) (lf 66524816023593) (lf 66524816023593)) (node (lf 729111) (lf 8265060189303468556360) (lf 729111) (lf 729111)) (node (lf 62129856913457) (lf 140747018305550) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11208417415) (lf 13872496543863466164312) (lf 6789194542823244169252) (lf 11208417415)) (node (lf 26940786647049) (lf 1179715) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187618913452080) (lf 138548666662936) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810637) (lf 116008409333780) (lf 1810637) (lf 1810637))) (node (node (lf 9731956875) (lf 3162371) (lf 9002893914660080746552) (lf 9731956875)) (node (lf 12819243151) (lf 1135012670153392192) (lf 12819243151) (lf 12819243151)) (node (lf 128107132035271) (lf 8855355982071061905448) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1004410480854859824) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080563219) (lf 3227955) (lf 2080563219) (lf 2080563219)) (node (lf 12416491669) (lf 112161729937484) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192783) (lf 9298059833138968330294) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 792721504474628104) (lf 15772246187) (lf 15772246187))) (node (node (lf 15100813471) (lf 3408225) (lf 15100813471) (lf 15100813471)) (node (lf 16711688377) (lf 8855148807692109463576) (lf 16711688377) (lf 16711688377)) (node (lf 1826967) (lf 8855392030659290234956) (lf 1826967) (lf 1826967)) (node (lf 132507192074417) (lf 90170691387428) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1204357) (lf 1990771) (lf 1044932980823097394) (lf 1204357)) (node (lf 1368227) (lf 3162479) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550600218) (lf 1116987275789402136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 138553498501216) (lf 15101272265) (lf 15101272265))) (node (node (lf 110512261177481) (lf 9445854497302006923448) (lf 8560118003799113007142) (lf 110512261177481)) (node (lf 97318121808009) (lf 878307491728326696) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 9298059819944828796958) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 17181696160) (lf 843877) (lf 843877))) (node (node (lf 114908697059465) (lf 3162383) (lf 140751447654460) (lf 114908697059465)) (node (lf 62126769446953) (lf 16107044931) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893214411) (lf 864793394579767354) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 1071979319209607224) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 101715094462601) (lf 3375425) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104703966975552176150) (lf 1008908580776837178) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178546321) (lf 8855337977568157040698) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104396091565) (lf 7674638242969750470664) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 2483200005) (lf 13724936103172250566740) (lf 134151156957244) (lf 2483200005)) (node (lf 1368103) (lf 3408249) (lf 1368103) (lf 1368103)) (node (lf 173731159187514) (lf 7822257240352062128152) (lf 173731159187514) (lf 173731159187514)) (node (lf 104576584825608356753915930) (lf 936823494854443016) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1663115) (lf 14020088513050675216444) (lf 8560118009296671146032) (lf 1663115)) (node (lf 1342130965958639626) (lf 131952939393136) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8412670170696942895236) (lf 138549069316126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1004399485067329574) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3408159) (lf 8707800059272789360708) (lf 10134659219)) (node (lf 106114751766697) (lf 10201727000) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906480331) (lf 1080976072298594380) (lf 15906480331) (lf 15906480331)) (node (lf 132506789388457) (lf 17181696060) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1302683) (lf 3424585) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 1080973871396290632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 138550948364346) (lf 64327672045589) (lf 64327672045589)) (node (lf 1648378493627318350) (lf 8560226073697495678984) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 4764803079) (lf 8121147495) (lf 140751448309840) (lf 4764803079)) (node (lf 1384489) (lf 107213659177000) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 112160387203096) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 1004407180038225934) (lf 8389402717) (lf 8389402717))) (node (node (lf 1417349) (lf 141304224686273) (lf 1153051258925187122) (lf 1417349)) (node (lf 11879686309) (lf 1008908582051905594) (lf 11879686309) (lf 11879686309)) (node (lf 57729259986953) (lf 8264979106917989695528) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1004410480452206634) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876933) (lf 3162411) (lf 10268876933) (lf 10268876933)) (node (lf 16308953267) (lf 837761899331797032) (lf 16308953267) (lf 16308953267)) (node (lf 131405532717199) (lf 16912842876) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742795) (lf 1071984269629177960) (lf 7315742795) (lf 7315742795))) (node (node (lf 10551960982613777399822) (lf 3490133) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526455) (lf 1080987065535823968) (lf 12953526455) (lf 12953526455)) (node (lf 974871) (lf 112163608428616) (lf 974871) (lf 974871)) (node (lf 62129722499121) (lf 140748226986004) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 40134926082057) (lf 13872496543862660726840) (lf 8707691955289546227748) (lf 40134926082057)) (node (lf 57727112224777) (lf 900827138058944536) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 8264898036627138740254) (lf 141300197744817) (lf 141300197744817)) (node (lf 778319) (lf 1044957719029415956) (lf 778319) (lf 778319))) (node (node (lf 113809185431687) (lf 3227907) (lf 9002947957855609290808) (lf 113809185431687)) (node (lf 11476983951) (lf 927851487487967304) (lf 11476983951) (lf 11476983951)) (node (lf 114912455598217) (lf 8265096200508301541416) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 1071979318672736304) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671562903) (lf 3359031) (lf 10671562903) (lf 10671562903)) (node (lf 101167016476820) (lf 131952939237488) (lf 101167016476820) (lf 101167016476820)) (node (lf 62128917192777) (lf 112162400469046) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930661) (lf 936836692550746120) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10805780625) (lf 3514795) (lf 10805780625) (lf 10805780625)) (node (lf 136902151184537) (lf 7084306412609045069848) (lf 136902151184537) (lf 136902151184537)) (node (lf 9076798002143725928598) (lf 9298239989218691383372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347177) (lf 140748495519780) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 1204359) (lf 16846332147) (lf 855785095008075832) (lf 1204359)) (node (lf 1315073083908046852) (lf 3441009) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 138001528610987) (lf 7084369463003828371480) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 1004380791356112904) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454313395251101828) (lf 8389615723) (lf 8560226090190170095654) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 954870334661230632) (lf 128104447385737) (lf 128104447385737)) (node (lf 55531042086981) (lf 113260301500446) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183))) (node (node (lf 14026940553) (lf 3178773) (lf 1071986461069115452) (lf 14026940553)) (node (lf 167133284139057) (lf 711652313672171544) (lf 167133284139057) (lf 167133284139057)) (node (lf 1679437) (lf 1080966176693944378) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 116011630624828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 101715631349897) (lf 3506497) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 12483428410) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 8855355991966666555450) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104127393965) (lf 828737102253850632) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 10000343173) (lf 16980549875) (lf 1044939577892864062) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 3539321) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 7822284261949826400280) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1044957718224109576) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 141304224768237) (lf 140749300006960) (lf 13624500363)) (node (lf 11611234443) (lf 1409187) (lf 11611234443) (lf 11611234443)) (node (lf 6912860231) (lf 1135001675372658728) (lf 6912860231) (lf 6912860231)) (node (lf 1990819) (lf 1004407181648838694) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3178789) (lf 1153051260938453072) (lf 1220629)) (node (lf 106114751733905) (lf 837756401773658142) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832738501) (lf 1008922876307046484) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803241) (lf 1062972120357503038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671579283) (lf 3391821) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 927853683088670796) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9298077853035035983936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194319) (lf 1153035862943596552) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 4765048839) (lf 16712130803) (lf 140753327358060) (lf 4765048839)) (node (lf 57727112241189) (lf 131952335257712) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356260921) (lf 9150539907251877609496) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305045) (lf 1062972117136277518) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828891648376964) (lf 141303956119745) (lf 1062950674377441336) (lf 918828891648376964)) (node (lf 1062946280693907620) (lf 1116999922454822970) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933166948361) (lf 9150449844055423057960) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1071979318270083114) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295441557) (lf 3309867) (lf 14295441557) (lf 14295441557)) (node (lf 133603213631667) (lf 927833891879370792) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 8264979114614571089974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960235) (lf 1071986468652433516) (lf 16040960235) (lf 16040960235))) (node (node (lf 8191075032088930599054) (lf 3473751) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288719529) (lf 1117024658647875696) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777863) (lf 8855446071655795523656) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510795824) (lf 855765297222090772) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 9740205152083657170950) (lf 141303956299961) (lf 140748494700580) (lf 9740205152083657170950)) (node (lf 57728185999369) (lf 10201096216) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197695649) (lf 900814494077878302) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 122606687879206) (lf 1826975) (lf 1826975))) (node (node (lf 13892706443) (lf 3293443) (lf 1153052358839484472) (lf 13892706443)) (node (lf 16040419471) (lf 1117002671837872200) (lf 16040419471) (lf 16040419471)) (node (lf 119311039013001) (lf 123156577386536) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 122607492366386) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159251) (lf 3522871) (lf 12282159251) (lf 12282159251)) (node (lf 134152767963284) (lf 864791193677463606) (lf 134152767963284) (lf 134152767963284)) (node (lf 123709085573321) (lf 8855392018564662329398) (lf 123709085573321) (lf 123709085573321)) (node (lf 13429734148749317144652) (lf 6125057697579801018376) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 15100813457) (lf 3260771) (lf 15100813457) (lf 15100813457)) (node (lf 34638710399027) (lf 8855193843688383250456) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 116562057658446) (lf 8120901717) (lf 8120901717)) (node (lf 141303419347121) (lf 1062940782262845478) (lf 141303419347121) (lf 141303419347121)))))) (node (node (node (node (node (lf 548869) (lf 141303419117745) (lf 855780696961564720) (lf 548869)) (node (lf 123708011454609) (lf 3309929) (lf 123708011454609) (lf 123708011454609)) (node (lf 67624059232299) (lf 864785696656195608) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 131955623329876) (lf 8120901705) (lf 8120901705))) (node (node (lf 110511187370119) (lf 141303956185273) (lf 1153049058962374692) (lf 110511187370119)) (node (lf 101716705222823) (lf 1080953531370700830) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620231053472) (lf 7822239229252087496734) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457315920) (lf 122607895838776) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7600770206283894702214) (lf 3547567) (lf 936856480001851452) (lf 7600770206283894702214)) (node (lf 855780697633505422) (lf 1080977173353726030) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8560226109437932765320) (lf 837769597792239670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 101161445589048) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 3178813) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772698647) (lf 1116992772810670134) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595473) (lf 138550679928886) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057873101) (lf 1153011673687425032) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 1597579) (lf 2007157) (lf 1071957877122252856) (lf 1597579)) (node (lf 11611218085) (lf 3195253) (lf 11611218085) (lf 11611218085)) (node (lf 1126004372998078618) (lf 8264961083723387158552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007709) (lf 1004396184519131144) (lf 1007709) (lf 1007709))) (node (node (lf 2885804043) (lf 16846315707) (lf 1062942977796046890) (lf 2885804043)) (node (lf 6789194545579406164104) (lf 11275624488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 9150593953745941037086) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1004417077119418404) (lf 1990885) (lf 1990885))) (node (node (lf 114909770817673) (lf 3375385) (lf 140753863868476) (lf 114909770817673)) (node (lf 16174686381) (lf 918817896531591192) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939109294114947140) (lf 918844286689706056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 129757338239036) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841239) (lf 1080969473349779520) (lf 105015642841239) (lf 105015642841239)) (node (lf 679955) (lf 8855392020763685584954) (lf 679955) (lf 679955)) (node (lf 9298226494919463764140) (lf 7674701293364533772296) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1613957) (lf 16712114405) (lf 936856485370658884) (lf 1613957)) (node (lf 100616656707719) (lf 3416479) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575611) (lf 8855337958876459368472) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 122606285078542) (lf 2056395) (lf 2056395))) (node (node (lf 1679499) (lf 1153060609606910172) (lf 1153055656837546032) (lf 1679499)) (node (lf 8633913990596238000266) (lf 1135007172595253302) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 9297978760649094119464) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1071979318001647654) (lf 7047258181) (lf 7047258181))) (node (node (lf 10182981044251920580612) (lf 3326245) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 954849992085504030) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 1080987067414872160) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855486620552901755048) (lf 1062972120760156228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1319067) (lf 3359055) (lf 1319067) (lf 1319067)) (node (lf 66524279136297) (lf 13691387980) (lf 66524279136297) (lf 66524279136297)) (node (lf 9002984002601856041108) (lf 131954281152576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 1062937482520002574) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10134610055) (lf 1117028513516142774) (lf 7010510435711887654948) (lf 10134610055)) (node (lf 57728185999399) (lf 136352529252472) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 131951596797976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353237) (lf 1004396185324437524) (lf 16980353237) (lf 16980353237))) (node (node (lf 1216014782356905990) (lf 1157563658807279808) (lf 7674728341350577111096) (lf 1216014782356905990)) (node (lf 12819243175) (lf 900827140743299136) (lf 12819243175) (lf 12819243175)) (node (lf 99135754527527676485877768) (lf 109962437656616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 122607358148656) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3260721) (lf 1237015) (lf 1237015)) (node (lf 12013838485) (lf 1134999474738790440) (lf 12013838485) (lf 12013838485)) (node (lf 62127843434573) (lf 105565330604086) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805829785) (lf 3490139) (lf 10805829785) (lf 10805829785)) (node (lf 136901614297241) (lf 16912613500) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728663) (lf 138551887888456) (lf 1728663) (lf 1728663)) (node (lf 132507192107185) (lf 1153055654958497812) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445818464107209818288) (lf 1098975076840013872) (lf 77978150488493595035746308)) (node (lf 352291) (lf 3244397) (lf 352291) (lf 352291)) (node (lf 32439015923739) (lf 954857689203769368) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 131956428636256) (lf 14564368585) (lf 14564368585))) (node (node (lf 110511187370117) (lf 9445854497302812360888) (lf 8560081975002093977638) (lf 110511187370117)) (node (lf 128105521160359) (lf 819747494782369827) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 127558315409512) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 14026940559) (lf 3227913) (lf 1044949469739221052) (lf 14026940559)) (node (lf 1071961176731336846) (lf 15033720928) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1663051) (lf 1080963977670688822) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1004417078461595704) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560988180) (lf 3326269) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93694038668630720082395158) (lf 900822189719748666) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556881) (lf 105565599039546) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104396091621) (lf 8560036922513145774088) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 1409359877) (lf 68727329300565) (lf 107762877497404) (lf 1409359877)) (node (lf 11611185285) (lf 3342709) (lf 11611185285) (lf 11611185285)) (node (lf 173727132655674) (lf 100065759117336) (lf 173727132655674) (lf 173727132655674)) (node (lf 1007691) (lf 122604673794056) (lf 1007691) (lf 1007691))) (node (node (lf 1171595) (lf 68727329366077) (lf 8707908131370195288106) (lf 1171595)) (node (lf 8560118009301034107016) (lf 109964250415176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172896167502018) (lf 131951999451166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1099000915631702052) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3490073) (lf 9003074061943710777406) (lf 1543675923)) (node (lf 12953460881) (lf 1080947483117223960) (lf 12953460881) (lf 12953460881)) (node (lf 12249124504285601153092) (lf 13423181896) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835915945) (lf 17180549180) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080595987) (lf 3342663) (lf 2080595987) (lf 2080595987)) (node (lf 135802505322663) (lf 927851484065415240) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 123157785346106) (lf 1728659) (lf 1728659)) (node (lf 1648379043718709350) (lf 8560172030501967134728) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 1105927) (lf 16443547861) (lf 140750643003460) (lf 1105927)) (node (lf 15503515783) (lf 3383707) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 8265060162915189489688) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1004399483456716814) (lf 1810525) (lf 1810525))) (node (node (lf 1417361) (lf 141304224751841) (lf 140749434224690) (lf 1417361)) (node (lf 11611234469) (lf 13087719478) (lf 11611234469) (lf 11611234469)) (node (lf 57729259987013) (lf 7527109343968265453608) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1004403883382341674) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268876947) (lf 3260711) (lf 10268876947) (lf 10268876947)) (node (lf 11289920815357025861650) (lf 1134993977180651550) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858300559) (lf 1135039059036438640) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 1071979320820219984) (lf 1925227) (lf 1925227))) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 13825605710) (lf 66524816023577) (lf 66524816023577)) (node (lf 679959) (lf 8855355999663247949896) (lf 679959) (lf 679959)) (node (lf 62129856716849) (lf 87970862825492) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13356032135) (lf 13872496543863466164280) (lf 8560081973902582349860) (lf 13356032135)) (node (lf 57727649128485) (lf 1597584) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 6715371534432717832222) (lf 106115691389105) (lf 106115691389105)) (node (lf 2072797) (lf 122605479100436) (lf 2072797) (lf 2072797))) (node (node (lf 113809185431691) (lf 3187075) (lf 1153029269094957112) (lf 113809185431691)) (node (lf 16040583345) (lf 12885426211) (lf 16040583345) (lf 16040583345)) (node (lf 114912455614601) (lf 112161460944936) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 1004417077924724784) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080563207) (lf 3277107) (lf 2080563207) (lf 2080563207)) (node (lf 16443187365) (lf 113261241565262) (lf 16443187365) (lf 16443187365)) (node (lf 53331750395977) (lf 109963377180726) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 828750301493657608) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88521357598865) (lf 3440993) (lf 88521357598865) (lf 88521357598865)) (node (lf 12416524441) (lf 9297870665461944008728) (lf 12416524441) (lf 12416524441)) (node (lf 2023623) (lf 116561923440716) (lf 2023623) (lf 2023623)) (node (lf 141303419363537) (lf 1044925284241702948) (lf 141303419363537) (lf 141303419363537))))) (node (node (node (node (lf 1335429) (lf 7986913395) (lf 1062947379332612146) (lf 1335429)) (node (lf 1400995) (lf 3244399) (lf 1400995) (lf 1400995)) (node (lf 105015911276715) (lf 1135001674298916888) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 136355548954736) (lf 16711950553) (lf 16711950553))) (node (node (lf 110512261243017) (lf 9445854496202495295672) (lf 1062940778772791334) (lf 110512261243017)) (node (lf 128104984289445) (lf 900812295390167080) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 109961766567966) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645))) (node (node (lf 114910844559503) (lf 3211535) (lf 1062977062656868412) (lf 114910844559503)) (node (lf 167130062790696) (lf 16107724912) (lf 167130062790696) (lf 167130062790696)) (node (lf 15772278987) (lf 900822191598796858) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 1099000916973879352) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 88520954912905) (lf 3408193) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407757334) (lf 1080966174814896186) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353681) (lf 109963645616186) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057627309) (lf 8560081958509419560968) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4630683653) (lf 139104933028083) (lf 17181179964) (lf 4630683653)) (node (lf 10846928731713944436742) (lf 3424633) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 173731159212093) (lf 8264979098121896673304) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827037) (lf 950373879711924232) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 14020088513050138345532) (lf 1153022671488221232) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 131952938975299) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412670172895966150788) (lf 864785697729937448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1004400584578973734) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3440927) (lf 1153049061109858372) (lf 12013707411)) (node (lf 97318390276241) (lf 756691608480841758) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432133) (lf 13691617356) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 1004410481794383934) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269907) (lf 3457353) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 1117002668415320136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 109964048269376) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194347) (lf 8707800026287440527368) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2617368583) (lf 8121147447) (lf 1062977066146562152) (lf 2617368583)) (node (lf 26940786663461) (lf 13087637648) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292319) (lf 113259898847256) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1004410478573158414) (lf 6241820749) (lf 6241820749))) (node (node (lf 1679493) (lf 141304224555201) (lf 855785088431390776) (lf 1679493)) (node (lf 130304007577765) (lf 1008913531397734458) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 8855274917277769089064) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1004417077522071594) (lf 15906709733) (lf 15906709733))) (node (node (lf 1253525) (lf 3195179) (lf 1253525) (lf 1253525)) (node (lf 12550824083) (lf 864783497096069160) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297862) (lf 7379535399074901999670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 1099005867393450088) (lf 7315742763) (lf 7315742763))) (node (node (lf 10551960982613777367054) (lf 3539285) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12416639145) (lf 1117015862554853472) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038938879508502) (lf 9150512912042392404040) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129454063665) (lf 1153011674492731412) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 9740061028098481635332) (lf 13872496542763149099064) (lf 9002839860469435924516) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 918841536568459288) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744801) (lf 9297915704756752678942) (lf 141300197744801) (lf 141300197744801)) (node (lf 778271) (lf 1062972117538930708) (lf 778271) (lf 778271))) (node (node (lf 10671497359) (lf 3252619) (lf 8707908139066776682552) (lf 10671497359)) (node (lf 16040419495) (lf 954873083104755784) (lf 16040419495) (lf 16040419495)) (node (lf 128107668906181) (lf 9150539916047970631720) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1099000916437008432) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268893319) (lf 3408183) (lf 10268893319) (lf 10268893319)) (node (lf 134152768077988) (lf 136350985748600) (lf 134152768077988) (lf 134152768077988)) (node (lf 114912858317001) (lf 7822347328837284118582) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727060930637) (lf 1044923083607834632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12953329817) (lf 3539297) (lf 12953329817) (lf 12953329817)) (node (lf 136901614182553) (lf 7379454317788934766616) (lf 136901614182553) (lf 136901614182553)) (node (lf 1777753) (lf 131955086458956) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 828753601639153702) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1335431) (lf 16443662515) (lf 882806692772347960) (lf 1335431)) (node (lf 1315106069458231330) (lf 3457393) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102816351084699) (lf 7379517368183718068248) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711884953) (lf 1004384089891045384) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454317793297612932) (lf 8389615675) (lf 1153049059096592422) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 1008898686447255592) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412128261) (lf 8265096195010743402526) (lf 46734412128261) (lf 46734412128261)) (node (lf 942187) (lf 1004403882979688484) (lf 942187) (lf 942187))) (node (node (lf 11879587985) (lf 3195157) (lf 1099008059235991612) (lf 11879587985)) (node (lf 1369155863667154984) (lf 94568201715736) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 59928820162635) (lf 12483657786) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820840) (lf 122608700391484) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 119309428007049) (lf 3522881) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505339063) (lf 900825488254632000) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609906966672) (lf 112162668904506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9298240007368016167116) (lf 7674674271766769500168) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 11074084997) (lf 16443662549) (lf 1062953976402378814) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 3187075) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356211743) (lf 9150449835259330035736) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 1062972116733624328) (lf 2056415) (lf 2056415))) (node (node (lf 1187979) (lf 139105067245805) (lf 8560145030894435418160) (lf 1187979)) (node (lf 15772000427) (lf 1597612) (lf 15772000427) (lf 15772000427)) (node (lf 98531217785703672605851654) (lf 11544100904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 1004410480183771174) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46730922074131) (lf 3195173) (lf 9003074085033454960744) (lf 46730922074131)) (node (lf 132504104607913) (lf 864777999537930270) (lf 132504104607913) (lf 132504104607913)) (node (lf 15906480325) (lf 1080980470345105492) (lf 15906480325) (lf 15906480325)) (node (lf 132506789159081) (lf 1071979319612260414) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671579275) (lf 3440973) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 1008918476381487180) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 112163071557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911055) (lf 8707908112678497615880) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 9597689991) (lf 16712130791) (lf 140753461575790) (lf 9597689991)) (node (lf 31339370061863) (lf 131954482741360) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356260913) (lf 116558433779736) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 1071979316391034894) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 141303419248833) (lf 1071957873766400056) (lf 1171471)) (node (lf 11879669927) (lf 12482723875) (lf 11879669927) (lf 11879669927)) (node (lf 57729259970569) (lf 105564391079976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1099000916034355242) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220741) (lf 3326251) (lf 1220741) (lf 1220741)) (node (lf 8929061901273685835922) (lf 954855489643642920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 8855274924974350483510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603))) (node (node (lf 8191210140627843104918) (lf 3490135) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719513) (lf 1135039057157390448) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023641) (lf 9298167929425630068808) (lf 2023641) (lf 2023641)) (node (lf 13577312604388730732592) (lf 1062930883168141332) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 9740205152083657170948) (lf 136905775456441) (lf 8560145024297365651492) (lf 9740205152083657170948)) (node (lf 97318121824421) (lf 13087473688) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197630113) (lf 918828892587393054) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 122606956314666) (lf 1843297) (lf 1843297))) (node (node (lf 10671480967) (lf 3318163) (lf 1062953972912341052) (lf 10671480967)) (node (lf 12819161231) (lf 1135017068199903304) (lf 12819161231) (lf 12819161231)) (node (lf 128107132035209) (lf 131952670539816) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1004407182454145074) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546503) (lf 3211577) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 900819990696493110) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 116560447045686) (lf 132505178595529) (lf 132505178595529)) (node (lf 13429788193594314408012) (lf 6493992579054663139336) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 15101075617) (lf 3309923) (lf 15101075617) (lf 15101075617)) (node (lf 34638710399019) (lf 9150341748868272947224) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 123159127523406) (lf 5973385241) (lf 5973385241)) (node (lf 132507057660081) (lf 140748629737510) (lf 132507057660081) (lf 132507057660081)))))))
set_option maxRecDepth 524288 in
private def p38251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27264608fbc92ff0acc3ab82db1f6d247e4a588fb9482255a005c00b238a002c4bf891f11f525fe10785c6923f171c484c3ff1f4124164578fa091f7470416a800b04fe46d47d688fb1f7646dc7cf8213008a08cc36e86e31f6a3edc4358fa11ed216dc3688f9f08ba22bc41a8a2911ee262c21948fba3823da416a91b71f3e0da47cd8fa102660ff41c0845d06921ed63da89688b8f0b7c7c9400b80163e82292c1330691002e2e38fa700163eec29283fd099d149616a8f8d0b8e3e9c2928f93236e3e7c22e8385041a0b941718fb91ece1bd402b823f12921ed64778987085d1a0647d896e8a4b0b548db8f9f0b8e3e9c7c6838500163eec373820d23823da410983ff008a08cc12a829706d23ed47cd86f302661492327d1c9130d171e022800b1f763e841708f930dce3e3410691c11ed20b548db8f9f042608cc12a829706d23ed47cd86f302660e0c2008525869225ac479894b047114363fe8fbc899f0da47cd400b9f1a0b54109800b099e3ed414b91cc899f0b548db8f9f070a3e9c7d0820d0de6099c26788ad115e3edc7de86e30ffa1e843a787631f260bb47b380a72346252c47989570569133e16a91b71f3e099c379886b0d8a47047b4850d0e46133448f8835144a23bc4a482d5236e3e7c43586c523823da413386f30a1a1c8c266891f106a28ac47d89a90e3e0e241c3882712fe136c2678fac89b7124402686e90965133e8e08f69099a247c16a91b71f3e099c43586c5104e38e471a8e37091a125c01b84db099e12942eb89d913b6242448289eb1392171c32787b51f6e14943408d431f7a233c69e47b5942a1f0c3798e390dc61e8c3a7875d0ec63ee47c991a30f6a14442a5464f85aa35022e3c5c90b8e193c333865d0c221a0c708497fa3823da428e897f1f5a123401b84a492ff0b548db8f9f070a3e9c8e08e370922013437484b50cca1714308860d0f863ef423a88e8923f16c42db8fad0922013437484b48a1b0b548db8f9f10d61b148e08f69140623cc5068a27106a20c42d885b70d3e3eb4248804d0dd212dc28e853f0f023eda005cf8d041a47047b482d5236e3e7c8e88255052e3ed4362886b0de6002c2d885b71f5a124402686e9096a133439191d31401002e7c691d1052e3ed437982d5236e3e7c43586c504aa209c8e08f691c6e475c7d68491009a1ba4005871f0e461f0c26684b5096619942e286110c1a14341e9897f11e6289c41a88ad1f7a3dd423f88ea8a1b1f0c7c68fb50de63e7c43586c5041a116c7de88eb115a475441a400b841a280450188ef11e6252448f850d0002002a8ebd1d1052e3ed437982d5236e3e7c43586c504aa08348e08f69006e475c3e1871f1402280c47788f31292247c286800b801605228ebd1c11ed200dc8e882971f6a1bcc16a91b71f3e21ac12a820d23a6123436289a314022894252871f106a14743bb88ad23b547468e08f6905aa46dc7cf91b51f5a123436880370b6e47447da886b0de6099c8eb8835115a47644a488ef13462804252871f0a3a1f0c3bb91db8f4a3eda8eccf9f04ce1bcc492c20d047123fe47f8924a3af099c379820d23ab28948e9c8ef129208e28e8c2d5239f084c8e6c6dd2397011411951c9947e25528e3c94b148225aa8e2c2e71f4d470e08f8f74a38307247ba51bf80160d328dec60f237719a42e251b99462269a8dbc293236a3eb48dc802d00923da41b0836f1f363eec7d08211026620642db8149236e24728dcc293236a3eb4109823306da0d841b786c10dc63da47cd8fbb1f423edc09985b7042220644578833144a46de4778969069e10041fe8f9305c23e9a8dac213009a1ba411951b3941e46c65188940a35f1b3c01a8224a35b1db405e82c6a35723dc4fd86a0a3531df48d3c955147e282a8d2c6ed0e3d1ea632e860d0d191e963d286a50f51468e1078057047546865278932a33b46848ce85710ac62f2a8d0d19d176a159c5d7519f879a0f0c1e78bf2983b0f1c1e88c1ca33b2ef45e0856b17593ec602986f3047534b62468039094a128469684d70b6e3da2696cfbb09ae3ec265dccbb0e3634b28cdc2ad054e1b743a15199845e057c1be5197903e1b64428519583fe0fa42455193946e28e44cc49b7944226da8c8c6790c2a164c34640f181e246323a6c8010e971d34351874a9f0b098c12b8f84a31f19e430b88d90d1d15e633c85790a2a15628c6c1b503b945a633d91689dd713dc27585f4881f3bb477585f48807103c20190a2a31746043e051898856461e45488a70d7d45868b081e5230b06fc015450d8de608f2283c50d0bba141a8c1c4910b7e1b9425b51818ece1d94326517f8c3a069a8bec1b7037200aa8bdc61d035145e64f68727948e273a392c7270d2a1c928bbca4713d945d62888528a2e714642af51718cf6130428a85770ab145be15d8321061945b6452916b857610a28b4c4c10ab9459e45288c8884b14542a141ab9266293c49341a1835617840d04423884a192c21151658eae1dea8b1c6ed0eb21ec28b0c17b037a07928afc6d90e85457606880cf0f45456e3c587990d7d45663c6879b0d7d455e0e081dea2ab182c1e48870a29b10fc8a651538f961f1c88b51518ce617e43288684a29f06d40ef514d82e2074a8a5cfb91f6e1f247ca51498c0a1a02058c0b1016a19328a3c20f07fe0aca8a2c20b0441) (ReplayFast.packedGroup 6 0x1afc3ae8fb7115e483c15a8955242723bc4c38436a41f3e9c7dc841f241e3e4a902c41f1f3e1a5434d8f8d0dea3ee41c28fa71f26083c90288ef12aa484615a920f814e476a902c00b1f3e133c15686dd1f1a0e0c7cd8fa106d23eec1bf898714024812512c00b1f2a118c20f8f93041e0acc4aa88ef130e28045128431144e133c12a875d23fa4694419520580163e5423184cf04aa084c217843707f622bc1af8fb70d6a46928dfc41f1f1a3e4c10784cf04aa1a6c34e86f3056a3ed44ab8959053623cc47b8f9f129625b41c191bf046d353e4ac91d1234534863ac8fb8944f22bc7db48ed91da003a20fc00b1f2a289c7cf841f1557118c7d0441f883e3e9c90280b3041a107c7d38a271f3e133c12a800b1f2a0bec17c8f67086625244778961130e0c643e192112295107e5138f9f099e095490988ef1292107c9058f8c883f2aac20f9209099e348426782851f6a002c9078f949a430904687441f899e0a147da8aab087208b49048a271f3e002c7ca83811f360da47d08fbb10d6107c7db87d3115e34846a68d4f11a2120a907c2f70f9a3ee2555c0b3242623bc4a492150f8610e4267822d045648245138f9f04aa002c7ca8213058e0fec90583191f1a258c4b282850486090417b824511e623dc7da880d1312281455583811f360da47d08fbb08621b148d24aab955600ac35f8357241d48565138f9f099e095400587630ed23ee440682851f1a08341c286f50471484e4b09212a423133c116920904261d8c16387a107f622b49085213899e095400583171f2948462188fa0a41f1aec453802b0386109a906c20d07060d2a904c227099d10ce90580571f4e10cc11d51e592922ade51f8961062d289e55b8769144d2ade26782811f1a083414d8fb500163e547dc87cd044e0dbc1b08fa11f763e6c3628819144e1d8c7db880d115e2adc8f64a27944e133c11383fb042602cc16348f191e2003a513ca2723c9481e37187a0a3eb28c44c54a27944e133c1408f8d041a0dbc1b68fbb1ed22064099834e944f133c12a82811f1a0a6c7da86f312d623cc4a58969841a08e411d838b00ae3e9c17c8f6688671bd48fa441f9c6e02cc3b191f31f5a1b4410982c707f6011426782551c7610cc477894912d2481c7cd83670842107c1ab84171ed23e9c8fe920b1f1a0a1412192091f6a00ac501886b092a23cc3268a270a8220d445687a6a41708341c28239046e1bd402b8fb905fa3d9a904c4cf04aa002c7ca828505ee3ed47dc886b0dda1f3438f520784222064903834a8867002c7ca84631c6e02cc3b191f31f5a1b4410982c707f6133c12a8987140210cc8d2c8ad0f423ef43e187e30fea3ee47da886b234947ce02284910a7e12dc3d38163109a47ca903c38107063e9c902c2f31f19480e5188a0ea403289c5208a02a3ff47043d351fd8b6216dc7d691fb892247e629f84b6a3ef123436885b7094947ce24884b70f4e136c333860f0b89133e02284cea3e32474506ca3f12d124c622f83ff085d241e0c988cb920e24c2267c4cf1f7628347cf88cb10324792465ca0d1f3e232c8f2c3611f35232e8f884cf1f763e847db88af0d96232c7b4800b1f2a08441a3813323ca23bc4b4834f08020ff47c98fa723e61b743748fb51f5a1f4c24691ed23eb0bec7dc51f39f42232c7b4813304220d1c8f288ef12d20d3c2008f9304260b3c1194a2d9066052447f8a2ca3cb133c7dd8fa123e23edc45786cb11963da45058a25106616c42db8fad09221ba425b851d23ca1e043ab8f92a3e3232c7b48a0d1f3e3e842678fbb04261b8c11982d106c23e4c7cd820f08022064099834f12fe47be4b68a3112b147b63a886ed0ef61a845058a3f13f1232e506836d1f3d230e4618639119547ae38082530e8a01b4037888510f617d28f4c491096d479624884cf1f763e847db88af0d96002c7ca82131c6e38ec3c087830e9e1f0c3e9914b1f6a1bec35f87450e8e217427588250c8e1f0417e8558997326a450c8a2a941b002c7ca8fa108c6133c7dd804519720b3c16d8f931f6e083c4578a0d1ed20d9c7cd840112fe193e3278430941b002c7ca8fa108c6011465c82db099e3eec7db88af04621b2c1678f930eae083c8f285b10b6e3eb424884b70a3a1e045058a0d11de23cc4aa896312fe0ad41ff80a71f4e3d9c18e8305229547960058f951f42118c0228cb905b6133c7dd8fb7115e08c436582cf1f261d5c10791e504f2097c7da8f8d23d21dec5058a0f11de23dc4aa892114520ad441a8003001a0f440a351e98e02133c7dd8fa11f6e22bc365820f00161f0c8a5874510d220d451288ef12aa25fc1ff91e786023e9a8f2c4cf1f763e847db88af0d961d5c0058f9523ca1f0c3e9914b1f6a1bec3a28869106a28a447b898b086d47963bd8319197b478c5064cb980163e547d08463099e3eec10982330dba1b8c7da8fb70fa609e44578cb9196e32f446a8812899f133c16791e0a3c729044b151e18dce477e10991ca899f1b9c10991cb1f26083c0058f951f42133c4bf895506de23bc7cf898708c610ba267cf930802133a8eecfb923b70c147b351d99206284a8ebca3f1291475637d88810e89474e3f18fbca3a323dc4a651cd8eae0aca8e2c79f23831d7c3b0864ca36f252451f896084a31afc01582510d7e00ac4328e1183060ee26a0c9610635)) (q (ReplayFast.packedGroup 6 0x22bc3ab8780944b002c7c1820b06ca3eec36983631ed200d411289411462283c7d0805b04321a9c35a86bb102a208c7de8a2523da3edc51588ad05b21e82515c21900b60d8c7b48fa106ca3eec35386b50d76205441191ed1f6e002c7c1820b0da600d41128943143228ac41985b723b547b60058f8304161b4c01a8225128228c45078943143228ac71b8e3b115e20cc2d885b71f5a011c25b851d0a7a1e0405887571f2647ae16582c6a3cf1f145564a2580163e0c36987c30fe21ff451251d38f8a47b2775c4c5005528967dc8fb7115e2ab202dc21900163e0c1058e371c763e5402d825504ae09bc7c68fb507361c04129801d00de01b4512835f06c60d9435388211ed23eec2fa80350da6089444589450e9227a42668eeb13563eb48d2c48d0b6e128a512cf9500163e0c02d82571f1a09541cd821904de3ed4380825300d23d9c010820b07f60d641b183651ed23eec01a86d3144e3e4c11282c5127a250435f8a3f14621b5c4aa898b144a3eda513c20b014e0ac44ac8a311282089202dc05b144e3e5402d839b043238dc71d82f705e63ee47d38fa1234a1f0c8a587cd1f6a3ef436b828f23d546fe3ac8a2f0565240e0538902945f25645188941043d289e7c98fa1144e24f451f8955145e029c7b3830305fe3ee47d391478eb2451a8d2ca2708be38e649f91e3063128be0058f8304160ad4481875907fe479c7dc405b80b628fc49e8a2780163e0c20283651f7516d636f800b1f0600b401c80351f5a3da424885bf23f1101610586d3043d016e7c683bd068e08640058f83041625244aa836306ca3da47d08fbb006a08744a08a31141e28bc5138f931556101c1ff84051f4e469402d88ad1f7a16d471acfb912ef1bd43ac91be8b6b11cc8e988e3060a221c7b38fb50de6468a02dc00b1f06082c01a821d1286286451586d31c7238d490282b50d361a7c3ad8239047620c4419805b10ae16d41c9863512ee291c4f1520580163e0c369820b001208ec34e86f310663ed42db86d723b73eb402391fca34b002c7c186d304163edc457875724222ada513c00b1f06082c7d08035043a25045188a0f0da646943b48763144e2ada8d2cfa100163e0c1058f95006a08744a08a311316283c36980b3058e0b4c7db88af156e0bec7d3845f086d2ade7db8fb922962ab63a8877a945f002c7c1820b1f2a3da401a821d128228c44c58f8d07f62aac5178f92955725544a482b305621a6c004823a945f0fec20b8fa708be10ba512c3fb00163e0c10591cd1f26105c7d38fa108be22bc2184909928228c44c5842e9207082c15848f38c1e17d2477c8831f3d21e63f0874687571c0410a800b1f06082c71b8e3b044a087436086cf0da61b5412a8fb71f763eb440f84910d7e1e243a2874710f23bac1d5806d04a5225e367877a899f082c3648224883f01bc12940e98096460a005c4cf044e3e8420f8f93112e1d5c7db86e30eb23ee43a7869f0d2e133c07482851f6a0a047cf800b1f2a118c4778fa707fe474c3d08fbd115a23042188fbb131e21ac4188903145d23be074841f1f26225c3ac83011f71225e26780e9050a3ed447986ed1f723e8447789091f4d223e44785df112d23ce7d084cf01d20a147da82811f3e09540058f9508c623cc1b48fbb0d8a21ac4778fa712123ee43e683190e3e28164b2897f94622812484c30101d123be20f8f93121223ba479c41f1f263e6c20088ef899e08b40058f9501d20a047cf8463050a3ed420f8f93041e0954159895511de25844c3831908621f0c3e687d3115a3ee47db875d0f4107160e281c300550d6e223842281d303a41b08f9b1f1a133c12a841f1f26083c00580e905363ed4379835b12ae23cc4a5823907163e9c8d18f6712aa23bc4b08f95060a3ee43e6831a86b73e3426780e905363ed4379841f1f2609541ad88f788023e821adc20f05660ac434f8009001a08ec8e3834e81d3107c7c68f93041e133c12a8f9f06b603a47cd83830472252c479895712d63e84200920d0d3e0aca074c35b1f3e107c7c68f93041e133c12a80e91f4e0e1411c894b11e6255c47b890912fd23de2678255083e3e4c1078f8d00160d6c7cf80e91f4e0e1411c894b11e6255c4a488ef1402261c7ca8461055a1b741b489091f423eec15991cd08621a5c3a791a51f6d03a60058f9f1f2a2aac1ad841f1f1a3e4c26782551f420da47dd80e91f6e1d5c4579213237d03a671d8213099e002c15686dd144a1bec3ae87e124121e8455687a30cd603a447b88c4955b191c45086bf0f82124c182855891ef0ab437d88d10f820c148b8919a81d34824267800b055a28943f086dd0eba107c37d835b1f1a3e4c12a8213155a1afc182835906aa3d9c05380572346253422c87c111ee073c2a2891901d128961ad84cf00163e7c20f8f8d1f2609547ca8fb90eb2289455b91bf841e25244aa823b00120ad2512c00b15563e521adc4cf044e133c1158fa11f1a1bd47dc869b083e3e4c107835b05660ad448480a723b63e9a1adc00b1f2a3e7c231835b099e0ab436e8f8d0dea3ee434e869b0d2a107c7c9820f04aa255c479894b046e00248df8f9b06ce0da47b48f751f7628944848fbd1f4e11dc692435b8426133c00582ad0dba3e3437a8fb90dd61a6c7cf841f1f26083c7ca8383070a3e6c1b48fa11f76118c902802906b6) (q (ReplayFast.packedGroup 6 0x200c440850d1f3e08e49078f8c8a1b220440186d9000e3e9c0148f9b00163e0c10582a10e8a1c047c6838b047e000428644b7929616d47db800b1f0623dc7cf8fa1096e00d41b88f6891ef001c7d380291f36002c7c1820b135609cc7c98409145e47322dac5b50a1b3e8425bc0291f36002c7c180071f4e0ff41058225127a28fc4a48955056614347c98f8d05c60e2c25b8f6680df08fc00482b8800f01bc0038f9280df01bc0058f8305c20bcc7ca82571f19001e037800b1f06082c0038a3112b2301c7ca82571f1a0c0417f9208800f01bc0148f9b00163e0c105894113f625a447b82e705de3e347dc82590eb21bd47cf80071f7624144bb8fb6800f082c40c8007044924160058f8304162aaa47bc96912da2504037800b1f06082c7ca826b04ae3e7c7c6830105fe3ee47b3920512be264c50988f71f6e2adc4828fbb15570dc48d78f6891ef00a47cd800b1f06082c5558fbb1032089400288f69557002c7c1820b12ef16d4112496992da00a47cd800b1f06082c34c89691ed204cc47bc8f7069d25a60058f830da63eec3678fb70daa3eb4025853f230501be0058f83041601bc7c682f306020bfc7c98fb91ece48144ac8a31128247b2219c20b128225341108001046d01be0378f9300163e0c8f691f9127a3d9c51f83051c69001e00386a080df00a47cd82fb1f721bd44b48f75129100a60058f83041600a47cf806f1f2a09ac555893d147e25246918f8d1a2a3e9c4bb8f9305f210cc7b349779a2a3e9c6918f8d155624f451f80291f3e002c7c1806f1f2a09ac4bb91f923b938de021802a9a4734547d38aab127a28fc4aa800b1f06082c179830105fe48247c94d15955624fc520896300523e7c0058f8300de3e541358461062d34263b180b305a60b1a65bd1e3127d08e61c286f504712aae0148f9f00163e0c0378f9504d647b205dc0bb0c9901be03782e11f262aac0058f8305ce0bb48fe8f8c980f0bbc690800b1f06082c176920c955701bc0148f9f00163e0c12c82e71f19143616f850d1f25171e8fa894080df345403741398c3617d2037cfa7027200a47cf821900163e0c71b8e3b1556171c7d0845d1a1232dc1e28385078e09cc6038f8d1a463ed430f870104a601bc03685f510f63ef22e3c3510b8d46fe4408fbc9557171c1fd800b1f06082c12a920b1f2646fc7c68f75155546fe12a920b1f26171c1fd800b1f06082c1458fb50d920bac8df8fb89eeb28fc49e91ec8b8f171c68acf7508fe3ef22e3cfa100523e7c7d3845d027234541ff8f930b8e0954905d1ed127a28fc4a4920a8b8f00a47cf813908ba002c7c18cb71a2a09641ff85c71f1948463fc86d7241f1c041458744a41b479c7b3520b805226ac7cf413982720b2c7c943ab8dfa20841d4887b10cd04e60148f9f00163e0c1d581391f190eae0148f9f00163e0c7d0820b05d20b9c7b38fa7014e11741ff82b112b225545188a3f1282261c1d58431006a0b647b48fb7115e0dac7dd52099f723d9c902c75923cd47b60058f83041647b209cc25902720bb48fecf6723f3015c10591f904761a5434d821f0446479a8fcc20b1292252c51f8a41127a255c10f869723cd04e60058f8304b2082c7d383851f4204e451f893d23db087c202821d0d9e3eec2da8fb6931b28644c651e7814e0ad21d5c0291f3e002c7c1820b044a087436482591f6a0eac7c651c3924628644a14d2d90c2186c3a088928473082c12c82389357002c7c182df05c23e347d38259241514f633788c4827325244aa81388a1b002c7c1820b0a19016e34d823e8053002c7c191ed00b63edc0058f8306ca3eec369802907f6082c11289411462262c3b58fa08447472449e405b8052016c0dd82228a1b451c29e82b080b700a402d800b1f06082c3af8421114a10647d08f931f4e0d8c1b28f691f7600d43698225127a251451f89e912aa26ac8a38fb90fce0b640058f831f761b4c3d087a50dc21b5c28e8fad1a5a3ed2111ce371c76289411142b793d226aa111c05b05b20adc3b1805b00163e0c10582df05ca0b8c7c68fb91ece1bd402b850d0f461b0437086d71f5a3ed401c825d044608ec515d1d712790ade15b802d1f2600a41fd805b085228ac8e1893d147e25540058f8304160bbc69082b2a387016c0058f830416479c7da82a10dae1e8c356874511063eec36982249457002c7c1820b0ff21f9c7da8fb923ce1d6449e8a3f12aa0aca15bca2b014a3e4c01483fb00b6002c7c1820b23861e943fc87e71f6a3ee43ac82b712b228c44a091e723db00d41b18f68a3cf002c2678f82a3b7082c11251c3945638dc71d866f016128ae02d91c301b9289629a85410c991dae45784348a7b029c7dc82f11ecd14ce299864c8053002c7c183651f761b4c1b18f69006a3e8402d82190416089449e8a3f12922554512802906be0dfc1cc839b1f4e3e3409c8f93016647ac3b482e31f723d9c37a84b780ae08fa09cc3ff05660ac434d8009047d00a60058f8304161b4c01a8225128628644918219025a04e40a48029002a008c71b8e3b0b6216dc7d684b714563e4a25bc2cb23d646b4352876b096e14f43264a2b8b6e3eb40058f8304161b4c01a8225128228c44c58a0f14561b6c3708fb51f6e22bc21a91e707fe3ee41778fa6945716dc7d685b1005200540058f830da612dc8fe851d1f6e) (ReplayFast.packedGroup 6 0x490625d89d9949e27642eb4ab7887e2adc8fa523f930e10d291ed20d08b146ee2d491baa47719e42c886150d1548e60dd8458956f24cc2168ab6934306ec691499f9342267a91bc157246b19bc0e649cb9442272a919c3eb034148c62cb8690a45f235c330868ea45b181c915c71710e9489633c81ed24493456222848083bb06d40ee435da30e1144213842906ba3452914c7010e8d489e058802aa44b060422b914ea4472284462522182ae069290fc499208d455e33e844922ad487633385c4a437301c0b489f703a624ee4d0893aa4330d4443084510769485e32f858f0d1925e651c8978a42b27bc909ca391255217642f885d0d7d484633185c0a41f054c015520d8cde483247bc8f703a5483645288c4a41726544ce8a4f13ea24cc4f981d30c521a12904ca4f12ea0e4a514ca3114513e560b584411f29113622689329f2b181433981b31f76074a49cc9391f2a11a28fec5a90cca17122e0c5a90b89129e25385c0a3eb05c44e851ed8dae1e828eed01d08c6401a8e5c073032546fe2d485c0a30727d44f9517782b217128a5c1fd0d1d3ef61ed88909f7706ac0c74fb982d22742051c1e9229d02860508011014521e637d86d710f120e641c88470d7d3ede1a884229f6b227c21688b49f5b0d4421349498c3e0692226ca4f13d5077633e844d0302077a0dfc61f129103c60bf80f081d706fc07581dc9f4f07e433181cc9f431144213496b8bfe16944b54f9fa3960dd24bec9f7072626844be4f9ba2a2119c4f98f9593ea26727c9c61b0e7622527c6c17302ee00aa46ec6790c2e23727c1c66b0f26231a7bac13d03993da64f591509ecf03ac71ac0cb0055348e0ab81cc9a4305640e64d15858a1afa65bc4530302455a46ec1ff11b9301e3028684956f293c4ca8466955705540a6802a925f19e44974a2f8cf2198c3474a138982142a4fdca471489274633b843d0366074a46ec66311ba1a3a4e7c9cf1393291c4d949ab947227424bbc5a50bf216f44b7d17922a125ae2de818f12d3273c5238928925f185c497495582ea06924a6d177148925260bc81a490830d441da4837906e210435f494193ea24e2497c661119e1a3a482c9f313ea28ea47bc46711df24cc52789948f5319e43d4422180720882385c60f0cd2170a384c665094e170a34ec3cf0c16064a286c0790867252451f890a883f1c2c38485f4844b0854385841e80df0afc35f405b9476002e4fa892e800f002c0038fa700b63e5422f8fa08053283449e400b844a016c7ca80071f4e00a47cd800b1f06082c34e8f9f00de3d9c2198f8d06060bd47dc8f930eb20acc4ab8a4112c60c5c18e825504de1f0c8a58fb511de3ef2219c38b04ae0c5c4b28a310a1a10ca037c05b1f2a001c7d380291f36002c7c1820b00de3e341c5825700ae0c5c8db823680df1a747cf8fbd11ee28c403748f78d3a3e7c7de822500b63e540058f8312b225944818317063a3e4c12a826f0f860bdc7da914b11df1c04443869f8dae1d12037c22500b63e540148f9b00163e0c105894112da47b41378fb50e0201bc44391ed04aa1b643a287f5120a3eda34ec05b1f2a002c7c1826b062e32dc8f6406f9f761b4c40c806e8b6b1b643a244b78dae1e8a112c0071f4e00a44aa8f9a80b7001c7d380291f3625540148f9b096e3eec40c800b1f061b4c105869d1f26016c7c682e90b6a3d9c05382b912b228c44a0896d00df08941a7405b8d3a3e4c0148f9b096e3eec40c800b1f06001c7d3820b07160d2c4b78a19129e256c02d8f6705e23ee43ac86f500dd016e053805700b60ae234ec0291f3612dc7dd881900163e0c0038fa704160b8c16f82e51ece3e347dc838b00ae1bd41a591c7047d12de0058f830d3a12dc36086cf0d923edc7da87f90d3e0b343b189c90f411a7e34e84b7000e3e9c0148f9b00163e0c7c984090d3e3d9c1748f8d11de0e2c4ac8a310a1923be0038fa700523e6c204800b1f061a7410582b28a1b1a64105850c8d3f001c34f800b1f061a7425b86c91f6a1b3c7db80df062246fc908469f8d3a12dc34a80071f4e00a47cd800b1f06082c17282eb05e23e4c7c68f6708120e2c02b80a7047e247c15c469d800e3e9c0148f9b00163e0c105869b0b6a3e341c5869d1f720b941788f931ece102402b80a7047e252c520895705611a760148f9b000e3e9c4aa800b1f06082c2da8f8d0d3600a47cd80071f4e0e2c3ac8f9305c63d9c02b823f129629044b5869f069516d616f82eb1a423e4a25bc0071f4e00a47cd800b1f06082c25b85b507160e047c68f9f05be0bac1748f931f723d9c20486ed014e3ed415c888312b248445188fb7128224122dac6eb000e3e9c0148f9b00163e0c10585b51f720b9417582f11f263e347b384090de6015c0538fb505721b643f689591462253411b825504b223bc3a245b58d3a001c7d380291f36002c7c1820b0dea3e3416f82e91f263d9c20480a705722564518850d92da0d2a25bc5b51f6e143425b8fb88a1b001c7d380291f36002c7c1820b05ca0bac1788f931f1a3d9c286838b00ae25648e8823e896f16d47db80071f4e00a47cd800b1f0612dc520893f12ae25ac2868f9311ee25561fe8fa091ef00a47cd80071f4e0b7c7c6838b00163e0c1058349044b0014112450d841610248e644b79f7a252c0038fa700163e0c25b8fb50db2)))) (q (q (ReplayFast.packedGroup 6 0xee2708c2471c214b9e96f886ca4e7277493992bb092e209c2e452e591da2472971c82d22a94b864828686a5bf174427152bb8e2e21da939c9b513ba1c5c27185d110e9482e2888548a3e70d9c14283b6a3d709048f3c351076117be2f78892a39b012c25951af81ee49ca8b0c9690b75452e36d84ae845708b411591e89f63136c1be48f1805e04fc03c88f112193e162608502983b00f402085c2949f01942fa4a478cba1a2a520c8270ee222c251fc17d005528e6339920a946f0b6c8f94a318cfa4582510c61d257525de328897684431b541104a1b8cf2452a50cc21723d5285610691e694130f3460e49ff84c23e12292c2110a4927f61348fb093f3083c8e649f5841646ba0eac67703a908de10682368d0f19cc343434d84220d321a5c21106950d3e108834e869308441a4423b841a08ea11fc20d047d0ad610782b48563083c15842b3841e0aca15cc20f0571128624684a08947123425144a5891a129210fc20b043d152e33a854a8b7b16942de45b98b4a16e20e8c67703a1075e33b81d68a9319d42a4421d841608724efc9f513bd24064fa890091eb28c447a492194622482487ca31121d23c652088f0934b29044d249899482262249fca41127d270651089c0935f28e44d749dd947228da4edca4713b526f652389bc9327293c4ee4983949e260a25fc993097d27a64c98a1a93cf264c50449ad932626b248dc9e9123524464f48910930328644c049239432248a4f1ca3f13c523b651f88ec93cb28fc50a4991947e264248aca3f12291a864fe86a093c727e435049e193fe1a8231ac9e50c69277e4f3863493bb278431a49db93c618d22ebc9dd0bad26be4ed85d69203277c2eb44bf935e12fa007c901001d23e647c800e91eb23d4007423d841a08f2341c17103a719dc0e946658ce61a0a253c60f0cca129a94ec1b503ce05d40ef515590ae45528a6c6772299485e33c9216a4b7187c94e525183f2496a917c20724a106fe1f381be8e1716a438552058cf248ba8fbc03723ed463610792049a5b0f9469640f18cfa03c28b9c67d2319209633d9172895f124425744b5892212d22d6c5ad104904ee2d7813a8467084c1194253842a094a348c6790d211a3e33c868e8d1b19e4346468b8cf21a2a2e4c5a90b91170e2d485c28a37125428d44b1892212c2259c4910965156633d85588d2719e434942c7842e0b1a2adc67b0ab5155e33d85568abb19ec2ae455f8cf6157a1afc21906bd078e33e81e2a29f19f48a741df8cfa077a0f0c67d03c1162630a8588a4e7114c93941dd83d60772684c2171a1146b610b91aca5bb07d406580bf25b700ac5558173034548c6331867903fa48c20f2c67d03c9028e33e80a28b8b18442e252d988724aca2e2c6690b52058c2e252d7898617d22e2c8490b8945263028673032648548a452d58c0a454448389f6a5a703ac01552d180760262967c12701414b3636c885125971abc3a252c98cd207340b081532589497e33485a902c6497a963d23502a2057c962c0bf00554b0e33d84c10be903ae33e80eaa58301cc24b8504a40713c42fa45898cf2197c2c4868c934f480c4d352bf9496270e4fa89c2a57b275452552a3897645d427289c9939226f290cc6dd0e8d301e1f98179243127ce4e784e2925719cc60389f313de27d451c8a3b1256182c1e880750e3a4a8a342c6730d094aee2ca8093034617c428552b9878e215c43852b78c160f4403a871d0326016c43a52b587b24992959c67702d2074a958d19308c94abe4228890a55b04f42e052ab827a0692499c5cd12654aa645188a10d7d4a9e32588c8936b28e44da47858f1e1e12952c92b14722664233527f8cc249fa951d29703251e163c286bea54319e433088d30d1d25b6518896ca53f241443a4fbd90c221147de529d90c20f9c44a529b878e4a6642b8874a2ef184c8bb45bb8b4a16ea92ac67724a924ce33b846b132a26645278a39126628dc0e992978baa21d294ac7190e3a34aa949c499226d28763ef8a3714722872948c933149e28cc43a521d8c224872947c3bf062a11aa946c49909c523f600789e911f9486e33b921aa2ef21348bb528b82d2063a7d6c4511f594a262d2813d0b794a1e2f881a293ab27d44ea52858e9641624e3ca4f138d4a0e452884511894a0618a8b74a4ff234c91d521d8b524872253c5a9094d1c262d48708a4fb27dc93dc99f08d9287e5108a1ea4f317842f98890911b217c394888ca4ef1c6443a521d90864872934c6b1005545de2d4866722ed23de33b88f6948b49a452248ef887a05a423388ef13a149d64fd8996a4d7182c935520fa49e21c20b2c165241d49ce33e818103820792938c5f10bde0ed2937c8d50662120a936c50f0c993e7e7cf83790dce0dd2935c18f00b621c2934ca471469499e1a883b388460b7c1d8c3b10be60eca932c15924c9478e2228fad914a3eb24abc95723c60c5a932c1790c260692931c6390c76109a930c5a5105a16f292fc84d0b8932de33e8cb6a4bb10b4233525b8c32488292cc13d24af06ec0e6522182f20f64910525583a623bc235525386a20f641bc52518cf2237c918524f8e4e28d2045c08b010200aa926c8d50686122a8dec5a9237926165238984a497169424c85b892eb293c4ba5249946a21c2690c6691a41491e1b881cca48b055c921c1bb2469) (ReplayFast.packedGroup 6 0xe561068211072951ce8e482b2a8e3508c4f645a78e26169aa37c66924ad51b6305818ea55b182c8aa92ad031d51ae31c863b085151a615d82dca8cf146401547098c1e1c22a32c60f0a15518e021938aa59345f49645185a8a2078c0f0817f23093d9e44f88b493c306d407894511ece0782315c6050d09169e2b786550c0a19cc8a4818f005e135426f89d90c56169c293877313c223fc0a45461a28a517e39089e7128d51760da866d03994c2624c865122ea26f4984545b810645f2a2cc6e50d7d515e0e081e0a8ab17842f88508a7934f2434140f5899203d42ac53d1a7a24552a29c6e50a114c4619e944ca5e7194498852c581964b12976c1eb25e5455e9cf84a0837b06f4976417b82f6455aa28c17b229d513e0da81cca89b07ec243544b83f6495aa24c72100f2511e4888a06a88b154c2cf54438f2a231aa20c2bb08454c160bf930481ef03dc0f054378cbe50da621c5fd0c0e310aa1fc447090d50f619a87a4a87703dc0f15439920221d2920c6752481483e416920ea7fb197c9fe52fd8cea12ec97e54378b1e1a42a1ac777113e22da349c6150b221a4a907d20f0b7150ce0db851b0c99277e4ef8a4a9f7705c47dd8682a863215c6c3542f8bc21a3aa14c603285150b63ca82dca85705a47dd92b28097012c8f454298bfa182c62c54278cae16f2276c4fb09da17d2a12c6ff0dfa17d2701d4250ab1317662e86051c0550961828556a84726f42965421841e0882a0fc7930f2a0372a0ec8571715506e0b5818ea8333d844578f64a82f12642dd541590ae35faa09c87128232414332540f90ae36029abc82d26ad503630589dd242621d42ea818ea81712649865409814e0ac2a03c5830d21286e3318a1aa80b111c8b55403857610aaa00c5fd27ff20b432c9356a7fb163434853fb8c2a1a3a9fcc8fb12c54fde260857f0a154fd621f81711472119a9dbc3b106ce0a9a385d3b70d09058625481610e154fce2ae85dd0d154fc642588c2a7df47643be53eda3920ad2226c44d27954fae416887087bb0f749d653e993f624d29f3c01301354f962fd930e801f26b400740b7816e00aa9f1c08900554f864f189a2a40f1d8c90353df8b061ef440853d791aa211424193d7118549be1ea926ea7bb112c93753dba6c6347a9ecc06325a14f5e3fc888ea7ab125432653d3a5c64f464829150a79f0fb424153cd888e120a9e5c6510cc94f262269150a78f1cbc95453c5905a4cb29e1d1a126c54f0616193bf849600aa1d9c3d5076546ae8d5842e908317842ef844510814ef612082a8a777063403982a6a77308b415447398e621ce435f51e38376478a25fc4bf001d4ede4829154876711141a883b309054ed64f082b709414ece1e8871910ed4ec61628428a75f27bc90989eb12ea05ac0c78193027a01cc1bc82ad068e08d41ca53ad8652120a9d5cd25275307ec5bc53a78f8623829d2c44b09054e8e1f48cbea743476c9cfc9ad128d4e7639e888ea7371b842595399948622c29cbc0dd0022041a986c65722ea4c342dc5395913e264a480c901147546ae8d5898aa7271b94257493b927628f29c8ca3b271f460c342538d87de06829c5c0470b854e262608556a70f18bc296538593ba26d497353438eee4d0c293538383ea024c0d05381808e12c29bfc5f30349482e25d920aa61719442fc856f09324c2a988d3110b794df60f280fb81f603fc015537b8cde4a9e9539234a6f31c7494d53778cda4dd68be81cc884b15ec2125373848601c29b8c44d0cc94dbe04881a081d705d407580f115554db62ee85f1034d4dae39b86bea6d3187c1fb81a6a6cf1cfc2ca83410a0e0abc02593658dd247a28cbc375232e0df29b1c44103661a0a96dc17725b517962f2864ca6c31d743d1535f80c60aa29aeca0126b727943d753598c8e23229abd20f0b794d5641385bca6a7011c2595351a57a22c29a7c10122e54d3605780dca69715fc99553498b22198c9a3c6150d19077e0da818108ae077a4b4c9690b794d1629693438c5e22c29a0c04101354cfe0398508a67306ec4529338a67b017c04d533b87e2225299cc8c7118a193436f87610f454a264139288a66f1dc429853358baa21c2999c86306aa16b2998c0b101b94cbe306925ea5fb175c4db84e69f5b06ec7d64a478c1a291a02dd32500b64a624e7c9cf0b7105f60be92fca65b4c9402d91548eeb1dd445852ad904e4ab22aad1810aaa146a94cc3c925314cae2608558a653183c92f488d911a4aa4462532789324c52992c16b0792064a991c4bb0a954c8602084b0a63f185c46c8692947f060c51f531d8c2e2364345531b81f204aa98cd1e90dc21b94464531793d61a1298ac651105a4c4e8a89179a2f216e2988c72713da1a12987c4990b76149c986c9c113a54c1e078810f017e032c983530b8b761c9c984c9ed0cc927ce32b849913e616ea4e4c4e31392149a983d173260b05ec01553038bc245ca2f7c61b0e8217bc284530180e6139297fc0cb22f94bf61a9813aa5f71b94259524fa49e16e2924c5ff105a19642de896b0e4e175492452f98c2e4bde331868ca5eb215c2ff85a5105a19648aa8a33146a276439384d10b7138e671c9144a5e706d491a52f18d924512977c651105a19948bc85bca5db05ec09d4fb19f6217228b0c49922c14bae36d84b292d325a40c652e98482)) (q (ReplayFast.packedGroup 6 0x22b44738ee087a708046798e9907a63b64364821f127a475c1788e4d05d653847594ead80ae08ea1e9cead01be47e417582d907a61d5c7624ead9d5a0b641788e5ca8e70b647a951e585b23c9a756c7710eae0bac17883d29d333b747aa8f2905b21b241ff8f5d043e1d5c7564cf384023a6476e8f2905b20ffc7ae87570d9e33ca756d47312793a6633d86fb129e1fb43e0832105d60bc4352874f0e8a0f4c76d8eb31c9a1b3c02b821f127a475c11b83851d9e221c77043d387a6397472986cf07fe33ce1598223043d0f4e05391f9056a3b144ac86cf2362087a100d4d30c8218fc6798e9904020f4c75691e51d360c8419282ef1d4210a475183ff16a947964a7831305b9253e37d867b0eba1f843e043d39d320f4c22d83231d423a6c4a78ea329de39ea74ed1d10475253e4ab914687a73a64320863f07a63a8c4a78e9b06423a84214898187fe33624a7c7ab0cf619f4189830d061202bc03491e5020d0f4e74c867d29c63a6c1e98ea129da0fec2008459074a3a721e9ce9929c63a5c37a8e9b1d3219e433e8ea129da0b741fd840129be116474e837f0732249474f894f23ae26044b083d3063221a43e188e91d61538e17394e30dea3a5aa76ce990eb20acc8e4896112b62634750867906260b74a6f831908621f0c45688e71d61537e33c84631d3e3ac444387f511d13a9e37a823a9c93029ca5d4201819e534c6798e990c8218fc1008323280a3a8416e8e4919b2036c73d81c907fe53c42388ea29c930c8c1f48e7b01b60724a7842018402534c33c867d29d9080667994d3040253ac753877116d20c8416e4201a9a633cc0c28ea91d320c9474d8e4904023a9a724c7570fa60c6c4b28961121e472415a80030012029c03b94df1c9126264c48962a9e3116c74d8ea106fa1b7ca778ea3090624c44608987131a47244b3914706323ab43e194b2a9df11dc75854eb82ae07dca634201840239ea753d4d31d563a9ca698eab019e53aaa76c2091cf553ae33c867d1cf63ac410483f311ca539e3ca88e89d4f0b6474d8ea11d3e118c06a80cf01b62d5c74d8ea11d3e118c754867b0cf219f41578e7b0412065c04b837d0b361b7c75384b329ce3a92a74c0af020d539e26b8b9ea9cb0f5c9de54e385ce0bbc1768e971d5a39248d1891f2319538602b86f30475537e0848e22a9b7015c8db51e5821639ea679d4d305963a6c1698eab1d4217ac2f6867d057633cc63c91e51d5a0bec17b8ea31d2e117c64883e907723a7c1c28c8aa3cb19f433d8c9d18f23a843a887c929b632bc74b82f305ea3a8c724845f0a8e0c646488ea712c2525440089e51d521bb43d74cf39d363aac750867b19e6368c66c91e51d5a1d443e494db1d2e0bd472485471cf6537c5ce51e59d360bec17b8ea308be363c73d8b9d07d204641534cf39d563a8467994e11d5a0bec17e82f71d46392474b844108be015c8f28236a9c31d443e494e129b63a5aa70c67b05e60bd41208ea31c9211046bc8e7b0a8e2e2ca6fc1211d4d33ce7558ea10cf633cca6f8ead0ea21f24a6d8e9705ea39242a38b691d4e048473d54df8bd617b417d82f71d46110422f8cc919be53761ea83b8a9b71bd43d789e51a81532e33d867916ba2d84a65856d0f2e2d8aa6cc157034d535e320863f0cf217b433e85db085650141b38361034e0822a6ac6410c7e53529e5c5f9279553561a8842aa6e3194c9b854c5a98a3cf2a69c227019e2da2a68c079121e2592a67c9e712a5533602f8106a99719ec33c8b6129932d742b28b5aa98f190431b81cca98b3d741808ec4a973029ca5c8316a98723244578d0487230e447888ee504de3a7a2eac6190d1d0e461c88ef104e63a6a1c8c26b04f23aa21c7c3910baa0e3aa60c3770b7e0dd2a5fc031228952f627a84daa9771d6418d94b9a7f20ad2a5bc0570de646de18d91b704754abe34a869b0ef9485e03c89ad122503de22780f69bbf234495741f18c32080c90b40f783e203da3dcc7b91be215cc2b88dde9b9715cc6e554b58ace15ac6e64dcb8ada15d46e554b38eba1e7a3dcc5730aea374a2abc6110cce210c8df44c78f72131c2ab44b589f21b6c02084b4a96307e49a44a21812628840d187330be247a428254af8c021a1a8e9c6c323a552b60ac86690c26170c2e086e50196034405f84b301264b6c0d147378e6e224aa55c0410db613e425954a98ec61b8c16887a2a94f1c6438b8ce2a91b0d7c1bd544d82b2170a984ca1f13e14a561a1944c9f131b8437288c29eff15bc9844dcf89ae373a7becf7f04de098c13d8f7c9eff3dfc13a825d1f113dfea468f7e997732fc94a8cbb1a9952961be94a3826e0d7aa50c25d043d527e301857328254eb61f493aca93b1f8434f549b8a76167aa4cc6e30465525e10a825300424562a4ac3e9066a120a582c98b2362476a57ccb0d15f215ac582444d8bf21132a49c3c7253d08161029204a923504443a548f811a0214015548d84d2418a94fc6030e324a7c342548b8cba183434754898dfa219aa43cb2f0ae62c9aa42c6030d09520e22781eb090d4fde39f93f6a9031784227914ea8ff194c332547d8ca615cc332547b8b3651e64098553101551de10a8213055551d6024804d0b854b9633491bea5c300bc95981d70c5a06c40d78051135e052424792e4a55b277490992aca457180c2ba92e12455) (q (ReplayFast.packedGroup 6 0x2a36364821f127e258c33d867d0ce233cc546840d815e1032679c67b0cf214ec3f2811d0b3d2a36364821f127e258c18d87d71dae39648fc8ec08ce31d7433d870712da1f02006c2d3000a03341008a8d127e258c006831b151a24f48eb85bf1c82168608c8e90801b19ec33c800d06321f0c546893d23ae16fc7208f5d0fa61f547aa8f4f09fe16822dfc7c30cf61da417b87c105fa1bac37d84070fa639747568ec4880f3b0c7568e5a801b003422d867d0576012c5468463127a38ec70f91d705f2116417d8e5f06fe1daa025cf2905f63c6a006c45b0cf219f422f85990ce238ba002c0cd040219ec33e85bf000a0b4c059800d080e012c18c8cf3020e0be402f8e3108be38ba679c201019a16fc00282d3001a101c025831908b619e433e82bb19e6395c725845f0b3219c63388e889c97012c18c845b1c9a392a72bc45b1c5e117c726c4631c75012e3e4804b1c7d392e75d82f31e3533ce6798a2b1519101e203831b0f9238fa71dc6790cfa387c17984591d7239f41ec82089c3f19e433e8e8b1c6219c47854cf38f560c4c33e82350dea2a2c492830f1cba0dfc3e4845908b60c62546c20b0442087410f8405006a1b243678a8c99a33c9c72986cf151628ac10f4671833a0822203c11d080d012e33d86790f861f243e6804b0b4213fc7a9459988be1184784400d85a616fc00684078636012e3e787c91e990036018821d128a244416985bf001a133406d804b021e0c6c03c87c900a23972025c67b0cf225b42cf400d81b61662002c201019a16fc18994d305ba001449e894523ae472415b8911001a012c36a8039080e19c466884d919e614ec2cc4cf39dae3c843ac918d228e0ad472c8f3900123a9c17f8ec099a3128428e8599063601e43e780091dae2aa63ac82b48b3319ec33c859912db1f0c18d467180e619ec2f486790bb6133428285090a761fdc2cf8121021e01e40288e46880f012c01c86d50ee216fc33884cd1c3e101a338c31b0f9e19c429d80d30cf619f476b8e3b0eb2463415a8e59014a5332338c67b0cf219f43e187cf0b323b5c71d8759231a0ad472c80a5081b0424a6644078096133425184a10b4a195c338896d0eb2463415982b5001202b40558ea706361f3c29689bb132610342038f1b1ca60bfc75d496d9c4e3b6427f8cd08097012c3ac8ed4801b0014023853f0dc212cc266896d1c3e0032002c21d000a087a006c6e1008e14fc2598cf30eb247ec49e89432392248c15a8003001a058c554496d899a387c6798759006225b4111821c9c3f1b243e686ed28be087a4b6c4cd006208744a289471222279c4b686c91b431f346bcc6ed0e4125b64b68cf39db213cc668ced70f9e0c6a4b6c4cd056a002403c404b9daa3c7c8c682b5228e395c0048f371d4e0bfc75f400d808e14fc8fd84b30b62003471384f91db1003615a800d0291001636986c90daa1a6434b86c1005a000c0028031006a012c15a895912da334478f8e731e920dac7808401069d334629f84b3155203a47ab94ab1c852aa670f84f91ce916fe105896512c246c48e48221043a087c0018031006a1b0434b86c90da61b3c54682d3056a012e76a8e671dbe14fc2df804a951b39dc7a949818cf223841f688e6819b260416582011302393449e91c9019a2aa46798a8d23f2334472a82f11e7d334617782ed1cbd2a366688a8c99e73b4c1778edc99a3029c15a875705b25312554ce4d127a47248eb8cf30eb2463415a80091d4e2a3654682ed05ce392a546ce5505d23af24c0c0cd0402534c7748a8d05ba3b344c0893d23ae47245548ef506020c1475a91f91c9d2aa63ac918d056a393c00482ff1d4e3ad2546c0cd1dd208041698ef30d9e087c49e91d705f20bcc17d8e4f1d6a3bd4545c0571d4d278e031802a8f5b11dc74043d39d0211dc77c40cd8c8218fc21c916b07a60b2c066476b80ae08da066c3d304023b9c1698ef30d9e087c49e894323ae26340668eb50f5a0e1477289e307163b8c1b2876b1ded278e33e8441087631e41f48c908f5b249411b86f500ae3bd417e8e4e819b0b4c77986cf043e24f415f89e50166085c105867b0cfa0bdc17a8ef51c9e3d1c066824115521eb464e867b088235e23d6c5471dde1eb42208e8102422e2a3d6c75113ca10e433d86790cfa322c5458a8d08763244a4a83e90902048466887c30f8a1eb42d08ef113c6205439c4cd18cfa32bc3d788010dda3bc2554c6cf043e251c8ec894512223a045ce87510d9e19ec33c8119024238a4777803100a201e43e385470efa15bc6d040cd8cf647940668cd116aa151c74081211ddd033677383fd1dc60d4c554802b019a2da28f2c75104a61bac3808ef10f8a1eba7a3cef31dce18fc31b801d0496090c66c83fd1dc60d7c40f94c31ded0f4e10094d307a63b9c16e8ecd07fe260449e91d72392451c77a82b305621a6c00480a70476393c1818eb49303082c2f485eb0bda176c110821d080a103c01a8ef70a7e03a473443d3840226041e94e9986762382726c20b0442087410f8031006a1b2436986cf28e60b6473b4981864233cc726893d043e1b3c4c091e49cef38fc73b8f5f1e8e16fc25a4e4d8eb2475c8e4918d228e0ad4729800905d23a9c75d4cf3864e0c8c192867b0cf20b6476d86cf0ea2087c4a391d919e61e043bd851d0f8e167c76b4cf38cf2) (ReplayFast.packedGroup 6 0x1ca472d85ed0cfa176c7738ee908b239d41d294f11c9a0da41b38ef7034e39a425a8eed174716dc08c8ba29ceb19f477484590bd617b41db8ee305e63b342008d8e9cb719f472d8ee71dd23b94778845904ce09f41bf8eb51c520bfc1798301074a065c7278ecd1dea3b8ca6a8e689cb719f47a3819728e611641bf949705fe0bcc18083a51e2a39ac13c8f231e063b6473a94d51cb539ae7848e6b1ca23b3c77d94d58266463420094c7a3de0d22a4bd4971d72098c788549784be09e476154739e1609e479d47298c8218fc2f586790bb60aec2158729298e51cc1b494971126539c47282db1cee3722a4bc63f0c820aec215947306ce08c4117872906ae0d6410c800504aa18dc16d81cd018a033c78294d7292e2bcc01586bf0df65432a4bc63f0c7a1ab435b876f00561edc0438746a8bf517c7405473a98e18fc32082bb08560d6410c94d507f6001412a85eb0cf2176c1c882dd29e251cc36b95130e02525c129801100421afc3a7878911ce1d14448884923f63c142078e7b0daa00e48ed893d23920acc766826d1c4d531e31f8641057610ac1b2836106c65424a6355159c4209b473d5513881a544a127c6b1049e00aa934ce9b1c5209d477840c18076018c04c8253018249a2a89c94f2a1a0c2ca88c70104a5542600286792a11541ea83950aaa1f17a42ed87010fee14143a4550b8cf2239477c47298c7e190415d842b000a19e431b872906ca0d841b181cd2a13542478247298c7e190415d842b29aa001412a85eb0cf217b431b85db1b9607247829473034e0da416d840d2a162324448889311ce1fa4394950d04a60c2aa86c06300be0c2aa85c67929ce239471dce3b1e6951ce31f8641057610ac1ac821929aa001412a85eb0cf217b42ed839105ba53c436b8701292e094c01080630d7e069c3c4836b11ce51caa84c3f329ce239477c95079d2a3ac40ce826d1c8933ce1378f228777190431f843922d639041dd859907b210e47828cf28777390421c85eb0bda2bcc1dd83b9076a0854125835301aa4efe062802a877717ac2f69505298e0d8c0af8151018a0eec10a93beaa0b0f647825503857a4efaa80c2bf05b9539e31f86790c6e3a9646294e7119101be31f85eb0bda18dc1dc83b5042a09341aa915911920da4425806f05b9103e2f485eb0bda176c752840f04d63c32a7fcb5129f710f45ce4e418cfa3904a7d94fd8b423242a7dce411acd53e64ac86f500ae474411f54f7a31a2564a7ad1b113e953ce49e91c92319088e8c6822323b553c6a778ee51d36096475a54efa9de3a5c1358eb8a9df097c12b8e9ea9db3af471894eb8e02538e03182529eab1d5c15a4e659cd6097c7324f159eaa09e478a54df91ca3a52a6ec27b1c4500a601491daa9a7388c1328e96a997469c8c654c59d0211f477c54c39dd252d62388e80a8e722443a253ed8eb24fb2a2fce7d04be3a1aa0cc5eb0bda5372764cf1704be3b228f2c8af1de53d763fa8ef89e8f3d747a38e3ca28f38c413d8f3a9ebb09ec13b8f109eaf3d4c75a8e2904b63a6a7a9cf5304ae09847114f539c4a09b474b4f4f8ea21df27a6c54722c53d1e13c827b1c593c1633c867d1e03033c1044edd9d423b9c12b8eba9daf3b5c13e82711d513b5e71e82731c453b5601e809c9da311dc7434ec79d8a22bc7644ec19ea622bc7ab4e77a8323cd2739ce731cee3a5c1378ec29cef098c12b8ea89ce73a6c778825d1d69399e31f86372885397e77787fb1df1397609388109cb353ac04c495b92b626342174e5788e211cc74a4e4d8c6e176c1b383690b8116662cc8ee708ba3b92725c45d1d0d390633e8e411ac210f46454e418cfa10ec21f8c8c9c773c642318ef89c3f19e446088e69c3b19e433e81570411372e7448e8108c63a1a679ce891d02117c7454cf180421afa546cf291dea118c78a467199b2337c33e843d18f116fe0298ea68b4311046c7440791262392100c45905ce0eda066c3851249003649f89630635001e05382b4800b534c10080cd000a001c018821d127a475c8e4893f12c600341698406847b014c11e40d38c7e19e431b80d2880f18fc33c8637062e0c6c22d87c30b7e3d8c069c8e711d22114464400d80e60c4c10582dd001a1684338894f0556034c3ae894f0cf619e418d87c30f821bac20389fd0fae3b0429d8e7d0242167a069c94f00e619ec2f486790bb60c6c3e18a8d01a6042c087850b1d1a372ca5a8cf0951b532c33e867b015e041c027875d0cf21f04375823b1d8214eca2246718cfa3ca47638053046e08ec1bf869b05660fec1ff8f3f08b2116c18b45a18b420c0c17f83171e52117c79f45a18cfa19c47948e5f12060c5c1fd840107fe116c7828f3f074a1162006ced11dba253c76c89fd1d660c04769845f062d001e00280cd06260804a69800d05ba001c76e8f291c8216842068e5f23f23b1c01d867b0cf219f45468f550d92087c49e893f2392258c48183fb08020ffc7828f3f074a116422d83190f861f5ca4d8f4e951b018c148809d09fe532c7a7440d8cf619f420640078cf619f44a780071db238f4546840d1cb52a364a78f2323f23b0c18086711e7625841ff91c91205001e364821f127a24fc8e48963151a389c71780071c3a47e44818e2507fe0c0471840078cf233cc3e187d7000e14ec087944499e70c6422f83051c61))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0421b806304a6112c240803b131b046472c47298fea1a7a21bc4370e523a6c1388e288e5309dc1358e22886f3b9474f826d1c5901be16d806e863b13fc04e406f800a01bc56e83bb08b60c741b484371de63b8c39487570802256e4ad82b2886f0c741b485ed0c820dcc09d800500de08c41178213086e26347318ed115d23bec380824f0e0e3d1c40680c929793bee2488231045e084c35f883f01b647a2768c491000a095433c8ed10036032412991e90e0221344708f1904f23d6a768c255049e00ac3a280631e8d398e4c68491086e0c741b485ed0c820dcc09d822f04260af417982f71e0a00aa4c6c0050776084c118806f063a0dcc1b485ed0c8204ec21b898d0bb618dc2e1822f04aa19ec2f486791cc6018c08c8253013a1abc380824f0a062144064859f11aa399a731c005046210dc2ed82550bd23d1c38087450e9214144008f1904ee39124c6c2550bd217b42ed848b034a03047a387010e8a1d244008504886f001411883d3292e0954167840d06161bec3a287e9086d0f4e1e9825f04c238b21e9ceb904ee389218ec005077608c40378e630c7e18dc4648add07a60c7477d8d87131a3b44002863f0c6e232478c898d878e386a18ec255063a1d14a4b94e31e8d0c7612a831d04a6259ea2f8477086d0c7656e845b1db211dc18e44379e32097c765431d9cee1f0c21b898d12ce0c7276cce8728be09dc0318e209cc718fc31b88c915ba1904a0286790906238476c8e631e123b6c7748f0b28e6097c3f48f051d793c2678491e51ded3c2676480631e0a1fa47a34ec99d923b1c457825f1e253c160348edf859e0c3276cc7c30dd61eec76c8edf1db63bee77d88af1e2609e412f8ec10e023b1277dcf171d9209e43808ec09db73b6c6da4edf9e1651cc12f87011d793b6e33e8d87088232d276ccef71de63bd445786cb1d9f1d443bd8e91a6b6282a731c25504a6398ca4b8ee51d6a099c7784e638fd20b3c1844add84aa3b9c784827904ee097c7918e2f29d63aea037c231042618fc32083bb280a116c00285eb0cf217b431b844b28320ed4241824d06aa0da456e82cf00de232473188e11e1209e413b8f231c5e1fa4735c40d061901be1dd822f0462112ca0c824b0bd617b41da835506d2120c167845b15ba09342408213000a19e4735806f0d7e1e244704e6b84aa19ec33e80270d6e124473587450f823d1c1868111020d39ae12a85e90bb61fec3fa87e31e8e140c18681110139398e31f86790c6e23244708ae90d7e2c6c5d18e5b07fe2b9272dcedf115e3b6a5d1cf41115e3cf2574c63f0c7a1edc3b74add9dce3ba477b864f0e530b3c766464f87fe0b6c77988af081f193c4fc43bb800a19f41dd872915ba2ba42078ee908b20dfc5d18e6b1cb63c141b4837305e60c047314e5b9cd619f422c8255072253c436c824d05e61d147ae82dc97471ca433e83bb081e3ba422c8ae9000a3bec1c894f1074a0ddc4408ef8881f2ba439483bb000a2e8c2078efb1cb5103e786800507761ca45748ba315ba0954748839129e2093417982ff074a0b741ba83770d3e1e5c074840f1d9e39ea748cf0d000a0eec3948ae917460dfc56e8f0505e60c041d28e6306e63b62731ce891cc63a0c73f8e91026610043ac94c705653c361dd8add1d152e8e33e8459174651ca77dcadd15d2372c1dd8f051df63a2a782cadd15d2517c0024efb8462084c31f85eb0bb6093417983011df622449998af30c7e18f433c86bf0ede1e248ac88e69df7084c31f863d15e620e416d876e9cb72ba439483bb000a0e44a788ba31cb60bcc17f83a505ba0ddc36f888110923ac41ba804323f6103c767c26b0daa00e47848ecf1ca23bec2008a269cb73c2c1358ea295d32b7439483bb15d2396c76cd4e71ceb19e4a6f4e5b8cfa0f6c73a4ae995d21ca41dd80050cfa0dbc72d83db1106116479d826f1d45396e1b78add15d21ca41dd80050cfa396c1ec8e7588b23a2a72dc25507f2396c1ce8e8a9cb739f412b8e7a95d33a0456ec729077619f456e8ae91cb63ba2735d4e72a152ba656e87290776001412a863f0bd619f457482151e0a0f641f9819d08b2451c718870104da094c751802100d208c41b0836f0e8a16b435f82bf0f6e0c32574cadd0e520eec33e8ae91cb7541422c4ae9800a3af41308e31033a3c1256ecf050e520eec00282550c82396c5d18ae91c7639d40cb817d1d7e39ac1e6840d1db20854126824b15ba118c1358f1b1d420e94117823106f24efc44087490126299a56ec00507761ca472d8ba315d239d40cb8e3b1d7e39ac2068ed9049608541e6864102fa3b9c77483a505e60dd41bc8ee31d9a08bc440840115ba4efa76cc0051db253c2735c00507761ca472d8ae91c763afc5d18e75032e3c2c73594f1081a3b66167830a9d7f253c3f480d29cd70dfc1d282ff05e60c047358a8c9ceb17b42ed94d89ccb17a42f6824b01e601c25d1c2550cfa11645d18ee895d300141dd87291cb6095433e8e7515d211645d1cf0b04be09dca764ae9800a17ac2f68e6504320d4c5d18f0b077209ac13b824b1d4638c41178e4d06d20d9c9df84b515d23d0473885b71e6d39962f685db29b217b42f583b704960854320819706ea05f41178af3277d2e8e00285ed0bb60e94a778e4d06d20d9c76481a71cca12d45d18f0d04be3afa73ac0050776) (ReplayFast.packedGroup 6 0xeee488894487031ab43d1421b9d46117474f41978c7e18dc46480c18bd619e42ed88e511ce200c449406f8cf21ff44734005800a0c9c19180c1000a01bc17782e105da0c8c1928e951c3a0b5416c8f611dc239847b18eb129ee39e2037c06f1e8600141918327018101be0028323064e01bc060c2d901a501be2f685eb00de001419180c11c820ee410a824b076a0d4c06a80c500562bcc076cf1908ba3cd2060c6410c7e45aa037c0c100de3a52060c06f000a0c8c19386410cf223a44c083db22da3904745406f800a0c8c19383250c8218fc33c867d04120b2c16c83d90852034c7208f42800b00141dd806f0182065c1b780ed2a2a11f4722826d1d61065e06083bb00de0fb41ea863f0c82501422d8005032e0e047738ef704360f4c4c68ee905a2193c76643d380de0eec1c094b4843738a412a8e9b24d2096c75a94b51dce263410d8ef88703065c06083bb00de0f5431f8641280a116c002838107a6084c117823106c20db4167876f04f610c41308eb71d763acc76284011d8e103a218c5eb0c7e16b41dd806f07da0f54002825508623c8c38082530e8a008457486be886317ac31f85ad032e0eec03783d5000a09542188e771d8226043808ae919e2094a218c5ed0c8204ec0cb83bb00de0fb41ea863f280a001412a8edb0f2e1b2c2188f4108e63d92365cf3d08e63d82218c6cb08611e5e31f86410776501403783d51db63b4c2388e7e8863116c3cb843108023a0c2388efe8f2f1d5c4c3898f239247644fc82b522ca100405287c31e06093c3a2476f9c5e390c7138e3f1c5622bc200840e87a73d4c16e82f307a609b47178e311c86396471f43d39d4220c4751438181820eec03783ed07aa001412a863f0bd618dc2ed82db1ea6085415e87010dae094c3a280110042543c3c487970d7e47a42d683630b810af615e8e3d04da3aa215ec26f29b9065e03783bb0c6e18fc462847d08e6232406083ed000a0954740819704360af413d8e20857b030400287ad04da38f210dc7010e51065e03783bb0c6e18fc4628473119203040028f5304360f4c3d6826304f63892060c0c101db0eeca62806e818303041dd806f07aa001412a80ed29d6065c3b78e7707020af41e9476f832e22b40028255077601bc1ea80ed08e61dbc4c04197800a09541dd806f07aa03b4a758197018218fc31b896708e611f451488c907a639ea514c3bb00de0f5431f8641280a3b6c7454967877601bc1ea80c10c7e1904a028637118a3b6c74a84711e8503b6076806f1cae0eea15ec4711d2903b60cb80c1077601bc1f583d5000a095432085ed0f5a098c15e89671d4603b475e42bd877601bc1f583d5000a095432085ed1d423aec076c213045e0d841b680630276094c07682bd049d259e0cb80c1077601bc1ea863f0c8250140028255081a20c4183830d00c6256e3838252906318fc31b82cf05a63abc4648e591d5503b6031825301321c1c12780ed06191eb61dd806f07aa18fc32094051d523c8c79d82db0c7e18dc76088c91db5065e00283bb00de0f5410d838b08fa0e02060c3bb00de0f54002825506de03047738edd1d4253ac67940c1818201bc1b783bb07aa00141c081968717095473d825704de39f4a758e8e818301bc1b885ed0c820d9409d836f07760fac1ea800504aa11cc1c5876f1ce60854060476fa9d61fa4206830e871701bc1dd847306e217b4320836502760dbc1f583d5000a09544c0884b11820b7410b840d018239cc8ea830e87030954758825704de3b2ca758f5a832f01bc1b8864106ca0dbc1dd83d50c7e501422d80051dc639a4a61825507fa065ca758eb5071635820cbce9b006a3bc4364890923b501be31f86410776501400282550bd617b42ed806f032e084c117876f112622541b48373027620c47738ee51de23b8c133827d1d6a38a43d683b51dd20ff41c08d60906317b4320813b0bb617ac44a8255292e3d1c03187ad076a094c383824f057a39aa3d6c5ed089611dc4a480c08edf065c10983bb0bd6176c037800504aa18fc31e895b08961eb438082f30602094c010883105b61dbc41c889108ee3b62418c7ad000a09541dd895b08961c04129802105fe0c041798add032e08c4109806f1d9a3bd4727918d12b228a416d88690c7e18f4779876f10721afc77b8815115e1b2c41847ad92ce0eec4ad87ad1df2259e00283bb12ce256a6efc67b0c7a19e431b85610a46150c6f48df10ad2374a4adc197077617ac2ed806f1bbe18fc3209405000a17b4241888112b60ee456e83d3131a3b2476d8f0b04be3af24c6cee91dee396477943d385a2253c184426587a63b9471482651d69256e1dd806f090622040cb8231042617ac2ed8ddf0c7e1904a02845b000a0954380898d1c9a2b74129801d004201a473183670b5a1afc3a782bf061a253c7688edb1cb60ffc4ad4ed19dd23c2c13b8e309cc70eec037848311b6065c31f8641280a19ec1bc835f0d6a1f0476f4e59915e3b6a726c98d000a095403783bb0906236c0cb82310e021d1c240822f042617ac2f6824b076a0d4c72685e90bb63964282849123d203240154e598cf619e409080db0b3d263600282550776065c240822f00c626320cbc06f0776001412a839129e210dc380806304a6112c241848111020df40cb803d03f60262037c3bb000a0954037839129e2)) (q (ReplayFast.packedGroup 6 0x3a5c75482691c4533c66788e2504ba38f2678c25b04ea3b0a394c0c30332190431f838b85ce0b7c21442bd82364f62100c0630131030e0028cbf040233c415e872907b60fcc0cc86370bb6263c1b1836506ae17040618cf3110e3be2061c2150bd2176c01d86cb00c6027c04c8253023a1a8c1278503018647a215ec72907b60fcc1008cf108b619e433e838b1d6239ec443820902320af21c5c26d1c6600ec031809902320e2a719ccf3110e3912394c20119e239e40cc845b131e0d941a883f90e5206741c58e808e53116c31f863719e61c0439488c52a0d1ca631f86790c6e239439488c899e70af4934498f8c8218fc4c74cf18332190431f8361131f109c44bc2f308550e6627084d71c6508060028201007601147ab8cbe8403001473c8201073239e41f9819908b60014320863f0bd219e42f6867d0c6e221c739821306c20db41198427085604ec35486e301660bec17c802b01a62034038811d041207323cbca3908d50e660028cbf03320fec22d86410c7e18f433c8637073223a447288ad112e39cc76e87f5100210d4464898f06e20d9442691d908561e5c0598f53096a150c06e81192485225e1b0836d06de395a3cbc7c31ce63a6c75f87f51dea3bcc3a888968733001465f82019d963be412b826104c63ac4722876f1eb5066622d80050c8219e433e819908b208041ce83d707320f6c1ec879719e608240858119066602fc73281c9019605f472c8e510cf2239472b836f19e1396610b82c70d6e00aa678c00506163afc6784e57800a18fc31b88c906f61e3c1194cf38f2e19f422d819908b208041ed83d7073a0014320863f0cf218dc74a88e51cae0734923836d19e6232272bc45b0cfa066422c820107b619e474a88e50f2e190431f86370ffa491c46447978cfa116c0cc845904020f641ed867911d21e5c72b811f1d29395e002867d08b6066422c820107ae0f6433c83db11d21e5c1ce8e950232394677c8ecb1c8a098465f479788b619e433e82091d29080633e845b0332116433c820104aa0904728879705da0cac1968e551d2a034c4738265052e391e7238e7d1cfe47e473d4e5584aa116c33c85ed0cfa176c70e8209034e0a541be8e1f1d96398477091f91d61387e70f80d28f2f39442f685eb0cfa116c0cc8459040209041db86790bb638ec6e58e551c3a08240d3840d06163afc3cb94e5080f0da42034e559b9638ec728867d08b6066422c82010482042c08c830b1d7e0ab2728c67d08b6066422c85ed0bd6080412083b706a6086400285e901660b8417c82c71b961adc718811900e20a9c720c045005538c622d86790bda19f42ed8e1d0412523c0d34201800a080465f4e2d9dde3c842318f0e9c4f001470e8f9e8f2f17ac33c85db0fc61e5a6a1c1c906f91eb640180d284cb17ac33c85db0ffa23043d6420188b60664002863f0bd618dc2ed82651b9608041738d430436011411983690dc623244498e589a87066422d82651b96080421c8005239e39425d1ce5702363ae474f825b1c59099633e845b033211640028ba31c7609941d28391239e0dd421b81191c390e461c8804504661b8c373840684cb38ec33e845b0332116400285eb0bda0edca788265008a1dbc11983690dc6101a5d1c67d08b6066400286790bda176c10082e7023e082470e8345034e263601d898d0ff2526410d498d88b600143388ba30ede26325d1cf191d96099c7ad46719006065c1b4821b843619c475482591d8519c613382731d2d086e75c8f1104ba3a7a0ccc0050ce239040cc8e27081e03b412a845b000a17b42ed8f0b1d1639d408f8e1d068a069c40187fd0076101c79d827304361b9c11941999c8219c412a845b000a39547458e75033a06647188e7117463a8c13682751dd23cec08f845b068a200c7a14ba3800a18fc31b85db008a46d41b78233237e3cdc7a086e30b6e23245d18d429ceb095433c867d0412032c08c811f1c623ba48a3826d1d461b741194e6b808a526272ac0051c4d39060028e271e3519c622d85eb0bda395478d8e410ce239d49744e559caa39ac725ce4b1d1539ae72a845b1cea3a2a72ac45b000a19e433e8e6b1cea39e41f883ef041202fc085811f024239547748f4311d21f0c7418ed30636029c4b094bb23923cfc15a87e30eae3cf2741cd09058e1da4187828f101939e60028cbe9ceb39041eb86709cd7116c2f586790bda19f42ed840f023e082470e8185034e39ac720867105120ee2735c40f000a17ac2f68cbf05120a8c1dc8f3b052a39c4751837d06ea00d440f835f0d9204b48a28599a386050a207c599081d398e36086d50da61b3c7a48f5f008e47ea72dc3bb2289396622d8e749caf53c408d94d304e209647124e518cfa3a2c73d8e8708b209641d28e7c9c9b49f48a84e43887a30ea71fc071005538ae7288e5308c6393a713c67d190237c621e8d1e9bd31d641594cf38fea33c67398cbe95bb19e433e819d024a0822514cf4308be3cd24c6cf191d620964765498183664aca4b3c67911ca1cf447348318c0e3dfa3b7c6dd0edd1eb644988e88f2f23a470f88928edf0a743b744078c7e17ac33c86370bb62324203476f807e08ca365c29129d5193e170842a840317ac2f6867d04010f4e76b83d31d3d10c63d889e51401103e7748f0b08c63c6a076c0ed1e850f4e71682751e21) (q (ReplayFast.packedGroup 6 0x1444a3893ca8e5f124424980930c3a1412396c61d14411ca63ca88c28e1b3df47cb906f04b6423a338c297239d193e0d9844d889a074a10dc21b085518fe1138335055d18f60598a188a330f3ca3640ef81de14642ac46378b0a07f434845eb8cb24d442de44378afe3e1220bc3690845103e32e85c2881b1cbc9b544078df61d9435f43d39166189c45c43918cc617521c5c60325dd099631386332435091612094188437111c6844199803603720cbc0470dc247ea076c7bb0f6e1afa069c241076d030e120845881832e742208b8a80df19ec33c949a8097012c0028d248097116c02580c31b963a5403780d30096030c0cc80ed00de095474a8dcb08b6065c060826505160b841768e468333392c74440ed80de012c0618e951b96116c14b80ed032e099406040ed80de012c0618dcb1d2a116c069c32d1c3d01be02580c31d2a372c0cc845b000a39e4037819723c2116c02580c31b963a5400281991cf201bc3d681970bda176c1e9821b057a06941b5864e80df190431f87fd00de0d1413291cf07162e8a061c199048a012c22d80050cf217b433e85db018638ec20780d3080e0e441048e1d1c4e069c1a88417081a0c2c36580ec8723001406981190186012c71d845b197e10dc8e78390880f034c02580c31c76116c0028ebf01db0e4465f40d38096030c2078e3b08b6034c08c81211c5a03b45468ebf07330c0415640d381a60e640028a5681a7034c02580c3081e38ec0cc845b0cf6190431f86790bda19f42ed80b3085602fc1048e1d018e069c04b859b1c5a03b454683011d7e1f8c20382a8873317ac0cc8245073204640858aaf1c6917ae0cc86410bda0d5c0e4813a87330664122804b08b638745148e30848b190431f822b8432085c21540ed8096030c207822b01da0bcc17c82ad1c5604642a3839881db034c06187ab0ac208ac406804b0332190431f842b04320d640768027015e38ac1858547048a1e1402580c31c76116c2f586790bb623944498369055e04641ccc67b179d03b60cc863f0c8210ac1ab82190096030c0768e310232042c1578aaf1c8103b633d867d004203b4085810681db19ec076422b8ac2034c02580c31c76066422d80050cf6190431f863d0c6e259c3fa87350e5a232441e822b08562ba410c86bf004e0064248854301ba042c076422b88b6012c0618e3b12ce18fc31b80d30fea232441e872d0e6a103c0cc867b042e0b1417c86bf01db38ac2a38b0881a7012c061840f1c76066422d863f0bd619e42ed8e1f11d2034c39b88930e5e1d044a78a8d01da04840858e2b1c5a08ac1cc8217082e1d8c2d686be8733116c02580c31c76387c2ed85eb0cf223a444980d3129e03b4085830b050a350a115c67b0cf2151c57c8b070aea2bd2076c45b0096030c71d8e1f0bb617ac33c88e9112617b433e82091c3a4da414e837c8187012c22d86790bda19f42ed811f041238740d3840d01860a54144837d065a387c07682e11ca9030e01d804b0332116c00286410c7e0d14327821906b2030c3fe87f11006201c0cb822b08520b9c3388cbe845718f42f485eb0c6e02cc16f82c501ba1c342a1849128b1030e0028cbf000a116c02580ed05ce0664327898d0689012e06183ef07e2066422d86410c7e19e433e86370096082492381cd1d2a010c1b188e911ca10ac46480b3283d012e0cc8729018609541fd839900963a5408c8121021608ac77c8e451d623d447308031043a24f449f91c912c6240c18d8ee10f9e0bec7b1422b818606640258e950232042c55781c9145204841cc80cb017e03441eb845b000a17a433e85db042608b41b7829b005648f428586b709221e9c7a58f511cee377c7b0404b81a2030c1f8845b0cf2176c47288ad24be2624025836106da0dbc14d829904563bf47378f2d1e4638bc78f8819026616dc36280331459012e4c485db08b6030c1f8867911ca497c47487c30196034412a8ea100961f8c3fa88c10ff61e3c7948f231cc63c848f486ed1e3e135c01c9460809726240cc8ea108b6030c1f8867911ca0e6421c82550c8218fc31b88c906ca491c4c7842b02163aec668804a9313176c22d80c307e219e4472925f115a23a406580d103321ca41fd863f0c6e262456e88c91de60dbc1b884351d3639a4a7a898a95bb1f0c12a87e30fea23043c78e5f1dea3bc477b91e90dda1b1477684d70e42280450191d7127e2b7474d8cf18072451256ec28105323ad471489fd841a27f24c4c45b01860fc433c88e5115a23a43e1819904aa0fec18d898908692abe2f485ed26e528a632085ed06ae04ea1ccc0cb017e03440cc872901860fc422d80050c8218fc2f486790c6e176c213821906c60d941ab81cd023204840858a2911d2239446487e30fea1e3c187850b0966090c0158cf115ba117c79d8f3907322aba56ec5e90bb6142c33d8f231ca63c8456e8f2899e317a42ed850b0cf63bd47778e4f1de22b762a3839915e928a622d863f0c6e2314514950a8e53030c1f7825508b619e433e82a1053e0a1c1498729041239f473d8e211d1e083401886c91c491ca619580c38e52030c0cc845b000a33cc08f8add068a388c6788cbe9c4b27f451591448c9f190431f864e9c47190431f83610c9d33ce0cc80c30c8218fc31b81cd06c6193e327842699e333c44018ecb1d62096c7224cf199e2) (ReplayFast.packedGroup 6 0x156c2af84c10b453c265ea80cf1a8d3bee19184828b4f3bec2d34f0584824eda781c65b0c061a142d28e1f105a343a77dcbe11dd30f5477f4d3f9dd21702687c9ed13f627ac33b865b0366227c4c98adb8a4222c22d3c3df17c207ec32d86030d0a27bc90989dd13da26f44f591a11a1e215c0b893631a7e16c43348e5518722b6c56c91551c3a0f2495688291056183c2d38d949a7f343c0678c1327a634fa687c0cf1a1d3bce1e4928a9dd3183c7d843df87be3862731c4db0b910f7e1ef8ef29c0339a496e46b18c3a024c73486b1034537760dc81b702ae02040458b0d97922c2e1098374950f15bc5da43df950e07dc1ef926502f214740ab923724423a7c0d081b70372187474793811cbe2c2c5868e011bba022c774921e9cbf398c2d14b0b9bca381c2b7921e950f2c2c5434a898c26397a543ca89150e07dc0ab923707d606840db81b901162d2a585cefb16162c340fb8157246e0fac0d081b70372022c5ea4efb8ca6180c34289eb234207dc33789a11df53bfe2258efe9de73bcc6574efd8cde52a446488a301660b3c1634ef398ce3c0c0b4866f1dfa383c6c18ef5079227bc9098ef328d93c0e8f18c671c1e3bd44f591a107aa36c44c084391dfe2f82116c22d29c93bfe0fd8ab29dfb383c77a89eb23423bee6d893631b053be63378163109a3ec277bc1fb17c13bd6329862a9de704f4a258be09de34a2c777d2150c553bb619780dc9dd315bc5ea4ee781aa4dd24cdca1f13353b964168e7c9dc7317c6258c0109320cac817846320113b8638b871916b13b7e21f843d1ac139067208c8c9dbb10b44774edb904e20b47238c249db349d42344933836610f44998ed09daf4a0465f4ed383762294a014191844e05ac42b89dd12f206448aa8393027a209c1a3837a9da306cc21e92549d9b44ec7f185b722693b0e76190249d8f3b1c81946278c4e4e1a765c6150afa1304281850b00824f8a764d0bd0d1242e2763d1210d124442762c43d02d226040d5869c9d8743ec34490f29d8311448f34b078cc618345834a238a621f7c4e18a229d7f090419082271d6613fca724a45948a22c275ec217016600aa75dc5830f7a1a342ee855c9d734374852840121953ade42b8d669cc3055c7304eb5837645aa759c3d7044e0a9a758ceb1215a434420090fe9d633ac485383fd21413ac620483ff219916be01185af286539ee2fe8e7a9d5f1d9430992fb1cbd3aae2f092da8ffb03cc12587fc9d530d5c751c17302753a862ec85e703493a7e2ef937e9d37093c12946b18d62187404980cb25ba1aac35991e90e8a51522c3c3330b0e4c6a74bc4990e3a44da74acfab225a09d48404e8f843208541db49038cde240a745c5dd250d1ff626280708d63024c35887fc9c8310f47204e898a16141436d91e89d0f017c01d809c9d07055c3b286690c26397c372938b09653a060dc81b702ae0fbc0d0803b1ce5296e52d8b7301aa45f25e4c1b704320d7c35d917c939f18743b2815909ea068a43bc5730ace2f22437c5a50cae276a350c9cf09c51a060ae8e7480ff1a04350407d80fa000403f45cb90de172c43b4e7f8f7a4e2273ec6570bfa1c5c24c8e7ba49e21da73cc1b3272939de0bc809107c606a22f5c5fd0bd539d61f7936e9ce703741138e7186fa0dd440f835e904b03f44124e6f862a32fa734c177010e068a732c2c305760372731c157023a0682730c0972719397e0ac91ba9cb34cdc9bd41e383c2078c31d942e9caf48d40a88e369cab19a40dd8e5382c60732728c6150afa1a32727c65b0932483a723c6631c8d392e3318827105a2f4c723c60d02c61702722ce45173905fe32b9416826b05fc09a802a832305ac42b860b13ba484c4bc8e1d03220e5c3878073046a089c1554e4588762e2a5fbc7190e2e2fda720c43b191538f60fa94ac9c77098ca5b4e3590ae524a719c65b286938c6305932c9c5f048498340eb83d203aa716c601264d38ae30593b280b7182c02d49f38bf627ca714c601257528de3708a3690e7182c439463f87d218fa122c44b0489093e10a824e9c4f1b648ea4e2584da52fa711c6c929413176a148c5c9c430fb49eb4e1f8bf24c5270ec60b2531377e30593248c6f198c31b42bd85120af2621c6fb293921063058c4284430f54420420b841608826a1d1a1256533463318cd0881f1834207439183f20e42102c619040903c60f480f099e715742ad84c928cd23ce0da81e70399173e2d488f28aab468433b889f13a206cc2e789928173193405c855499a307f48c8495583ce25525d1c37d06ea207c428487390ae0f244394b09892219a4583c1630b852be6216943495eb477422e845f200503de0da80f695d3235ca454add91a22aee42288c295670cbc2404aaf819e2afa546c447090128a65148aba8e5f1c6489f46b18d621aa43a4872f0e89295e32d934494532acc3bb8ab894430fac2404a1982ae06fa3b2c6690ec927fe306865d237d263e24a84930b0a03e42ac498da1e2430412f909c931312443b248ab915619322f5c82d0bd5259e3378163109a4a9a4a7c2950465240e32581cc9173192c46348b38ca6527a397c5950e5d1c367be870d13fe41a41368f8e8ffb1244249861d0a111ede19193a48f5b192c31c81fb0399106e20d864c8f0b19bc24a85ab0376229432647658c26513239bc6530aca)))) (q (q (ReplayFast.packedGroup 6 0x2b6c69e450b8a3a142a54ec3eb1e05147e747808a8a170fac9c18e82835701540d5448f898a142a0d5cf3d16a104ae039812a80ab015409e83df0a3e06ac54e8e63091e2cd409e8a9d192631b2247c0550a3e06ac09e8a9d091d398e09e8a9d166a058c09e8a9d10ae04f428e8c5f2616500462583bd078e300404a9366953b05c477a83c9242a51b20d5cc6307be015428f8a9d02e2215c09e83c903563d7470a41ab8a3e015409e83c902e236bc9b181ab28d92a766318857027a0f24a0081631c09147e02a83df1cc62a7428f8c2e99272354649451f87be01547318a9d1e52147a522ca4510e13ca679483de9e6f02cc06e4f2987aa11145428b348a3f2a7428f83d527ba31b228fca9d027a058c30186530cee30ec62f81b3113e16941c592610bd6147c4d58634953b180c329813d1dea27b43938f37153a3d7c0b18d871afe4d547944f5f8c0604f477a89ef24264a2c1e883bd088a05440af835123c6108c1d891eb042e2a949e04a9d9e6e180c09e8ef513da1c9c32992611ec23bd44f687270c06194c09e926113de484c94583d1077a11140b1815102be0d4421183b123d6085c54e93c09e6f180c09e8ef513de484c94589eb23423d7c7b18f3708723d964c08d609e6f361c46a8f369ec73bd4301813d13de484c94583bd0662112c241848111aa07ec5f34f5f8c0604f477a89ed0e4e194c9308f5f1ec3058c6bf4f5f9dea27b439386030ca604f4930816913de484c0c6807325160f441de89eb2342058c67c8da9067e260421c8f049cc7318c02a8e6307bd3d7693588271e51398e7318bdb1b02385479fc44b11aa4a52731cbdb027a182c32d81631e060ef41ea940f1cc53c0e77f8d809cc74d5c6bd405580aa2c7264dc669192b46f47314c93888e4a525a3c6df10a12d061e4885713ba25e48aa8393104e0d1c1bc4b1d9a96033c5ed4b0988e240da542c34303f61202541c19309c240823d6c2bb06111ca639485b88aff1c7432b84991cf512fe081802a80ab2c241ef8055097e2fc430187ad068607ec0658b410afe51fc2b0856f0aca2a0c5428c95163a324a2bfc7ad0afe2d060fd80cf0c0614745a0947f0ade31f25a0c37f13de27748aa92e3104e3294334946f0b92073426d9353036e0dec353835e8f5b180c3d6947f0ade2d023d6c9ef13ba45544138e1d0e1e0f2442b86031e062d0438e8b36897f12fc7ad87ac963b235491a917d090e19242648e028f5b12fc59a44d58cd2172225fc17110ae180c3398ef5079227ac4f791a113ba484c9b18e1d22aa064c38788271e0612fc0fd8f3f09aa1c2ca378d97256e3362385cddb256e33e225fcef513de27748aa8e1d13d646849b18b9d104e0f240b8860313de484c0c988570ce63ca425f84d58b4a20b44d784d51bcd12fe387851d17a619a47d885c928de11f49a984790dc2204c40587bd0b35015658483df00aa2c7479e84be8aff27bc4ee9155104e1eb465a44bf82d60f243018653097e1c2c70e91550e1e209c8de8b4f11aa230c3b881970d0a27b44f789bd2426377ca3680730a0e15842bf85310a5a16dc2888c9a8e17194c9c844bf8c06194c3858827105a46f45a3405580aa12fa3d6c8d50cde1eb4462405580aa3d6e0678c18897f015459a448f8c06194c98b91a126c630ea02ac171099a215c30186530ce63bd41e489eb13da27bc4ba89bd13ba484c1ca8e1d22aa377c945870f104e01cc01791bd1eb60d0c0fd85951eba141c3168631035e06c424b852913b2159424786f100aa12fa7adc82713d646849b18bd3105a2e747948be69e070cfc1f493ae9dd33d6c1574c7b83f6493258ecb1d019e2fa2584cb0918f62c245a84c7b819e3ba463d4b0987be3c0c3348b09068607ec06781cd035a3d847af86531dea27ac8d092b3087212041ea83e9199224ac6b74f618cd207ec0e681ad019e0d0c30185951eba3d7e7748c029ebb05a477a89eb13de468490992b303a210e406f848102560ef48e54b0987be3c0c5848b8b166a112c28e866907aa3ec441f884f1e923bd44f591a10ca60cc40b48a6f177629ac5ce892b03662da40e880df048203b418747898f121afa7add35f01352c2678181610c1e46f4584884f107e2e2c59a86530c061a144f591a11eae14747a4816914d62e740d9898103a210e406f8b79066203b47a54f57836e05f279ec0cf19011ca641387289e073cf41ea8eff07aa3c0c2258f53866212027a8c44b09013c0e7818bd29e970c3ca81830c9e930f542228f4307aa11147a04f039e062d427a3c22729c93c0e19883d527563c0c9d288d517cd3c0e781844b07aa2e747a1c35108460b3c1ba4f4186a2108c1ba80b3008a037279fc1fb0686235491a8487035a4b6279ecb8b1e77033c6894f398662121a79bc3bd07a2120c19f8cc89e5b089c9d54f2991aa483273fc57f1cfd3c8e0678d249e3f011411380dc87bf0f7c78f8dc69e43058c33481eb289d3c7e07b8be0826b06d48a781e1015e04d2787d3bf1a49169e99481970a0d0f7e6e383df1e1e169a78dc61d24413c660fb815724653c5e2608e889e2b00ec24083b902363c4e1448f1180c60272787c15703ee0fac0d088ad10d22384245811b17c13c260ab8f0895b727ec393865b0bfa20b42dc8adb10dd3c362b7849922f21992784c6131d063484734917c8b4f32bc2d38f089e17) (ReplayFast.packedGroup 6 0x198c0ff81cd037206dc92b886917f20374008804500760dec1af86a70d5e1d14129905d08f211ec3868e6297f30f541f483bd0cc607fc92b886919a21d2c23c872f905a351223cc72f17f10e9e02f809880cb07fc3bb837d008a14744568c2312120de433181cd0c8a3bfc06782d5044e120482d882d165619e4812847907a2028404c8065182218541d34eff86fa1ddc77f882d204a21ac60784790ede415a77fc77720b53ae662f8499189539e600e81ff0cc6495c0028e79077a07340d683d51846330c3da4e7987fe00740028c231cf20df416a8d509cf307fc611848106fa35441138cff1cf2330c8144e7987a20f1c2258c28998720b4703490985b61e921ffc01d03fe198c92b80051846196c456851d10d2209c31f81cd035a0ffc1de83e907aa4b3448487770cc607fc92b8bf90e32415a5fccc5917f629142fe860b17f1316642b8cc892130ef43dac6a50cee0ea42008871146a2b6c70346a58bfa182c62d440190ae360a1ffc01d0cc607fc4348005115a07340db851d1056308c31f925708020ca4966893117460dd43da86a50d4e1b041af87771dfe0ffc31ec47520b90ffe0ff866324ae18f43bb81cd0372116c28e83ff064624225fdc89f19b1242606e803b197e1c6484282711f7d0ffe8728fdb21ba43ac87b90a520ea00dc38c83ff12124512498c6e705aa477a40ac3d120551ed62008c230646354223ccfd103163de2200c66303fe21a445681cd036e1474611863f24ae116c24089310eee11e49668bfb06d21b9c022823310a20b3c40a87b50896316438c83d1078e434c88b90af0802306a62ccc0118230f2466447b59fb643748658eb902661ed41a74bfb915a21a462c4479837206dc5fd8c11008a334423c4931984624c45f04c5997460dd4353844b06bd304678f8bfb9746465c1ba82a90d4e0e941af493198461aa60678d5088f311e410986e710a21abc35d915f22fa020c12182ac88f32e8c8cb82af0d521aaca2d401d800a308c32d88ad08b6073c28e80550eee24c40fd8c1118b20ef423e83e908f23eac8a190c70f4a1ad41ea82db224e3f9c845837b006a00741fd842f131646c410e826d1f2e2cb200ec35f003a005404c8fc304da2fec66188571eb93166608893108b6073c02a8777000a308c456851d1cf23c0c1be8f49228643ec416886b18b245041e8829719e93d2616b87a49e07116c241837d1e92450c78190fa9e9322b443487a50dc6089c3cf94b30d5a1a7c7be844b1ebd3c0e4168c5907a23cb467a4c119262116c0e780550eee001461188ad0a3a21a431f8c1108fa0fa49668d3da2821c6467e4c1190d20014456851d184618fc413893103f6116c0e780550eee196c73c90fb1a7a30447a48f02982321a428e88ad0c7e209c6084d3d89064f347bf493188b6073c02a8777000a308c28e8f631f0a34f47d590611f563e1482d847308f63eac7c288ad0f4a065c16982db12613eae4168bd0926340d48218ff31fa641348079001006a1b5458289309f3f51ac92b4d3d9846147445680cf0f4a001422d81cf00aa1ddc7c28d3d20b53e164568dd990d218fc6ec905c9db700ec5a3c2cb1e6d24862b88bb290571b9402391e88c7f1ad45a340059db600143069211081e1b9424b882703fe1ea42b0946f0cd2308c32d851d039a518c9a981b909ea13cc06e863f17c21ddc29883fd137e227c4ee8c3b1c5633621fec65b0a624afc45843a9913e36c21d3c3a9074e17d2002cedb0cd216c4611845b039e147402a87771cf23e140028fe522420ff41fd925708f243141ea8c95211200d4217898b2362248410e91db029609b44158f979c622e121fec45b039e01543bb8e790a3a308c76d8f85000a4484434905d08e244c41f483fd237a529c3a5914087fb0d941fe90d4800b22b43348f3d0f3e1d7c3b086ad29661e942d4886907d2001434f864d038e3d847cb4c958cd20dbc64a4f97a0be40443e690589f0b39e422d81cf00aa1ddc3348c230cb6147469f8827109e3e1487d8c1107664f34781cc6306523c0a608c77721f6196c7bf848306460ca460883d119f93dfe21c8f7e9f1f227c54e93989eff3dfc0d98dae9f0b19a42d488ad0f4a1e7c00287610ebe19340d681bb0646120c21c8f7f9efe290c458889f1b5d3dfe8d092b318c53df685b90fd0f9a43e27b1c51d1cf2116c0e780550eee308c456848b20ba3d8616c87a487fb0ff45ca4f5f9e06309c1e38bfa9ebb182c522889f17293cf636f86e10b911ad635386b50f3d3ca619184809e070f241e88cc29db714740658edb1c8e2c1c668884f09653b6e0fd8c230a3a22b406787a508b6073c02a877720ba39e66118dd990d222b44704c2388b6073c3e181ab03fe198c46f922f1926308c59a81ff11be522c1f48663039a06b49a48dd90676121c21c8d431466455470e882d1cc61c746ed4e63905a33e2611c45b039e1f0c0d581ff11be4d2433186912916324c1ea88410ac2501c7318edb184a307ca058c229cc7116c0e787c30356237c0ff866324ae0734917948b035a324c731833b090e10e41ea81690cee074c5bd8935113e2b6c6bf4e6388b6073c3e181ab1bb3198c9178b7899270cc42454a9d8cee39e2285c67703ee033c54e88570a160fac73a93831a3606cc44f8cfd078e37646498d3d905a34f26ecc5fd0c0e3762649c871146a)) (q (ReplayFast.packedGroup 6 0x505219ec717252501960ff851d10d220546a4833d1666481446b8615095e019462d8c4706523762032c51d11ae07fc9028615095e198c348833f100a019219ec51d10d20d0c668833d18b631946238bfd0e96235c2578e969a9320540ff8d49240a235c30a8329065e028428e84af1cc5352640a8e731a922f7c33181ff11be4d2434880a1100a2d9c6f28bb89ce70ca440ac8151ce62cd273cc499186939ce331851d10d248bc6688c5b18ca311c46b8d43095e0fa46eccbfd0e963a5a40ac1ff0a3a20541f48dd91ce6481446b8615014212bc1f48e6396d22f4c7318bba9ce737645f34e63893201d47d94de58e3a01d47e04dd9902a0fa4331851d245e33446a488d7095e376231ac9af0c693766434874b19fe379474b8e06895f3e242574d498cc648bc70c48159a8607fc6a48e191a0a237c40a4d499a86386446f91949a8707fc46b848a9a7f006c0dc92c69a2b209c72c4cc789fe1d2a661c0cf1a9530a60db835e9847089c1be472fa94a0dda2e3c72f104e391c2e34bfb8cd217248de8f3d26a52fe60b191bc960b19a40b18d3e8e5f00142e381ff1caa058c334860d0e5e07fc9028b05077a07340d683d5166650c43058871146603046a14b058a3a33440658a8d82c624ee306921125f6103a397c51d0e5e0cbc0b181ff0c1a19e433485a9039a518c325832326611cbe0b1893b0e5e147430681ff240a522c46f8e190cd235540628481039a10e459981b7035a183433494631ce6350c5198e2b22aa331a4e0c4f5183a12ca49dc1ff0c1a48143efc0cf1aa91cbe0ff8f508b8f058c2e346ad898a173a312c763058d091e0418247054d14ae29586250a61171e2e380050d5a3854426896708fa230a385cdaf08823602356c0050cd2147479e8e15109a4ca49a985c88b8f19a4002851d0802171c5ec46a5a2aa18be49d93628b8f033c6a444798e2e44e2200c84d1a7d001600284010b8e11e22f5ce650845171e72580cf0e5d14be38c87de8947033c3d2447988020014222c82d1c090cd635286e10c9a22a43cf40e989e64baa044c5610945001600280890eee14742008c2301d20cd422281ff20b606ec3e1813d115a1e9416980cf08f222642f58bd288f30d8c2154445866a0ef40448777027a196c2228cd1108230a41ea85eb282a2912222c3bd17a617ac924889f18750cd607481ff01121ddc82d851d01121f0c3bb80e9066a198c0ff813d115a116c3d2844507f6065c7b082db1a2a14bc87090ed20ee10bc01c86d5160911160ff8777205211142f5889f17f60f4461d444599f20f4462f40e9866a198c0ff80890eee1f0c09e88ad0a3a21a4074863f259a057c1b5837306e211e42e384450a5e43dc38b871918b22fe22e3c48108460b2c0598eec88f31ddc09e904b1fe2415c38b871907fe2fec2f5433583fe02243bb8479066a416a297c65b0a5d0cd628e865b01121f0c3bb83e908f2095433181ff027a22b422d87a5066a120435683fb1a2a065c16d85c70a5f330c2fe92610bd6274c393862f138228d4297852d093215849a3870a8b8f41dc87090ed085e171c10546ad8f86147445687a5018a1ad4434815102be089c1bb821929460e9415382a90dae1e7c35686b727c61d0a31ec5fd24c111e604487c3027a22b428e886901d218fc0af836b06e611e40ff8869115a14743e1863f0eee2a3419a833d1e6e18f42114a8d83fe0fa45464cc398be0f246bf447983fe1ddc23c863d0eee07fc23c83e904aa330c16e90252096405c7f882f905e6082c7e38ffd127a015c1c191d7046d330e6618d3d99a22de2661c777108230a42f58d4498531ddc32d862f113e36a46cb8571261d11e61f48478984700140e480050112308c3e188ad10d223848304c239846100400280890eee1f0c456851d10d218fc96687c3115a21a44708d3c9847001404487770f8614746118c2910d222b49d34c2987d222b4245943d2285308e200800501121ddc3e188ad0a3a37625fcd0eb20ea50041ff470b9ade455462546a58dc21d843cf44a38eee3b0a23cc329090110060b1800487ff00e436a84a3056e25148a241ab8d5a1e7a044c08902c606ac1de813d07aa10020d5c16301120fa41ff845b039e06ac33181ff11be4d24917906107aa20b459a941502d21c2a044c16308b6073c0d581ff0112398c1ff86a5198611e2352c6a508b6073c0d581ff0112398c3da8c228d4b058c22d81cf035607fc0448e631986116c0e781ab03fe0224731816307fe04f423c86a507a20f1c6088c288d4b196c22d81cf035607fc7318bf908f21dc467f8335044e1a92731c8df19270cec2454089811235423dac44524ce345223cc45b039e06ac0ff902887ff21a4456816306e20dcc1b5882708b6073c0d581ff027a14741ff863f1aa211e43da84011847319c1e48d828f6b111468a82cb0845100620094011c0d11e632d847906461a96352848105ba0bcc3da8c6702d20f449dd8cfe88f311e4608c3231ea10ed62ef85e107692fe61d485eb1c0d1ed6494872724c2381a23cc4010f6a50040d98da687ff0dc4044c45b039e06ac0ff88df1925019662f8c011d2e312a00ec4c501121422002c005003a0ffc73c851d115a308c0ff866324ae07340db806507aa196c3bb847917f2033c725914308e603048974bf98d6a0b6ca464479915a1e941ea83e9077a) (q (ReplayFast.packedGroup 6 0x392c73dc0cf1a89275e28e81bb15060f3c0b4866313ae38345f3865712d607f47ba49d78a3a06ec54183cf0c16198c32d8ee517a62eec24c896b1cf616e409e871d13ae07345b488cb27020f5c34e90ef09c21a248734ee58cb60f3c0dd866303fa033c0e6813d12d6351275fc9bd13f64d12162c8a5085245b416287a28bd703542f549018b4a182c75f88710972240276dc3510bd711442f54a458cae1ddc4168871148a28d44de86269da3195c38b941713e61c9c2e88a352459336e66d8e5987ae09047604a8382c6266e331860d28c624ea354ca831cb21aa44cd8cd11739266e5ce8ed1079e14740fe932f27021f0c0e788691b2e36a438b84992092407c3a583d708b23b7c81c446d933611b2768cb9d1d7636c2354ce59079e2a0c0b4843d13a23b447628937062601cc35483151db633445bc8b69161a06445c54edb82d20f3c4e88937242651b409e89b513ba182c772932f17a63b6c5dd4ee5879e182c28e80cf019624ec6978d451db71c5c2b8922d09324b7a354ca830d521ca693f8cd117c11aa672c816913a224d43938a830c161aa49978be117a62eec5bc88d30cae126439446a99d761aa275fc60b10e228d451d8727001616e496081929cb32a0c72c8bab265e182c28e8cd103fa3aec9c08dc71b8636dc32b84990e2e15c482385851b8212ec4f9818b254539665418bab265e05a430586770a3a21a466881fd1d764e046e38dc31b6e169424c87170ae237f480f90490b0a1d2c6e083d709763adca1c49b3936626f472c4ebb91a648c274bc3cf02d23a5a541ca831d6735540678be695072a0c6a44dff87ae37fc7618ebf0f49287618a8719143a38aa68bc0cf1a2d3a5e42b843f15ae398e4cc846a9507398c1e78edd1b522a0c6d88ee51d652a0e74b83cf1dba365c54185971cbd3ace6cb8e9799a2397a541c82d079e3b7432d81690c16126472785b91cf6215c4eb871d1ac2232c66c83d7150607f472f4e7f81f23aea739c0c5147d398e4348d471cbf0f3c76e8b9c9bff43d431f90f29bfb411c8a590509bcb0c847a34de186422c326eec9bf14924d0a6ecc7771161364e6db934b1b8135267918baa81eb161407a4d4783fa33d26a1c5850f5133d6a4587a90b2e238a671c89f1b1d31963ca916680b301640d781b1186f23e44918142984f215c1e1887097a3309c1e18ab7186d0cde18a87191265091e1eb8227066e091a5e4c0df060d21be288886e95af0f3c4ee921312f238748aa85190d3a0e4c1cb881902662b5a286c4751a360f3c0b4860b03663b1476889d11a1a351c49b88571f760c544ee8979005e21d4916839713fa014c2864475887a11d2586c2411d652b5e1a791c713f92b560b186b694b70d44a20498d86fa1b7c5d1492194660d1c90448ab905a22d23a1c0bf019628fa35dcf011ca91ade42791ba8d67209c8de46419396274a24acdaf087a371223ac43f1ab9008e1e78edc800b1474434800503ee008c10286630c321a34928815707d63c644d081a51f4e047401d81770a1602745e484f506f20dd43b282130dce45f435d8850883f107c12941ab8d4606aa19ec6bb0d6e12544554023800a07dc22d851d004619bc0ab83eb1e3248dc4d086b31d4200ec320864b11aa0f7c19e870b0a162a14588933108ea18747348b0d1dcd11d628e815707d61acc46a8f19007645dc0fb88692702397ca53874b0e86296c23a8921013a018c4c64a859e3200ec1f58aaf1bb9296e240912b023624823a1cce319ea15c424c91328a17055c73a8e80867b14740ab83eb0d6623540fb9237036e3c6474f886902f24884747861d067a397c4908f1508ea142ca53874b20a11ace0fb848b0cde06840e68ea10076046c320864b26620b6446346378d561acc3a2450b83ee06849b78097010a296c222c6ab0d66085410987430551008e00280231e3207dc1f5848b02362f6a011c0231c290cfe2af87ef0ab1008e00283eb10d2008c4704065852a24c2011c00502ae1474011844700c90cf655780bf01150196542833c804700140fb80651ea611d4222800503ee055c011837d1ea601946a582db089638142fe8c651a8636ba011c00502ae142c78c803b0cb601940fb851d10d2209c01184811a96031419f877117a217f431b8c650e4e16e424c8d4315ae2b546c9861d1cd206940b9802a9a8719dc0d9889f15b53196a078a3510da1c3c6c092b919fa089c16e881585e60aa231bc1f71ea10cfe32d8e051b5e16942fe889f1f1e22c42878511149637fc4ea85b9093239fc6f040239e32055c01d81f7067e0cec49880dd17460dd400d80230d4e027478d835e8b8f0b343d2433d83ee12040d08edb1f3d019600281f702b251bc33489890c261d9428e80650a3a3a0c002406582c239a469083eb256a3c245e482132981001600285c7163a019419e863711ae07fc90286150f8621a440a8bf7250920561f483291a8518de00285c7163a31b419ec06503fe0cf431b920511ae185440a83e9014221a43e1874b16d237945dd48158f8607fc902861511ae21a46a183290e96416438b871919cd1f7e38c90588c6f0cf45f3404d809a4d9219ec32f19a201943e1866303fe147443487df11ae350c9c08691090e18dc1f485610e96205419e8c47819e34ba40ac8690f861d2c6ed81690e2e3d6438b860b19f237f403a92fd0896) (ReplayFast.packedGroup 6 0x2bb632a8aeb8c06504a568c2a10e952b1e93d8a3c8b9b173499a45518aa217d2562d1ef05692b0e42b83c3087e05c41cb887508d638ec0eb4ac18cfe1aa24e9c7bd1015273e8088f7b04da3fd23edc57113a511b623687da8e9b0aeca3546b790ae10fc56b43fd887a4972077c60307864fd2002c0ef0e9a45dc0778b1d0e9a147435480051d0618640ac81f90a3a1d94331868d24221b944e081a302ee06844138497092215849a481611342491c8be8ad115d62bb444f877707f91aa60778b1d0c32198c0fc868d0a3a055c92889a10e9a1d9499792111d0626240b089cf0d6e13d4413919126923944734816702e6068475e83bd192a491c0d681b922fa037435c879f05ba0c4c354843f24a91aa65638ac115861aa4562474d8e9a39ec3a68bd28e531ddc3944c1f82464032394c72915f12c5e1de88f68e9b00145898b1d01de49440fc866313422c5c1c886190d1a307c28e85b110d2238c9c08157246a142c3a681cf08b2359c6db8dc71b1e110424c87172251307e2cb8baa962f00145898b1d01de07e4331919117552c4e6188b1d01de494400281cf03f2198c4d0845902ae16c428e8edf1626307c1de83cd078606846b78cc9011a12642589038962707e433181570c321a341c888690b2e033c73a88e30e9a48d40dc80cb023a048c0d18b131cde32ec85f4b1396262c5c7554c1f963a03bc92881f90cc6268476f8c31000a073c22c81570b62186434683910a3a21a460f88e3246a4e04740874d17c22eec77084992251307e2fe88d31716215c60f8be698af0f341e18b5298632c7407781f90cc6055c30c8e69232229ac5378ee716f12cbe24c8b2e983f393c5dd4c0f827a490a4e9c65709321c5c4e94c0d87de308a604c66303f226825d1cccd0e323652597c5fd0cae16e2594c09727ed2c960ab925290cb219496b4a23859e3cda50ec7951a49275e30e809707de089c9b68ba306fa465ca294933862a1c641e6893293a7181c4e949b38eca124471e498f82ae4dba2c0c4c10b023a22358c6b10b2a3a22480c65b1f691a26425883d0d7d03e63038657093216e443584e281eb209c2e540ef800a2c74344801d01de2cd4668801d189600744808b2503fa334407a80f9079a14749c08ee281f315c438b860718be315c75c86571da239f425d84e3027a209c4d940f5a65e2402077c9d71202007428e8cd103fa28742c28b2501de03d41e18b2f0e2e15c46fe84991f5a3092077c01d12022c940fe86630b0a1a342f085df0bba263c50e8cd1039e288c21e80ef077a2ca481d84591c063a3c07c86490aba033c177900b263639bc04192c6944714746188c350e2e15c45114b2f87863eb460f40f583fa2404921813d019e00745928cd1143a210407a85711da2303a07ac01d19a2312a077c01d12022c946688b29189616140fe86630d1a1774077898f19a228744208c5f14f63b4409e92350c9206dc06580f500552ca62b88c4a964b3aec6334689800a1a2458e457d8c2a15f43454a8389b63c0425949019202007463649d38b72274c39389b7146a4b9a52dc7190b952916216843d1f6a49d4233476d8eda146a4ebc01d16691aa62b387770a22196c3548fb49203240400e8cd11669240600e89d712023d6c420865b16562c9424c882d0e2e15c49c28ddc944712646fe4a1d83fa350a4ebc9d7003a2cbc0678c1293af00744eb8901108228745958b251652126441685632619287628e81fd0b2e033c6048c0f181a12644168563208e4e4c82949d7803a2cd433181fd1cfd240600e88691a8e2cd2394c5110ae21aa652589c30a591a2600e8c408a4f4bd49e2417d8c1a484200ecd490d521a240be8527265206ec452822b0cf21e1430a8cd107f6198c394882711923eb45c58e97062a2de45b4878d1da60d641ab8739032e031406a801d00551ca666883cf02d23eb45c5941d087e4554519897516f20e4c1a38ed28a4f1a24394817d8d123524354817d0cc6185443487c311c61a2c2be856119a20f3c0b4860b0a3a2f3c5f385110eee392c50e8b690a4e2f4c6ff941d1489149e5f3865b0376198c33c851d0b522c1c24b83350a4e3b0c4df83d7255a2e2a0bec6891a9205f435446ad88a2296a316c22707f117ae11882dc8a07124c28145919b0e20b46bf449389263baa160cb5f105a2d9a0bec61519a20f3c0b486770a3a2f9c5f0865b0b22392c0be8bd3120250741a885eb16f105f66688e4b14d629bc30a83cf037605a430586630cf219dc0b08e4702c61adc41f8b79018a05f45c5941d087e4ab48aa8e31126e266451981d303ae11ac4ba862d00a20e5c4ec82610df246da0bec35102fa28fc01586ad10ca1afc16091888d133b9435489d7114a35241e781bb07f605a430586630a3a2a0c77680cf17762f4c2b88657093239f47688827027a483446481cd0d121dc47d69381220e14c45118b8b283a117c56b89be9ddb198c5bc8d451a5e07f42b881cd027a3b42511c663039a07f45dd8bd30e2e15c432b849914453b9635489d7114a3b9433180cf17c2234ca214ee59aa23aec5bc49d79a921aa44eb81bb02d214745418eff0a3a2a0c1e781690c163bb47728bd31776507472749d79a92275c3544f018dc20b724ebc1bb02d2147454189d71dda3bfe30586631c1a2f9c6f3865703fa073409e91610a313bb6416851d1506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c1e781690c163b7481583d70a6219b42aa8d4313de484ca36813d0b2603445c9459390d21c2420a874b174641622aac8691b4a33540b187190e124a12298c3cf1dba15546d58cd702c61c2432a892b1b29149e0b7807f10d2116c0a388eb069b0d341a4c0db180905be03f851d10d2116c0a388eb0cee0fec0b785270bfa196441690610a620f3c0b492492056050409f83f906ca0dbc12a90191fea087449e8945141a0adc1a4858d869e215c9e28699241e4bd4250453180fe05bc293805901a22c82293ce5501a2036c5b844a990ae10fc2548d42882b15d4939416f87f601fc434845b028e23ac1bf8351203205bc2d8882d20c23bac1e792492056050429283d706de28349668ff5127a133c82c416f82de06441e7860b20560f5c72a8e0519f2350c336871913de495c1afc13d2819064672a8c5e80ff21a422d814711d606442d8882d20c218fc82e807f06be31541e78edd12710d7e41685fd1d261ddc5898d431c3e343c68e80cf172d01fe434845b028e23ac0c885b1105a418431f905d0bfa19dc1fd807f06be10541e78169249240ac0a0813f07f20dbc1b282551fea4064415821d0d9e413c49e8945141a0adc1a485270941105602c8c2086bf01fc434845b028e23ac0c885b1105a418431f905d0bfa1ddc5898ddd1b0501fe1fd8191105a17f4434845b028e23ac1bf8351203201fc6fb8df318aa350c1e789ef205627741eb8e2b19dd01fe108886908b6051c47581910b6220b4830863f20ba196458987770ee61de475e8e1f162a0f3c924852315d6149442a885300fd06460a381910a620d7c2c68415079e182c76e8d591b32366c0b188571bba48ac41391bd1b2110566108e3118650d7e434845b028e23ac32d84150eee41743d286b50b260f3c0b4860b20561aa41fc8d430ae6095411389ef22923fd49098031043a51b44a18923029204b4099835f2031164e772800502c6180c81b8bfb085a209c6ee8c1a882b19dc2aa800502c6180c6a18fd513d627bc8d09213082a0f3c0b48edd0326357c56c8857087e4b82298c19110d2116c0a388eb0a62163462a83cf0c163b748158d9b07ae19546a18ccf13de24ac38c89dd1b22172c4138bf91b31163662880231b3914c60c8886908b6051c4758531206e10b46d445559b4e008c62d4531832221a422d814711d614c43bb905d000a058c3018d430ae62fec4f68827137a27ec52b45318cb600140b186031a8627bc4ee9213082a0f3c0b48edd0d3a40ac1eb8c9519ae3fd449582751b2a1acc2e5441598720d362169036832321a422d814711d60d3420a8e55285231346f58ded1ae20f3c0b486551a8610fc71a8d3113de28e4235819119d112a656b89ee882b21a422d814711d60d3432d84150eee41743d280051caa180c6a1857313da41544de8c5f079e40ac1fc80cf04aa089c2d18ff5099a0ffc2984415800a39543018d431afa27ac4f789f7234225d44ee899f158506461898190869b05bc1a6905d0eee39546f7434d82de21a40d58e5518be0f3c81583d719f21a7c3ef416f9caa381a0aec7771aa1051e0b78619030a2b040a3805902ba49446b04147828e05bc30c92f70b1a10520a3cac102de18640c2867f028e0164928815d069a07c45bd415d905a19647da8a451486292c1de91a113aa27446ff863c828f2b040b79251028e10542548e3102ba2e0a254c16f158249440a38b93082a05760b786190cbe1a340ae8537081d10560b7861925ee05bc928867f082a06cc21e842d1c6212a40028d708953186432e815d081e170437289c1034606840b38b16882b2b0433f84150cfe2b040b7865d02ba26242078e83095200145698f08869b1aa46ac41478c324bdc0f8867f0b26051c718834d082b1aa46cc434d83e23a0a0a3c59303e221a41a6842d028e1ca432d8d70869b3a0c6ad416d913e3ed42aa89d1082a075420988b710521d540b680a7158a0d3249dd3e91f691ca643485930b0a051c6ad8d711afa35a43948d76828f18640c2865d02ba1a0449d85c10e96005460e9475107e0d7c0a34ac1908205ba53ec65f0b1a1a3202cc82d0cb217f42d2867710ae0f0c21f8171184e483ca008a33091a00dc8d0897513b245340eb839500b129e6099834923e2050a014c6c90051210633189a0828f404c7b88fcf1fda40c4099802f0d9209d40a391c32289126e0028b2682df2b042c48e7b0b1a1ea467a816f01a2397a0b7c84114fa29e462f8c4b1876196441681b3087a3ed45218a4b234215544ea89d103aa02a431e85b902da05bc24d8c3699eb2b0432f8e7b0b1a1ea47618eeb079e33d45e94eeb81b63062761c0d1158139ee560865f08b621a473d88e3286e3b0c72f8b349d872cd41e7902b17a620b476190609dcb30947188c349dc71b548ed4cf5a4b24922560cac118aa0f3c76e8d9f19ea37bc924813d1db3198c92b4cf588b621a467a8bc69d8706ec9234ebd90d2319c62f8777105a417431f90609d7302c428d4d19827a500249ccb91019e34620e9c93903a53a5e2b1920a9d03180c6a14e7f827a39f632c863c9cf71ea4a45858d11c5393e32c8fb49c970f3c4774e3187862ada701c42d113e3b6445a4dff82ce4aaa6fec5930f51351e42b8171072625ec8c189411a8d37766138a33147646848c18d47a29a18a43424d438caa1a12618c9e9128d) (ReplayFast.packedGroup 6 0xf3438e902307f2016c7d683cd099a21a452b874b265e032c068833680b72b141e7816902de133443486a915a6295c3a586070e3a01d495b90231d8a064c02d85d110a60fe449689b709ce22b42b58351206240541a58a0d247d15ae33085610d1a177452b8db115c22b942b8856b0ffa367c6d180f30af12b4e0b784cd10d22b4c474874b20b21c5c38e8cfe95a72b4c1e683cf18012b4e5698f5a8f67408c40087e90fea408481390250eff15a42b787510efe282c4f287b291ff317c9858c5480ff225c6318c5f1876454447f807f13dd2b4e0b786a9158a05a4303871d00ea4adc762819300b6174449689b709ce15840958ad31f5a3602569c6070e852b3e3c99166825704ac6d74acba666456c4644ac5819e32fa19bc71d099a12c48248ac5066e316c24c8c50958b39e46194463a06e118c19590108387053c0e14ac182e210fc0eb46b1927e45120b7c8690d5205bc3588c4694f3116476f90448d631874049917702ae032c7308e8b01a21ac252bc66111a6165c348416f82de1aa40688661232219fc00280cf1a4d291621e8d9693071cfc474497384c216fa0b7c16f1985163e002858e88bb11742309004927305948de416f82de3d6a47fd1a113d6454462f48eb95ea40b23fed2ff258d060e0c187fc9067086410b842282df20cc0b783cf0c061aa43a1ce552486034409e928b242627bc77a91511bdd05be1e781690c061aa444b88eb15c22b946d4915125aa27bc0399213251604f40b792351ac2032c3a148eb82d223aa3a1d17d0e861ff2475c9d1234227ac06880cf1dea4544698412b912e36a48a889eb13de4684909928b027a48d40d68333025520ce475883318961aa41e788ff127245444f79213181e4a2a49cc6a911fe39546ed48ff82d223fc8a889eb2342274468b48ff912e033c69448eb800a03446e6489781a220a2095c169025520ce301860b188920a60b1884d17f6259a3efc1571ce91de61de887489cb12ec2b184e48ee70c34394c06904a51ade37086df237d1ad61e38cde8d5300a46a4469f80a223c234cd3e9116d197e11394688cbb11042c946398c7228ea28fcf5707b205e40d08e9f0a3d18f632a8603039e01543bb85730cca3afc4f64639a3063a022c9c6552435163e0688c4e8b1b033c0688d328aab195477845318ae23b42293c5fd27d5149641687da8953196c9a14475862a34d21fec60726f10e5648f82b88387070c754408d811a0d360ad81a0869310fc0b892548557163c3d4414790664804390407f93ba4a5c4e8402980523aca02cc659105a3ed2014c2ab00fe00a40c2814706920e5402c834d000a06446f54395800a06446b9434d828e00a403f82ab1caa0d261a483c3000a35cc06d8d0c869306141a4834d0cb220b402c8a451ab90d366bd8e311b490d2623a8349036610b41fe88f713322a244ee88270b990d263548d9b01b6346a155c07f0052051c22d886907b2239481583cd19fa2c4458783d902ae00147ab81a11be6023404280c7005501fe014807f028a05b46b08acf1596055c72a81bb032235fc7548d751c5a344c6b780d5018a1874734802a82db05143018d4313ee267c4f789dd13d625d48d08857078605b20c8c66d134105b621f81711a8e37748a6839710ea11ac0eb8829035e015c3798263069e471c11d41459c6205b203fc029028e116c434837f02da01fc1a888e5203206140a281571fa90516292813312e223fc0a28143006e387a03fc37f02da00a41ec92b50caa180c0a3845b10d223945708ae51b5240ac0ab92211eae20b41e681a10c3a336404680851b2e00ac78680c71b3d00a60a38349069a01fc0148c2f00b20642014c6031a8627bc90989dd13d625d48d0834d00fe00a40a3845b10d20f3c0b4928b032604f4039839511ca40ac72a81bb24ae0fe42c886390b964184689870f06de0d9419c82ab112e498a1cac60302d2484c1e78193251619dc42b843f27a60e521a6c07f028e12a41a68bd0895312a4293816d1835149e3018d4313d6468402c914d1dca06b4286c6691ca512a61e78edd0c06350c4f7816f1a0e033c5bd416f82d21ada03fc02902de0f3c76e807f173a10560678d1e869b0f3c76e81471b5d01fe1e78edd0c1605a41bf87c306a20d346a189ef13ba484c9458193005e01fc8159019026614944b8897311fe279c0a4882d1c3e41842e588710d8e0dbc26f88551fea09d4390434d828e0d260028df301b6352a095c1d10326037c095416f86fe051c0b78c63187605b63018d4313da27ec4f58983234219540d9843d085a05b20b7c37f028e0fec1a8807f2032318c30186551a8627b439381911c3e18f401b8a7880ff051c22d886911c900a60a3845b10d219dc475807f0a3a05bc014834d079e05a43058edd20560fe412a83490cb220b49249061028204fc1b2836f20323fd410e893d128a283415b858d0a490d260a38349079e3b7430581690cee12a46a189eb13de46844ba921328da1a7409e866d082a215c21f8395872a4b8220acd5b0e1210546ab44a9972a033c2864349879e3b7430581691abe12a46d5402990d2116c0a388eb06fe149c2d8882d20c20d241e78edd249240ac0a083d706ca0dbc96690191fea416401485248693149c41686590bfa05bc03f814718c6350c4f689fb1f6a0d22293c16f00fe21a422d814711d6)) (q (ReplayFast.packedGroup 6 0x2f9a122c3b302c619a444b8249048a07ec434867f160a2fec8de847d07d2459c2d187b90e9611e42c6452f8aea2eea25fd115115e44f223fc82d17a50ece124824503f60ecc4138bd327a22e2a1d9c1fb0c062f4c8a881fb283a27bc4ee8be7171648341e4845f1c3a11fc3898b6884930914434867f23c623841d9424583f607dc59a81fb0c0609246a189eb048a177a200c4970951091612488690cfe22b4470824503f60f543018d4313e2287c4f58bc711fe15cc3bb843909060f74189852f16d103f607e84be849309140fd8be7178e15cc03f82490bbe27aa124c3d50cde05a412281fb0c061a1c4f589ef234223fc4ee9213087209247158b690652090425383b108022f4c3288355043209045378b9d178e06cc78681d11776037c18783070ed21ce4a7283691df909260fd86030d0e27c450f882704920c4c23f8329118616f45b4424983f605a412288270e2a2f4c301868713d6468447f843913de484c3a183d510d2129c1bc837d04323bf41248b6907a21c6494585b714de2e740d981d116f2037c8cc82311e960c1c8f487070e8a43a2253c1690c0604f4945818d07a201cc7828b68848b07dc0fd8b350c0609146a189eb03f6129c2efc0c111fd129e12281fb07aa180c6a189ef13ba21a433f88ad11c20f745b483d10e3238ac2aa90f9105a04f43a5870917a5091612284a68b7b1dc429744a783ee07ec59a42458bbe0912128d1a11ec9092622d8f2c848b07ec5f38245094e030442688ff1ed22f4a122c1fb048a2f4c4268248848b05a40fd86030ca245444f589ed13de468447f872713ba10e42de8e2b027a09445b483dd1176071c3a1866d01b6035c0638b6906520f545378a6b16d224940158245235a179470842518e860f540fd837906fa086412888a30f3109461ea837906aa086433681fb0a7a2324128847f0f3a1e2c0d681b903a20b1c06f83070482093452a915a8bbf07ec41385df094f180c06088ff13d645441238bd3094e2eea47fd1a113022e722efc82703f623fc5f382498cda058c2e484ab23fa17842ef83d506f208641be8249077211dc496c53f11850926248866d125a4aa406d8248925b12444648acb0f3a092612491b491ff07ec5e98be711fe228c22581fb22a227ac8d0874307aa209c0b481c906f20df410c879981ae031c06d82c7124a11fc19488c30f3208ca492ca6f173a00ac0d9824b1792074247fc8270cda07ec22d88fe84a319b4464878b0f3a1e64999874307aa0de41be821901ae031c1198251048a16ac51248ff97ce23243ce93aa91d7093418748cb934a280a44bc45b0fe91c4e1f487128feb036c9d545338cda06ec2d481630a6617223ecca3f07711ece9b1857326e11d0e0a88f568e2b0f5458247138e1e4eba2bdc23104a1131e28a857727110f7622583dc884b19bc3c985150af610942638f831f124aa2226c169173a06cc4268bd3089a10e493780c08d5321340b18bfb1185147e5578157017e147a2d0d1a1130233622c7d1cf232d16366e98ce51bc635b43298e34811b0fbc04645798bce05dc91344cb846a1eac18544638e1e1f6222fc7192535117637091e8888b0f7c6dd4341837608aa195c05b1e4505be2d08d6681e73fd412b8ffe818700c4038c6cf2289016e02d87df00e1020e474903680ff3bd400240718d5201c40b7807f07860f3c44b924301a204f47d68c250186308203fc07100fe016c0b786a9019e03440418713000a302a061d30b0009020e921813d01a2181c94585791196001451e8df7245a215c72c8d7480e301fc1a083cf1c860f0c1de805b02de13343548869039e118c474867f000a032c19580d1088a23ac53b8c21018634fc3fe8a3f010603cc8cd84cb00e10d0603f805b10d20d04474867f01a200140678d368683073c81583d714f1091e2ba8686812319ac567407f80b601fc1de898f0d52295c02d834100fe0f0c1e783bd08ba163c354889702de024492180d1027a3eb438a409180b60d0435488eb039e116453d8a7f0ffa091c60c407f8d5201fc922805b00fe02441a081cf07de39d4801845f203a11640bc8e770482177c15691f3054d01fe3548a570b1a01fc0b787130d511c56612930b18411c4e30385798e86490c44b80d1027a23fa03fc6a914ae330c03f81cf08b2016c0b786a91dbe407482287c3115a15e438a87130f6640ec3f787fb20823b3c81f4579915a15e481e407f80b6396403f477fa8564a2c3148eee80ff05bc03f871300b60d043e1877e8f670d0480387c309c23dcc1468ffb1c7604247e2477f86fe09541eb900304823fdc4928587a3ae350222fc45f203504ae4f4895280ff1aa452b805b02de181c1eb807f2056408c4008cc300b60f5c81083410d52295c0b786070ad204ac76280730b0e2c3469d45c3887a33622b5c5c325f6170207cc56f01f1016e02d8ac488eb0014675405b82de1334434856b0e961c7402d86a920b223a433081f10c321a3433f80cf000a11d460f456b8d52016c922856b0d5205bc0e784591dbe1f0c38e88ad208a40f43f487f51002410481f903b0efe1eca2b5c6a902de016c2b587b394ae1636002858c8ba34e3c4ce456b915a15aa2bcc7c3208a20043f487f5207641043bf903e8ad71f0c1e6871d07b21ecc81543378286470c8ed405b80b63004434816f099a1aa45698a570e96) (q (ReplayFast.packedGroup 6 0x18c43418d66828f015403f814522ee370c8a889ef13ba27b439384791b7e194c75b815703ea19bc30181470ac20524413882b165e2bac4368db7077a1c3c0e180970d6a2df20e1c61d28aa069a0a4c8a522ce1fec462414780aa01fc0a291771b8645444f789b513da26f423c8dbf0ca6055c0e181bb114a08ac02587850cde180c0a49319028e01cc0ce83d31b6e15bc786849909d221ac87343d3837636fc6e1814904560c960438f0e829345444f789dd13da26f43298eb70c06011c0a4861d0a09051e6df865322ee370c0259319028e05266db856f093214a47a2926c828f187474485e30162124a0a2c1cf0cfe0154791820880ff015403f81451b9204f40ab8163097227bc909844d18d9051603f81470292051409e815702c614ba0a4c07f0caa180c09e8d4313da1c9c930805502c6370a0a3c07f028e04f43018d4313de484c226865513da1c9c930815702c6317a0a3c6550c0601fc09e8d4313da1c9c9308055028e055c0b18c3c828f0fec301813d1a8627bc9098055030a3bcc32a8603027a27b4393926102c6051c6b1407f87a605240fa8c6d064a0f4c2a1814903ea11e46fd84ad13d601fa192c54307a603bc0a481f5064a30b43568c16864b150c1e980ef029211e46c38dfb16322c6c3a1835108a2396432984231a0a0b0c49580cb023212ac6f3414980aa0f4c0fa85430aaa0514434867f11ca30ec3018d4313de484c22681690d3a00bc03983cf13d6051456f8ae30b1a27dc4cf89dd23420c9495981d708d606c40d780511a3e0c4c47c8b0d124616840a4882d0ab50c963018d4313de484c0b4869d00e60f3c0a2858d13ba195468f8325161a170c49584d30ab6209c8de85148ab7172c13d8275218e42dc1b790708aab150c3018d4313d627dc4cf89ef242627748d0816d07a607d423c80550cfe073c2ad843908a235d46178ac9159a15540b483cf089a4acc2c88d7f0d3a075c23581b10b9638b4028827b11e1156e32a83d303ea20cc2ad87430d5a39641a884230586032c08c8c19157e32fc015892b030634ba2adc67f00aa150c3018d4313de484c4ee816d07a607d423c81cf1aea30bc0b483cf0d3a01cc2aa85911afe172c70f8e2d0e1e125c6b781210a0d155635d8d128a870f4c02a8f228957060c015449d96d2089c5bc43d380aa0f4c5d5814517cd100639586be87a7073c33f8055041211e42a185550cfe1114301855b13da27ec1e985691b1a12ac6c48ce30caa37621e9c6030ab627bc4ee89ed13f626f475b8dbf1b9215cc1e98dc315121d94413840087a71ddc32986031c3e20b4246849d116221b41e9889d11361c4457791aa8a87073c33f8055041211e42a185558aaa15a45ce458d82da35822aacbe702da2e2a2a1c0551b1e015423c81cf0cfe08242aa86030ab627bc4ee88690ad236fc6e48dc3105a38b46db8d2513ae150c6b3456987b211441164505808e00ec282850726da1c3c3bc45558c0615542adcd430d0a194c6de45559b1e184c33494631db619a43099463038627bc4ee88690cfe2394544883f104e213c4c487650c063adc438886d077a1c3c25380ed1a4a0c9c0628811005627040bb81a68a874ae466f45338b564f52297c6030caa350c4f689ef0e4e484c930844d186911e623c826583ea099228cc3cd14b514560a2882d1b51134e6f381451b2d12fe0dd83511f4112e63018d4322a23832256d1a118da05a44e88db48957209c4168a891b15129e10c8b0a88ff021c8bf41478caa27b4393860324c2051a21ac5150ab5051e4f792130c0630f46c5928b07a2336a077c1470786180c0b8843f147211ac077816d10ae0c5421a86850d0e18a43eb9291229910d642b817113d627bc8d0897513ba4d8c0eb839710ea10d402b86f31d3a262a0a3c6031bba0f0c21f8d47103205c451c846b02da215c33b847f0d0a454434386290c46453449b89dd12f226bc43a839709a61b143788263028d11fe4f589ef234225d44ee8ac288f3015433f81cf048911360b48518884b248c4d443b38ca216e21afc0d104cb036c5bc424989724c049b6424581a20822116cf431e8108861618e3680ab07dc0fd8b350cfe07dc22d81cf048a1f0c02a81fb0c062f1c5358a6f0cda088446a87931f0610944618647114a2f3c41381c9089a15842b485431776125c3848bd30ca24c4a110c1fb0cfe07dc22d81cf048a1f0c02a8bc70662180c5f38d4313de27744f5866d14de29ac0b482211716177c1e493d322aa38742aa8bd3104e1c3c09e92ad0b92176c29b853f095614cc40688a701d90886198860317ce350c4f792130caa29bc535816908960f543a18483045a2e740dd835104423964760842324e22da4125824d05860f44495802b06ba064c5dd84ad0e664cfa116c60317ce350c4f7921313d6468432a8a6f14d605a443481b3094e074406f822d16d20f444958193177601cc2c5870917a6387c24b80db0b1e141a116c24107620c3c1aa87e9045a03b2122c2451ded091e3018717048e15d44f7835f24e509160fb81fb166a07dc0fd845b0c0621a433f8249112e09144568d4311c227bc4ee826502c60ecc8aa863d1ae90ece434867f115a23844138bfb237a168c29784be84cb180c6a189ef13ba27b44fd865508b611fc8aa8e2b1aea33243bb88b12756099421c9494848b07ec1d98245109a) (ReplayFast.packedGroup 6 0x4e63a3874510c204e2567cacf22a6443c3e29110959f444c88c87d12239086e10d9242959b438c83e825921312b2e09e92ec90d7449c435911a95934e84250478f8f1e4fc2562c28f2a212b0e0cd803d053e044c1d347fd83d203c43fe4abb8cc607f43464a7983e6198c53c4aaf888e4eb210dc1bb11a222942c8920d06d6086c213469391be1a4a53fc44f1e7129ee46f93fc94f3073409ac15f026929de22781eb0901295e191848a93c307044f04a3d8f2a233455d4a2d87b6055c0bc861f06ea069c1db8227045e3c42512c5832639287646786612505278622a916c93af07b465b49b7852202723ccc66303da1a3a2e8c6550c0a17443cc424583ee267406a80c51f1906461228190935f186497b49a982ea26760ab83f3129101fe03f8028931f114c94e4941914a06ec4a049798c2e233c7de46fd918a223c44886fd255125a6227929c810f05dc043917a928328942c8492b82d60f240c74847908e1b5c4474927891a4ed2492cd4f142923fe03184ff0e96028476a894902f21b2a47ccf3d0b92170429f860f26a520d6368883491e32cac5af80751761001e3ab800691d7148c26c84a0906b16dc8d28cb91069231e40c8133145922762f083a104a5226e280920284a70894129806d0be9225e22394408c8313e4320486d8dea095ca6d40138036004c04e4867a00a095c7fc48658036004c04c48218f923d3a40dc39f10fe1bf4152846f07f2066c41082d51035213e3e38f4e90431bf43b7881b90ce206c410837a90970e8c365483f874e017c94e81069063067c28080a089f7222c27d874a8da71b4c01a9144877700cc1dd80788feb029c8c680e5123625723dcc95312be1e7611d800905691e661e085688f270f04a0d46418db61d222a5c17f0c82152a0b0ce8302c23c223c5c45725391e1609981428ef3096c13690908ecb3e9426f910c8033009c00c80dc802f009400b80dc8dcb1b949a947398c36185c2d14733927e082a395c7d709c22ed238ac4471e511c4e38c8cd287770eec10547118c065242384c44f091104d60e481348d771b0c37984e10fa21c8235ac6c713fa128434fc9a5129518f614f8623833a0262066c25f0199086e0dd821a8a6719f40da85328bcb182c1e788708bbf185c331868a8bb7187c44845bd80c60a0c04f45a1a0da41cc131906483c306d40f045918cde2294463458f83da4d222c6c66303fe1a3a2bdc4df094115a621d925c8ab7165c98f45559b4610f46e045439dbe39021d9c5f9076505fe2fd817e8a5f042474345298fd2389a28ac3c925591416303927289d319bc99c44e383d22782269c0cb259112e62ff8968895b158c95144ab8cb62be21f0c3e1274909960ac921c848b0994122449d8e7a225223cd215031909163fa81cf0cfe116c122444581f231aa1aec927242646844f7835c882b10a432682e305ca178c2af44018caa194470443d3a30625041aec62b0c524aca19fc0f917c90c9639d8506858b0d64206425182d2075a0e1c6051a85060e46d93ce828f1144475835c828b06c434f40f9828a03e403f8479028e1d0c0c181f502ae05e41ec84a7038645fc043808f14de00ac0628b7883870f648bb8603178e194c34289eb13de46844da8bd3173a27442e98bbb1e1a209c1be856f0932138c38e849c830703e40a2867f00aa11e403f8147039e08240e1860304a2194c34289eb23420b141928743082a260453f8a7b0232060a192c743087a390c5728ae11b5205a41e792d500e6060e0c192c4858b180c23c80f9028a19fc02a807f028e073c10481c304a2194c34289ed137a27ac8d083d3058a0c942b78499019e0cfc29443d380aa11e403f80f9028a051c33f81cf0412070c1288653087a390c5228da9079e24ac2b784990b8604849c083d721cd0cfe31892b318310c9662589811b2d0b1662f89811b5109466f7915113d646841248d9f13023152124c43d1b3d070e3a1866f02c64ca492f884d1df217742f08c9b0b920dec2488219073602fc065810b023238fa0a3c14501f211e40e181f5028d0756381886683873b7c30180ef1aea194c34289eb04a230ba0a2c0f908f205140fa81570ad2051e0778b8a828b01fc7d680f9039e19fc02a820901de3cea07cc14700aa01fc02584790c0621a433f814503ea055c8bb8dbf0ca61a144f58af115e6370c2d281c30e8605e41ec82c50c86226432388a3114203e4266861d22fe00ec043802b015e2194954884b03aa0df437188c31b2623a20eac6770a22264c0d98b8c81f345dc6df865303860f64301868513d6370c5798af113de26d44f689bd234221a433f8db7270215bc78684991062209c295852906fa1dc43188045118623a407c859b03aa092419f41d5808a037c05781d501ba10e42bd40f990d219fc47484990ca6180c786856f0d0a27ac5798af113de26d44f687272342439c07c886b0ba644cc0e88dc10fd2037c67942c5a2ee36fc32981c307b205e43a18af315e2055c33782c522fe00ec19241c38c06070c34242c59b86180c4348db70ca619fc7868827118a23a450e88c884571ccc20041c393d646846c793631acd051e0a2815703ea11e42b4814682930114511414780aa01fc0a291771b8645444f689bd13d6468423c8dbf0ca622940dd866f10d219fc0a3844511d215cc90688c710961dc4162852d0872)))) (q (q (ReplayFast.packedGroup 6 0x2cb264fcc9f195220b465346a78d4e4b2a32fc3210cbd32ee11391968f6b20b42e5405580aa1ed22c6c6150b1907be0ba81ee99730cec0c144898662236c2444cb7889e121a64dc60f25c9311e21d8c4683df07bca1d49df913e19d428889de89ab058c26a440f881e0dcc4ff4c5f8bf23c3262dd3c917a511961df831508c9313646c839098972afc0678a6e988f06cc9e44c4583d207325c9c603172530f63a886cf0ef646cca5f48b98c7622e261cc43d1b611e263c88788986f27a44af4c158d8a137c4a74be9859210925bbc53717692c6e16e87e10e19210e0b583c928da4854a424557908612442ab48438c22210a3a5c74b1aa9022e6aa808b16f21d2e55e8abf0ff90f761e083c31829022e197808a82db05b44cc432b9636064a102c1f917d1022e0458d5516f23204102892f1aa5081655c867f0656235c102943707ba05c460c885707924adc9d1902a87bb0014685408b9aaa489404589791aa5022e0458c8100b7016c197c1fd16f1016e692805b16f1022e46b820503ba07fc46e844b1832320455c8b7701160f742438cbb197e1d2c197807501423f025bbc92f039e2dda59cc1ed03fa2ce25bbc7c311a63aec5bb4c3584b242d2496c83d12592dde33f8b3916ee4ff45ba449d90c20f9424e4c3390c21cf41f2889492ab07f419546138cd205660ac8a890c26079c0da924712a9147e0fa851e893b185c46c849c8b1316242df4a2f8c2e28ba612c4ff11252dde6128b6c93bf277c7194b1582ea2c52579d4b116312ae669e8d2e956b0bc417781e08b1328aca5f408b8b1234dc6198615240a198c2c78cd10d1a15846aa81b515e62ad455c808a95e723745bb81dd1832344c42b83c91e422bcc6a24c33990216246198cd116d930ce33f88dd19a230960028b768f6b0f543da4c21842a084c15446a18bf612642b184bb0d41307e5b6856f16d5307627f85a28913111c244470986621c222bdc0330af5306e84a826f2119305e0ab84a6895b12642564c0f8fc24d82446c2030ab5210e2ab88430cce3e244464c0b89323eba602d2150f252fee3ae87e70f4503a629b80e897a3062c017807697931b6c9a9407b831600bc03d4b5f8bea0e8c20f4b038de62c0a589c6f304d22c0e39094cf23452c06402812306892b5e4f287b0931f09a47fb44c78076046c057852f05e21a7426380dc8e47475c5038913047a1c8c1e4807a929f00dc8d248b580c2065404c469d85da20fa31cc3d9083d173627a8bb5013516e614592288967011c25991bd23d112de3fc84b688a71bcc5894425807e253a0e0c0412735052e212814a81631e943d1866f114602c2011c023178d05b642b8ad68047008c64c845b17a20caa011cbc7004637ec5818b010ff905860da8b5e8047008c0b68dee804707040118df3115a21a422d8b1929623a0a011cb03160201fc64c84530046058462a445383ce07060118c5480ff22b403f416d8046315445685fd105a05b46f9915113da27bc4fd89dd1c9e309c6cf8d75131e01fc64c416d8046315445681f90052326430c8157181205b44aa4023915a21a422d83cf0c1618e46f7882d0cb2008c64c81c11b3e05b47278453149629246f9800b13aa27745e485b90b9a172c6ea84df0d3918e645a8bfb1be603e431c8c9897f722d445681ed0046326245ac8ad005232645818b01178e03c426941c19b7e070431cc1e9178d07060e08c550c160f3c72a8cb71bde35d4416885722aa4ffc51d813d23063b647408df2838307040f3898f181234846ba8df31bde215c1e186390a4d15a607892c488a737e45818b0108a635d49e988b488a737e46df9151079e19fc5818b0108a604f492488b488a727b44fd8df91b7e0f3c2b48dfb11ca20b48158e4f03d2367c229822c8ad32c0c5808568916b37ec2b4c7fd178d05b66cf8dfb077a15a46f9816d19323b7455b8c5507b235d22b4c3bd085a196444f91511f3627b421d89fb1aea22d41ed882d1bf105b61de816d18aa15a49128d748ad317fc2b4899924261e4c09e8bf98cc607b4a27416d877a0fcc1ec8df91aea17f441685692326309a011cdfb02da008c6ba4bd181f207f46f9402380462f446cf416d9bf600a40b68df303fa2f1a5e8c6ad1a6d2f2630a858f11c61e6228ac16b0a292ed675784b0935f07e44d74bb1a73e082a5d1c03b01352e365c6817e97432354a214b97a60a17d22a5c5110a9524b645093328d5319bc42681630b9224b43544b93905a4bca5c6c9cd138e3a5a5c1c8d70d212df630f83f3034d181e303882d28152dc607c832a96bf079c91b4b2b82ea2c54176929c9353079c4d44b27908a230c29e8847278e223a3b3c7670a351f7e0fa87de81030fcc0404b1ba426398a58cc8e3072129e60d9859292931ce42ac41a98c364b0a045c44f14f1020630f80bf019606a4040808b155605cc4a441a99d5606a258bc219042a0ec22bdc6c70af51e7637a87590f3917a68eb91c923461a6c50a45e38bd217742f885e3284a0a8c2788746962b079c8b94b138476533c38f4b0d81f20012585c6d70f3d2c1607d82f928a102ee8d6876301760b1a57cc84507e24e7257ac8571a312bce32b87770a4e20b475f8a3495e3055c0d14aef9dae3492572cb3f000a2e82571c15727192b8638d8bb695bf05dc5274ad99d721932569c215042e0c2a2bcc1730af1) (ReplayFast.packedGroup 6 0x44122a9c553060d35ee72c8d129aef095c83e416d82d60f3c0b6846691830da46a346899182540434447af8eb2014c37a823b02561eba615cb691bc22de2232c45f23261192563c8570e320c546154519862a0f34563851898bb1bec3d64b77808e2dda601c6f50f612ffe3618bfe913b116c6014117822e22722f9c7cb1e99179e2f385f28d7709a435d4a2d806231722d6c8a70b590496019812481d3011c074469d819e28b220ac67b082902c606280b08227044c34e4b2787e22c9a47fc29111fd15e62f685788a1706ec28546078ac6181a582c217160935ce61d843d17e135c62a38cde9adb3b2476387d3223535a62888d688ee70aec3b94d698ac64c8a6b1cc2101da0c049dc4af988b2150c88248cd919a2be235bc86107b6224a2d4c5a90d6e471231dc63b0c963a926afcd5f06ed2ca617c90fe86eb1874594422f82b608bc1ba454b8ade4a3225dc4bb0ac6152a03ec725288e01f221bc73b0c3610da6afd28906e91d1e36d874693e7246c07147138bfe1c4a3b9c7730f5926e625d856313e52636882846121c5241e0ce90368e270f04952879283e7241c4dc41e3931a0b72082c1f3089e04140f146498e26369a213c6470c92109a6aec6470c9250126adc44f1ea52ace2258ab28bb70f9c43085da9ab30c8c46883e09aaf11f48164905920a309a6a7c6dd0dce224a688c3d511a2211493c83d511a221847de8e21108a2b7444784830772186c42385b8970724d44fd8f66951b07dc81b422d8cc607b4348422188a20f6c3a18d11045a08847db40a38302028a155c6611705081e06582071bfa0aac5464d49817a106a661c0bd0c992ec65d88cc286b7085c10c835a94f707fc53d43998ade52ba1a1cfa520fa09d488d42afa18e422c1368fc28553215c38840f3819e0d0c46a80f3055201143c7823307d2122c0908119068620441f4839926210aa646a80f305520aba243c0530de65122157c343197e121c6a490c304ba09d484882af1f3135261a1826f04da095c7e082af213d121e1a1908720e209ec1318f8720d60abe08c811d090e0c0440842a991aa03cc1f483430916120c15482af060239726a3c8a5085534fe3f0830a8e530a1439440f391aa0d0c07981fb1a7a122a394c7010e5131ee076830881e703cc63d49cf8d2a1a5c3d840f391aa3cfc1a1845b07d232fc9d580f30d96273a69ec29b239d34ce076881091070fa4441874899af195c66b4d31842e03b2333c667114220ec46240ed989603b2437c79528d119d633a886e81e703cc8084d2981f64612690c571093214aa68ed4250e91333e2888cce9a3706ec2144d198dba1d125b1c1bb114a0b2c214491f96c62d6c3bb8b668ed7502448f876a9a2f2d8c2b98b5a88ff05dc23f4d1186a2092c1d845ad86b216b2687c5b711610aae10382aa9683484c5a0813d0d4130ae1e18ac710e9300e5fa919f18550f7660183dd1a2130ae1e583bf185533763379166998b060422b937c998306d4982934f1cad14f634492a90a7905f64ff91cd02f92ffe3e28f4e948f1ea423e8a4697eb33045fa919f17fd33066628cc107923372662c3c1233e3312219c077086616fa62ec6c904ea45121c0c6a3070131363308e5095631b7414b874693931b7414b8744929b001c446d3f90635210662e94290bf217fc630471b8de62492204d1050812433a340c215042e0c22204c409215519760d9865c8b0b215c45943f7929a22c2101c43b220907c6361875126ba1c7a0f7c303213106fe5bc8203037e210468f41bf837e2de462581f1104e022c2c28e0307ee10e40f78c8083e307c404586590cb62ac471e8d308b0b2de444681bf104e022c2168f67149627540f88203157234dc6a88cd71cde1a046a243f7887a380a0dfc45b07ee32fc0df837f077e31342c28aef068a30246874585935e15845448c4d07ee32fc55c808b03e2161469b8d511a7635143bb865b0e3612ec28885fb09322722687c45b13520fcc2a18459216506fe0ab81f9037e344a1fbc15707ee2de4101936e931b0df4460898c9a1b13d49904c03879e0f746014d0b84c65382683c237078201da311c03f0532188a67fc2b71422281c95787209197232c3904cf58b6e2f4a679c111074d33be364825d0de61c82675c7eb288933a64a5893f25e11ad626f86b499cb014403c4cdf8dea2a2c09587b099b710746df4cd78bf6492a66acb0d1b71334e30e8097142510760118df88837107420d4c3589ae23aa597c66327f52a164168b2e92571fe47b0489d8fe6511241ac037106917ce2f9889c8d6b00cc35a451f8a3e2a123bfc6590efd23ae01c8c348d43182c4954557919a155a31ec6570d41049636688ea804f049431e4025804e0092668d3291df1317e3298c5e99871b546614ad385a2481a4a7c3eb182d20c615288308da31b444a745bd807e16f2014c8ad005119c616a86708edb0b6c73540bd817a1db20a3cad3028d2d060b58b408a17071c285472d8b2a1cb2282c5750a092a160dd8a848a6317f4298477f8bfa483a2d5c6050efd0cf62d5833c804b009469f4ccf8cae4f9264ac1631929330e01c84a4995319b433491e8986b1b548ab820a9837011c0cb853f28ca4e6a2d0cc1b186a168412f826720dd306e6548c1b04d609cc8474ca9a0ca418c13c9068986b095c12e8c34994f15945e54b2da90e)) (q (ReplayFast.packedGroup 6 0xa82114c1bb1e623cd48e090ab04aa109c19a91c5161613348868229223641f43b2942101aa4cf404d8063127a3f342f4909883e30c8485e90ab04aa255c4fc4103a06e07c485e8663072a263408184cd16f206ec1fd82bb22da0e142139120820707c485e8395131a0e443318b79094615140dd83fb1e623cd415d916d1d6a0e1421188a922420e6c19a84271616040c88d80d501361d921cac1f1217a095433183fb1e623cd41ca84cd0afa352485583dd10d21d0488d849509d21e9420a9120892b21a485590bd04aa198c1fd841522422874213c25503763cc479a8335238a443411486df083341f489383ff039216dc7f0441593f21f4c4ac897f0e490f7679a8f310cc60e542be861516f206ec113865f039203148e0851b0c9a229420c85a90c7e0dea1cac1f105422de2170c2f905f63f3489287c905c10e16855877113f20b744ac828105360a648e89099223627f47d242e185f60bcc162d12521321d4466f42a184aa0fec15d822701aa2a0c855907d050f443436a821f007224f451391c91f9a0acc1828759224907c612a83910cc60fec17082870946185472c8f351e6206ec251832109d21e948908255072a21a43a0911b03e244948c58703267507c63e286ed03e10a1e72c8f311e6a0c8427483910cc60e5430b85df058a0a1c1508293053e426488d907d1f4a27f44a5893f14590b16419910506423cc479a84e90f4a448451481bb21c60b147e6854f05d20bc420a9099224a229c4548385081a360c3e2911a858b20cc0dd82c5082a229c454840d111e225442f8838858b151441982550c8e145c2a684270852449416f87512132337c3e282c522350e563d2912104aa0f74871828705420a4c14f9099223641f47d289fd1456030a170c2ed05de0b9c1708fcd224a426485587591516029c1ca4241852a0a5c12043e5899a166a02ec6f900ba08ea1f0cd0b21310e9623b8caa873742ac7e6830d060e029ca04839b12b225748d8891b074a256c562828d0502446c7d28a2d20f90e9602780e4866300ec1d342418eca446a069c0d3048209260f690368483034c5ed81e9206d05be2b88bbe81a7092419880d30cc60e44918923b02de09041d283e10c2e127443080a11f4a2cd41f2840b971e01d45aa43e591de3ee41de83cb126a22445ad89fb104e21144808b6687c340dc069816f04820e94918839109362c445f243a58cc648ec9188391074a127420543a5a4623292120d23116a105be57c816f192105b621f816c824f0fe487140d3a06e0e940fa849507c20ccc85e85bd19fa2184199873d07ca30cc9ce824118424ef42f082ad0dce034c093881f1a6516f643083db21c63e4c13b825f04d616f224ad037074a07d46558c9d189e318470943a59afe291430f8b4907c2125492d8c33220a1cec6c990bd16c20f9c871886104be42645b983a50d3929165228caa88eb11d467d44779be6001470943e195f205bc647433184922a345d38331206e07dc0fd83e1217a2374385847716122c3c9ce88271b5e37cc6318c411c2a260432d8b82961f2c3c39d911b04f233f2646c26f20f92e9e46e8caa951b362c5464b0f81423e9413b8b60948b2f5c34cc005177d09261248a450d322c3c5d38c8d19c625e40b7c45902de4412671cc91191b25e457c4ba78492291434c8b0f174e40dc0fe8c8c99ab001420e4ca5975200146df4ba7974e07f45a84ba78cc2522c9fd84af192e4432588ce4b161a2e4224dc49b16612c3e5468cab18c637146d788ef07962c3c5888ba6951b32ac5469036993b366c0028dac98c3392c66a4c4f98c2313a34ccd8b0d31325e64c8ca50932325a646cbe513bf00145e34699948a09244ef86990896344234cc9df0d321c2c23b8c41961e2c446318d81078a2e9e5938cfc8d331a6481b4b9f85d642624efd03703f6277a546ce13161a37ca522c391151a0924522861f195612548828fbd08b1291681b81f513bf2d245eb8b0d177d0926124839117b607d481b469983f62d22255c4ab27d23ee2251d19d0b3a4452124c4a30492170e0fe9036849336442518249075353fc5d542498492170c5a58df718ce38646d889810752196c34c45c396a2170c5e38be7173a2cd425593e91301170e6df8d8f188237246c68980881702842058fa4849309246cc8c388493092485e910508b2170c5a58ba71bee319c70c8db1000a23bc4c08e17077a24d430b8861112227ec41389008b8711641bf87c9224a0c1418082fb1f9a42648558057000e25648e882370aab0c545d542499b2a364c1248c392209092689085c721561e943318f2f0642364c882824901423e945a8840b0b86291403a8d7288172e7c62042498afa092465a8c990cb63274646840b13bd092612485550a2253ec6e4865b19c622dc5218a9d1b1d36566ce8d95187332bc61c8dc69b3b364c8828d999b322d0c3bb8b4e9b3309243bb8be6849309246df4d95a20a364e22c82e105de0bb4173837f215644947e6909929f246322decfa520fa16f484c4d919b16128a6c6d3e91c65362e0ff90368947128c5ed81fb206d36261758acc8947128c6bfc209206d128e25191211c2a383c3bb8df297d7313c5f58c61800a31826bec11f206d355e130906a88ef2c2423b44859d321212584cd5708e62c2223bd01b21c611dc86b4b9f96ae01d45cf4d579aae) (q (ReplayFast.packedGroup 6 0x1084212d1150faa0c6a210c03104da030c4a28911099a33947e6893d239219fc7978f330ac2043c074910d11d60ffc3298521279627ac67591250f9230f421090ab155202ac9ca89f8884300c413680c3128a24442668ce51f9a24f48eb897303330bd484c410b9f4a00b4069907d006242f413691210186251415b89110216040c85e826d018624fc4b1802d0cfe25b42d1410ba17a448488a82b1024a33948868fcd179240dc88d881302161caa069d12120fa1b3c7d2867f0332445409182710186034c49e894701d2011c4f289e722362d1c8558421099a106489281171f9a17a45cf4421a22a19fc2d1859b0f861fcc2a29163224909c683e8fa51e623cd412a834304b609c4402909921c6167c2d1870109f6179c26085f510fe0e8c353948888331f146bc40d3a21a4454091867f1f4a1b3c105894713ce0ccc2d184cd01a60eea199c7c3100a1fcc88d912509be35e20ccd07d1f4a3cc479a856108424434023841904aa0d0c12d827117921b6c27b84eb2132438c74487010bce173c43f83a30e8a107c1998327033110663678fa50062030c4a289471222279c21286db223613843e886bb0e4242643768418884b3e949a984cd00f2034e028805301a5108683e86cf1f4a1364291812511d60adc12d8a112132213c20cc2eb2249105637182d70849103e3f294448447088c7e643e1822e0bac7e6909904ba17a449e820a859b0b342e384e905ca209431243dd93ce368489241ef84f625fc4878da100f23394892805303de3f321cdc2fd22490e5655490aa870b0ba47e64115822a02721a5c4d709410cd601f805f28f20a7404e42e785ce15cc543432d85e23f32094c1290b450ca61968b5885cf2f042ba8bac8543445489088130a460a82170c6e126a50ac627084d922360a865e4910c851f3f34129c10b206d08a608c90368207048481b40d39f9a0ba484c40bd899a0a8c14484f52236426488a87d119dd00b658e85c3163a0e4433180d3005a02f491d80a11f4a040c11490bd197e09b413b827b20fa438c69e911a84530e44331923b01423e9411487ff0ff2445488d84e119ce1db41a1422982060e44331923b01423e941fd9121197e08a484c82e905ce0bac16f8fcd0846449485580a70ea20ae44af91d904a646d420b910d081e449c47885b7050f0d9c7f042538f8641f41a186cf100a2f243be91150493148c886422984b609a483e86712235040e1c88663247602847d283fb064e0aec85e90ab020608a4136876d20f908a63e18d4123ae4724a0482b105663f34004869b0eb208ec0f8c1ef2249040e85590bd0722198c91d80a11f4a1f0c0dd83fb22420b744fc821323922584625831b04c209dc13d909921c6446c38086dd06c2462205ec0bd1b160d1457790bc817b198c0dd8f311e6a07c485e8229238202f42668b2f0afa092458591c50206446c3718c8c849306ec8e088a515b1040e0dd8f311e6a0cd48e2910d0dbe1b8c20c40bd845242f41c880a11f4a02f4136826104f641f484c911b0dc648a205ec4a3045242f415d90ab0cc606ec1fd8a55049222949068ed30682207c3b6915902061bac05e893c84930e44050866303763cc479a91c116160cd48e2911b221a1b7c3b2912713fe33842db8fe1039240da114d0bd057642ac1c8866307f644842c882dd13f203544ac91d104521854597868b123e09247d28cf3013213fc7e6806307c2446a124c2bb05ba42f47988f3504c209dc13d909921c6446c38086dd0e8a21fc356825284530e440508fa5123e098413d909922361c0490c41f185760fec16c90ab072244844fc8959236207c459782d520fa07244fa8fe083e302847d282d520fa1b3c01891da820741f410586e5221902f67988f350c9a15148e489e528123f3405c854f224a44543ac87cf0f6100b658e80d302060cb48ca81f11a4a034c58e810303e20cb412482550cc606ec1fd8f311e6a00b48e08229017a42ac21488a50f4e1cd437086e327be443483e9421127a4724a0482b11f9a02949cb40bd865a42f412a8229131a198c0dd8f311e6a470405e86e305361e9c9ef88a5198502f612a8229220a198c0dd824920fa3cc479a91c1065a48ec12a83fb011622b43d387350dbe1b849ef912713fe443405e820b0c9a24f42108a0d219e20641a5843f192d08a633181bb1e623cd48e083fb04520a1c37187a711824832143d0ab20fa022c45687a70dc20a1a114c2f905f635242c193f2805b2c740698249020607c419690bd0cc648ec3e1825507f644841478229131a00b483e84db05320a0414d910d1f4a426488d86cd00a61d942298c7d10d23352016c3fb04aa1f0c196828f224242f4732802d001a01c2147d121217a42ac44689f8848702bc7e642299e623cd46a4854505c107c619690bd0f8609541fd82bb215607c418c896512c246c48e489f905620acc89080030d2e0b6c8a2907c83e30aec19690bd04920fec0f88833131a3ad41c288a722421e4463d80ed04860a3c8b793df29d107c6196866324760a82081cb1d01a6040c0ff8329287d040e08182550722198c0dd83fb1e623cd469282bb064242ac85e903703e245b4114912105ba27e48e4896106321f243ea8d6d224a445414286fb0aa6462a0f8c2bb0722198c1fd81f1224208a433181bb1e623cd48e08321114a1934062851b0afa) (ReplayFast.packedGroup 6 0xde7d290bd20fa09b4018867f006e446c3648095099a4514364826d006225144a3891113ce33946d08fcd081e449204ad07d0d923e9485e826d0b461f9489282e1221a1d946d08733140500de83e90bd01d2443436a867f0fee168c266856104da00c43b894bf07fe23ac49e89450ca24f2c8eb91c9122227b467289bd1f9a14b42078513224a2aa44b981992155003e016800f0076025408d80bd052a0b5403280dd236a449c0098865221a13340c281571fc216dc3688037029502f601d811b22423cc479a907d017a0954092911b04e609748719099116a0af4031819f0c71049633f907d0216445412a86cf2956443401c8523024a13345644125a9564434291803b02362d1c855875705ce14bc3e187ed1f9a1df4a6591248217095408d803b1e623cd404f911b04e609748719099116a0af4031819f013a107c27780d3874617d205ed121023619fc0699115021604a405e8cbf064e345a05ec0d3222a1334092910d0d9e02f4501893f043d04a688d9115224200ec08d8b4721561d5c60f82e70672202429782eb02563f32069c03b02362d1c85586cf0eae027c88d80d3099a13d488683e1041644944a389e70831034e04f911b0076046c5a390ab02521fcc89286ed01a614bc04e8fcd00c6249484c40d38076046c5a390ab05120ce484c80dd124a090a04fc80509fe04a204ac00f00764484016867f1e6a42f404f8213012a095406991150312446c409826304f24264871806306de230c0f880cf04660db451486a306c24b148be85e7027507c6311903683131f5401d94ab0ede443406782cf0d9a148c85587570efa282c50791c92372001c7e6852f074e13340ab84a1006e3f82069c25500763cc479a811d144642ac069911b04c609e484c90e300c604be45a809d09de13f45af40d38eae047427f811f0b46166c29780630f861fac2a28fcd213244940038c371805025685e91210cfe034c88a87d5025e033c3b7911b1026062404a91b5049233b20c4c4db221a148c6e7412fa24242f433f80d3222a1f5401d8a2321561d5c09784cd0312446c40986c304a6345c14190988313445489094ab053a44342918b5a825f19fc069911505ce204c150829d16b5034e85e803b22420474a5e910d0d9a288c85580d3099a13fc213911b1f9a1f4c0038b0312b2472484c897f12c2018c81b8da10632188c89283011319034e08e91210b46166c2a283351f9a274c3e1829d023e1fac03182c4813f42f40078f311e6a41f4069825504d609bc12b90e32236426403186cb10960e8444d803b07b2027a08fc03b023a0c72069c00f0452448485e907d001e00b406984cd023e44543ea8125221a52ac4098b75224241f485e80d3099a4454092910d2956204c88d87d505ba04bc7e68e3b0852426417b9168825f42f488a8125221a52ac88d87d5178215941cd86cf0ea21bb42188da0824b148c475411f899a1b3c7978f330ac213d427f910d223600e410583ff0fa6250c4a385f92796248c8ec89e713d627bc390872513ba1a6c37786f10ef627641c58527031204bc0a140d3a242034c88a810b10260b9a085d4ab221a148c5e340d3a24241f401d867f0b46166c2a289d30f8652ac3f5910d224a082c3a8893d13ca300c84c8063136d003e0168fa501a6042c16a86712236047c12a826904fa24c48da909921c6449c88682df06c20db4246803305d242ac8678fe11f9a083c0538133182a0144007411f8ce2084c7d291210cfe04940f8811f0246141c248804d0c1e123c26941f1a24219c488d82d5008a2d1c06e90ab015e1d5c7e68cbf04fe04ae38d9098824b04ac091810d222a3f3402881248257136c886867122361b0c16a8045168e037485580af0eae3f34028812b024a4452095c5a30b361f0c3f983330a8a449450086ed15ad042e0698fa5005a42f4085825504f609dc88d90e30dba473c1b6836f019e32547f09127096633d4886412589b60ac48868033242e0492085d0bd1f4a448433f810b22361f4c0f89115102604ac283804d0c1e284c21480cf08a734d42b28d388853329c5e041f1a242446c36190bd0fa607c426684271f9a38ec4a6909921560bdc8928da1140a0c6a213d12122361b0c85e87d3008a02bc08780dd059e42ac3ab825321320c0c892880b1b421bb42cf8a010a8a2b5a129c6f30e42279c3dc41f1a17a448488d87d309b61d941298fcd1c7607c44a69099019e42ac17b880b1a55094e087947b0b45042e85e80451f4a448433f86dd021644543ea812b04a63f344a690ab059e08cc79b8d3d0fbe1d0439f90e31a9a34d460983cf07bd094e12980af222a011406e8427044e345a213d115101e1cfc5ad85650f7a2d72095c4db056244342918d27019e2eb2085d0bd008a3e9433f80e9221a00cc081810b099a109c7e68ce512164724003812a884f19fc7d28045015e33ac06e9125059e42ac21490991896109a214c7c90f5d109e10980690e5210863a1802a8217042c7e681f1808a168c3e1894d0257288c855410b8dba011410980af021e168c2cd8ceb01ba1f0c2a291250ea2042c84c8701050a01a4394874905fe1d0c65c83db0056263454a410b92e604ac60140d39f4a4484016907d00621b3c06990bd04da030c4a289471222279c08584cd19ca3f34210911b0fa6368467781f0884309b4061893f12c6))))) (q (q (q (ReplayFast.packedGroup 6 0x36c006400f915a0a5c55889c9046646d42668869108a01248869127106a3f82006c02d001e005c0068013082a41f2009cf351e62003416c80170076046c06e8095223602d405781b9168e42ac00c911500261f9c7b082e7070219bc995918a80271b2488a8fcd224a1f2c2a3875922c6285c4bf801304aa09cc432890721c5004e3768cdf0e4242642668289002502563fc86d70161006600682d9002e00ec08d80dd015e3f3405a8b47215619fc7988f350ffe027c08580951ec2167c88d8f891e164434175803921321bcc67491a2801b005c1148017001a0b6c3b7911b0eda0a0c84c829904aa1b8c10990bd007619fc7988f351446006406e90ab015e02c47e687c31a16254c8eb89e912c202fc408875d063e1e9c4c6853d0d5e358a05fc76f22361b8ca5e80bf221a44943639163160615141f2400d802e08a40064037a17a3924855400d802e00dc88a803b001a037405780b5183e2db42b2857316de4d2c5ba400d802e00dc88a907d217a00ec33f82d3018a42ac086911b0fae09bc364810f0eba045c266800d221a12440cb86e1195204ac84c821500c61c1c09489390d7e20ec3cf412b84de0492094c21500c61c1c8be802b0f12059449c881f1fc2073475181bd006a082422d8e38824b1b243798cef1402280c8eb893f047600048a2400d801a42f208bc26f0fae0704006910c821f446c36490bd04de4454892881105ce13346d08a011406472449f8aa900064512086c2d3215600ec7988f352956443408691250fc20b9c2788501022e09541358c4321c621fc087411785ce1334a55910d11d615cc006410d80763cc479a87cf021a13c4280800d04aa09ac12b90e32132212c087c8b50be900360069420821b00ec079825504ae0274031909881e7508449e91d723921e748c690991f9a0a442974037a0fa42f401d87710cfe158408e8037223609bc0878f3701ba42ac05280f3224a1f949b085a30f4a3e24266810c821f19fc08e8037223609bc2b0877105a642ac07991250fca51142d18fcd099a13d4053810da21a50841ff88eb127a19449e591c913da0ad44de875b0a5903ce01b911b0d9209bc07984cd09ea36848868a03127e5082079c03722361f34137859b0382151488691631862508201bc7f71839005e7988f35006e0b6400b80450eda19c4371825504fe446c5fd9125012a44543e58d7d224a42640228a2301ba42ac05787591ae23f3204ac2d902461ffc05880dc802f00dc7d2907d006203cc88a809522360d0c27086c9002e04347e6810380a2396c03c4017812a446c1a180f3222a3e9401b82d91e623cd400c80170206141c02386e1183632a499884c30ebe4aa43d3410389c20ca41734095806e0b647988f35125612dc337809481e73e9483e803705b20c4c3b8867f1e623cd42b081230ffe09c42d1859f1ec2133426082cd0cde42ac079911b0d92040c3d5811717f63f347c4910d0a1217dc175909916261ad43ee930928f9040e7d28f610cde03cc88d82d902061b7c7c49127118a44343238f0b015e03740218fe10da64e7c60a41039ec219bc16c8f311e6a02543d140f385b23cc479a84b7012b47040e39036806f3e9433f8f31006e0254081812501e6141c2d38a3712121d7440840f3820644547d281252236138485e87d70eda1f7c12a86e305b6084c26d910d00661b1c24390990502438c087875d26c21c1c3d380f3119a14f457e8a75079e2b9a087d0bd22364494087828e824b1db412a86e305b642f469e828521c642640298c0f224a25cc4a88911206e07245e88fe0821f3e948868765017902fe3f29360812b1db412a86e3008a0b6c10990bd1e623cd4511801901ba42ac0dc80af01623f3404a80bf10221d743d387bb0a7902fe0228a2305b60374057876d050a34fa04acfa50f861b8c7988f350fca1fdc892911b012a133405e910d009a32a499491fe817b00cc3638ce5288e368204acfa509b6166c88687650a8a00cc36381ef142e458a01bd0bd1f4a3cc479a907d006209b401b80cb017e033c04a9115017a446c3eb84e10d92121c84c8215021e141c24881970dc2306c65485f109861314249917d02ca24e48e0813b103e1afa087c0371f4a41f406580cf012a0b8408740bd806e032c067809520fa42f47d281250dae445405e87a326c21d8489293890f9e114a092c0370196033c04a907d1f4a2f24087d10d222a0ac485e826d0776014414740959f4a42f483e826d0062043c7e6809522361b2409286e1273613342ca8ce526c20f744894125a0fa3e9402890bd04da44343b283ba812b41f485e86d70fee03a43d19361221a1d8c89286d5215653cc71240379f4a42f483e826d00623cc479a8037222a025488d87d709c21b242439099042a04942838491008e065c3708c1b0cd2130c26084c522fa470435f86670f4e03142498939103a16ba092d11b1f4a445427082e7175a20442b287bd175d025685e907d012a133436b911504da02f468b8731024a4d84a5980d50252443424891e90cce456452c857314b904a63378f311e6a23ac1dd8573009e014452e8a5f22fa3f3495480b8824b445405e91250f9e2f8205ec4cd04da00c43e187e10e7e449465f82d3215652ec18d800929a1025685e911520fa0b9c5e482b10fc2443489286d504da52fc1dd8b6b127a002416991c90729) (ReplayFast.packedGroup 6 0x42ac8c683848093004c892800d0a3a2ffc50791b91416475c2bd910d009227f484c4049800209fc16a91b480274494006851d17fe282c8e491d7000241f400990ab231a3f34174909904ba1e72009c00d0a3a2ffc50791b120fa28b47d2897f1416475c3e28001042e004c84c825d19de01c4545820b099a00d47e6910d023602cc7f0805f09222aac9a04017800219c400b4037a19e47dc40c93e0802f44848928001001a005c7d282a320fa1b3c3a8851d1e623cd408d80372156012484c86f5013e3f348c6892512be2b348ec8831109e1df488a87c3016313fc08f8cc7014221fc56f409f8d9e017c297811f099a13e488a910d109e00e44d384a080930ba40168fcd222a46348d3884e806f0a8c83e86cf0ea214741658cbf05c60b7c7e69099159a1bd401b91150f8e213c2a38ad7141500de08d82a3100a13fc6638b0107ea028200bd07d0d9e449400080372156005c01886cf05d2088a01bc6cf0026005e84c825b0b11004e16f80018092445404f911b006e004c00b800d217a1f5c28e853f0eda443412a82830d8e135c84c86f30e42280450191d7134a08ec00084a0813f039c01bd07d217a00dc88d826f00924454009800d0a3a02fa01bd07d001a005c0098037013e42ac85e80b12132095c28e853f221a082c475893d127e13342f4896310f23f341528305131a0c5a058c7e10df61d741488879060602c204fc0370026005c00687e10df61d747988f350a6a150468482d308360bf43e0809f22e20a9443c40378092445485e91250f9e004c00b800d006e039c88d80bb21561d6429f876d221a095414184d70d8e094c84c40bb8092449401b80e71022004c3718017007e084c88a90bd0f9e312c0068f311e6a0b4456982330cd62c9c14c8d4d21c6027c43588bf017614d420d40e78026005c16d876e806f012488a8013217a003428e907d006e446c13780bf8a7e017661a910c806f41f40249115217a44943e7805d1f9a00dc4369098806f012488a90bd20fa01747e680130dae44943e780170d9602fc01b830d04d60e7487140bf802e018c10a8c4b002600ec68481c5028d017685e91250026005c006851d00ba426412b853f017e443485588eb099a03ca05fc2d3197e0be4152809e80bb312c0098017001a3cc479a82910d961c0410a86d7007602bc2978a3f09e2140409c85f50f0e218c1154049812a004e89080490026204c85e911b0fa60172054c263063501260098049002e0034890911b0a3a02a405f40dd8dce03b2054c11d0a721b0c85e87d30a3a037484c82630de602a485582cf01ce0a6465f40e7859e0bec04f40dd807e084c7988f3500c60a0c4ad83030e0e027404c81790b1615dc27784fd0602312c2fa918b220a28c41d181c518721edc04f40bfa242446c85e91250dda1d443e98e9117fd02ae02f81148027005c02480130edd02a63ab93ef0f71012689090bd009244543ea800d20fa1b3c28e80a92132095c0559125017e3f3417e90ab0eae1df45058a0f239246c47aa800300e102fe3ea94db063632f495740ab84ae1b3c4278a0b141e475c8d88ea7000201c2054d121217a012488a87d520fa1b3c006851d01520c0c17b8fcd21561d5c8d480068153448485e8049222a1f54407805d801a036c0544049a24242f483e86cf002e003428e8f2f1e6600ec29b811d221a00e4024911b0fa609bc03888eb176224f44a18947099a475c49191d913ce2ffc95787830efa449438f86590eae1d4c3aa90ab11560bf45218a4b1f9a264c4ea8d0b1cfa4264098814300c6061404d4049a0fa00e489090bd0d9e3cbc799870f005a426412b807111d62ec449e89470bf6475c8e491d91042449405590ab05ba32fc7aa805d054a002402490e2815715840398f2f1e660bf47e680571d5a017411b86f709ce26c44ec838d05f64412016c0630522047a00bc02d0156005a05ac261047502c68b887c081573e9404a9115001a147429f82db0eda443426c80ab0a0e03445b540ab80660954142909900a601e4485890d23ae269425086950475025629d800c805b448485e800d005a44543ea80130152203c4098017217a473c69e8255013e0254855894d060a3f32054c0d116e900b689080171f4a42f4006851d0a6e44343668013005a446c3e9827b0eca33fc2bd402da17a448401691250a6e443401991cf1a7a095414290e32132014c04a90ab0eae027c1828fcd000e52e42f4895912164744683409fa17a26342418d24812b02cc3b482c705f62abc4c68d2480931d5c366893d128a251c8eb91c9056e476411b8f5513f212943c08389070e02ac0568659113e18d2016c537221a1b3402282130a3a20845058a0f23ae47248dc89730af6426488d8285239e032416790ab1896001c7e689f900d21ca417f802b06a6102200bcfa5001a005c85e907d04da006628e853b0a7e445488684d911d5005e85e912120fa3e94018826d00e224fc4b18425001a147485e912120fa1b3c7d2803104da01c44a391d91042449449f8963128a0adc49e89152392475c7978f330ac214dc88684a109ba134400980171f9a014400390ab05ee426417d8ead046e0c5c88286f7071a10fc2eb80e301ce272c0548548802f41f485e8fa504da32fc0188071127a47248eb82fd060642ac84c82a70eae014c1f482b3046e349418282028027)) (q (ReplayFast.packedGroup 6 0x31ca000c3230576111c211946b06c6495c0fb83e906c20b741ab82230562031406a847d019e0fec22d82c70216093c0008773085e310c4c38e9513222f9415e84428563111c15d946b08460d8c92b81f718da0fb422382bb28d63ad4453842306c6031406a925703ee0c8c1ad83e906c20d5c16e8c010caa0b1c74d824f00421e2415842c785761eb41838c4319e61c32162c3df19d90af69e98bd285731954a08845f07be314215bc19704de09b47bb42238646088a15ac9df16a10a5e0dd82968447111c15d88970e9a0d941b183610b82172416e860f04450ac66358c2f1c6a319a153c60502d211e431542a198d619746c24297914a501214ac827115e118c4494293995a3224658845f18ed0a3e2238efa85170df452082dc850f2fcc61687190f6900f601f803d06f909fe4178774802b00540d0427d8432084c1bb427190f6480a133c8d5192505962278164849727bc4ee8e1b1a0a0ff46f342499dc22b8200ac1a50c3a027400a803f1ce1090e10c86ab04261af442883768483217c96b40ad815a264a11ec37b0c5a0de211dcb9b1c422e62119c7e30bd603b200bc28d002d049612e8124845701042e641999382343208cc3cb0331042e08c810a801f09ec0074229864e21ba04ac283012904260848330806f0a7c01b42238a7e0b820a3cc4b028d080e134848684031b6444141f38b5a103444940fb989603ea0f8c8a9276107be5c58be51c6a2da2047c61d011d069e1e8927682b7169432c89da811f0f640bc815b011e069a0f2c4990ac6411a0e3d3932296223a0b6c3cb00ea05b209cc5fb0271071638788270c7905b630481f309c904ee2a1816c82631964098407b9d1e278c03d401f827631a200dc17907c60692008c01100422e8a008cba30036004400f805f017507061e6871908d906e65f8800518a906660c28a09078a35920cbcf6d201a09d47f4418995ca2ea20b6d4fd1acd0596a288d2882970f3c477816c8277314c0028bee8273195c2564133a44a35aa098c65b1bdd04be5048bf482573dbc4c790228253198c0f693030d19046e5db80751661034e1d080d2822f10a45ea4115836a48e200dc01b27cd044e12f826321b5043e4338fec821b13fc967410b833a4f62083c28509fe00fc788406180c2293a079c831116a5092073c87f111622d4901806681bb04cc47a40c38426037205fc5c5009902f633e8b9681774c148b940b1a60a0792052d1b90da1025601f820080f728fc1db4071872216340504067813a028430f8ade80cb019c083405d989608aa024cf2b1e3a16dc7364027a3921e7200cc24b0841005e031803b023a04ba009c19d2065003e26f80bc801b072c0e3864c8003000400980170fce1d7400c841505ae1b8c7d287a1001e446c0068269173d003600080170032009c006400f8df6003a013c4151f4a147429f86710eda443488d827f0526090436380330af6426487189a3056e26b402986f30e4500660098001002e1f9c7988f3520fa006412a8d89004e3e94175909904ba446c36b85e310f2310c280887f0bea00de01d811b1169009e83e825b173d006600b80130002003400c8fa5004e017485582eb213241f429a82f11f9a012488d86f3006e1a7c8d140498eba1f9c36b86fb0bc615643e04019a0fa005c00c800c804f025400bc01300020034890802722361b0c28e82e52156083c3ab804920fa0b540328255126246d4893910d091a0bac84c86f3002d0196024907d05ca42ac3ab851d00e23e9417590990de60b5414a91b5221a019489382eb21320b9485584c705de3f3405391a3129623ec4d282b923ee0a1c2044071809241f416a851d05d6426403d91150d7601c450190e3134a0a4c2bd91b5221901ee28e85370d6a4432038c0530de61aec2708a01140e475c488823d00f60e0c7f08367219d0126175909904ba0bac84c86f305ca42ac3ab89250659009e0098001004e012484c405d80020b9400940498df61fb4890867120fa0b94855875700ba095412d8fa505e23f3450a895900e201248864071807201c204fc83101610176338907d05ca42ac37d87ed05e23f342f4893d0186082c7d2910d0546012627c8746804f004c17580008027000400691250026009c20a8fa50092446c02e909904d21bb47d2851d0a7614fc88a910d0eca1f2c36388cb0af501760008013004e09fc3b64049800219c401340378d92147429d853f222a443401c834a804f41f4009800d0092446c013909904ba147429d853f00ba4452013c013013e3e9401b8001001a0a2465f827321c6018c10a803b057a312c013819b26ed027e006851d145a251415b857b0a7e4432024d07d006e004c000800d0ff20124855809f04aa029484c8acd04b63e9408d8345098e11bc18840a580261b5c00087f9224a003428e82e90b723f34266918d12b246e429f910d00721b54250409fa24a32fc151828b1f4a42642df894b0a7e24fc105910c8093000400987f9006e00347988f350ec601248f64071a3623b8a024c9411a1100de00982d90001005e13390e306da0d8401b8fe08027449489087510002003428e801722361bb43e28bff1416283c8e489e52372004c0248fa5052a00fc0389099013e42ac8c68aa90f623f3405285450225027e14a8be905921b9c3748cbf224e443413391f721c60db47f0407185be) (q (ReplayFast.packedGroup 6 0x61f683e907d601c408d8001003e19bc5d088d50f2a230c45088a311720cec3c7924706de50b410b80ed101e202c02e810d04021c040858b368237007c46a87951172230c33781ff248d00061ea80008183194c3288dee8003007c3378071174223543ca88c301b6209c45088a30c8e190c45c8e6706760fac45680010d521e3c923836f08e250b410b8d31101e202c2b0870f00ba08042cd86211a3a1bfc2af816701be030438581d7126e27746318bd710e62e12060c0f904762f4c060864e80e30fb41f48b5107d6007c0b2867f03fe2ba490282ab11ae036c30a84fb00e212bc5b482b517ba046c0ad4165803e116c06d8a4507aa2f9407c81b910522f4c32881ee820b1a645a440f7836611049e48e0a803f041407b83e9003e0cec08281eb02ca236c65b4165820a07ac06a8165045a06620b2c10503d6077400f896901aa3c84116824715222a4c0b2424783d629fc625816511be2a8454f8c0127a633e2116c01f020a25a406a81eb0676312c227816503c2085410982170d020e9c58d4105819e0fb41f4822d020a2d9a116c105003e00041f483eb07aa08b433f8a7b000b001463c422d98f233f466c82a1045a1104664400596ca00145ad422d83663a042c989eb27862fca082c0cf07da04120f8c0f917b104165f3810517ca07fc0cbcb5101f22f6a082c01f01b60f541f581050002065c5a682550542384c34988df00e207c20cbcb5107aa0fac06082b50366164c59a410580022e7200fc3ed003e07ac06a810501ee298c5338164820b007c0da81eb0cfa000408281970cc6073419e80cf01aa0fa41168aa302c908b6123866303d60924a40868e832f041400f81eb032e0fa406a819995462a940b24197820a036c22d8197003e036c08280f70e323c840ee83bd17122f4c5ec8bc510ae19442b98710820b007c0da81eb03ba0ef408281990cc6073409e8f2107d23164a008cf88333007c07b801f07d23c8406d810503ba0ef422d82c516a62d845ad82c10b09041600f81b501b607ac33e80010332198c0e6833d019e03541238249045a2cbc082859c849309541b681eb08e611ec0f08135074e085431b870c848f4a7423983908333007c07b80db08b606640dcc3df1781066600f80db00023c840988199113e036c09883bd17a620b452d8a3513f622c43bb8bc683331c640ee83bd16f62e545c885730551007e1ea801e832f0f7c6fa401f819e065c5c38197003e06e41f481ff291611ec523860d0cd22c1c72380db15aa4d4c279819906de05ec68141b9832e2d340cb8be300020fac0cb8b31173219745eb4197819e065c0dc8b3b0cfe036c0028d748373065c5c483e907d6065c590801f077a2e140b18d830cd2091c74089ef13ba2d4c5bf86b31c55065e00f8197148e15840dc8249160e391c06d8497104e32d48aa8a3513f626f465784a919310926000867f000a391c06d88270d4a2e420dcc3eb0cfe036c0dc4197832e2d240cb80db0d31065e0cb801f04920fa41de8b4b02c60a1c4f78e81169d0a1e305866913ba14148aa845f0d6631c2124c00108b60fa43058669077a036c12482c51a2e091c34389eb13de468428a93630c1e3332124c24917be38d43298bc48493215c32a865d253e0f7c5c8419787d2007c1f58163077a116c06d8beb165a215c3018b330caa2bb415c8711104e2ff48de8bf6803f033c00f415b97a62f0c5db82491815007e5f280cf07d200041de801f1b06056c6448c6f1906321c44f8719105a19642e58a3501b627ec6ec8c8482b7007c0ad819684ff49245e94197800a036c5c0401f82b60fac0cb801f01b62d3c657813117a6227c42b83bd105a149c51a89fb11621ddc5a1401f832e007c06d80051bde2f1441686a4803f00140cb8857077a036c00f8def0c5e149a0cbc001167a000400280db1721056e1f5800102b6033c200867f10821a144f591a117322e1c9b18b4c82b70fac1f48001077a033c33f8841032e360c5bd8b3b171206cc44f8d4313da27bc4ee8bd313f61954339882d050e149c9248e1f15b609fc0ad8a5b116238a4429885502821d545478926832f215c0cb8293169e06cc2208c5a85270a4c14b8ca127a62fb214bcbd310ae20b445980db16850a4e32e8bd30caa215c33f882d15d6036c59641979736350c4f789dd0a4e192443a417b832e0adc7b5827b1fdd000614b8000821705ec08587791aad000622382bb084651ac00081ff0525088e3b987ad0356036412741f182363dea0dcc1b918d505ee0858f8704ae3e42085cf990ef241c2000c001089207ac419817b28ae035407d400187da111c15d946b08460d8c06a925708fa07dc06d832300020fa4158822306ca0d840f8810b055e11dc64f42b188ea31d2000c4470576108ca35800103d60a4e1b1925680030f540004225978a15bc5dc41f185760b1c16e4021888a2fc2000c3ed0562111c15d946b1d6a229c2118363018a035492b81f7019e06ec0f883231aba0d6c1f4822306c20d5c16e80010042340407c8c768043181416382251d36093c03480210ee61e243e085591c1a15849e589ef13ba0a4c07c8be28003111c75a82bb08460d8c06d946b01aa495c1f4822306460d8416e845d0ee20ac4302847d11320fec22d86550002350c4f689fb116222dc217898b236246e42028fd7210616dc8fb8cf7161a) (ReplayFast.packedGroup 6 0x42e2ca832480b7349400f805b1a8a4f4c6aa8b7901832af455f801f0ffa2dc4640405b803e016c5bc874b01de320202dc01f00fe17446408d1f1caa07a45bc4059803e03049d480591a26347c02d8d450216355432e8f211901042e02d8d450cd20f2400f8f2119021a947ca8827027a042a02dc01f22a24f4c4f589ef1aaa468490993630d422b2c64040599a2605ac08d93a9003e18146a98c811e423514328915113da27bc4de872713f6484c1f6815d078a32fc02d81530b7625dc0c68497104e01cc02c4153836a04f491a815282bb007c8a889ef242627b44fd89bd0c0a063c815813d11a2236c0a9d45d1aaa056469b411b8182344c0a9811b1a89054e00f915113d646849ed40c181822afc55e8c810892138c5bc40c188b64eac060411b8b8a354a060c01f0c0a03046aa8d4313da27ec4de811b02a604f492b866d28de35146a98d3707da12240acc01f0caa35440ae85730a56189c68741538182355408d8d13003e18146a189ef2426195494582a7077a0f1465f8d5302a601cc00f86051a8627b439386550b7625dc24b882700b317bc697930b00b234da08dc01f023604f45c981539caa351208dc01f28de35149e98d12818305a40dd801f0cde344c9d4821b039a354c09e83c928da484c0b189ef0181042e47c937a811707a40da866902b207345398a7102a615a2044c5f90ca2059a02dc8db07d21c2200fc0591a96007c692866316f248bc6a5801f1a4a23741038d451aa6352c55c808b1a6e14946a8405981a22de200fc01f1a96354c02c81bf183101666a5801f1aa6185c55e8abf0116016468f8b7903fa03442ad8abb1a6e35442558e2f1901016602c83cb078235ec65f40599a9606ec00f8d530c2e198c5bc81fd14362aec02c81cd024604741f8888706da05ec65f40599a96185c04588ad03fa03442ad8abb0f4a34dc0448d50803f116c6a5810b079e016468f805b0376352c00f86630116320459c89d7039a2bd4689405982160f3c6a5801f0cc6022c76e805919022ce452581b513aa39fc0e6410b821606ec434845b1a96022c4568c190c3226bc0fc8b191f4e00a453e859702aa32049a68b148217352c045801f105a21a422d88ad0216046c55c8c190c322c6453e841d1a3e2a1495e8900823707b4102410b88b6352c045802912aa07e458f40f183d2032c07881810e864b4a06dc9eb018345446a2408787e207ca00fcd45065e2ae426687a902c62c1c29b899a8003033c000401585ce2ecc0b78bd48003005400f884511a2356408d8add000219bc16d92230e5d007e00f808703d62d42043c087003e07fc5ed4087867e007a038c60b034d007e00f808716a1007e00a807111a2007a038c001182200540388001002a099c5f08be5039e000438a80db148a180c5c58b9d0f662f1a038c8d7003d00560008071002a07fc60840bf962e0302038c071017d03de58b80d5018a032400c83b881930354739407197b601c45f340c180321f62038c01500e2218432a80010b8a2f4c06081690c5627ac4f689f1143e0324191844b0306036c4fd91a10b4a19545f08bc7173a1ddc7198573113e06cc54e88b103a219d428780df179e3c2c3d582950bba2522060c01500020304608407180e22f92064c6ad002901c600a81dd01b601c408240bf817e0052038c01500e203e405fc1dd16a101c60858015810e036c00a88dd0cfe0ad45f24015802a2e2a010c141027e23d200acbdb010e2d445f3802100e200542e2865500420c8c00081bb01b60d6c38a811b088e501415d88db113218ac4f689fb03920a2c1138231017e105c16d944106ae2f4c5e38be114de2da42b98777230e3b3439c80c8804300545378020818307dc59a40718cba2e72010cb3514d6091200acbe5010e03dc0108b3b0042005430180f9018201c200ac015185d008601086690b6205945a8816b0792215c00080f92056238419d848108720d741e985ab1bbe28ec4bd813d005e38748aa8393039a1b140d68593118d059600a8b34810f0004043402180422f6a07bc0db0749021e1918a7680432f9401081eb0002356c00088e114ad0086010808701f2322c15e8b4e810f008400a88410002021c00f88e106761204060cd870872350c4f591a1191626042238d60810f00040388439168224dc4f78e810d0a454431492b31945008600a8c2f002a210463686550d0a27ac8d08087004201c60008070810f2fc49b184471875007e0008a56802b07dc06a894f01b6005433489891e110056191815703ee0004510848b02ca07dc00080c501b63c644a7815701aa007c00a83a5010e36cc65980f71b0900560ab8b1502ea017c00a40879716180c060808703320894125866483332f4c416885703320f1c5ac8c5f16b5021e30e8087034a05cc015cc4b005506663bf8bc709322eea0b3c77707ee51f200fc1f7003d059611381e3197620520adc37d026e0dda08dc001051d036630d824081930aec42f80c9082e224c3808c5c81930aec16e81ab01920364111824f0df61682086c52f061d042e0008c1080e31214240401f8e2a000606783ed003e00040f5807111aa29fa038c3e90002007c06a92ed00e20dc408592ed06e219bc29988c5049211cc52981348217042c46182d92905042e00f92ed06da05440f580d508e611ec45e81e105ba085c07d407192d2)))) (q (q (ReplayFast.packedGroup 6 0x57e35e816682a318042a54139a65e0a5a060c8cf018104ce01c8ee28263085415b409f823a027a097c26304a503ce15280f281cf0a94073412980020a3a00cc2150031040643085c507b62f4c44881c51129006e322811502f2006c0d181a5007602741cf8ade81f703b40a3830a80232fe4080866303da463c2c7801115f6008e0218151018a0812008c0fb020204bc011800117562fe4021858f03da04a457b801082532fe409e882d1cfa17f439389ab146a29246138e4f1b2e275c6b740fb820204bc01188d300022fe402181ed0b1e2bfc008c15102ae004407d81288203008c469810117cd04a64698bf90086198c0f6918f0252200440380c522e602ec0c0824328ee0fe2080c0c502620d7c097858f17f2010c25880011756198c0f6918f026604a409c810114d6057a09cc139178607945e64139883a181c5e7413380462fe402181ed0ff6201c09980eb042e06e405d413397f2010c0f68213040d04c60978bd2804707b4a458bd30b1e2eec098835f00022eac01181ed0cc61a3c2f0917301be2fe409e817f139a271c6b481ed0cc6501c5e7413186be2fe40f686630d1e163c2ea86910ac217dca03948b00022eac09e918f17a604c40998bc316622f345308a65093204e44dc8ccf171a4c3440b91d28267163c33181ed231e2eda098c1ed2916198c2ea868f0bc245cc06f8bd30d2215842fb8bf9027a04c415d8dd11892375c28882bd12521e4c09942bd937a1c9c2969427115e40da15dcbc309762f32097c1b503da143208cc12f113a04645fa42b984ba3e2a08cc119187d086610c821303920dea078c0f107f1059e0b385ac803b2d4400e8be482bf057c0a8802a816f05440af80b6856f02bc034802a827f218409f42b58a9a1d9a158c67b0aa10abe186839d06150aae0d681a28553229468d42a792de0eca150c66f108a459a035c06b00550a5e35485c511d10a561b5824883ef09041be401f83ee007a149cb63003d0326064801e81ef03dc00f423d847a007a119c233003d07a60f4801e851f18ec00f428b98ca007a117c22f003d08a6114801e850f308c00f4267a882007a127cde1003d092e6f2801e84933b4c00f418d831a007a123d16d003d05660ac801e848b1e3400f424185b6007a11dc2cf003d08c616a801e845b0b6400f422785a6007a06ac0d5003d0896165801e84470afc00f4221844e007a10dc327003d08463cd801e841b08c400f418781162f8209cc5630932195c2d2813922ea26ec4df92411356061c0bf420782a2081607d80ba8403278400f41fb981a007a0fbc157108a30320f9cbf9027507be3808d1883d719bc4644027a3ae009a064cc4b019102fe62580be81ef312c07b40fd989603f2043cc4b010d01ee625807a8033312c00c40bd989602f205dcc4b017502c662580b083d3312c34441e3989608820f0cc4b19810776625885c83af312c66241d198964df20dfcc4b260906e66258b04835b312c2bc4135989604d20d5cc4b1d55069e6258eca8333312c72b418d98963b9a0c1cc4b147d05ee625840682eb312c206416f98964aa20b3cc4b107105966258aaa82bb312c8be4159989645620a9c2751fd5051e15d801e827f187c4494117822e21dc09f856d177d04fe43b8bbc81b3312c06c883682431e5400f411ba85a007a085c6b90d564572075c2dd003d036e4528340818b031400f40d19d6a007a067c021158102de6258217016d030662588c3108e198430b86fc814718140b4843f07820d740c940938642007a045c0cf003d020651e801e80b7198c51240558d5a007a000c001003f015460c80811aaa007c33789a103ea2de200fcb790102355400f805b01162afc55e8d1f1c7a35148a889eb23424d8c68981f5246e147c50c80c11aa5022e02a8c1880b7015460c80811aaa2afc02d81611501016e0408d550cde022c075805a8117055c00f8055011635148a889ed0e4e26f432881f501023554068809318fe31f466b84990ade3452045c08b150226ca049c1f50c3a024c700408180aa2afc55e8b79183207d471e8d45014620b40408d5281472de402a8c1903ea007c2d8915112ee27b409e89bd0e4e27ec06580d11a6e335c0ac872d1a5d016630189051d0101565bc8055014601646a985c501b603c62288fb681b7351402c80a3003e034469b8ef513da1c9c3298861037618141a883db1abe11441da83b11a9e0bd416f82f7028d01560518059003e01545bc8b71235e320202ac0a300b2077400f80551901028e0518d2516f207ec02c83d51565028e68f80a300b2007c06d8d5514f22afc55e8b7901e2320206dc8ad1a3e116c00f8b790e9632040b489d116e246846a985c501b5028e6f8843900b22de40518c80816b0834108838e8043014409f802f0b4a05ac01088fd12322544028897501ca042c4ec8397097a02d2085c97112a2216442d834f016a0e3a02dc1b51889016602c8d251a26016c6a98b7901a2007c3028d370ca61a144f792130f2604f41e080cb0216046c6a286690c2215aa08dc01f0c0a05ac69b86530d0a27bc90981931a5e01d465f856f0b6212649c083f1203e0484873410b81960f0400f860502d634dc329868513de484c0c980730f2627b44fd89bd13d6468430d85c51a8a160469d85650e6e45d43b88497021605646aa874b0cde21148b393db1901) (q (ReplayFast.packedGroup 6 0xbe487f8037212e1bd485d907b06be08ac88486d5041624f44a391d713ce033486e819d0222133427f8da1222d00b601b802d212d00de015803105ea03aa016c0312176004c83d802d12e500c683d80311f46004c01582e9212e16fc016c02d129500c6015805f002600c488b82a3023d00c683d86c90056087c49e82e905c6425c01390a6802700ac83d87ab011644440188fa300be00dc01c801315860a7c0308fdf222e2b3c01a86c90dda4bc44a389e70e42133426b809d00824422009c02b00623e8c01b809b031a00ac88880311f4600dc85d87cf016641ec88b803b0116004c99e84cd024902ce152809b8026042201cd07b007242ec075825702a500e612a907b00c2445c12e803880c341ec5618fdf006a022c7928f270356442436a803b0a5e03cc07384cd2242200c2da911f27421b4201bc02b20f6437401b826b04b2013e85d803985d2425a01bd0dd20f600e47ef8035009e00dc01582f5212e41ec49e91d700c1013e83d80391fbe00d4027893d006d018611c8b28809f47248eb802b214e03ac174879d212d00e601580311f46017c0ab80b70212024c0754037843a41ea018c037217600ac83d82e9212e00c417190a68063096c0188027127a087201bc31301d641ec13691110f9e00ac17a8176805741ec7e58037217600ac7d1826d007244442a387cf063625944b091b113ca273ca5f402d927e00b201ccfcb006e00ac7d1907b0ac242ec1368031011600b44a2893f1222258c672831b099a1f0c763835f0b4500b6516820b222e03a4884402b806e42ec83d80390056013c031909704ae3a9c4a5893f041644240748e23222d00ae01c802d007600dc85d907b0116062488b80610136043401d90bb20f609bc07580b3005604b40c281651fbe00d497880350b31027e00b90dc807300b401b80eb217604347e5907b0f5620341af87c3016652ac01c806310da425a01cd1090daa00e401d808b005604b404f818502ca0cdc7ef409f8076026c39f92d0805b00ec01b90bb1f961eac045802d2222151c3e78bcb22d2157421a8015099226bc04d402d806e42ec83d808b0ac200b412a81330522018c88b86c906be08ac884820b128e279c6d084cd013d04ce01682551f9641ec84b80571d4e252c49f85610116082c884853709ea027e76385a2805b00dc85d8fcb20f6022c016909700ae095c753894b127e082c88484f516ee0282016c03b006e42ec83d808b005a3c4488b8061899a13d4364826f1b42442450180390d6100de7e5907b01163c9479381b71f4600ec11290a7231a25648d891d1006e44440308133013e425c0168f13002e445c27a90dd0d9244241398cf08267095414481a4813f3c947938a8b04b2097486e809f222d01864039120806f06dc7d18225214e3f2c8c6895f13d217cc88b895923a246c401d907b0116448401b8f1309f204ca01bcfcb0f56022c7928f27212e0c44545825921ba00dc41880611036480a099c133221106de7e58051224206dc045822506be429c3fa85450a8e4444403859e836f014411290a70fea151c76341ad83fe40ca0d5c4f900c244820d2ca8b212d019686e888700c9068e72490a6834315143e0419583923f7a054d0bb0152445a029c26100a610ca0c6c28d212d0626400912082ef425c2c3897280eb028403a8fa282a70bd484b411180be04445d1413fa046054c7b74007814e001a091c03b015e079208ed0bb222e1f3488e41158fa21f5c85d410b83ea0ada05ec3e7027d01ae3a0898280cb0a140f740619006221c5684025837a02c403580bc803706fc0e840058c3207e4002801b004a4a844d7811d0196048c03081ab15e10186085810c800b055c00281f90cc607349288114800b05dc30c801b03f20d7c03083ef253a01949508187057a19fc80385550009019611680610c3207e400d92a1057a0e444d786630cf20624062806502ae348c928817701aa240c1af937b0c8a06dc08a8225046220f40c682151d36018c155418d862214a40ea818d032a06b41348aa6831b068c15885f509de1672032d25103f2006c30c92a103120bb414989af05d203145958187057a198c09d815724be0354481835f26f624c441380650156394441f40658c32068c0d680650c6e39441348a9b15322a843ed8a9683130fbc030cc1700c1006e15e8391135e2c640c487fb021a006c030c15703f218643318679039a3a8474f81a1034a0182086c213042e03aa00dc10d135e0af458c859715e607e430c86630cf2055c00d8d2282ef055c604925103e504360fc82bd16320d7c57989af07221fbc0c486190cc619e40ab8d23057619140bb81a3002e04320bbc1f90cc6055c0bb818c84d309d413442bd83f2198c0ab8d2307e62674253864b034a06b215dc6631a46494428542b987e20a1a15bcba903ce07e459f80f917490266a86809883af1d0c06bc1b503ad031e06b80c700310076008835f0cfe007203acb6900ea2cd20c4c9af100e0e4200ecb350312007420e427584ea426c12d8fa884eb09d415c4269a0fe419c1348f80852f10fc63c428f966a0f2c1e08b5284a7102c59142438ed21d740754207966a05ac0b48b3a83cb017c015406180c20572003c00700a227cc4ae41c5818a00aa0e1cd1716c106e60308098826b04d45fc41a580760d320c0c605180a070a0b3c8270971) (ReplayFast.packedGroup 6 0xc0417d810d1f96425c8538057014e032411b85f51296254438288fb12362854072874f0341009e00486630026000c88e8f251e4e0fec0dd9181060a0c0417d8fcb212e429ca048057014e25644ae91d112363ab407286eb0341003e0078008802f00240f68003223a0bbc08680c50175004e0048003223a022c0008013030e155485d82ef21fe005c1d481ed1569005e001911d0012004c00b8187011600042aa90bb05e23f2c175909700ae0b9485380a705de43fc0028b35004a0f2c86e83fb281225644ae912123a2246c44380e3222e10fc379823e802f022c0048001000a2cd401283cb21ba004c12a8003223a0fe400b8bdd062a42ec17782e501e2489487f8b99087a2d3200bc0250026005c0c340258116007e0008baa802f0c5400181c08027000412a8009011600143319033002648ec03a8bba801300040049032801b2cd40f38b508013000c88e808b001a073c00490bb05de0bc417582e521fe3f2c84b90a700ae029c0718919122e474447d8a1528121a6c11f843b1755002600681e700120954890801306be000c88e8017222e14a400f8fa304c209b413b909700ca41ea00fd11f01160284a55910919362f4c2db8194802f022c137827b04c6005a009c003223a022c3f887e92176445c13d826304de004c00bcfa3212e025483d400d80124484001911d0116082400687f10fd242ec0099116801b022c0049121000644745d588e7030e0c5485d82ef05ca43fc15483a88013022c5b4808b00064474890800d22221fbc004820911ce007c474400d81160024104835f2242158400680150386045c0358cd2801b022c004820906be4484001911d0fd2445c00680d5176a442426b8bba801b000c88e91210fd2445c3e1808b04120614266800d002e2d84082809700fa3e8a00bc4cd030a022ca6480971f4601f407c8b450aca2d0a006c20906ea2da2004c1e706be4484001911d01163c947938b3501aa072c0e480c51fbe00247e5801722221fbc2d182b511ce23a4266800d243a22ec5e9911f028216dc8848d0d009a47a47d1907b0d82040a00bcfcb000644747928f27036a460406280d50116448400b810d217606fc05880250f861fa488b8e3b0602425a012c56111ce23a400a811701b213049ac8558802f1fc404981c28013000c88e800905e242ea004c08b00064474890835f004e44447928bab03b643fc0ec846121ba00ac00487e9222d0026792808b22420d7c0ec8003223a3c9c0e581b50172009c88881db21fe2eac23090dd005607247ef831300123e8c017810d018a035408a84e1002e239443e8889004a0bf44118232802f000c88e88bb223e1b141018016805723a400a811710fa06a2013c7ef2889002608482990011005e1819096802709ec13c80311f45003e0f6903280130bf40754003801e44440168013046208ec85d90a70f9e000c7248fca8007004c118823b001e4444022802d0f56022c0018fa30012203411083a706be26bc0e1400980260a740154003802608c485d823b214e1d6400791110f9e011401694bb0636000c004896512c2243c8e4802700f20acc84b84e105fe04c488b8eb106a61ca2007d0330002005c7d18037217600b4045803921ba003c5ab846121fe07247ef802f0316014c84b82ff1f96014403b890b05e647248c690a6801f00040458bab006e004c3d5800f00660472007c013001e00ce14290970072437481980171f4600dc85d80e9039244247ef80330316014a007c037217600e486e846121fe005c7d1802d0026022c88b82ad05fe3f2c00791090a6e05240d14039802e3e8c01b90bb00261eac01c829b0502047484b897323ae25840544039805a022c5b440178002004c1108017212e010402f8037217600e48538759002600fc3d580ab023e133427a9117023a4424363812e802f004c109803700720104091805f007e42ec016808b1e4a3c9c14180951e22005c30e817309de437420f85f505fe0eb487f84231d6211846654041806e00e48538013007e42ec016808b1f96029c265909705063c4408384cd09ea445c88486c71b424fb450040398476004a016c02d006f08c4009402d805a3f2c009808b006e43740208fa300a229b411d836d214e0d847ef820f014e4634866802f00710106009804504aa1eac045804104760262020c013047600dc86e819f04aa022c0098045116a42ec01687ab1e4a3c9c8538041222e098c84b8063055e107a020c03721ba066c7ef819f04aa022c0098045116a0dbc88f802d1f963c9479386dd01e6039c8c686411a3a256488484cd014900de0098045217600b412a87ab01163c94793827904ee097c88b8fa3212e08ec04a86cb1e220c3430e817909e20ebc2fa402d802600b401b8fa2807303744ac4037806e08c485d4037808a095413d8261222e425c03495110e8604c2016c01304aa08c485d80af0426048c0169117047600aa016c08b04aa00fc1d3817300be027430e8f251e4e09e413190dd212e0bfc0ce841f28a2034c26094cc8057004c118808b007e0e9c109812302e6017c04e861d1e4a3c9c27885f5029e004c10987ab02ba1d0c75191210e520eac1844013a0f600ac009802d006e3e8c02f82551e4a3c9c08f911704ba09cc04f9096806f09b412d804e8063067486e402d811600ac009803101d640cc0168fa300be))) (q (ReplayFast.packedGroup 6 0x28641ed824b11020a7447f84ff054600f41bb933d06aa05d4121822306150066127800d003e28bc50c8b3507b60064109827d14a622041e5813e8033007c0068a19166a00641e58b688033007c00683db01aa03140c192f917ce406c216800d14320f6c0258861007200645aa8f6f1d0a04ac2768252804f006c0068a19166a17145e98039003e45444f591a11f722e72006c00d17ca007c5f380290037000c5a8400d80362cd40028bdb17ca006c07c800c8037000c0c2806500aa007c5f3803300ae0232001c01f00062f9c00d8b35000a184c5e9802713522f92013c82d00b22f6a00dcbe7004e10b400d4027807e000c5358bdb026a2fe40138439027a1c4c5e9403f80062f9c2e8801b80362e72013c669036a19f45f3800f0c1a2f841af804e804707b40118bf880072e2c5f381df03ce07b459a801f007e2f9403183cf000610b4013400380060f5c871403f90c20f6c01f4035885a2e72016c13d02c609fa009c849151100264268044800721a400988270006002401a802d17a640dc031804592ce135429f8828805b004c0018009006a21a40168063206d00b60098003001200d4413886900d6011c048802c806b209c032803515122f4c0238b2519ba04840224047803e020c5b483cd1f362f6a022c5fd10d201940428c57008a383c5b08ac71709011607c8e4d166e0c545a54035904e01945448bd3105a07c45a7400980062d4400f8009000a2cd4725802780aa2e72004c005166a182c0078003001210e400f8187004e2cdc2328b3a804f007c0a58b8a801321a4002807d00be435c007800300ea06ec0048247004d000e009882710d200d40018045244a04d402f827c808b007c01a8b3516d20f440018869008a017c00490d700c6080472240458026209c0ef82190039001e02380d680072da422b941d003e21a401a807d08722cd400988270006003c0c38315256201c2001c45700be09f403e8455039e438c0308063043642c4090800303d6228c45080c50e5e01147e4805b21260bcc04a90a3000e3e7202dc11304c201740508f9c808b06d40ed80ff033100d6009861317a620b40b08be68027004c00f8b690a322f82009c01f001e00d400983d90f16305c022866f125a45dc0088bd300a22da41e6857f00a70d7c5e3404590d201140474013806a086c007801f10d22cd41e7805300c62da402590e31e6242f4893836f20fa004c137826d2132446c7d283a10746093436c87491062480a029c01f166a0f3c01a80550436003c0498b69003a0194041902d203640d41ce836f021d01161e683cf16ce2d8459a807f0f162cda01ac01f006a507462b80450476016a022c1210006086c049866f115a1f0c0758045041a0d7c02991e917a6025c41e80c306d20dbc1b985fd0b4a21c47ec90d921923c1c86f90a3146616cc3669165141647246f48f55080610440564097800622b43e188c92152442c450816f0eae1b3407686eb0ef63a44891405b86be21a410d803501265074007801f00b62cd402f85e519a228ec5e9918322a22f6a02dc121000608a4456821b0f8605840ab807500b63f7483c910522061b3c4fa81e9128e1eec8ec8aad2201024e1098217023500d60078869006a018c8934035803e025c10d800f10d2024c02f836f06e20d940c28063217a41f47f090cf006a1e144918943043a133c009826d223642643658fa4812f0f341e18cc88127003c434808f80c6438a027c8ad0b52013c5e3408d915a2f945e9882d16a207b45fc813d1cfa1c9c51a8005166a198c0078be5003e061c01383cf0b964fec38b805080af00cc30688ad001e009c3cc8b508067001459a8e5f17c900ae33781e7006500460ab801100ad0006000802a8013000400440858002042a002c0010009020e00083a880fb000408c4079800204e203bc001047901d6000813a80d7000404140698002336a032c0010411018e00088e480c30004474405f80020fe202dc00108b1012e000804a8023055c60b847f02ba023c008822e80af00043a181cd0116009410483d908fd014e994884d26a61352026cd2315c60234026405181162eea027c77700050136042815c806723cc0198b14808300040fe8005166900e6228883300720f6c76080c703c500fe22b80f6807321842288fb707b60b0c06580be806f21141f880c0806702bc0aa814d0409006e22a883308aa06ec133835701aa031400d402da486010c33781bb1cca351c1b5828a804b03540e2401d81aa075a00bc1710c0a0f043cb4011837630a2007c001000a003c331923b000a2cd4008835f0cfe2eac5dd8bc716a205a400b801d00b6185c5e98bcf093205b45b4810107e22e2c0e383c121dd007633f835f0022171400bc02f1755004e6bb90bc8013046409340038012009422d80050006022c890800f91b20072001c02d0006447400982fb05de03ac0228305001e002433f808b2242235c5d5801700630d7c017cbe519aa2d42016c00f2242009e00088e2802743fc00780090116004c89088e3206607b41d481bb048d004e0d68008801f022c007800911ba009c87f83a910660fec5d581870026000c88e814704ce034485388231d8e00b417882eb01263f2c84b82970ed500b6001911d01d6045488b86dd02f5009e007800911ba185c0098003223a3c94793802708b20dfc43082ef060a) (q (ReplayFast.packedGroup 6 0x40078005125e2cd45f2801f030e0f3c009941d001a01449168a3b0016113400487a917a614c41008b4280130004001800701b60044497801f17ca001459a81bb0cde073409e83cf001e061c009941d001a01449168a3b001611341af859d002a3374108817d17a614c40048b42802b06ec3378295039900360008003000e00444978be5000a2cd400f83cf0cf20d7c0dd866f039a3134006829522cd00364528245044e2b646a383631d0900060038003114a12fc00080070006005c0064001800e000c3378011002e3374116828b241a0d7c00f8019002a006c2f6806f1b9600047464015803e001c001866f0022005c66e8241045a0a2c906835f03760734021861b0c3e22244428739002a3ba414790208037001c001866f0022036c0dd81cd002e33741138d47026e0094452824506be006456c84c9008603f410881dd045a17d4036830b0f7e057c0ac40198006001c00b8cdd0422036c12281dd003e06ec3378011044e351c0e685d906c648dc043828f1d09005e00180070492001c0dd80030cde00cc008c003000e006433f801700222f940018007054221140ab83f303ed00660088be50006001c50e8bda802f0804032401186be0044434801f0cfe07b4017401380063eb40034011832e001c1008002801b483466e812100c1002606a80c503c1001e003801f001a2f6c0088b350c0a000c2e2884517a645444f689ef0e4e484c0048b6907e20a1c09e8793171634b4028817f00a500260088b35003e00345ed80070b8a2f4c8a889f7133e00245a88a6b0796004c00e8e448027007c001846b01020c545f0400780122d44535800300262f4c00b884d0e86001c26a401780262f4c0088b35003e2f941e7800d17b6000c7228b8b283a05ac9948051109a058c1af807700d20d1c4be83988027004459a801f17ca0f3c0068bdb0ca245444f589ef12ea27740098e45171650740b58843168245541c9813d00be209c1a3822106f5004e0048b5114d60072008c00916a229ac0158002801300345ce8bdb14d6007c001866f00262e2c0048b3500222f9407c91772442348c0268bd30c3a2da48a88051079a1c744f789dd01ea04a2008c00d173a002459a80131716007c5ed81cf000609945e9915113d627bc8d089b513a2174c001826517a60f9c30f8bdb14d619bc49688450d6e00441af870f00a205445e34009839e2f6c0c28065003e3ee48d089eb000645440048bd28027007c5ed8a6b000647d407791a117ca27ac8a88bd30aae01e2006c01f000619fc0078005030e2cd400681cf29f629ac5ce8fb9234226540098b8b251e2da401b80308027001459a801f001e061c001897917ca3b14499807318550036535802316a1000e0068b8b003e004c1e08be700062d4455b8b9d037600d45348a6b001a06141038a6d0032209c00d8bd30cb2005c4b58bdb001e0d7c0c380d5018a20ac0178bc70eee185c01088b10c6622649598349126a0c544de814716d23484313842b00a215841ab87410a0500862ff83c11486292c52691a10016270c4cf8ac10d06064c690928f0289006e2e2850d06be2f9458680688033004c0c280030032143472380648027003400f800317ce2cd4009801b171629ac5a8817101de10fc5f281570b8a0fcc0c88bd3178e17e48a893c9147227ac31981af036246844ba8ac101be008441381fb06fa0de45b4820d068e0d641df928f071e1e5c5f08235062603ea010c5c517a629a45368089054e25dc62f8be1092e127c0288143086e24745e780e111d9006e59a800517b5004e59a800517b62cd4006801f00062e2c5a88b9d01de311c5f2801317a500660068b8b00a6007c5e985ff17ce006401a842d004e05a400d802d14da005c5ed80d50782196428e877700520082016c3c1069250ac18a813d05722da2014cbc70c2e29ac5e985ff0ac2159c2b88bcf00a23c5c039832b062a2da406283f104421d040ad81a6804306c43188a69078217fc0b4867714da00a43c981930a5a26ec4e291a1133e2b04010846a8053508c4944027803e2f9c5368027002e00a2013c00d1715005e1e0843f0bfe19dc9e49151002e0f4c0c080a3036227ac4bd91a1016a033a00dc01f078217fc0c2800d17ce2f94416802d10ae309c490807680332f4c006801f0036009c00c8035003e3e6c014c187001e2f6a013c03502d22f9c32c801f004e074c2348633132e27ec45b877700a5009e01a8027005100d6006801f087e2e2a014c5ff02d219dc006801f14da119c47b8995133206c48d0921304a2063c0c98b8b14d20082013c01f001a006200dc00d003e23bc00cc3c11715003600f800317ce00640138041005200341fd889f085a020c00d8fb911de06cc49a83bd130a104c1a381c906f1003601a800c80532f9c00685c517a61964413801f004e0064020800316a200a401ac039173900a649d8fb8804f0034001801900ca007c5f385c5180e055c5e98bdb005200d40134029803e2f9c00685c517a645444f689fb180e209c7278b9c804f05e45be804b07ce187c43080bd0bb600f425a81fb009209c40334019804e2f6c5f3800d0b8a2f4c32c8a19166a0f6c001800f003201cc0148a51094e09f40b4813d02cd00a601d861725f2198c50c83db10c200a40508c2510ca1d0c02581b90306191403d803386d60732014ca2f25f2) (ReplayFast.packedGroup 0 0x116000c3378007037600440e6813d06be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38251 : (runProg 6 (evenMask 217) (s38251,get4 s38251 0) p38251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2883,(R Z7330 u16 16),(R u1 Z3 1)⟩,⟨Z820,Z3793,Z820,Z820⟩,⟨Z1471,(R (R Z4951 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u43 Z2247 43),Z5853,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z172,Z3089,(R Z7467 u64 64),Z172⟩,⟨Z1017,(R Z4194 u22 22),Z1017,Z1017⟩,⟨(R Z1672 u94 94),(R (R (R Z5221 u22 22) u63 63) u127 127),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2456 u64 64),(R Z6248 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z344,Z3327,(R Z7773 u94 94),Z344⟩,⟨(R u87 Z1192 87),(R (R Z4646 u63 63) u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1883,Z5415,Z1883,Z1883⟩,⟨(R u113 Z2605 113),Z6508,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3585,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,(R Z4841 u8 8),Z1361,Z1361⟩,⟨Z2082,(R (R Z5701 u63 63) u127 127),Z2082,Z2082⟩,⟨(R Z2759 u22 22),Z6785,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u113 Z2934 113),(R Z7356 u16 16),(R u65 Z27 65)⟩,⟨(R Z906 u22 22),Z3830,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1510,Z4994,Z1510,Z1510⟩,⟨Z2294,(R Z5968 u16 16),Z2294,Z2294⟩⟩,⟨⟨Z192,(R u109 Z3137 109),Z7584,Z192⟩,⟨Z1033,Z4302,Z1033,Z1033⟩,⟨Z1754,Z5299,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z6316 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 Z394 70),Z3415,(R (R Z7793 u64 64) u94 94),(R u70 Z394 70)⟩,⟨(R u87 Z1228 87),(R Z4739 u8 8),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1949,(R Z5469 u22 22),Z1949,Z1949⟩,⟨Z2651,(R Z6580 u94 94),Z2651,Z2651⟩⟩,⟨⟨Z612,Z3620,Z612,Z612⟩,⟨Z1394,(R Z4860 u8 8),Z1394,Z1394⟩,⟨Z2100,Z5733,Z2100,Z2100⟩,⟨Z2782,(R Z6850 u94 94),Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2983,(R Z7374 u16 16),(R u65 Z65 65)⟩,⟨(R u87 Z967 87),Z3868,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1584,(R (R Z5020 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6020,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3195,Z7673,(R u70 Z276 70)⟩,⟨Z1077,Z4470,Z1077,Z1077⟩,⟨(R u107 Z1815 107),Z5353,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z6380,Z2522,Z2522⟩⟩,⟨⟨Z474,Z3491,(R Z7845 u64 64),Z474⟩,⟨Z1246,(R Z4775 u8 8),Z1246,Z1246⟩,⟨(R u70 Z1989 70),(R Z5496 u22 22),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2674,Z6624,Z2674,Z2674⟩⟩,⟨⟨(R u109 Z660 109),Z3675,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,(R Z4879 u8 8),Z1419,Z1419⟩,⟨Z2202,(R (R Z5773 u63 63) u127 127),Z2202,Z2202⟩,⟨(R Z2834 u127 127),(R Z6877 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u107 Z3035 107),(R (R Z7397 u16 16) u64 64),(R u65 Z116 65)⟩,⟨Z995,(R Z4037 u8 8),Z995,Z995⟩,⟨Z1630,Z5048,Z1630,Z1630⟩,⟨(R u109 Z2358 109),(R Z6168 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z318,(R Z3311 u127 127),(R Z7739 u94 94),Z318⟩,⟨(R u87 Z1176 87),(R (R Z4550 u63 63) u127 127),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1856,Z5384,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z6448 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3545,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1335 90),(R Z4794 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2049,(R (R Z5662 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u113 Z2713 113),(R Z6700 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z774,Z3733,Z774,Z774⟩,⟨Z1446,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1446,Z1446⟩,⟨(R u107 Z2230 107),(R (R Z5810 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2867,(R (R Z7264 u64 64) u94 94),Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2887,(R Z7336 u16 16),(R u1 Z8 1)⟩,⟨Z828,Z3800,Z828,Z828⟩,⟨Z1477,(R Z4957 u22 22),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z5860,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z177,Z3097,(R Z7485 u64 64),Z177⟩,⟨Z1021,Z4240,Z1021,Z1021⟩,⟨Z1676,Z5256,Z1676,Z1676⟩,⟨Z2481,(R (R Z6260 u16 16) u94 94),Z2481,Z2481⟩⟩,⟨⟨(R u70 Z380 70),Z3341,(R Z7778 u94 94),(R u70 Z380 70)⟩,⟨(R u87 Z1196 87),(R (R Z4672 u63 63) u127 127),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1887,(R Z5444 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z6536 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z568,Z3599,Z568,Z568⟩,⟨Z1369,(R Z4847 u8 8),Z1369,Z1369⟩,⟨Z2086,Z5709,Z2086,Z2086⟩,⟨Z2764,Z6794,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2947,(R Z7360 u16 16),(R u65 Z32 65)⟩,⟨Z922,Z3845,Z922,Z922⟩,⟨(R Z1516 u94 94),Z4998,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2301 45),Z5984,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z207 1),(R u109 Z3151 109),(R Z7603 u94 94),(R u1 Z207 1)⟩,⟨Z1037,(R (R Z4312 u63 63) u127 127),Z1037,Z1037⟩,⟨Z1772,Z5305,Z1772,Z1772⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z398,Z3433,Z7798,Z398⟩,⟨(R u87 Z1232 87),(R Z4744 u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z1965 u6 6),(R Z5475 u22 22),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2659,(R Z6592 u94 94),Z2659,Z2659⟩⟩,⟨⟨Z616,Z3637,Z616,Z616⟩,⟨Z1399,(R Z4865 u8 8),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5742 u63 63) u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2786,Z6858,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u90 Z2988 90),(R Z7378 u16 16),(R u65 Z69 65)⟩,⟨Z971,Z3876,Z971,Z971⟩,⟨Z1601,Z5026,Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6112,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 Z283 70),(R Z3209 u94 94),(R Z7688 u94 94),(R u70 Z283 70)⟩,⟨Z1122,(R (R Z4509 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u107 Z1828 107),(R (R Z5362 u63 63) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),Z6396,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3498,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1275 u26 26),(R Z4779 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2017,(R Z5501 u22 22),Z2017,Z2017⟩,⟨Z2678,Z6648,Z2678,Z2678⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3683,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1423,(R Z4884 u8 8),Z1423,Z1423⟩,⟨Z2206,(R (R Z5788 u63 63) u127 127),Z2206,Z2206⟩,⟨Z2844,(R Z7128 u94 94),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3052,Z7406,(R u65 Z126 65)⟩,⟨Z999,(R (R (R Z4045 u8 8) u63 63) u127 127),Z999,Z999⟩,⟨(R (R Z1649 u16 16) u64 64),Z5054,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6188,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z326 u23 23),(R Z3315 u127 127),Z7749,(R Z326 u23 23)⟩,⟨(R u87 Z1180 87),Z4568,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1863,Z5391,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6464,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3553,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1342 90),(R (R (R Z4798 u8 8) u63 63) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2054,Z5674,Z2054,Z2054⟩,⟨(R u113 Z2720 113),Z6758,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z805 78),Z3756,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u90 Z1450 90),(R Z4922 u22 22),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2235 107),Z5821,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2871,(R Z7295 u16 16),Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2891,(R (R Z7342 u16 16) u64 64),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1484,(R Z4961 u22 22),Z1484,Z1484⟩,⟨(R u107 Z2271 107),Z5866,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z184,Z3101,(R Z7511 u64 64),Z184⟩,⟨Z1025,Z4266,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5276 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2485,(R Z6284 u16 16),Z2485,Z2485⟩⟩,⟨⟨Z384,Z3357,(R Z7783 u94 94),Z384⟩,⟨(R u87 Z1200 87),(R (R Z4708 u63 63) u127 127),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z1892 45),(R Z5451 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,Z6552,Z2633,Z2633⟩⟩,⟨⟨Z589,Z3606,Z589,Z589⟩,⟨Z1382,(R Z4851 u8 8),Z1382,Z1382⟩,⟨Z2092,Z5717,Z2092,Z2092⟩,⟨Z2773,(R Z6805 u64 64),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2968 u26 26),(R (R Z7365 u16 16) u94 94),(R u1 Z38 1)⟩,⟨(R u90 Z927 90),Z3854,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5003,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2310 45),Z6000,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3179 u64 64),(R Z7643 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4338 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1779,Z5310,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z6348 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3439,(R Z7814 u64 64),(R u1 Z411 1)⟩,⟨(R u87 Z1236 87),(R Z4748 u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z1969 u6 6),(R Z5482 u22 22),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2664,(R (R Z6598 u64 64) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u45 Z633 45),Z3652,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1407,(R Z4870 u8 8),Z1407,Z1407⟩,⟨Z2155,(R (R Z5749 u63 63) u127 127),Z2155,Z2155⟩,⟨(R Z2810 u23 23),Z6867,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2993,(R Z7383 u16 16),(R u1 Z89 1)⟩,⟨Z982,(R Z3982 u8 8),Z982,Z982⟩,⟨(R u87 Z1609 87),Z5032,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3303,Z7708,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1128,Z4514,Z1128,Z1128⟩,⟨Z1841,Z5366,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z6416 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3505,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1281 90),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2028,(R (R (R Z5505 u22 22) u63 63) u127 127),Z2028,Z2028⟩,⟨(R u49 Z2682 49),(R Z6672 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z746 u16 16),Z3710,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1433,(R Z4889 u8 8),Z1433,Z1433⟩,⟨(R u43 Z2222 43),Z5793,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2852,(R Z7184 u16 16),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z139,(R Z3075 u64 64),(R Z7433 u64 64),Z139⟩,⟨Z1003,(R Z4062 u22 22),Z1003,Z1003⟩,⟨Z1657,Z5199,Z1657,Z1657⟩,⟨Z2382,Z6204,Z2382,Z2382⟩⟩,⟨⟨Z331,Z3319,Z7754,Z331⟩,⟨(R u87 Z1184 87),(R (R Z4586 u63 63) u127 127),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1873,Z5398,Z1873,Z1873⟩,⟨(R u49 Z2578 49),Z6476,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3560,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1349 90),(R (R Z4807 u8 8) u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2061,Z5681,Z2061,Z2061⟩,⟨Z2734,(R (R Z6770 u16 16) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z811,Z3761,Z811,Z811⟩,⟨(R u90 Z1454 90),(R (R Z4936 u63 63) u127 127),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2239 107),Z5830,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2875,(R Z7303 u16 16),Z2875,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u49 Z2902 49),(R (R Z7352 u16 16) u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3823,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1505,(R (R (R Z4965 u22 22) u63 63) u127 127),Z1505,Z1505⟩,⟨(R u107 Z2275 107),(R (R Z5871 u63 63) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z188,Z3105,(R (R Z7538 u64 64) u94 94),Z188⟩,⟨Z1029,Z4282,Z1029,Z1029⟩,⟨Z1742,(R (R Z5291 u63 63) u127 127),Z1742,Z1742⟩,⟨(R u49 Z2492 49),Z6300,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3385,(R Z7788 u94 94),(R u70 Z390 70)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4730 u63 63) u127 127),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R Z5456 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,(R Z6568 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z603,Z3616,Z603,Z603⟩,⟨Z1387,(R Z4856 u8 8),Z1387,Z1387⟩,⟨Z2096,Z5726,Z2096,Z2096⟩,⟨Z2777,(R Z6828 u64 64),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u90 Z2976 90),(R Z7370 u16 16),(R u1 Z45 1)⟩,⟨(R Z958 u23 23),Z3861,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1572,Z5008,Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6007,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3184 u64 64),(R Z7654 u94 94),(R u65 Z233 65)⟩,⟨(R Z1068 u23 23),(R Z4356 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1784,(R Z5323 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3465,(R Z7836 u64 64),(R u65 Z449 65)⟩,⟨Z1240,(R (R Z4769 u8 8) u22 22),Z1240,Z1240⟩,⟨(R u70 Z1984 70),(R Z5490 u22 22),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2670,Z6608,Z2670,Z2670⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3660,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1411,(R Z4874 u8 8),Z1411,Z1411⟩,⟨Z2176,Z5763,Z2176,Z2176⟩,⟨Z2819,Z6871,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u43 Z3015 43),(R (R Z7391 u16 16) u64 64),(R u1 Z101 1)⟩,⟨Z991,(R Z4018 u8 8),Z991,Z991⟩,⟨(R Z1621 u127 127),Z5042,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2335 45),Z6148,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u70 Z292 70),Z3307,(R Z7734 u94 94),(R u70 Z292 70)⟩,⟨(R u70 Z1137 70),Z4537,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1850,(R (R Z5372 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3521,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1287 90),(R Z4790 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2044,Z5655,Z2044,Z2044⟩,⟨(R u49 Z2694 49),(R Z6685 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z755,Z3716,Z755,Z755⟩,⟨(R u90 Z1442 90),(R Z4896 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2226 107),Z5802,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2861 u64 64),(R Z7248 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3080,(R Z7453 u94 94),(R Z164 u8 8)⟩,⟨Z1007,(R (R Z4117 u63 63) u127 127),Z1007,Z1007⟩,⟨Z1668,(R (R Z5207 u63 63) u127 127),Z1668,Z1668⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6232 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3323,(R Z7762 u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1188 87),Z4604,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1879,(R (R Z5407 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u49 Z2591 49),(R Z6492 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3575,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2077,(R (R Z5692 u63 63) u127 127),Z2077,Z2077⟩,⟨Z2751,(R Z6775 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z816 78),Z3765,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1464,Z4946,Z1464,Z1464⟩,⟨(R u43 Z2243 43),(R (R Z5836 u63 63) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2879,(R (R Z7311 u16 16) u94 94),Z2879,Z2879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2884,(R Z7333 u16 16),(R u1 Z4 1)⟩,⟨Z821,Z3794,Z821,Z821⟩,⟨Z1472,(R Z4954 u22 22),Z1472,Z1472⟩,⟨(R u43 Z2248 43),Z5854,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z173,Z3093,(R Z7473 u64 64),Z173⟩,⟨Z1018,Z4218,Z1018,Z1018⟩,⟨(R Z1673 u94 94),Z5247,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2457 u16 16),(R Z6252 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u87 Z345 87),Z3328,(R Z7774 u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),(R (R Z4648 u63 63) u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1884,(R (R Z5416 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3589,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,(R Z4843 u8 8),Z1362,Z1362⟩,⟨Z2083,(R (R Z5704 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2760 u22 22),Z6787,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2937 113),(R Z7357 u16 16),(R u65 Z28 65)⟩,⟨(R Z907 u26 26),Z3831,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1513 u94 94),Z4995,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2298 45),Z5972,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z193,(R u109 Z3139 109),(R Z7588 u94 94),Z193⟩,⟨Z1034,Z4306,Z1034,Z1034⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6320,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3417,(R Z7794 u94 94),(R u70 Z395 70)⟩,⟨(R u87 Z1229 87),(R Z4740 u8 8),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1955,(R Z5470 u22 22),Z1955,Z1955⟩,⟨Z2652,(R Z6584 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,⟨Z1395,(R Z4862 u8 8),Z1395,Z1395⟩,⟨Z2101,(R (R Z5737 u63 63) u127 127),Z2101,Z2101⟩,⟨Z2783,(R Z6852 u94 94),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2984,(R Z7375 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z968 87),Z3873,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1594 u23 23) u63 63),Z5023,(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u70 Z277 70),(R Z3206 u94 94),(R Z7681 u64 64),(R u70 Z277 70)⟩,⟨(R u87 Z1082 87),Z4486,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1818 107),Z5358,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3493,(R Z7851 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1247,(R Z4776 u8 8),Z1247,Z1247⟩,⟨Z1990,(R Z5497 u22 22),Z1990,Z1990⟩,⟨Z2675,(R Z6628 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u109 Z663 109),Z3677,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1420,(R Z4880 u8 8),Z1420,Z1420⟩,⟨Z2203,(R (R Z5778 u63 63) u127 127),Z2203,Z2203⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u107 Z3041 107),Z7399,(R u65 Z117 65)⟩,⟨Z996,(R Z4038 u8 8),Z996,Z996⟩,⟨Z1636,(R (R Z5050 u63 63) u127 127),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6172 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z3312 u127 127),(R (R Z7740 u64 64) u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1177 87),(R (R Z4551 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1858,Z5385,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6452,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3546,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1336 90),(R Z4795 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2050,Z5666,Z2050,Z2050⟩,⟨(R u113 Z2714 113),(R Z6708 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z775,Z3735,Z775,Z775⟩,⟨Z1447,(R Z4901 u8 8),Z1447,Z1447⟩,⟨(R u107 Z2232 107),Z5812,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2868,Z7279,Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2888,(R Z7337 u16 16),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3810,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1480,(R Z4958 u22 22),Z1480,Z1480⟩,⟨(R u43 Z2252 43),(R (R Z5861 u63 63) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z178,Z3098,(R Z7488 u64 64),Z178⟩,⟨Z1022,(R (R Z4251 u63 63) u127 127),Z1022,Z1022⟩,⟨(R Z1677 u94 94),(R (R Z5257 u63 63) u127 127),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2482,(R Z6264 u16 16),Z2482,Z2482⟩⟩,⟨⟨(R u70 Z381 70),Z3351,(R Z7780 u94 94),(R u70 Z381 70)⟩,⟨(R u87 Z1197 87),Z4694,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1888,(R Z5446 u22 22),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6540,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,Z3601,Z579,Z579⟩,⟨Z1371,(R (R (R Z4848 u8 8) u63 63) u127 127),Z1371,Z1371⟩,⟨Z2087,Z5711,Z2087,Z2087⟩,⟨Z2768,Z6798,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2957,(R (R Z7361 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u90 Z923 90),Z3847,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1517 u94 94),Z4999,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),Z5988,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3153 u127 127),(R (R Z7604 u64 64) u94 94),(R u1 Z211 1)⟩,⟨Z1038,(R Z4324 u22 22),Z1038,Z1038⟩,⟨Z1774,(R (R Z5306 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2510 113),Z6336,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z404,Z3434,Z7803,Z404⟩,⟨(R u87 Z1233 87),(R Z4745 u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z1966 u6 6),(R Z5477 u22 22),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2660,(R Z6594 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z617,Z3639,Z617,Z617⟩,⟨Z1400,(R (R (R Z4867 u8 8) u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5743,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2787,(R Z6862 u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u90 Z2990 90),(R Z7379 u16 16),(R u65 Z70 65)⟩,⟨(R u87 Z979 87),Z3878,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1603 87),(R (R Z5028 u63 63) u127 127),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),Z6116,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z3210 u94 94),Z7693,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1124 70),(R (R Z4510 u63 63) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u107 Z1830 107),Z5363,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2527 49),(R Z6400 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3500,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1276 u26 26),(R Z4780 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2018,(R (R (R Z5502 u22 22) u63 63) u127 127),Z2018,Z2018⟩,⟨Z2679,(R Z6652 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3684,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1430,(R Z4885 u8 8),Z1430,Z1430⟩,⟨(R u43 Z2213 43),Z5789,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2846,(R Z7141 u94 94),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3067,(R Z7410 u64 64),(R u65 Z127 65)⟩,⟨Z1000,(R (R (R Z4046 u8 8) u63 63) u127 127),Z1000,Z1000⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5055 u63 63) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6196,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z328,Z3316,Z7750,Z328⟩,⟨(R u87 Z1181 87),Z4574,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1866,Z5392,Z1866,Z1866⟩,⟨Z2575,Z6466,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),Z3555,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1343 90),(R (R Z4804 u8 8) u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2055,Z5677,Z2055,Z2055⟩,⟨(R u113 Z2725 113),(R Z6764 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z806 78),Z3758,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u90 Z1451 90),Z4932,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2236 107),Z5823,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2872,(R Z7297 u16 16),Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2892,(R (R Z7344 u16 16) u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3817,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1489,(R Z4962 u22 22),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R (R Z5867 u63 63) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z185,Z3102,(R Z7522 u94 94),Z185⟩,⟨Z1026,Z4268,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5278,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2486,(R (R Z6289 u16 16) u64 64),Z2486,Z2486⟩⟩,⟨⟨Z385,Z3359,(R Z7784 u94 94),Z385⟩,⟨Z1201,(R (R Z4718 u63 63) u127 127),Z1201,Z1201⟩,⟨(R u45 Z1899 45),(R (R (R Z5453 u22 22) u63 63) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2636,Z6556,Z2636,Z2636⟩⟩,⟨⟨(R Z590 u16 16),Z3613,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1383,(R Z4853 u8 8),Z1383,Z1383⟩,⟨Z2093,Z5720,Z2093,Z2093⟩,⟨Z2774,Z6812,Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2971 u26 26),(R (R Z7366 u16 16) u94 94),(R u1 Z39 1)⟩,⟨Z932,Z3858,Z932,Z932⟩,⟨(R (R Z1542 u14 14) u26 26),Z5004,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2311 45),Z6004,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z3180 u64 64),Z7644,(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4340 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1780,(R (R Z5311 u63 63) u127 127),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3460,Z7818,(R u1 Z414 1)⟩,⟨(R u87 Z1237 87),(R Z4749 u8 8),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u70 Z1976 70),(R Z5483 u22 22),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2666,(R (R Z6599 u64 64) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u45 Z634 45),Z3653,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1408,(R Z4871 u8 8),Z1408,Z1408⟩,⟨Z2173,(R (R Z5751 u63 63) u127 127),Z2173,Z2173⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6868 u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u43 Z3002 43),(R Z7386 u16 16),(R u1 Z91 1)⟩,⟨Z986,(R Z3986 u8 8),Z986,Z986⟩,⟨Z1610,Z5034,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6136 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u70 Z289 70),Z3304,Z7723,(R u70 Z289 70)⟩,⟨(R u70 Z1131 70),Z4522,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1843,Z5367,Z1843,Z1843⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3506,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1283 90),(R Z4787 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2032,(R (R (R Z5507 u22 22) u63 63) u127 127),Z2032,Z2032⟩,⟨(R u49 Z2686 49),Z6676,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z747 u16 16),Z3712,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1435 u26 26),(R (R (R Z4893 u8 8) u63 63) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2223 43),Z5794,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2853,(R Z7186 u16 16),Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z141,Z3076,Z7448,Z141⟩,⟨Z1004,(R Z4064 u22 22),Z1004,Z1004⟩,⟨Z1658,Z5202,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6208,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z332 87),Z3320,Z7755,(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),(R (R Z4588 u63 63) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1875,(R (R Z5402 u63 63) u127 127),Z1875,Z1875⟩,⟨(R u49 Z2579 49),Z6480,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3561,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1353 90),(R (R Z4808 u8 8) u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2063,Z5682,Z2063,Z2063⟩,⟨Z2742,(R Z6771 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z813,Z3762,Z813,Z813⟩,⟨(R u90 Z1455 90),Z4940,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2240 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2876,(R Z7305 u16 16),Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2921 113),(R (R Z7353 u16 16) u94 94),(R u65 Z24 65)⟩,⟨Z883,Z3825,Z883,Z883⟩,⟨Z1506,Z4991,Z1506,Z1506⟩,⟨(R u107 Z2276 107),(R (R Z5872 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z189,(R u45 Z3111 45),Z7541,Z189⟩,⟨Z1030,Z4290,Z1030,Z1030⟩,⟨Z1746,Z5292,Z1746,Z1746⟩,⟨(R u49 Z2495 49),Z6304,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3388,(R (R Z7790 u64 64) u94 94),(R u70 Z391 70)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z4732 u63 63) u127 127),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1939,(R Z5459 u22 22),Z1939,Z1939⟩,⟨Z2647,(R Z6572 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z605,Z3617,Z605,Z605⟩,⟨Z1388,(R Z4857 u8 8),Z1388,Z1388⟩,⟨Z2097,Z5727,Z2097,Z2097⟩,⟨Z2778,Z6833,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2978,(R Z7371 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z959 u23 23),Z3863,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1573,(R (R Z5011 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3185,(R Z7656 u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1070 87),(R Z4364 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1789 43),(R Z5324 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z6368 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3467,Z7838,Z455⟩,⟨Z1242,(R Z4772 u8 8),Z1242,Z1242⟩,⟨(R u70 Z1985 70),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2671,Z6612,Z2671,Z2671⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3671,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1412,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1412,Z1412⟩,⟨Z2177,Z5764,Z2177,Z2177⟩,⟨(R u87 Z2820 87),Z6872,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u43 Z3019 43),(R Z7393 u16 16),(R u1 Z102 1)⟩,⟨Z992,(R Z4032 u8 8),Z992,Z992⟩,⟨Z1625,Z5043,Z1625,Z1625⟩,⟨(R u45 Z2337 45),Z6152,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3308,(R Z7736 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u70 Z1140 70),Z4539,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1851,Z5376,Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3522,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1290 90),(R Z4791 u8 8),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2046,Z5657,Z2046,Z2046⟩,⟨(R u49 Z2700 49),(R Z6688 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z758,Z3719,Z758,Z758⟩,⟨(R u90 Z1443 90),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2227 107),(R (R Z5806 u63 63) u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2862 u64 64),Z7253,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3083,(R Z7457 u94 94),Z165⟩,⟨Z1008,(R (R Z4118 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1669,(R Z5210 u22 22),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3324,(R Z7765 u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1189 87),Z4610,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1880,Z5409,Z1880,Z1880⟩,⟨(R u113 Z2602 113),Z6496,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3578,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4838 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2078,Z5693,Z2078,Z2078⟩,⟨(R Z2756 u22 22),(R (R Z6778 u16 16) u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u78 Z817 78),Z3769,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1466,Z4947,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R (R Z5837 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2880,(R Z7312 u16 16),Z2880,Z2880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2885,(R (R Z7334 u16 16) u94 94),(R u1 Z5 1)⟩,⟨Z822,Z3795,Z822,Z822⟩,⟨Z1474,(R Z4955 u22 22),Z1474,Z1474⟩,⟨(R u43 Z2249 43),(R (R Z5856 u63 63) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z175,Z3095,Z7479,Z175⟩,⟨Z1019,Z4220,Z1019,Z1019⟩,⟨(R Z1674 u94 94),Z5250,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6254 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z3333,(R (R Z7775 u64 64) u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1194 87),Z4656,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1885,(R (R Z5417 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z6524,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,Z3591,Z565,Z565⟩,⟨Z1365,(R Z4844 u8 8),Z1365,Z1365⟩,⟨Z2084,(R (R Z5706 u63 63) u127 127),Z2084,Z2084⟩,⟨Z2762,Z6788,Z2762,Z2762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2942,(R Z7358 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z908 u22 22) u26 26),Z3842,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1514 u94 94),Z4996,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2299 45),Z5976,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z194,(R u109 Z3141 109),Z7593,Z194⟩,⟨Z1035,Z4308,Z1035,Z1035⟩,⟨Z1756,(R (R Z5302 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6324,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z396,Z3418,(R (R Z7795 u64 64) u94 94),Z396⟩,⟨(R u87 Z1230 87),(R Z4742 u8 8),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1960,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1960,Z1960⟩,⟨Z2653,(R Z6586 u94 94),Z2653,Z2653⟩⟩,⟨⟨Z614,Z3633,Z614,Z614⟩,⟨Z1397,(R Z4863 u8 8),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5738,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2784,(R (R Z6855 u64 64) u94 94),Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u90 Z2985 90),(R (R Z7376 u16 16) u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z969 87),Z3874,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1599,Z5024,Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R Z6028 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z3207 u94 94),(R Z7684 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1083 87),Z4498,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1819 107),Z5360,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3495,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1253,(R Z4777 u8 8),Z1253,Z1253⟩,⟨Z1996,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1996,Z1996⟩,⟨Z2676,Z6630,Z2676,Z2676⟩⟩,⟨⟨(R u109 Z664 109),Z3679,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1421,(R Z4881 u8 8),Z1421,Z1421⟩,⟨Z2204,(R (R Z5782 u63 63) u127 127),Z2204,Z2204⟩,⟨Z2841,(R Z7060 u16 16),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u107 Z3045 107),Z7401,(R u65 Z118 65)⟩,⟨Z997,(R Z4039 u8 8),Z997,Z997⟩,⟨(R Z1647 u64 64),Z5052,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2360 109),Z6180,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z3313 u127 127),Z7744,(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1178 87),(R (R Z4552 u63 63) u127 127),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1859,Z5388,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6456,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3547,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1337 90),(R Z4796 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2051,Z5669,Z2051,Z2051⟩,⟨(R u113 Z2718 113),(R Z6712 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z776,Z3737,Z776,Z776⟩,⟨Z1448,(R (R (R Z4902 u8 8) u63 63) u127 127),Z1448,Z1448⟩,⟨(R u107 Z2233 107),(R (R Z5813 u63 63) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2869,(R Z7289 u64 64),Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2889,(R Z7338 u16 16),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3811,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1481,(R Z4959 u22 22),Z1481,Z1481⟩,⟨(R u107 Z2269 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z181,Z3099,Z7502,Z181⟩,⟨Z1023,(R (R Z4252 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5267 u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R Z6272 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u70 Z382 70),Z3352,(R (R Z7781 u64 64) u94 94),(R u70 Z382 70)⟩,⟨(R u87 Z1198 87),Z4696,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1889,(R Z5449 u22 22),Z1889,Z1889⟩,⟨Z2626,Z6544,Z2626,Z2626⟩⟩,⟨⟨(R Z587 u16 16),Z3602,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1377,(R Z4849 u8 8),Z1377,Z1377⟩,⟨Z2089,Z5715,Z2089,Z2089⟩,⟨Z2769,Z6800,Z2769,Z2769⟩⟩⟩,⟨⟨⟨Z35,Z2958,(R (R Z7362 u16 16) u94 94),Z35⟩,⟨(R u90 Z924 90),Z3848,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1523,Z5000,Z1523,Z1523⟩,⟨(R u45 Z2308 45),Z5992,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3158,Z7608,(R u1 Z213 1)⟩,⟨Z1040,(R Z4332 u22 22),Z1040,Z1040⟩,⟨Z1776,Z5308,Z1776,Z1776⟩,⟨(R u113 Z2511 113),Z6340,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3436,(R Z7811 u64 64),Z406⟩,⟨(R u87 Z1234 87),(R Z4746 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z1967 u6 6),(R Z5478 u22 22),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2661,(R Z6596 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,⟨Z1401,(R Z4868 u8 8),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5744,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2793,Z6863,Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u90 Z2991 90),(R Z7381 u16 16),(R u65 Z71 65)⟩,⟨(R u87 Z980 87),Z3879,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1604,Z5030,Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u70 Z285 70),Z3301,(R Z7701 u94 94),(R u70 Z285 70)⟩,⟨Z1125,(R (R Z4511 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1837,Z5364,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6404,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3501,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1278 u26 26),(R Z4781 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2025,(R Z5503 u22 22),Z2025,Z2025⟩,⟨Z2680,Z6660,Z2680,Z2680⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3707,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1431,(R Z4886 u8 8),Z1431,Z1431⟩,⟨(R u43 Z2214 43),Z5791,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2847,(R (R Z7144 u64 64) u94 94),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3073 u64 64),Z7424,(R u65 Z128 65)⟩,⟨Z1001,(R (R (R Z4047 u8 8) u63 63) u127 127),Z1001,Z1001⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5056 u63 63) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6198 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3317,Z7752,(R u87 Z329 87)⟩,⟨(R u87 Z1182 87),Z4582,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1869,Z5393,Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6468,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3557,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1347 90),(R (R Z4805 u8 8) u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2057,Z5678,Z2057,Z2057⟩,⟨(R u113 Z2726 113),(R Z6767 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z807 78),Z3759,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u90 Z1452 90),Z4933,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2237 107),Z5824,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2873,(R (R Z7298 u16 16) u94 94),Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2893,(R Z7348 u16 16),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3818,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1490,(R Z4963 u22 22),Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z186,Z3103,Z7526,Z186⟩,⟨Z1027,Z4276,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5283,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z386,Z3382,(R (R Z7786 u64 64) u94 94),Z386⟩,⟨Z1219,(R (R Z4719 u63 63) u127 127),Z1219,Z1219⟩,⟨(R u109 Z1918 109),(R Z5454 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2642,Z6560,Z2642,Z2642⟩⟩,⟨⟨Z599,Z3614,Z599,Z599⟩,⟨Z1384,(R Z4854 u8 8),Z1384,Z1384⟩,⟨Z2094,Z5721,Z2094,Z2094⟩,⟨Z2775,Z6823,Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2972 u26 26),(R (R Z7368 u16 16) u94 94),(R u1 Z43 1)⟩,⟨Z936,Z3859,Z936,Z936⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5006,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2312 45),Z6005,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3181 u64 64),Z7647,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4354 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1781,(R (R Z5312 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z6356,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3462,Z7819,(R u65 Z434 65)⟩,⟨Z1238,(R (R (R Z4750 u8 8) u63 63) u127 127),Z1238,Z1238⟩,⟨(R u70 Z1979 70),(R Z5484 u22 22),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2667,(R (R Z6600 u64 64) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3654,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1409,(R Z4872 u8 8),Z1409,Z1409⟩,⟨Z2174,(R (R Z5752 u63 63) u127 127),Z2174,Z2174⟩,⟨(R (R Z2813 u23 23) u63 63),Z6869,(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u43 Z3007 43),(R (R Z7387 u16 16) u64 64),(R u1 Z92 1)⟩,⟨Z989,(R Z3988 u8 8),Z989,Z989⟩,⟨(R u87 Z1612 87),(R (R Z5035 u63 63) u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2332 45),Z6140,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3305,(R Z7729 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1133 70),Z4534,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1847,Z5368,Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6424,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3517,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1284 90),(R Z4788 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2038,(R (R (R Z5508 u22 22) u63 63) u127 127),Z2038,Z2038⟩,⟨(R u49 Z2687 49),Z6680,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z748 u16 16),Z3713,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u90 Z1440 90),(R Z4894 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2224 43),(R (R Z5795 u63 63) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2856,(R (R Z7187 u16 16) u64 64),Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z161,(R Z3077 u64 64),Z7449,Z161⟩,⟨Z1005,Z4088,Z1005,Z1005⟩,⟨Z1660,Z5203,Z1660,Z1660⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6216,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z333,Z3321,Z7757,Z333⟩,⟨(R u87 Z1186 87),Z4596,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1876,Z5403,Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6484,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3572,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4809 u8 8) u22 22),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2066,(R (R Z5686 u63 63) u127 127),Z2066,Z2066⟩,⟨Z2745,(R Z6773 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u78 Z814 78),Z3763,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1458,Z4942,Z1458,Z1458⟩,⟨(R u107 Z2241 107),Z5833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2877,(R (R Z7306 u16 16) u64 64),Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u113 Z2924 113),(R Z7354 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z904 u22 22) u26 26),Z3828,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1507,Z4992,Z1507,Z1507⟩,⟨(R u107 Z2277 107),Z5960,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z190,(R u45 Z3113 45),Z7552,Z190⟩,⟨Z1031,Z4292,Z1031,Z1031⟩,⟨Z1748,(R (R Z5297 u63 63) u127 127),Z1748,Z1748⟩,⟨(R u49 Z2496 49),Z6308,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3412,(R Z7791 u94 94),(R u70 Z392 70)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z4734 u8 8),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z1943,(R Z5460 u22 22),Z1943,Z1943⟩,⟨Z2648,(R Z6574 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z608,Z3618,Z608,Z608⟩,⟨Z1391,(R (R (R Z4858 u8 8) u63 63) u127 127),Z1391,Z1391⟩,⟨Z2098,Z5728,Z2098,Z2098⟩,⟨Z2780,(R Z6839 u94 94),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u90 Z2979 90),(R Z7372 u16 16),(R u65 Z63 65)⟩,⟨Z960,Z3864,Z960,Z960⟩,⟨Z1575,Z5015,Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3186,(R (R Z7659 u64 64) u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z4366 u22 22) u63 63) u127 127),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1801 43),(R Z5325 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2519 113),Z6372,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3488,(R Z7839 u64 64),Z459⟩,⟨Z1244,(R Z4773 u8 8),Z1244,Z1244⟩,⟨(R u70 Z1987 70),(R Z5494 u22 22),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2672,Z6616,Z2672,Z2672⟩⟩,⟨⟨(R u109 Z657 109),Z3672,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1413,(R Z4876 u8 8),Z1413,Z1413⟩,⟨Z2178,Z5766,Z2178,Z2178⟩,⟨(R u87 Z2823 87),(R Z6873 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u107 Z3028 107),(R (R Z7394 u16 16) u64 64),(R u1 Z104 1)⟩,⟨Z993,(R Z4034 u8 8),Z993,Z993⟩,⟨Z1626,Z5044,Z1626,Z1626⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u70 Z296 70),Z3309,(R Z7737 u94 94),(R u70 Z296 70)⟩,⟨(R Z1143 u94 94),Z4544,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1852,Z5379,Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3524,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1293,(R Z4792 u8 8),Z1293,Z1293⟩,⟨Z2047,Z5658,Z2047,Z2047⟩,⟨(R u113 Z2708 113),Z6692,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z772,Z3721,Z772,Z772⟩,⟨Z1444,(R Z4898 u8 8),Z1444,Z1444⟩,⟨(R u107 Z2228 107),Z5807,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2864 u64 64),(R Z7257 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3085,(R (R Z7460 u64 64) u94 94),(R Z166 u8 8)⟩,⟨Z1009,(R (R Z4119 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1670,(R Z5213 u22 22),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3325,(R Z7767 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),Z4612,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1881,(R (R Z5411 u63 63) u127 127),Z1881,Z1881⟩,⟨(R u113 Z2603 113),(R Z6500 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3579,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4839 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2080,Z5694,Z2080,Z2080⟩,⟨(R Z2757 u22 22),Z6779,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z818 78),Z3771,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1467,Z4948,Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R (R Z5842 u63 63) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2881,(R Z7316 u16 16),Z2881,Z2881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2886,(R Z7335 u16 16),(R u1 Z7 1)⟩,⟨Z823,Z3799,Z823,Z823⟩,⟨Z1475,(R Z4956 u22 22),Z1475,Z1475⟩,⟨(R u43 Z2250 43),(R (R Z5859 u63 63) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z176,Z3096,(R Z7482 u64 64),Z176⟩,⟨Z1020,Z4238,Z1020,Z1020⟩,⟨(R Z1675 u94 94),Z5252,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6256 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z348,Z3339,(R Z7776 u94 94),Z348⟩,⟨(R u87 Z1195 87),Z4660,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1886,(R Z5443 u22 22),Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z6535 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,Z3598,Z567,Z567⟩,⟨Z1368,(R Z4846 u8 8),Z1368,Z1368⟩,⟨Z2085,(R (R Z5707 u63 63) u127 127),Z2085,Z2085⟩,⟨Z2763,(R Z6792 u64 64),Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2946,(R Z7359 u16 16),(R u65 Z30 65)⟩,⟨(R u90 Z920 90),Z3843,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1515 u94 94),Z4997,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2300 45),Z5980,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z206 1),(R u109 Z3150 109),(R Z7601 u94 94),(R u1 Z206 1)⟩,⟨Z1036,(R (R Z4310 u63 63) u127 127),Z1036,Z1036⟩,⟨Z1768,Z5304,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z6328,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z397,Z3432,(R (R Z7796 u64 64) u94 94),Z397⟩,⟨(R u87 Z1231 87),(R Z4743 u8 8),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1964,(R Z5473 u22 22),Z1964,Z1964⟩,⟨Z2654,(R Z6588 u94 94),Z2654,Z2654⟩⟩,⟨⟨Z615,Z3635,Z615,Z615⟩,⟨Z1398,(R Z4864 u8 8),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5739,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2785,Z6857,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u90 Z2987 90),(R Z7377 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,Z3875,Z970,Z970⟩,⟨(R u87 Z1600 87),Z5025,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),(R Z6108 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z3208 u94 94),(R Z7687 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1093,Z4506,Z1093,Z1093⟩,⟨(R u107 Z1827 107),Z5361,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3496,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1254,(R Z4778 u8 8),Z1254,Z1254⟩,⟨Z2006,(R Z5499 u22 22),Z2006,Z2006⟩,⟨Z2677,Z6640,Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z3680,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1422,(R (R (R Z4882 u8 8) u63 63) u127 127),Z1422,Z1422⟩,⟨Z2205,(R (R Z5785 u63 63) u127 127),Z2205,Z2205⟩,⟨Z2843,(R Z7064 u16 16),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3047 u127 127),Z7403,(R u65 Z125 65)⟩,⟨Z998,(R Z4040 u8 8),Z998,Z998⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5053 u63 63) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6184,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z3314 u127 127),Z7748,(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1179 87),Z4556,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1862,(R (R Z5389 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z6460 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3548,Z512,Z512⟩,⟨(R u90 Z1341 90),(R Z4797 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2052,(R (R Z5671 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z804 78),Z3739,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1449,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1449,Z1449⟩,⟨(R u107 Z2234 107),(R (R Z5816 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2870,(R Z7292 u64 64),Z2870,Z2870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2890,(R Z7341 u16 16),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3813,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1483,(R Z4960 u22 22),Z1483,Z1483⟩,⟨(R u107 Z2270 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z182,Z3100,Z7507,Z182⟩,⟨Z1024,Z4265,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5272,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2484,(R Z6276 u16 16),Z2484,Z2484⟩⟩,⟨⟨(R u70 Z383 70),Z3353,(R Z7782 u94 94),(R u70 Z383 70)⟩,⟨(R u87 Z1199 87),(R (R Z4706 u63 63) u127 127),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1890,(R Z5450 u22 22),Z1890,Z1890⟩,⟨Z2628,Z6548,Z2628,Z2628⟩⟩,⟨⟨(R Z588 u16 16),Z3604,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1381,(R Z4850 u8 8),Z1381,Z1381⟩,⟨Z2090,(R (R Z5716 u63 63) u127 127),Z2090,Z2090⟩,⟨Z2771,Z6801,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2963,(R (R Z7363 u16 16) u94 94),(R u1 Z37 1)⟩,⟨(R u90 Z926 90),Z3849,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5001 u63 63) u127 127),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),(R Z5996 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3176,Z7623,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1041,(R Z4336 u22 22),Z1041,Z1041⟩,⟨Z1778,(R (R Z5309 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6344,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3437,Z7813,(R u1 Z408 1)⟩,⟨(R u87 Z1235 87),(R Z4747 u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z1968 u6 6),(R (R (R Z5480 u22 22) u63 63) u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2663,(R (R Z6597 u64 64) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u45 Z631 45),Z3651,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1404,(R Z4869 u8 8),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5746 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2809 u23 23) u63 63),Z6864,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z2992 90),(R (R Z7382 u16 16) u64 64),Z88⟩,⟨(R u87 Z981 87),Z3881,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1606 87),Z5031,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2329,Z6124,Z2329,Z2329⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3302,(R (R Z7704 u64 64) u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1127 70),(R (R Z4512 u63 63) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1840,Z5365,Z1840,Z1840⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3503,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1279 u26 26),(R Z4782 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2026,(R Z5504 u22 22),Z2026,Z2026⟩,⟨Z2681,Z6664,Z2681,Z2681⟩⟩,⟨⟨Z724,Z3708,Z724,Z724⟩,⟨Z1432,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1432,Z1432⟩,⟨(R u43 Z2218 43),Z5792,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2850,(R (R Z7179 u16 16) u94 94),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3074 u64 64),Z7429,(R u65 Z130 65)⟩,⟨Z1002,(R (R (R Z4048 u8 8) u63 63) u127 127),Z1002,Z1002⟩,⟨Z1656,Z5196,Z1656,Z1656⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6200 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z330,Z3318,(R Z7753 u64 64),Z330⟩,⟨(R u87 Z1183 87),(R (R Z4585 u63 63) u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1870,(R (R Z5396 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u49 Z2577 49),Z6472,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3559,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1348 90),(R (R Z4806 u8 8) u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2060,(R (R Z5679 u63 63) u127 127),Z2060,Z2060⟩,⟨Z2731,(R Z6769 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z808,Z3760,Z808,Z808⟩,⟨(R u90 Z1453 90),Z4935,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2238 107),(R (R Z5827 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2874,(R Z7302 u16 16),Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u49 Z2895 49),(R Z7349 u16 16),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1503,(R Z4964 u22 22),Z1503,Z1503⟩,⟨(R u107 Z2274 107),(R (R Z5870 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z187,Z3104,(R Z7535 u94 94),Z187⟩,⟨Z1028,Z4278,Z1028,Z1028⟩,⟨Z1731,(R (R Z5284 u63 63) u127 127),Z1731,Z1731⟩,⟨(R u49 Z2491 49),Z6296,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z389,Z3384,(R Z7787 u94 94),Z389⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z4720 u63 63) u127 127),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u109 Z1930 109),(R Z5455 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,Z6564,Z2645,Z2645⟩⟩,⟨⟨Z602,Z3615,Z602,Z602⟩,⟨Z1385,(R Z4855 u8 8),Z1385,Z1385⟩,⟨Z2095,(R (R Z5724 u63 63) u127 127),Z2095,Z2095⟩,⟨Z2776,Z6824,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2973,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u1 Z44 1)⟩,⟨(R Z957 u23 23),Z3860,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5007,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3182 u64 64),(R Z7651 u64 64),(R u65 Z232 65)⟩,⟨(R Z1067 u22 22),(R Z4355 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1782,(R Z5317 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z6360,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3463,(R Z7826 u64 64),(R u65 Z440 65)⟩,⟨Z1239,(R Z4768 u8 8),Z1239,Z1239⟩,⟨(R u70 Z1982 70),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2669,Z6604,Z2669,Z2669⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3656,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1410,(R Z4873 u8 8),Z1410,Z1410⟩,⟨Z2175,(R (R Z5760 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u87 Z2817 87),Z6870,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u43 Z3009 43),(R Z7388 u16 16),(R u1 Z100 1)⟩,⟨Z990,(R (R Z3992 u8 8) u22 22),Z990,Z990⟩,⟨(R u87 Z1615 87),(R (R Z5041 u63 63) u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2334 45),Z6144,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3306,(R Z7733 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1134,Z4536,Z1134,Z1134⟩,⟨Z1849,Z5369,Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3519,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1286 90),(R Z4789 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2043,Z5654,Z2043,Z2043⟩,⟨(R u49 Z2688 49),Z6684,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z749 u16 16),Z3715,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u90 Z1441 90),(R Z4895 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2225 43),Z5799,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2859,(R Z7201 u64 64),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3078 u64 64),Z7451,(R Z162 u8 8)⟩,⟨Z1006,Z4092,Z1006,Z1006⟩,⟨Z1661,Z5206,Z1661,Z1661⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6220,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3322,Z7759,(R u87 Z334 87)⟩,⟨(R u87 Z1187 87),Z4598,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1877,Z5405,Z1877,Z1877⟩,⟨(R u49 Z2590 49),Z6488,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3574,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4810 u8 8) u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2076,Z5687,Z2076,Z2076⟩,⟨Z2748,(R Z6774 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z815 78),Z3764,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1459,Z4943,Z1459,Z1459⟩,⟨Z2242,(R (R Z5834 u63 63) u127 127),Z2242,Z2242⟩,⟨Z2878,(R Z7310 u16 16),Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u113 Z2928 113),(R Z7355 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z905 u22 22) u26 26),Z3829,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1509,Z4993,Z1509,Z1509⟩,⟨(R u107 Z2278 107),Z5964,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z191,(R u45 Z3115 45),(R Z7560 u64 64),Z191⟩,⟨Z1032,Z4294,Z1032,Z1032⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨(R u49 Z2499 49),Z6312,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 Z393 70),Z3413,(R Z7792 u94 94),(R u70 Z393 70)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z4736 u8 8) u22 22),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1946,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1946,Z1946⟩,⟨Z2650,(R Z6576 u94 94),Z2650,Z2650⟩⟩,⟨⟨Z611,Z3619,Z611,Z611⟩,⟨Z1393,(R Z4859 u8 8),Z1393,Z1393⟩,⟨Z2099,(R (R Z5731 u63 63) u127 127),Z2099,Z2099⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u90 Z2982 90),(R Z7373 u16 16),(R u65 Z64 65)⟩,⟨(R Z962 u23 23),Z3866,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1578,Z5018,Z1578,Z1578⟩,⟨(R u109 Z2320 109),Z6016,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3189,Z7662,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1072 87),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1807,(R (R (R Z5326 u22 22) u63 63) u127 127),Z1807,Z1807⟩,⟨(R u113 Z2521 113),Z6376,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z463,Z3489,Z7844,Z463⟩,⟨Z1245,(R Z4774 u8 8),Z1245,Z1245⟩,⟨(R u70 Z1988 70),(R Z5495 u22 22),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2673,Z6620,Z2673,Z2673⟩⟩,⟨⟨(R u109 Z659 109),Z3674,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,(R Z4878 u8 8),Z1418,Z1418⟩,⟨Z2201,(R (R Z5767 u63 63) u127 127),Z2201,Z2201⟩,⟨(R u87 Z2832 87),Z6874,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u107 Z3033 107),(R (R Z7396 u16 16) u64 64),(R u65 Z115 65)⟩,⟨Z994,(R Z4036 u8 8),Z994,Z994⟩,⟨Z1627,(R (R Z5046 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u109 Z2357 109),Z6160,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3310,(R Z7738 u94 94),Z300⟩,⟨(R u87 Z1175 87),(R (R Z4549 u63 63) u127 127),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1853,(R (R Z5381 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3525,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1306,(R Z4793 u8 8),Z1306,Z1306⟩,⟨Z2048,Z5659,Z2048,Z2048⟩,⟨(R u113 Z2712 113),Z6696,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z773,Z3722,Z773,Z773⟩,⟨Z1445,(R Z4899 u8 8),Z1445,Z1445⟩,⟨(R u107 Z2229 107),Z5809,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2866 u64 64),(R Z7261 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3087,Z7463,(R Z167 u8 8)⟩,⟨Z1016,(R (R Z4120 u63 63) u127 127),Z1016,Z1016⟩,⟨Z1671,(R Z5214 u22 22),Z1671,Z1671⟩,⟨Z2435,(R Z6244 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u87 Z343 87),Z3326,(R Z7772 u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),Z4614,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1882,(R (R Z5414 u63 63) u127 127),Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6504,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3582,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,(R Z4840 u8 8),Z1360,Z1360⟩,⟨Z2081,(R (R Z5697 u63 63) u127 127),Z2081,Z2081⟩,⟨(R Z2758 u22 22),Z6781,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u78 Z819 78),Z3773,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1468,Z4949,Z1468,Z1468⟩,⟨(R u43 Z2246 43),(R (R Z5846 u63 63) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2882,(R (R Z7319 u16 16) u64 64),Z2882,Z2882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38251 ok38251)
