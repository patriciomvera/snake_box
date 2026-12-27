import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s40392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833459) (lf 8560036937906308562980) (lf 57349)) (node (lf 88255274414891845003001860) (lf 13087637528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 7822230227550390878248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474257) (lf 1062972120760156228) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 22541666230281) (lf 3260675) (lf 1062963868517138480) (lf 22541666230281)) (node (lf 163834346430498) (lf 107214598930486) (lf 163834346430498) (lf 163834346430498)) (node (lf 114912724082829) (lf 1098994316682887176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3424567) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557187605) (lf 8265042144118633463824) (lf 3557187605) (lf 3557187605)) (node (lf 132505178595529) (lf 1062972117538930708) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091565) (lf 1153029266142167052) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 21206925364) (lf 16912842876) (lf 21206925364) (lf 21206925364)) (node (lf 6510288981) (lf 122606955397162) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107210014928) (lf 801730904363253796) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1335431) (lf 141304224719085) (lf 1062939679261130788) (lf 1335431)) (node (lf 10846928731713944436742) (lf 12080930868) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259987013) (lf 1080969475228827712) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 1071984269629177960) (lf 876647) (lf 876647))) (node (node (lf 900812293645844612) (lf 3211535) (lf 1153055656971763762) (lf 900812293645844612)) (node (lf 1062944631225090188) (lf 1144021519950659638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 1004417075508805644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282160193960348811304) (lf 140746615554056) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44531361898505) (lf 3440961) (lf 44531361898505) (lf 44531361898505)) (node (lf 134152566636692) (lf 13690830872) (lf 134152566636692) (lf 134152566636692)) (node (lf 8265082710607389065360) (lf 122608298491966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438324303) (lf 140747018207246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560971784) (lf 3506545) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691372703) (lf 116560447045686) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007699) (lf 140751649718314) (lf 1007699) (lf 1007699)) (node (lf 68727329169461) (lf 1044928582776586282) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 882796790993584166) (lf 2483200005)) (node (lf 31338833174565) (lf 14227767331) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 9298113888429124780108) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 8559919828922833928200) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 1071986461069115448) (lf 7453250302387237781643)) (node (lf 130853293572238) (lf 1144030866671910996) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405666967695) (lf 1004396184921784334) (lf 131405666967695) (lf 131405666967695)) (node (lf 15638012073) (lf 8707800026287440527368) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417976457) (lf 3391821) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 98966650126366) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 122606552743972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943823) (lf 140748226986004) (lf 16040943823) (lf 16040943823))) (node (node (lf 88521357615247) (lf 3506557) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592313) (lf 123158724870216) (lf 4362592313) (lf 4362592313)) (node (lf 2056395) (lf 116010422566962) (lf 2056395) (lf 2056395)) (node (lf 139104664461493) (lf 107762877497400) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617319431) (lf 17249050865) (lf 97860293378096) (lf 2617319431)) (node (lf 57728186064937) (lf 107213927727134) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 1004396184519131144) (lf 13758980235) (lf 13758980235)) (node (lf 16443580645) (lf 87970057420808) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 3162411) (lf 1153052360450097232) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 123154966773776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 122606285127700) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930661) (lf 87970325921804) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 112161460944936) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038938879508502) (lf 122606686961702) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129454063665) (lf 1062930883168108564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123158188531870) (lf 878288798419763216) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471756) (lf 130856044576824) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114783927) (lf 1044949473497514064) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 90119) (lf 16980599019) (lf 936838887815643172) (lf 90119)) (node (lf 125905692598437) (lf 112163272884248) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 7379562412976084877352) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 140751649931332) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 1062977062656868400) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 113261241720910) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 1004384090159480844) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3277113) (lf 10671480971) (lf 10671480971)) (node (lf 3825639445) (lf 8855355968876922372112) (lf 3825639445) (lf 3825639445)) (node (lf 132505178595473) (lf 116009483894820) (lf 132505178595473) (lf 132505178595473)) (node (lf 130307497500845) (lf 1153049057351761932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 173731159212084) (lf 109963242962996) (lf 173731159212084) (lf 173731159212084)) (node (lf 6510288921) (lf 1004407181917274154) (lf 6510288921) (lf 6510288921)) (node (lf 1153054011731804368) (lf 1098968479770247204) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 1597579) (lf 1153060609606910172) (lf 7674728330355460833316) (lf 1597579)) (node (lf 11342766215) (lf 12885426211) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 1135039059036438640) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 1071986467847127148) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3375377) (lf 140750239547448) (lf 1006739467)) (node (lf 12819194023) (lf 1008913531800387648) (lf 12819194023) (lf 12819194023)) (node (lf 44535523106831) (lf 1071972719187050508) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789404841) (lf 882780298319167496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44533509398541) (lf 3178821) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508531) (lf 16107044888) (lf 65424767508531) (lf 65424767508531)) (node (lf 8855446076609772716176) (lf 127557510103144) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503584177088541540430) (lf 8707800029585975410702) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671579283) (lf 3195253) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 139650191573046) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007643) (lf 122608297689136) (lf 1007643) (lf 1007643)) (node (lf 16980549875) (lf 104464342564912) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 10000343173) (lf 9445881521099197104318) (lf 140748628885542) (lf 10000343173)) (node (lf 26940786663433) (lf 15033720928) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 950336496316022792) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876069) (lf 639585917635510280) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3178789) (lf 8781587032269226901566) (lf 9887797105876965343236)) (node (lf 62126769446953) (lf 9663873040) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125265038) (lf 122605076414478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 1153049057083326472) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3408207) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974220161174) (lf 112160789856286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002018649834406084) (lf 950363985986175012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718415) (lf 7674584206371291693076) (lf 17114718415) (lf 17114718415))) (node (node (lf 105014166282383) (lf 3408255) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 113263388508236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321749) (lf 950373882530496562) (lf 6510321749) (lf 6510321749)) (node (lf 8523800691) (lf 130852622024760) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10134560903) (lf 141304224686273) (lf 114354578456624) (lf 10134560903)) (node (lf 92919941079177) (lf 900827138461597726) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 122604673761288) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 882793497022201864) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 3309867) (lf 1153052362329145452) (lf 918828891648401540)) (node (lf 133602945179827) (lf 7527028265980833103888) (lf 133602945179827) (lf 133602945179827)) (node (lf 62128917192781) (lf 1004396185324437524) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429788193594314408012) (lf 1062937482385784844) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 46732801155093) (lf 3473761) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259563) (lf 131952670539816) (lf 12819259563) (lf 12819259563)) (node (lf 2023641) (lf 950367284655325222) (lf 2023641) (lf 2023641)) (node (lf 13577312605488242360368) (lf 1153029266679037972) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 303139) (lf 810727101253836816) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 138553498501216) (lf 55531042054213) (lf 55531042054213)) (node (lf 778271) (lf 17181597752) (lf 778271) (lf 778271)) (node (lf 17248985321) (lf 140751448309840) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 140748494602276) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 10940039198) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 7527172394363048755240) (lf 13893181639) (lf 13893181639)) (node (lf 8302034753247350751392) (lf 1071979320820219984) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110512261111943) (lf 3293449) (lf 1071986461069115440) (lf 110512261111943)) (node (lf 1400971) (lf 139649520787582) (lf 1400971) (lf 1400971)) (node (lf 130306155323533) (lf 950352989259120652) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3277117) (lf 13892706439) (lf 13892706439)) (node (lf 7852171285) (lf 9298239956233342550032) (lf 7852171285) (lf 7852171285)) (node (lf 132506252353741) (lf 116009886548010) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 87970460139534) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159239) (lf 3162479) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 123157382692916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777877) (lf 1004417077522071594) (lf 1777877) (lf 1777877)) (node (lf 111830139851395719213236274) (lf 936839992696242214) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1089541) (lf 14093884496544902529118) (lf 1153035864822644772) (lf 1089541)) (node (lf 127004935774343) (lf 13423108168) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 8855392024062220468288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 140753461166163) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3277077) (lf 1044949469739221048) (lf 10403029131)) (node (lf 16040583339) (lf 927851487487967304) (lf 16040583339) (lf 16040583339)) (node (lf 61028197523471) (lf 140752454778892) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175145189) (lf 1071931485487300616) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605750792) (lf 3342661) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855654) (lf 116559775957016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 130856044986478) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 738678309751390228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 1564831) (lf 116561118134336) (lf 1564831) (lf 1564831)) (node (lf 2056413) (lf 127557509644336) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 129753110380592) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074117765) (lf 141304359002353) (lf 140748897255466) (lf 11074117765)) (node (lf 57727112241161) (lf 16107044931) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 950340894362599432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 720657313366704136) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3309861) (lf 1153035866970128452) (lf 95117487743115)) (node (lf 1369155863667154984) (lf 11543904272) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750412365) (lf 1044957718626762766) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726091) (lf 720654015100207116) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155217544) (lf 3375445) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558581) (lf 131951999451166) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1044951123033391140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946257) (lf 81367618945044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843072142) (lf 3539327) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140750441922720) (lf 138552156323916) (lf 140750441922720) (lf 140750441922720)) (node (lf 8389369941) (lf 116011227922488) (lf 8389369941) (lf 8389369941)) (node (lf 7986798647) (lf 1044939577892864062) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11208351879) (lf 17248821441) (lf 134148203675696) (lf 11208351879)) (node (lf 92919873962120) (lf 1134996726899245086) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132458639373) (lf 950373879711924232) (lf 51132458639373) (lf 51132458639373)) (node (lf 15369543845) (lf 1071944681372106760) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 3244337) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282388627) (lf 9297915697060171284496) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 116008409301012) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873069) (lf 8560054939110678544396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 3162467) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845791403) (lf 12215222326) (lf 16845791403) (lf 16845791403)) (node (lf 1728663) (lf 1044957720237375526) (lf 1728663) (lf 1728663)) (node (lf 132507192107217) (lf 9003056024455457079316) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1351843) (lf 918841536031588368) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 139654889193596) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1044951124778221630) (lf 1826975) (lf 1826975)) (node (lf 1153056760913527000) (lf 1071986464424575084) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 1335429) (lf 8389615725) (lf 1153019372147982372) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1409059) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 9298239969427482083368) (lf 13893165191) (lf 13893165191)) (node (lf 843877) (lf 140752455336016) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3260685) (lf 1098976173398360114) (lf 110512261177481)) (node (lf 130303739125901) (lf 878307492667850806) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 122604942196748) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960349040712) (lf 1044909887320358920) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9346855575561) (lf 3244351) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 12080021528) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 116010423418930) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 1098966279539032078) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 3375473) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581247) (lf 105565330604086) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 1071972721200316458) (lf 761931) (lf 761931)) (node (lf 16846315699) (lf 140748629737510) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 91263223595046) (lf 4630585349)) (node (lf 127005875298439) (lf 13690830915) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 8265069196502723313736) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 720652915320127496) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3473689) (lf 1062977062656868408) (lf 11476787339)) (node (lf 16040386703) (lf 927853686511222860) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 950349690858405902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638241449) (lf 1153025967338799112) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697059469) (lf 3457353) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730988573316399126) (lf 1135012667535654936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610181) (lf 17181696160) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114734831) (lf 882793497827508244) (lf 17114734831) (lf 17114734831))) (node (node (lf 10551960982613777399822) (lf 3375485) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 130856044576816) (lf 1826971) (lf 1826971)) (node (lf 16443547861) (lf 97867272749106) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 17249067201) (lf 7674728333653995716650) (lf 13221798021)) (node (lf 31338833158153) (lf 16912449603) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1004392885984198664) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 1153002877594271752) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3227943) (lf 8781695128555888640080) (lf 112709673787525)) (node (lf 11216124835161333628944) (lf 109960827043856) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843434569) (lf 1071979316391034894) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 1152999579327774732) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 98967321215016) (lf 35737953558553) (lf 35737953558553)) (node (lf 778263) (lf 1098994318561935396) (lf 778263) (lf 778263)) (node (lf 62129856716849) (lf 801722101290909716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123708011454623) (lf 138551552344099) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 131955220676686) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 122609505796152) (lf 16980386013) (lf 16980386013)) (node (lf 2023607) (lf 936856485370658884) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7305658333200028598407) (lf 3195139) (lf 936856480001851440) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 900827139132686376) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827885064449117683724) (lf 1062965519663857672) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274535) (lf 738665108900970504) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3195187) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 1080958478233501712) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 950373880517230612) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091621) (lf 936825693676175372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116560313360530) (lf 3342691) (lf 116560313360530) (lf 116560313360530)) (node (lf 137451705548954) (lf 13825835086) (lf 137451705548954) (lf 137451705548954)) (node (lf 2023623) (lf 1071979318001647654) (lf 2023623) (lf 2023623)) (node (lf 141303419347177) (lf 1153055654958497812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351717) (lf 1144021517400522768) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 954857690277511208) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 140750239719486) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140753999036632) (lf 140753864228980) (lf 140753999036632) (lf 140753999036632)))))) (node (node (node (node (node (lf 90117) (lf 8523833451) (lf 1153012775078117412) (lf 90117)) (node (lf 10773348927598900822020) (lf 107214597963800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 8855247895680004816936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 1071972722945146948) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 40133852274697) (lf 3285391) (lf 1071971067906097200) (lf 40133852274697)) (node (lf 1342130965958639626) (lf 107215270019136) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871749) (lf 1099000913752653832) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 747672308155727880) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671497359) (lf 3506487) (lf 10671497359) (lf 10671497359)) (node (lf 7852171315) (lf 8855337954478412857360) (lf 7852171315) (lf 7852171315)) (node (lf 114912858284177) (lf 1071972719723921428) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057627309) (lf 8781587004781436207116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080579607) (lf 3342697) (lf 2080579607) (lf 2080579607)) (node (lf 173731159212084) (lf 17047060606) (lf 173731159212084) (lf 173731159212084)) (node (lf 5973385289) (lf 950357389318963242) (lf 5973385289) (lf 5973385289)) (node (lf 1153054011731837160) (lf 90170691354660) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1597575) (lf 9445872513900345131228) (lf 1098968476816965668) (lf 1597575)) (node (lf 10847144912192706764834) (lf 13087703092) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874309) (lf 954875282731991116) (lf 57729796874309) (lf 57729796874309)) (node (lf 942183) (lf 1099005866588143720) (lf 942183) (lf 942183))) (node (node (lf 900812294115631238) (lf 3244303) (lf 882809985133166648) (lf 900812294115631238)) (node (lf 129753983303820) (lf 900827140743299136) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707854107422429315212) (lf 1044951121422778380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960214593576) (lf 801715504221143048) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 44533509398543) (lf 3506497) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 13825064984) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 116011631378500) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826438291535) (lf 936826793187803150) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 123157516910646) (lf 140200686117047) (lf 140200686117047)) (node (lf 679963) (lf 116010422517808) (lf 679963) (lf 679963)) (node (lf 13724936101522781798452) (lf 140748898172970) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630683653) (lf 140204578824383) (lf 936839987327336486) (lf 4630683653)) (node (lf 22542605918217) (lf 14228414548) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 8855446073854818779212) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 1152998479547695112) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3473695) (lf 140753326932024) (lf 1155085)) (node (lf 130854635782286) (lf 1135039060579942512) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125297862) (lf 122605076348942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855486620552901755048) (lf 8781587002582412951560) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697043081) (lf 3457357) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 100066161770526) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 950357388916310052) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452495) (lf 6567779561946705330196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 105014166282395) (lf 3539325) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592305) (lf 131954818023496) (lf 4362592305) (lf 4362592305)) (node (lf 1663131) (lf 950363986925699122) (lf 1663131) (lf 1663131)) (node (lf 139104664330421) (lf 114359947362360) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617368583) (lf 17249050849) (lf 1044932977064558640) (lf 2617368583)) (node (lf 57727649128457) (lf 819744752982736926) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 122604673695752) (lf 15772278987) (lf 15772278987)) (node (lf 15638241477) (lf 801728703729385480) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 3195179) (lf 8781713156148537688168) (lf 7527046280383705464964)) (node (lf 11289920812058490978322) (lf 131951059927056) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750395977) (lf 950349691261059092) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930637) (lf 855771899526365196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 113260972589096) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 950357389050527782) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510992464) (lf 1098959680723943444) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1008911880453079184) (lf 878294295977984016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 130856849883192) (lf 794719) (lf 794719)) (node (lf 16577781943) (lf 1062963872007028816) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 155655) (lf 2072827) (lf 1044925280483147812) (lf 155655)) (node (lf 99517145063557) (lf 131954482479128) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 7822284270745919422504) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441441) (lf 1044951125986181200) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 79791760605864921497911300) (lf 3178761) (lf 1071984262045827120) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 131952939393136) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 116009215295500) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1153012773199069192) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3178813) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204085) (lf 8265069165716397735952) (lf 7852204085) (lf 7852204085)) (node (lf 123709085556937) (lf 122606553661476) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 1153052355886694412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159251) (lf 3260781) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 950367284923760682) (lf 5973286937) (lf 5973286937)) (node (lf 1153054011597586640) (lf 140748495519780) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1335443) (lf 1139548161054703836) (lf 1153029267752779812) (lf 1335443)) (node (lf 15503532199) (lf 12886237248) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877828) (lf 7527136372163099492404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 1099008065611399276) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3522833) (lf 1044942872669356088) (lf 2885787659)) (node (lf 11476983951) (lf 1135014321366990912) (lf 11476983951) (lf 11476983951)) (node (lf 61028331806735) (lf 1071979316256817164) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638257865) (lf 936823494652919816) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398537) (lf 3227973) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638441930791) (lf 16912449560) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 127558315409512) (lf 696403) (lf 696403)) (node (lf 13503584176538450182222) (lf 8781587005880947834894) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671579275) (lf 3228021) (lf 10671579275) (lf 10671579275)) (node (lf 1564855) (lf 109964048269376) (lf 1564855) (lf 1564855)) (node (lf 1827037) (lf 116011630624816) (lf 1827037) (lf 1827037)) (node (lf 16443662549) (lf 107762877497392) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 9445881518900173848766) (lf 8560226090190170095654) (lf 11074084997)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 1004379691844468744) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726437) (lf 7674485120582419595272) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006482650996746) (lf 3195173) (lf 1153035866567475262) (lf 1207006482650996746)) (node (lf 62125695639569) (lf 756683904919994384) (lf 62125695639569) (lf 62125695639569)) (node (lf 8781650092016033906830) (lf 950363984509779982) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960491) (lf 1153051256106614792) (lf 7449960491) (lf 7449960491))) (node (node (lf 936828446616682632) (lf 3440975) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 113260301500446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8117540287063797563540) (lf 950367284521107492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 9002749779680795328532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8191075032088930599054) (lf 3441023) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 116561923440716) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321741) (lf 1044951123972915250) (lf 6510321741) (lf 6510321741)) (node (lf 7986896951) (lf 134151156957240) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208302727) (lf 141304224555201) (lf 127550328602672) (lf 11208302727)) (node (lf 128104447402149) (lf 918841536971112478) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 950363984107126792) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 936836692550746120) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3326251) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 7600815242275805528080) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 116008409235476) (lf 53331750395921) (lf 53331750395921)) (node (lf 13429788191944845590604) (lf 1071944681640542220) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10182836929063844724740) (lf 3490145) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819259547) (lf 138549740404776) (lf 12819259547) (lf 12819259547)) (node (lf 1777815) (lf 950373881725190182) (lf 1777815) (lf 1777815)) (node (lf 13577312604388730732592) (lf 8560226080294565445652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 319523) (lf 878300893047848976) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 950367286265937982) (lf 1843423) (lf 1843423)) (node (lf 17248985305) (lf 1062977066146562152) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 801730897383931940) (lf 1106053)) (node (lf 125905692565637) (lf 13087522846) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 8265069178910537269288) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005191840) (lf 1098994321514725456) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 92918464454789) (lf 3178765) (lf 140753326932016) (lf 92918464454789)) (node (lf 1925291) (lf 139651064365182) (lf 1925291) (lf 1925291)) (node (lf 130306960629957) (lf 116007872364556) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 74770549178376) (lf 1908841) (lf 1908841))) (node (node (lf 13892837519) (lf 3309885) (lf 13892837519) (lf 13892837519)) (node (lf 99517816152213) (lf 10603446296) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 122606956314666) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368015970476) (lf 882793497424855054) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 819742003734659206) (lf 3211631) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672799) (lf 131953475846196) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272265) (lf 1044951123436044330) (lf 15101272265) (lf 15101272265)) (node (lf 16577896691) (lf 1044926383753330726) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 14093884496544902398014) (lf 1153049058962374692) (lf 872488965)) (node (lf 12282290311) (lf 13423370312) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485861384) (lf 7600977402648716738632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 140753461993582) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3375385) (lf 1062963868517138488) (lf 11476770955)) (node (lf 16040419471) (lf 954873085252239432) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 950340894765252622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388489) (lf 1098953083654176776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035389090457605734408) (lf 3375433) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104730989123407855638) (lf 123156845821976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 130856850292846) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 87970862727188) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 2089151) (lf 123158187999296) (lf 2089151) (lf 2089151)) (node (lf 1810587) (lf 127558314950704) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 130852622024752) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221601413) (lf 141304359002337) (lf 882798990016839722) (lf 13221601413)) (node (lf 31339370061861) (lf 16107724912) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 1004384089891045384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852630117) (lf 666607515399782408) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3326245) (lf 1153051260133146692) (lf 112709673787531)) (node (lf 1369155862660448272) (lf 98965710602256) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843434573) (lf 1062965520066510862) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726059) (lf 639588116121894924) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 138549069316126) (lf 31339772813353) (lf 31339772813353)) (node (lf 729159) (lf 1044957720103157796) (lf 729159) (lf 729159)) (node (lf 62129856946225) (lf 936830091722620948) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140077751713934) (lf 1597475) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17181450400) (lf 139651667968076) (lf 17181450400) (lf 17181450400)) (node (lf 8389369933) (lf 116011630624824) (lf 8389369933) (lf 8389369933)) (node (lf 2023667) (lf 1062953976402378814) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13355835527) (lf 9482770506746634698944) (lf 17180327984) (lf 13355835527)) (node (lf 127554691580068) (lf 1135014319085289502) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 1004417075240370184) (lf 59928551661581) (lf 59928551661581)) (node (lf 9003074085041038983332) (lf 1098966279136378888) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961376916589078724614) (lf 3309873) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308953267) (lf 810742500590780432) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 950363984912433172) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639757) (lf 936825693676109836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 3195235) (lf 117110136283269) (lf 117110136283269)) (node (lf 104465551409306) (lf 12886310976) (lf 104465551409306) (lf 104465551409306)) (node (lf 1827015) (lf 1062965521677123622) (lf 1827015) (lf 1827015)) (node (lf 141303419363561) (lf 1153049057888632852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1368227) (lf 1008913528579162128) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 810742501530304542) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1062965523287736382) (lf 1843297) (lf 1843297)) (node (lf 140753999134952) (lf 1099008062188847212) (lf 140753999134952) (lf 140753999134952))))) (node (node (node (node (lf 1597573) (lf 8389566573) (lf 855774093315080228) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1409187) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777927) (lf 864790096044884020) (lf 15503777927) (lf 15503777927)) (node (lf 876645) (lf 1062977069569114216) (lf 876645) (lf 876645))) (node (node (lf 756683911430455428) (lf 3293453) (lf 140749434191922) (lf 756683911430455428)) (node (lf 130303739076749) (lf 900827140072210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 950367282910494732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040680) (lf 1062924286098276360) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 26939175854093) (lf 3277119) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517749035156) (lf 12214255640) (lf 99517749035156) (lf 99517749035156)) (node (lf 132505178546321) (lf 14161281080) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826572574827) (lf 140748226936846) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028832560988180) (lf 3408241) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 1071979318270083114) (lf 1007709) (lf 1007709)) (node (lf 9224480056519836713138) (lf 93469226172458) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 141304358985975) (lf 936839987327270950) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 13691805772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 8855446071655795523656) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 630578717843881992) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3490073) (lf 1071984262045827128) (lf 13624270987)) (node (lf 16040583311) (lf 1080976073842098252) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644899552838074382) (lf 950350790370050062) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175145161) (lf 7674728314962298044424) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520417992841) (lf 3490121) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015642841255) (lf 1135023662652096536) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 950350791846445092) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194319) (lf 936836693356052500) (lf 16175194319) (lf 16175194319))) (node (node (lf 10551960982613777367054) (lf 3391869) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 112163608428616) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 130856849883184) (lf 1728715) (lf 1728715)) (node (lf 16443547829) (lf 1098976176351641650) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904033) (lf 1153029268155433002) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 16913031292) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 950350789967396872) (lf 5302231115) (lf 5302231115)) (node (lf 7852564517) (lf 738678308946083848) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3309863) (lf 1153049061915164752) (lf 112711552868493)) (node (lf 1466419) (lf 112159850332176) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 1098994317085540366) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224444023324234301610) (lf 747685508469276684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (node (lf 974919) (lf 140751649669156) (lf 974919) (lf 974919)) (node (lf 62129722695761) (lf 7010564470111323176980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 123708011454609) (lf 107212047581200) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 138552290541646) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 127557509644344) (lf 14832804045) (lf 14832804045)) (node (lf 17114783987) (lf 1044942876427747396) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1044942872669356080) (lf 1122313)) (node (lf 127554691563656) (lf 918841537642201128) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114947084) (lf 1062972116733624328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 738665109437841416) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 3227955) (lf 9731956875) (lf 9731956875)) (node (lf 3825639475) (lf 8855247882485865283600) (lf 3825639475) (lf 3825639475)) (node (lf 132505178595533) (lf 1044951121959649300) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823949) (lf 1098955282677432332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 3178857) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137450900242586) (lf 14228488276) (lf 137450900242586) (lf 137450900242586)) (node (lf 1630359) (lf 1098994318696153126) (lf 1630359) (lf 1630359)) (node (lf 132507057856721) (lf 747687708834709540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773132748219717271556) (lf 1335320) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907571875973) (lf 1080958479844114472) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457348688) (lf 140751649882174) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140753864818904) (lf 747687701318516772) (lf 140753864818904) (lf 140753864818904)))))) (node (node (node (node (node (lf 155653) (lf 17114833147) (lf 1153014974101405732) (lf 155653)) (node (lf 99517413531813) (lf 107215269134360) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 9297969753449839362088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474209) (lf 1098994320709419076) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 40134926016521) (lf 3293443) (lf 1098992666072973360) (lf 40134926016521)) (node (lf 1342130965958639626) (lf 109964250415176) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 112713566560397) (lf 1004380791624548364) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 747672308692598792) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3178809) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 7600977371862391160848) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353743) (lf 1098994317488193556) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127590605) (lf 1153035863212032012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691192343) (lf 3178861) (lf 3691192343) (lf 3691192343)) (node (lf 21207416896) (lf 100067638165556) (lf 21207416896) (lf 21207416896)) (node (lf 5973385241) (lf 116009885696042) (lf 5973385241) (lf 5973385241)) (node (lf 1085498367919587536) (lf 936838893184614436) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1204363) (lf 1153060609606975724) (lf 140748494667812) (lf 1204363)) (node (lf 10847144904496058220550) (lf 12215148598) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 1080976072298594380) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 1099005867393450088) (lf 942187) (lf 942187))) (node (node (lf 900812294115631236) (lf 3293455) (lf 936853181466918968) (lf 900812294115631236)) (node (lf 1062944631225090188) (lf 918841539252813888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1044957718492545036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145191) (lf 7674647250169005228040) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175837705) (lf 3522881) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638441930803) (lf 14227767320) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 116012436684880) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503521126143666995278) (lf 1153025967741452302) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080595987) (lf 3391859) (lf 2080595987) (lf 2080595987)) (node (lf 12953575583) (lf 131953610063926) (lf 12953575583) (lf 12953575583)) (node (lf 1007691) (lf 14160429104) (lf 1007691) (lf 1007691)) (node (lf 112434676543674628493180980) (lf 97867272699952) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 4630814725) (lf 9445881521099734106334) (lf 1044926379994841126) (lf 4630814725)) (node (lf 57727112241189) (lf 14227767363) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 8265096221399022469198) (lf 128106595131529) (lf 128106595131529)) (node (lf 1597603) (lf 720654014831771656) (lf 1597603) (lf 1597603))) (node (node (lf 1206973497100812292) (lf 3490079) (lf 140753863868472) (lf 1206973497100812292)) (node (lf 130854635749518) (lf 1144046259834699888) (lf 130854635749518) (lf 130854635749518)) (node (lf 8191291231262545068174) (lf 950357387439915022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817677) (lf 3490125) (lf 114909770817677) (lf 114909770817677)) (node (lf 855784546461073558) (lf 105563719991326) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007206549) (lf 116009483042852) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114718439) (lf 738671706507608084) (lf 17114718439) (lf 17114718439))) (node (node (lf 88521357582479) (lf 3359103) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356228145) (lf 138551887888456) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 950367285460631602) (lf 2056347) (lf 2056347)) (node (lf 9298262528114529304756) (lf 127554087092280) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4765048839) (lf 17249050817) (lf 140749434142768) (lf 4765048839)) (node (lf 57728185999369) (lf 878301993499017246) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 950357387037261832) (lf 13893197963) (lf 13893197963)) (node (lf 15638241445) (lf 87970057486344) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401546) (lf 3244331) (lf 1153051262549065832) (lf 918828891648401546)) (node (lf 12282405043) (lf 138548129792016) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 950350790772703252) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788193594314408036) (lf 936836692819181580) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46730922074131) (lf 3408225) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511056563710617616424) (lf 116559507521576) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827033) (lf 116009617260582) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992432) (lf 140747420925972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1008911880453079184) (lf 94568939913232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 139652204838996) (lf 55530505183301) (lf 55530505183301)) (node (lf 778319) (lf 134154579509304) (lf 778319) (lf 778319)) (node (lf 17249001717) (lf 1071971071261786192) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 548871) (lf 17114816755) (lf 1062939679261065252) (lf 548871)) (node (lf 125906229469349) (lf 138551552344088) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912860231) (lf 8855301938875533361192) (lf 6912860231) (lf 6912860231)) (node (lf 141302345375905) (lf 1062965524495695952) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 92918464454791) (lf 3211529) (lf 1099005860212703280) (lf 92918464454791)) (node (lf 11611234443) (lf 131954482970736) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 122606285062156) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 765686707202113544) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3195197) (lf 13892706443) (lf 13892706443)) (node (lf 3557072917) (lf 8855364976076177129488) (lf 3557072917) (lf 3557072917)) (node (lf 132505178579145) (lf 116009618112550) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 720657313769357326) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 113261777895476) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 1004410480452206634) (lf 15101272277) (lf 15101272277)) (node (lf 1990771) (lf 91270202916902) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597587) (lf 1153060609204256988) (lf 8560226089090658467876) (lf 1597587)) (node (lf 100616656707719) (lf 12885450816) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 7822284277342989189172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 1099008066416705644) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3178773) (lf 1062957271447273528) (lf 2885804043)) (node (lf 16040419495) (lf 1144021520621748288) (lf 16040419495) (lf 16040419495)) (node (lf 43435743043599) (lf 1098994316951322636) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638257833) (lf 1044909887320424456) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389073414974177288) (lf 3260741) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638307680295) (lf 17046683672) (lf 34638307680295) (lf 34638307680295)) (node (lf 942163) (lf 129756533358700) (lf 942163) (lf 942163)) (node (lf 140203907735787) (lf 1153035863346249742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302683) (lf 3277173) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 112163071557696) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 122608700391472) (lf 1810643) (lf 1810643)) (node (lf 16443662517) (lf 114359947362352) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221568645) (lf 9408965512754617893054) (lf 1153035864956862502) (lf 13221568645)) (node (lf 31338833174537) (lf 16107044899) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 950337595827666952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 8559928836122088685576) (lf 7852597349) (lf 7852597349))) (node (node (lf 1207006482449645572) (lf 3227941) (lf 1153052359242137662) (lf 1207006482449645572)) (node (lf 62126769446929) (lf 86871082516496) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 950367283044712462) (lf 1712209) (lf 1712209)) (node (lf 16040960235) (lf 1153052355618258952) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233932) (lf 3457359) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107989974220062870) (lf 116558836432926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406036) (lf 1004410480049553444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 1153011674492731412) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953567392) (lf 123158993305676) (lf 12953567392) (lf 12953567392)) (node (lf 8389402717) (lf 1062965522482430002) (lf 8389402717) (lf 8389402717)) (node (lf 8523800679) (lf 17181179960) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13355786375) (lf 17248952545) (lf 129749620293680) (lf 13355786375)) (node (lf 128104447402121) (lf 954870333990141982) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1004407179635572744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 1044923083607834632) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3178801) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308936883) (lf 8264898028930557345808) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 122605479002132) (lf 62127843418129) (lf 62127843418129)) (node (lf 13429788193594314358860) (lf 1098966279404814348) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10182981059645083369476) (lf 3514795) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16845889715) (lf 139649252048936) (lf 16845889715) (lf 16845889715)) (node (lf 1728711) (lf 1004417077253636134) (lf 1728711) (lf 1728711)) (node (lf 132507192107241) (lf 8707800032884510294036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352291) (lf 878307490117713936) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 138554572243056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 950373883335802942) (lf 1827023) (lf 1827023)) (node (lf 16443580633) (lf 1071984265401319528) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 7010564478907416199204) (lf 1138821)) (node (lf 125906229436549) (lf 11275624488) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512007) (lf 8855392010868080934952) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005126304) (lf 140751447679056) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110510650499205) (lf 3195149) (lf 140753461166128) (lf 110510650499205)) (node (lf 95119232770189) (lf 1080971125033140276) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 122604942131212) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 882780298319101960) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600770206283894702214) (lf 3326269) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573477) (lf 11274616856) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579089) (lf 14161281072) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298226494919463764140) (lf 936836692953399310) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759285257) (lf 3285391) (lf 31337759285257) (lf 31337759285257)) (node (lf 1432213955031851062) (lf 138550545711156) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1843417) (lf 1044957720505810986) (lf 1843417) (lf 1843417)) (node (lf 16846332147) (lf 1062940782262845478) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409359877) (lf 14093884496544365527102) (lf 1153052357497307172) (lf 1409359877)) (node (lf 15503646887) (lf 13690830883) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 8265060189303468556360) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 140753462091886) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3408153) (lf 1098992666072973368) (lf 13624254603)) (node (lf 12819161231) (lf 1135017070347386952) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 116009215311886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789388457) (lf 140746615619592) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724190736521) (lf 3408201) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 1135006070465789976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728659) (lf 134154579869812) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 801728704534691860) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960965571011592206) (lf 3187075) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 131954281152576) (lf 17114325151) (lf 17114325151)) (node (lf 1827019) (lf 129756532932656) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 134151156957232) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074183301) (lf 17249067249) (lf 936842186350592042) (lf 11074183301)) (node (lf 26940786647049) (lf 16912449571) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 116009215262728) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3162407) (lf 1153052359644790852) (lf 112711552835723)) (node (lf 1369155863667154960) (lf 100065222246416) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523155985) (lf 1062972117136277518) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846282987) (lf 7674485122781442850828) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 139648580960286) (lf 31339772813337) (lf 31339772813337)) (node (lf 974937) (lf 1062965521542905892) (lf 974937) (lf 974937)) (node (lf 62129856913489) (lf 1098959680723877908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 106113677910161) (lf 107212987195422) (lf 106113677910161) (lf 106113677910161)) (node (lf 1597507) (lf 116562057658446) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 122608700391480) (lf 15101305045) (lf 15101305045)) (node (lf 2089207) (lf 1071961175657136190) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 936853181466918960) (lf 11208417415)) (node (lf 1044928033423917192) (lf 1144021518340046878) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 1044951121154342920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 140748226887688) (lf 1892455) (lf 1892455))) (node (node (lf 9961593089371192508422) (lf 3326257) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16308920467) (lf 819749699845537808) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192721) (lf 950367283447365652) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639725) (lf 140746883989516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966046916740) (lf 3228003) (lf 98966046916740) (lf 98966046916740)) (node (lf 137451705614506) (lf 13423181896) (lf 137451705614506) (lf 137451705614506)) (node (lf 2023647) (lf 1062972118746890278) (lf 2023647) (lf 2023647)) (node (lf 132507192074449) (lf 9003074038853966594068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 1080971122617221136) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 819749700785061918) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1071972722542493758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140753999134936) (lf 140753327358060) (lf 140753999134936) (lf 140753999134936))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 936838887815708708) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1409091) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1080962878159061044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942181) (lf 1062977070374420584) (lf 942181) (lf 942181))) (node (node (lf 900799099506311300) (lf 3326221) (lf 9002866889763781591090) (lf 900799099506311300)) (node (lf 95119165653132) (lf 918841538581725238) (lf 95119165653132) (lf 95119165653132)) (node (lf 8117504253868195217548) (lf 1004410478438940684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807456308923179341512744) (lf 1071931485487235080) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361898509) (lf 3350935) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152566751396) (lf 12885426200) (lf 134152566751396) (lf 134152566751396)) (node (lf 132506252353681) (lf 14966587448) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574823) (lf 8560054940210190172174) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84628054252196339615170568) (lf 3457393) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114341567) (lf 112162400469046) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 1098994318964588586) (lf 761883) (lf 761883)) (node (lf 2007157) (lf 93469226237994) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 141304358985967) (lf 1044926379994775590) (lf 2483134469)) (node (lf 1384489) (lf 13825761358) (lf 1384489) (lf 1384489)) (node (lf 119311039013061) (lf 8265069198701746569292) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 630578718380752904) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3522841) (lf 1099005860212703288) (lf 11476885643)) (node (lf 104465014505614) (lf 1135019269370642508) (lf 104465014505614) (lf 104465014505614)) (node (lf 131405666967755) (lf 1004393985898496014) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175145129) (lf 1153029265873731592) (lf 16175145129) (lf 16175145129))) (node (node (lf 114908697059465) (lf 3539273) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642841239) (lf 92369580261406) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 1004393987374891044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485263) (lf 1044923084413141012) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 86441664369572064459407374) (lf 3416479) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 113263120072776) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 134154579509296) (lf 2056403) (lf 2056403)) (node (lf 16443416757) (lf 140749435043890) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 141304358904001) (lf 1153035865225297962) (lf 1105927)) (node (lf 57727112224777) (lf 17046986878) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 1004393985495842824) (lf 13893214411) (lf 13893214411)) (node (lf 6778560549) (lf 747685508200841224) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3326247) (lf 8781713142954398154832) (lf 112711552835717)) (node (lf 11289650596080848748562) (lf 113259361976336) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 62128917192783) (lf 140751649488910) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 765699906978791436) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 105564391079976) (lf 35737953542185) (lf 35737953542185)) (node (lf 581655) (lf 950352991003951142) (lf 581655) (lf 581655)) (node (lf 62129722695729) (lf 1153019371074240532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105563922088080) (lf 10939924496) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630403) (lf 139651802185806) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 127558314950712) (lf 16980353237) (lf 16980353237)) (node (lf 16577880247) (lf 1062957274937262148) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852209157) (lf 3227907) (lf 140750642249776) (lf 40133852209157)) (node (lf 1400875) (lf 1135014319756378152) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1071972718918615048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6912794663) (lf 7674584199774221926408) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431691) (lf 3309875) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864371) (lf 9298023783451228373008) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858316945) (lf 1044957719029415956) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057823917) (lf 140746884055052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087049461892) (lf 3211625) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372394033306) (lf 15033794656) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2023575) (lf 140751649685542) (lf 2023575) (lf 2023575)) (node (lf 141303419347153) (lf 765702107344224292) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10773348927599102173218) (lf 1597464) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377247941) (lf 1135001675372658728) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 950373883738456132) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056315) (lf 747687701855387684) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 286725) (lf 16980599027) (lf 90163711967268) (lf 286725)) (node (lf 95119098552453) (lf 109964249595928) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 7084369471799921393704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345441489) (lf 1099000917779185732) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 40134926082057) (lf 3350935) (lf 140751447654448) (lf 40134926082057)) (node (lf 1417387) (lf 112163273670732) (lf 1417387) (lf 1417387)) (node (lf 130305886871693) (lf 950340894631034892) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 7674593206973476683784) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 3211577) (lf 13892722831) (lf 13892722831)) (node (lf 3825639461) (lf 8265060158517142978576) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573265) (lf 140751649538068) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104127590573) (lf 8781695091172493295628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 3195245) (lf 3691241495) (lf 3691241495)) (node (lf 21207416884) (lf 105565196386356) (lf 21207416884) (lf 21207416884)) (node (lf 6510288969) (lf 122606955462698) (lf 6510288969) (lf 6510288969)) (node (lf 1153054011731837136) (lf 1044925284241702948) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1335435) (lf 1153060609606975708) (lf 9002866882067200196644) (lf 1335435)) (node (lf 12282306727) (lf 13087719478) (lf 12282306727) (lf 12282306727)) (node (lf 57729259970569) (lf 1008922876307046484) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 140753059340392) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3326223) (lf 1098982770468175928) (lf 1138699)) (node (lf 129753983254668) (lf 954870336271843392) (lf 129753983254668) (lf 129753983254668)) (node (lf 1695823) (lf 1062965519932293132) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 855758700152291336) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3547567) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 15033171992) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 122609506451536) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13503584177088541573198) (lf 7674728318260832927758) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 2080595979) (lf 3178869) (lf 2080595979) (lf 2080595979)) (node (lf 17114341567) (lf 138550679928886) (lf 17114341567) (lf 17114341567)) (node (lf 614427) (lf 14965735472) (lf 614427) (lf 614427)) (node (lf 13724936101521842143284) (lf 10737877040) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 9463472261) (lf 9445881521099733975230) (lf 1098969576328593446) (lf 9463472261)) (node (lf 31339370061863) (lf 14228676692) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668971721) (lf 8855446074954330406990) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 639585917098639368) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797105876965343236) (lf 3522847) (lf 1153029269497610302) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 1144052856904466556) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297806) (lf 116008006647822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817673) (lf 3359055) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161190) (lf 109961766567966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 122606552809508) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911055) (lf 7010501419716539875348) (lf 16040911055) (lf 16040911055))) (node (node (lf 105014166282391) (lf 3383707) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362543153) (lf 139651399532616) (lf 4362543153) (lf 4362543153)) (node (lf 9224371956932425629850) (lf 1004410480989077554) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 129753110380600) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 141304224686305) (lf 107756703383600) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 878307491057238046) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15772246155) (lf 116007603994632) (lf 15772246155) (lf 15772246155)) (node (lf 16443613413) (lf 855771899257929736) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3260715) (lf 1153052362060709992) (lf 918828891447050372)) (node (lf 100617462112403) (lf 139647641436176) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 950352989795991572) (lf 44535388905489) (lf 44535388905489)) (node (lf 13429734148749317144652) (lf 1044923083876270092) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 46730922074117) (lf 3440993) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511056563710483300376) (lf 123156577386536) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777863) (lf 122606687027238) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510795824) (lf 1153025968144105492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 123158188531856) (lf 107213927612432) (lf 123158188531856) (lf 123158188531856)) (node (lf 42336097181701) (lf 131956428636256) (lf 42336097181701) (lf 42336097181701)) (node (lf 1040479) (lf 134155384815672) (lf 1040479) (lf 1040479)) (node (lf 17249001705) (lf 1098992669026058320) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 1071946878650023972) (lf 155659)) (node (lf 99517413499013) (lf 139651063988248) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302181895) (lf 9298023796645367906344) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005191888) (lf 1071972723750453328) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110510650499207) (lf 3227913) (lf 140753058463792) (lf 110510650499207)) (node (lf 15772000427) (lf 138551552737404) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 1004393985764278284) (lf 121510062301325) (lf 121510062301325)) (node (lf 15503777959) (lf 7674611221371986198536) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3244349) (lf 10671480967) (lf 10671480967)) (node (lf 7852171301) (lf 8855446040869469945872) (lf 7852171301) (lf 7852171301)) (node (lf 114912724066449) (lf 122606687879206) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007368016167084) (lf 87970460073998) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282224791) (lf 3342701) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 116560312827956) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 950373881993625642) (lf 14564368585) (lf 14564368585)) (node (lf 7852679219) (lf 91270202982438) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 9002947946860493013028) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 13087801408) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754491495030974873608) (lf 9298023804341949300790) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876163) (lf 140753327775852) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3227925) (lf 140750642249784) (lf 9597722763)) (node (lf 12819193999) (lf 918844288233209928) (lf 12819193999) (lf 12819193999)) (node (lf 61028197556239) (lf 1099000914021089292) (lf 61028197556239) (lf 61028197556239)) (node (lf 128108608430249) (lf 1062924286098341896) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090457605750796) (lf 3293509) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93694038668630720082395158) (lf 864783491727163416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745107) (lf 129757338665068) (lf 1745107) (lf 1745107)) (node (lf 16175194347) (lf 1153052356020912142) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269907) (lf 3342709) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 113262583201856) (lf 17114325175) (lf 17114325175)) (node (lf 1810635) (lf 116012436029488) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 127554087092272) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000375941) (lf 17249067261) (lf 936842186350526506) (lf 10000375941)) (node (lf 57728185999399) (lf 16107462768) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 1004380791356112904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 1152999579059339272) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006482650996740) (lf 3260709) (lf 8707800059272789360708) (lf 1207006482650996740)) (node (lf 1369129474381381648) (lf 92368640737296) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523156041) (lf 1004417075643023374) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846266603) (lf 1153055654153191432) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233928) (lf 3539279) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 123155906297886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 950373881590972452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 801722100888240148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140627843104910) (lf 3506559) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17181450430) (lf 131955086458956) (lf 17181450430) (lf 17181450430)) (node (lf 6241820749) (lf 140751649783858) (lf 6241820749) (lf 6241820749)) (node (lf 8523800631) (lf 936853186835775550) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10134610055) (lf 17248952513) (lf 130849266139184) (lf 10134610055)) (node (lf 128104447385737) (lf 1080971123556745246) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 950367282642059272) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547813) (lf 1062937482117349384) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3211569) (lf 43432789794827) (lf 43432789794827)) (node (lf 133602810945683) (lf 8855193839290336739344) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192777) (lf 950357387842568212) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 140748226920460) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981059645284720644) (lf 3539297) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12013887643) (lf 12081004596) (lf 12013887643) (lf 12013887643)) (node (lf 2023635) (lf 1044951123167608870) (lf 2023635) (lf 2023635)) (node (lf 141303419363565) (lf 1153035863748902932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 417827) (lf 900827137522073616) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 139654083887216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1004417078864248894) (lf 2089183) (lf 2089183)) (node (lf 17248887001) (lf 140753058922600) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 9002812838871671652388) (lf 1204357)) (node (lf 8412526040113757855906) (lf 13087604776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503843527) (lf 9298113868637915480104) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397715736690848) (lf 140751650029648) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110512261111941) (lf 3244301) (lf 140753863868464) (lf 110512261111941)) (node (lf 130303739125925) (lf 1144021519816441908) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 116007872430092) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129453998121) (lf 936823494652854280) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3211583) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 1409048) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353737) (lf 14966587440) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007367613317292) (lf 1044923084010487822) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428896601853558792) (lf 3342703) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575607) (lf 139650057355316) (lf 12953575607) (lf 12953575607)) (node (lf 1777865) (lf 1062965521945559082) (lf 1777865) (lf 1777865)) (node (lf 16443662515) (lf 1071947981517602854) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 14093884494345342271550) (lf 1153055656032239652) (lf 2483101701)) (node (lf 15503515783) (lf 13691543628) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 8855355999663247949896) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 5239505895649074839560) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3424537) (lf 140751447654456) (lf 10403045515)) (node (lf 16040583335) (lf 1144024269602144328) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 122606285078542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241481) (lf 7674701293364533772296) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520417992845) (lf 3424585) (lf 88520417992845) (lf 88520417992845)) (node (lf 93696104730989123407757334) (lf 954868679756480536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 17181597856) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 87970862792724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10551960982613777399830) (lf 3219847) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 138551351017536) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 129757338239024) (lf 2056415) (lf 2056415)) (node (lf 16980549813) (lf 17181179952) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221666949) (lf 17249067233) (lf 1098971775351849002) (lf 13221666949)) (node (lf 57727649128485) (lf 16912769148) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 950349690455752712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693605) (lf 8559955857719852957704) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3211559) (lf 8707908152260916215888) (lf 95117487743109)) (node (lf 11216124835161333628944) (lf 105562780467216) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750412361) (lf 1071972719321268238) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 8559928838321111941132) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 11544100904) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 1071972720797663268) (lf 729111) (lf 729111)) (node (lf 62129856913457) (lf 140747420860436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123705863954577) (lf 107213658325027) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 123159127523406) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 116012436029496) (lf 15101305037) (lf 15101305037)) (node (lf 2023655) (lf 140750240350270) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 140750239547440) (lf 13356032135)) (node (lf 1044928033423917192) (lf 878307491728326696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 1044957718224109576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593097067841052682) (lf 3162419) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8929043885775664726162) (lf 900814493138354192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 1004410478975811604) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307900154029) (lf 882782497342423052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558232961156) (lf 3309923) (lf 116558232961156) (lf 116558232961156)) (node (lf 137451705614490) (lf 13691617356) (lf 137451705614490) (lf 137451705614490)) (node (lf 1826967) (lf 1071972720931880998) (lf 1826967) (lf 1826967)) (node (lf 141303419363537) (lf 1153052356423565332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1466531) (lf 1135014318145765392) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 864785697729937448) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 1071979319612260414) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135256306680024) (lf 140753461575790) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 1204359) (lf 141304224768245) (lf 1044925280483213348) (lf 1204359)) (node (lf 1368103) (lf 1597612) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1080963977670688822) (lf 1646665) (lf 1646665)) (node (lf 827427) (lf 1071984268823871592) (lf 827427) (lf 827427))) (node (node (lf 7379454313395251101828) (lf 3162383) (lf 1153049059901898802) (lf 7379454313395251101828)) (node (lf 129753983303844) (lf 1135014320695902262) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707800064226900869260) (lf 950373879980359692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 1098953083654111240) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854089) (lf 3375425) (lf 26939175854089) (lf 26939175854089)) (node (lf 134152566751380) (lf 13422362648) (lf 134152566751380) (lf 134152566751380)) (node (lf 8855446076609906966728) (lf 116011228725310) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826572574799) (lf 936826793187737614) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560988168) (lf 3482023) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575607) (lf 113261912113206) (lf 12953575607) (lf 12953575607)) (node (lf 680011) (lf 1099000916034355242) (lf 680011) (lf 680011)) (node (lf 68727329300565) (lf 936842191719497770) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630618117) (lf 141304358953199) (lf 140748628820006) (lf 4630618117)) (node (lf 26940786663461) (lf 13826023502) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 8855365009061525962828) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 7674476113383164837896) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3359007) (lf 140753058463800) (lf 13624500363)) (node (lf 130854635782310) (lf 1144026468625399884) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858267791) (lf 950352989393338382) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789159081) (lf 8560226073697495678984) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114909770817679) (lf 3375437) (lf 114909770817679) (lf 114909770817679)) (node (lf 100617327796375) (lf 11544018974) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 950352990869733412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718443) (lf 1098966279941685268) (lf 17114718443) (lf 17114718443))) (node (node (lf 88521357615255) (lf 3473789) (lf 88521357615255) (lf 88521357615255)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 134155384815664) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 104464342564920) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1006706695) (lf 141304358772929) (lf 1153052357899960362) (lf 1006706695)) (node (lf 31339370061833) (lf 17047249022) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 950352988990685192) (lf 15772262603) (lf 15772262603)) (node (lf 15906709733) (lf 765699906710355976) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3375401) (lf 1153051260938453072) (lf 774698310208405636)) (node (lf 11289920813158069854242) (lf 116557896908816) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 53331750412305) (lf 116009215361044) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930667) (lf 87970325856268) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 109962437656616) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 1004396186532397094) (lf 974871) (lf 974871)) (node (lf 62129722499121) (lf 936830091722686484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 123156108132496) (lf 13087408144) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 129756532932664) (lf 16980353229) (lf 16980353229)) (node (lf 17114783975) (lf 140750643003460) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40134925950981) (lf 3252619) (lf 1044949469739221040) (lf 40134925950981)) (node (lf 163830118498314) (lf 1144021519011135528) (lf 163830118498314) (lf 163830118498314)) (node (lf 114912724082885) (lf 1071979315988381704) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3359031) (lf 9731956871) (lf 9731956871)) (node (lf 3557187621) (lf 7527172381168909221904) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573321) (lf 1062965520469164052) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091597) (lf 8560145011103226118156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116560313360516) (lf 3228009) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389140533) (lf 16107536496) (lf 8389140533) (lf 8389140533)) (node (lf 9076798002143725928598) (lf 116009885630506) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419314385) (lf 90170691289124) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10773348921001831055364) (lf 107213658325016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 7084360464600666636328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709890961569) (lf 1062965523690389572) (lf 123709890961569) (lf 123709890961569)) (node (lf 8523849851) (lf 7674593222366639472676) (lf 8523849851) (lf 8523849851)))))))
set_option maxRecDepth 524288 in
private def p40392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125c07351a7864a0c9c75b919585523a1a8b6c9b11311301629b853b1d76300e1ed8c01892e101a5fec3d70cb214ec1f74bf98926120c2e349ad936a23da4b8c3c3070122f60cf8889911222f2441c2b11d8520b62e084a0904b1b1c33b86e50c4e26144da897085c30b84755461f904a16c441642e1a32a3b1474b83c718060b84441861f0cb23aec8af82971d1e26ae4d58e3e91070b848ca8ec5230e3a5c6388ec7135a016402a8ebb1caa14ec5fe8ebf0ef231c474b9187232a3b144d680551caa016475d853b17fa3afc1eb80311106205c170866b078e2fe41238e870d0a1b0c20f83ed125621fc487838097f3015402c8bf9041e2d625fccbf90e26176c2a84bfd80aa01641308bfd041e469a5fed16d18012fde342823b00ea01dc3f787e70afd26b66018e3f05c22fdc14b8e8f03da3a5c1e389aba30e45da441c2e10cd6300c71f8e97078e4654762918703e226b45fe8bf704360a5c1898e8f1caa07b4055803b0712242c487891110ee21fc44188e11356226414180cd0c4a11a43d285370a763aec5ffc3db080d2ff674b83c7232a3b148c3805900aa3aec72a853b17f926b6170866b232a07c475289ad17ee085c02a831e935b07bc1708e97078e461c14b8bff1d1d21a603b857e85c326b402c83db1d2e0f1c8ca8ec51d82206c1708869230e301423484070a6e3b1440d865317fb0e245fe890e980b3a5c1e391951d8a3b0440d8653230e0e24487891110fe220c4d5898b0dd618943d149ad9d2e0f1c8ca8ec51d82206c17088690ca6300c71f918703e23aec1eb803f08e6301472a805504360c4c752878f235e0fac20f89ad1106262c376874d0eba43e475f91b18cfe1b0a4d6cebb180638fc76091951d8a194c74b83c710360b844349187180a39540f8805504360c4c752878f135946be8ca8ec51d82206c3299187125a220c4d6c9ad0f4546b64969175932a26b2602c473007e0f5c40d86530a760e241f79161121d0b86601915f05c1300e74b83c7232a3b148c3805117ee0a5414d8e8f1d8207b440d8bffa30645d41c14bfd90fe26ac3d34bfba352261a434cec1230e3a5c33282111d7e1d741308c0317fe21a46024bf79d2e0f1c8ca8ec503e20864332866b1d7e3b043ae826110362fec5fb8bfd10d321a43c551a7a2da2fe28cad195050e469a8d5c895235326dc47751a78cde461c74b81f1042e086418c8315006239547558ea5078e07bc0a983811216243c43b887f11ee22bc8bd816b064a0d6c75b839917ed465633791871d2e07c474781ed232a08640288eab1c7e0f1c8bb51959d1e07b433791871d2e07c48d38ec1232a1b2415180512306086c47088e506320c5443b887f1caa3aac75288ed130a23ec0a983c705aa45ec17182d1022e0c8c193861d04c23a1c3738ebf08d21a14070801d0475469e14d8e3f1d1e07b48c38e9722ee0f1c75551a58576392a4c7c887131d468e4da88d4a34307c402c86710435465676091951d2d461e8c38ea505f63aaa8c2d18511a9467e3b78ec691b321fc46c519d91d625e6313888712f1466e3648280a30f461c72a815900aa0be40ba51998e1a465e36786d10b8d46563ae8ebf0fd23b1a8c9c2d1232323544da88eca31f191c01782390c8e00bc3f1918d83220d328c5c8ed05a546260f8866f0f2e087400b82f6a30f0c24755518590ee25ec34d5183a3020a0471f86c905363b028c0c0ab04fd45fe46b917d936e238a8bcd17911ed45ee0a982dca2f321dc4858380a2ef02ac1c0827f22eb45a44855173a2d2224a8b8c3db00b219c4201516f87b601643388404a2db16442a7516b83d6088a170ce3f05c23aea8b4c9b511c11296369871085c33b0424f847316ed002e00582e0893f12942d7849ea2cf11842505165931a226e4b0889aa2c7225c8b0c9b11255457e0f880590ce208628aec98922b726c446651598cae0104101515790fe25d4313515591c226d44c251538cee1a6a38bc5d50b1a1842389c7130c561c5a8a8c1ed00c608928a7c8a9229b271c45f514b8ac223044d9895ca293018433c8224817f02fc2e351478176171a49cc99f127145162f585930a3218428a1c5eb0a5e16342bf51418bd616544368612a27f17ac27c845d0989447e2f6911e8887110c21a857e9b5b36b46d5857ea27b44f43b0875f217144f6835875b20d944ee36b874aa2730dec89bc8151026191a89ad10503a6115e0d5802e88a3115c2b38450a2670f6c2a3866d080d1b5e36b86d50b8d44c64b286a3937a254a350c6a30c321a82897c1ab018111de22d8476a25b1194265512b8fae1f4c404864684ef07c40f982768ab3157c2ac8832a25317b4208845d09ee1312893c287058544964059123850e0de2890c5eb09fe447e20884c8a23b10442f584ff0989446e4088848a23317ac28585d70c1d445e405882aa22b117424d4e639cca39741938e62a22717bc3f08811109a44461598378a21f3a0c749824f1d31443645f89c71165442e4198375918a25b44e7437386ea17141b951098d921b92883c6770d961c92882c1890352074a379c6f30e0a191a881c6f50e0e191a880c1ad039943fe1c690faa1fb178c2c085c90bf143ee0c381b6a1f33b0c76087531d2d43de2f184f50b1217f287ac5890be943ce05880b50b8d43c60f68280a1df056417b50ed83d207fa875c04f01c1) (q (ReplayFast.packedGroup 6 0x2e48b80b705c23aac00580071d0e3a3c0f6823d230e3a5c76186cb12ea269c43b88ed059e045c43a8c1b0416037c4d549a783da2354470822500120a0a4bac3c71d2d245e05b8eab000e3a1c74781ed05c208f474b89171d861b2c4ba822500120a0c470887711da0f1c0038e8f05c207b411e91871d2e0b4487c829b22ee38fa4bac0071d1e3b0c36581ed05c208f474b88d511ae21dc43d88ed11c60a0c0558e3f053643e44b8c3c705a1245e0038e8f03da245c8c14895936e225248bc2e1016e001c7438e8f047a238c43d88d722a2469243fc6dd054502de31080071d1e07b41408e971d560f1c05b82e1047a461c47080bb90ee24141b240b7800e3aac3108e870cf63b0c1958eb71d1e07b405b887711c20a0c05691a4816f3aac4858970801702ec311800b1d4a02dc00a8e8705c208f474b81f11d5609e4332821d06260c5472a8ec5078e21fc470887711da242c4bd8985134e0b3c08b89750176186433d8ec3122e392c08d8e3f01d211a44d48ec110361baa4d4c2e1047a461c3668c0522a61e924b8ce97078e461c1c04917a30e3a5c15d89711d6d02ee74b8eab05c20f1c003823d01763a1c74781ed122d25d61708e971d560f1c05d80071d0e3a3c0f6823d0c42245e8a88e4b015e26aa43fc0a7000e3a3c203c1ed04fd02ee0058ea5016e029c00a80071d1e07b4170823d230e3a5c0f888d511ae21dc43d897b134e238c141861b0c4a1b143648ec10cd6087418983151d56395476283c722a626ac60287a48017029c0038e8f03da002c46b887b11c609fa005c0a70016001c203400b800e3a1c74781ed05c208f48c386210c460a0c47188e510f621fc75588d711f6002a05bc0071d0e3a3c0f682e1047a461c05b8ea50176238c472887b10fe235c47d89170c463aac005c3270016088248bc007016e3a9405d88e310f6235c203ce871d1e07b4170823d1352088a05dc0071d1e07b48c140b7814e001c7438e8f03da0b8411e8917016e3b0415186c9015e0a0c72588e511b2454205bc91705c2081410480a70052009400a80071d0e3a3c0f6823d03e231c46398af9044608948a88323001a392c17b80bb016e204c1bc863b0f1a1e5c2e3827f05763b144728ec310fe1b2c4ba86270c9a196475f8ebb17f245c420386bf0bba1c3257cc0071d1e07b446b887b11c6460a48bc0a7000e3a1c74781ed05c208f474b86210cea19ec1418ec311c2238c43b887b1d5623b448b83c705a20b3c3a68af91d820a6c3668e3f0236392c08682bb0e963adc417832b07292be6170823d000e3a3c0f680a70c420a0c470887711da3a5c75583c705a2242c10291870dba0a8c76380af01aa0af473583cb18561b8c1c14af38d963b0a4d4c3271d5521d68d98e6a85af21d400840079d2e3aac1e380071d6e46540f580071d6e3aac170823d1d2e0ac41578e4b05ae235443b88ed12160b443a68af321f1001e75582e1047a307443b88d5000e23de8da8e86800f46bc00388f705c226a4170826b1d7e46e474b49a9844e307a003c2e104d63afc8d7838b1352083447b8eab1d2e0c9475283151d8a0aac57c80071d821d7440d8c21185246ee43283ce95f338fc170826b1d7e23dc74b8e4b0296046c57c91b9855a1d5c76151af8522307443b88d523721d341c582e11352083410588f71d5608f48c38e9703e246d41688e8711de23c41358229044e0ab4115887b10fe3afc3c2890d12fe46bc1928ea5062a3b141c1864d22a546be540802f0c8e0bac8d751b99d560b8411e86d30db23b0c3c2826b1d0e07ac195867b04453076170823d1d2e23b460e874d05a130764768c1d05c208f474b80b3017238fc72591b782360b3a60ec90b15e623b417089a9041623dc11e8e9705a20b3c87c81170566037c725811b1c7d2bce17089a9041a23dc36991b6935323dc75582e1047a3a5c0f88c1d04d61994743821d00a22bcc15982af1d6e0f148da89a911aa1d3487c88770da6242c8dbc70f102e461c1c14af39c7e461c74b8e4b0296046c57949a985c230741358e871d5608f474b83c51351307647b8eab05c2461c74b8ebf04f20aa41568eb71d860f143ab8c1b183a21bc3c451b387963b1a8d7c641102600bc57dc1af06ed27a60f5832705bd23de74b8eab078e0a5c170823d11ee0acc15582af21f23a1c75b89a985a246448da48f79d2e3aac1e382951c7e0b841028297047a461c725814b023627a416788ed10ee235416b8e8704d60ab487c878515f50b5e8da80631d6e0b5c112487990f20042441c66b0e1d0dc64d8890e865b07ac1118225065a018c75b82af1c950b5e33d8882800f31c405986d3235e3aec32c81f100a20874170823d230e31cc003887711aa23dc16b8ea506260dc41b782eb06d2395475b8c05236a3a1c11491b3005e25f41ef887b0b8e26a424c87a7102e1c528dac1eb0656088c110867b00c63b0c1598e4aa3670b8411e8e9704d60ab475f8ec3234f19dc3ab869a85af07bc3c791a705bd001e74b83c718e202cc36991af1d7619641eb81f100a2087400382e1047a31cc476892901be039c08b84690932121c16b8bfd07de1d3472a85370e1e202c2e3815702ed001e170823d230e001400380431caa0c641898ec51d4a19643c782e311ee21dc4bd89a70f46454e40b870f1d8e1d343b787791d86454c75f51af80a2) (ReplayFast.packedGroup 6 0x477e4e389c5236925ae08181e6917f247c49189c712da22fc4b591df036d484e2d985c51055454e2979152a1f343e40c1896f036e231e49388c6a4230eac1a451958be24652907c5d70a2618428f9c5f1031e06b41d691f2a41b3f341e38fb6a4170c3c80c5209866624064d98900a40f066c902c967116f26cc45b52038fae1f4c3234e7d938e39f2900c375234947fe4058826a3fb158445989c712b547ee48f8923138e25b445f896b036e16742fc4907920e27128fcc80f101a191a8fbc533101a1e6a8fac5ef10220ed442651f18a5e47c28f9c10303a547c62ed854ca3df14bc2a651ed87e215228f5cfbf078e3ea28f4c52f0a91479e4b6896aa21b44340cd51e58bde0ef439c884a814b063420a857e8147028c00980a4a3c717bc1de8846a3c3176441351df8aae17e28eec6930ff1476e3d587b923b31cfc3a28646a3af1eb43dd8646a3ab0ab41b951cf90aa1f542f787a90f6620148e751d385ca0dca8e8c2e506ed473e42291cd8e5a1cc432351cb8bce472a73ec5e71cf9472e2fc8963138e39f645f89c51cf93afe2f58ebe9d1f16142958e8ea39325ac4b68922a38f165c35d87f8a38b1ffc87e91a52387258c8e0c9c7138946fe2ef86ff105146f63ec818f23730b941a451b58bce1f3c1c78832a367258c87e51af833e0c240cc51a58bce1f3c1c98832a33f0a4c3235195875a063c88050f98b1217e275fc5910baa3afa4bac5eb12e93b0e2088454937726f44dd4ebf90e2184a4a9c9531d6f26f449a4e8f8a82066c743c953137a22d273ec1b70abe20ca725c3b3108d2bce40887d50bde21641ce884692eb16544ba49af8a5e1ee436b8646934f1ea43d98646918b25b446249758bb2218c3094917917e241e4e3891e8e2f17ac38b48f78faa23863de88d58b221fd20ffc04503fd23362ed83f10a95222e04588d5136a222a346c68f0d1a15fa45dc8110f471f8442342e183e61a3c170464d8516191a140ceab05023adc74b83c3231203a475280071cfa0c9412989af119626dc4838364865b25b445d42818502001c3268e7c850303a475280071cfa07a41968e8705520adc15a8e8f1d86392c76288e513622334140432d81d23a940038e7d05fe0cb474780071cfa26bc76088c91c9626d415d89a6865b03a475282b11d8619ec19688d5136a23240748ea5000e39f4140c2ff135d09fe16791a9119503a60038e7d1d2e09fc7478af3119226d446a8eab01d23adc12988f704fe3a3c15680071cfa3a5c13f8e8f15e6232c4db88ef1d5603a475b83c504a60b443a68307119a26c44878383102e3b0c87c87570da63afc32f897484470cac33d822284ff3aac74b80071cfa094c0f4828115e623244da88e1122e09fc74380ad0f450a060038e7d03d23b0c365828111ca26c44668af39d56001c73e8e9704a60c1c4d740e99d56001c73e8e9704a607a41b48e8f060e26bc46489b511c22bcc75580071cfa3a5c12983071d1e26bc46489b503d20adc48b8e8681cb039400a80e89237246c4ca88e686e30dc446651899d56001c1838e7ca30f05640ba4ec58d960a0a4d7c0071cfa07a44d74ec180c607a476082250c3218840fe8e3f05053b060f488d511ae26d44db88c911c607f430d8282935f07f44d581fb0cae3b144d78ec0a30701bc2bf4911932a2442141c0ad0505454e2ea854ca2671f6475dc5970d821fda111c1e90482088a71fd169119124be4b0892e95e72bcc1404c2b890e12642e34c2982b2013c0ba4c21892a171a60fc6c90dd53076340864693531d3c4d448258e9e209260dc415005d30161eb853b07d930060f480ad04fe23944d888cd04052be6056891495071b2c87849af8cce001c73e8031008a010401e8ebb1caa38fc1ed8547180126ae0f4865b061e07f24d3cec30cf61b2c4d349a98d8e1b924bfc0a9023603124bac2870e1d245e47088d5050209fc3108009044924560f4827e910f1d3438648778b1e15fa326ce9704a63aaa170c0770475002e02b9132800f3a5c170823d000e3a3c0f6800b04d63aac75f864d078e460c470887711da0b4416787570eba3b0c760829b1c7e046c3d1c2b91c9519360038e8f0c9a1b24760866b0d963b0c36286250c363aac8c38e97078e467c3878ec7102e20841c18ec5122a1e8c44389ae8ff71d7416847f38fe615a43fd48f9936225fa326c2e10c9a083474b800b1d560f1c1358ebf000e3a3c0f6823d230e0a04470887711da242c16883830e9a1d5c3ae88171d863b04366870e90f706c40d7802e8c9b3a5c75583c7000e461c60d864d10870e641b9464d9d2e0b840058eab078e09ac75f80071d1e07b411e91870502089c470918910ee3b14476890b12f6193416883830eae1d747618ec10cd61b348a940bb83da0f0c8bb40b780ba00ba005c0071d0e3a3c0f682e1047a461c75580b700163a94193822311ae21ec47188f913d21894140400b85c208f47558e8700163adc19591871d2e0f140038e8f03da02dc11180bb11a9002e7558e97078e245c05b80071d0e3a3c170823d230e210c18a8ec500163b04364881b134e21dc485838890870e6460d400b98e607c417082790cca002c33f86cd0eda245c38788430e22177c4ba8865104d210e2e088071086191c3a583dd057613124bac91705c209e400586650d9a461c33f81f118362a0c43ac2ed0c8d))) (q (ReplayFast.packedGroup 6 0x15224dac1f317ed26ce2f191fa917f178c45f49b183da45da4d4c5f1226926961d59112934717b4914499f8bc6485a0ffc65d03fd02962f880a4932f192c4d4428383d60a0a4cac1ef22f526461289148930f07b48c0498383da466a4b6c1e922b106e62f481b8844307ac11045fd8bc617f216fc1ef05bd0b8e0f782e285bb07bc16e422583d60892142c1ed05090fae1eb83ea87db0f5c1f643ef87ae0fba0fec1e903f9080e0f48202896b179425a45418a56150229ec52b0a7917ee2f185fa9067179c41941bd8bd206f20dac5e9036906ee2f481ba906b179c41a48318bce20c241cc5e7107112ee2f284ba8973179425c44b38bca12ca25bc5e5096d08060f4820083f707a40fd488192da220249dc96d127521f64d8887c915f26c4457488f9362223a4aec9b712b921e64db8878921b26dc48648cb936e232a4bbc9b7130d250e4cf89428ac326cc2b0495f937a257a4a0c9bd12811e464e38790923b24744cb4961923a260a498c91d126122964b088a4912325844484909932a2422458c99511610b5e4da82d692e726d44c8489f936a227a3c8c9a30f21257e4d287908c4f25dc313495d92e6189a2b0c95d0ac122064af856080232204008487d90fa00422fac5e30be94bf60c381b78bd206da97dc5890bef178c2fb51ed8b1e176c8f648378bce20da87fc5e921fd483e2f5920ea46f17ac91b4bfd80862ff2762c1ed1d89446e2f7911aa25b17b4896421d83e2087210dc1f104350ffe1ed83fe880b0f6c202479b8a661e6a0b0c53502c108660f88218847707cc11d46158bd61852309c5eb0c2518462f586108c1f17ac30745518a5e15422a5c52f0a95153e297854e88030f6c200440387b6100a262c5ed0989185e2f58616883b0f7420e44c78bda131a261c5ed098513262f684c8899717b4265484d8bde2132422c5ef108921262f788489d4b03a475242f783ee0bda877c1f721dd07462f881d0839717c40e541cd8be207320e7c5f1039d211e2f78846909717bc42552c78b264b1a92ac3ad24a949964029264a3ef1f6c8fb51198b264462882c5f122094be6083913ea5ef013405052f5831e0edc0e9c5f103a54bce38986e321854bc6209857ea5df0f8c21652ed89d21b8c86f52eb836a169c25a52e98822140c22a52e78dc63fd2972c45b08e94b8e00f817aa5c3061487ac5890bc6067c90290f4a5bf162496d90fca5bb117425052db917a25ba96cc59710c24b5e35d87f0a5ab011c04d52d3828e028a968c5ed082215fa967c79d0fed392e2f787d51c954b3621d857ea5970eb40c78348a59314ec6de52c78bd6175c2858610a2db17ac2cb886d0a2e185a495d16d12554b161d691b8928b25b44a252c3924e2702960c79d0fe5488e2f59222a57f102c23b842d1d6f3adc4a052bd8cca1b0a95dc7d510aa4ae62f78e4b9022392a95bc953085517e62f185f8a56b11742eb84f909354ace2f48183036d4ac626b9294842f07c410b523f8f6a48fa957c90707914ab640488070c8d24de4d98936a5571be495552738bb249ca57bc08715ed4aae3778646938b271c2f389c5106523ee4d888faa5531f64953c7b70fe9472e8e585570aaa442a952c7d90ff14a8e3db87f28f4717c41dd87a2a543030c23d529f928e24ca94ec0d9005d14fe295853e8a9315248f683f70e214a6e2f586130c1e4a6628e81dc922f17a448b52978e32447a94ac40b08614a4e0b1854d8b221532948c35705920f22947c1f106394a36427928b8faa1fd2944c05502ed22ee2f7884f11754a1e1729277863a49dc18f48858022258444250f98bd243e2942c65f0c8d4a0e0c1819aa50308fc7d3527f836249f623085c6a1f717a41c990faa4f717bc45d52798a56058c2a0527780aa08624abc1072239249e4b689569157249c4554947938e251a93ac80b0f6e209a8e8c67f0e95068640591d0832f06842ab8196a4e7219c9235271a38226622a6c52f0a9947b629791ec919b14bc466499d933e2672937c56b0afa1fd2936c5df0dfe208a935c7d70d4a1fc2934c80b07664992933c80b076a49962f7884f0faa211a880c3ad031e44022a6c7b50a9944060d6896b8be244044b581d2a4c7247c1e4526180960c82887d03d04ca443a92fc7d924aa063c155834ca37f21848df525d8a02447a92dc3af035a444c92a510b8bce442a92cc373055a0d1292bc17302e200ba92ac5f1031e06b40e952538af615e41a4523b8bba20aa8d4c45d0b8d0d1e2f185cd0ffe48ea1a2c3450afa0d1a885d10b036d238e47191a9059d22ee1d788ba922f06dc48b83c8a4a314ac1f1853c91ff271c47f524f8e7e492a926c40b12b7271c4ad8560a4971f6c3ef8646a39347241e452498b524692923c5eb0a2e164c307524585fe3e0a492c9271249490e4e6894d933e2532920c083033d48fe2ee8826a47b457c19052018bd20e4c900523b9066470c2fc5111a22247d291bc86b246d48e62f883b5220148de2ec8612a45f44dc917523585ca0c7a2fac58709de17d2919c105225148c629985c6a45f0eac1bb837905e6467a916c4f12457020c14052298a121322913c7d90fe948963ff91a4a447175c288860ea44316f41bc521f8aba066290ec39b079d486e0418198a4331bbc4048822842f199410b52018ffe480487d52178b0e13c42fb454d8bba153290ac1072251) (q (ReplayFast.packedGroup 6 0x26d617c8b73083e21645c187ff15ea1e7489989b495eb26ec35185d10a7a150440e804307021b8c370890f22c20faa4dac7d90fee1adc50d92868e573bdc1ad91c516ae1b045c187d510b21fe234acb7d21fa259c45b8b731dee060c0cf807b12ca1a8c4b188ff0ba226d429e83e10d2a1b04984935708a615e43fc83cb10b209ec18a834915e91a5687e89650d46259c45b8b731dee060c0cf819b0d2a1cac3b249738dc62dda3b2c39f079d1cae3ec8b570ba201ec1e5872b0fd24d5c8dc472b8fb2058c17c90711bca379c18f8321214e1fdc12481f705d21aac35b904704320cfc00d80510afe191c77d8439017642d482b87590ebe0ab436990c08d2b2d5c2e890fd12ca1a8c29e8967116e2dcc77b81830336059c0cf82f9083e1d345fa90c50f7641045b8869508d24bca34ad0fd12d226748e28381121e242c8b0897307d6186430d86e10d2a1d943b584dd0e55410612a824904c6409482490bf04321a14009823a97eb3bdc42c8af596e247145c149b5833e01ec0cd81630ba21e744da86c1261244cc9ad87f70f8e0c7c190827905b64bdc10f850f066a2bd24dac79d136a1f643fa87f707961aac35b8bf49def2b440ea8b3e97eb1e7417c81630a760c7c19081f705d2457c10c90672146006c028881b0c8e3bdc85686d30176414a4dacb570f3a2fd40cd81630a7626d491e90ae984f09548394bf5830a060c57a81d517e926d63ce819b033e058c29d832122be419c6ea8dd30492098c82089b521552cce5998b310b12309a599c5850b022ccaa12c96516de1a8c9d554238102485aa10c203283f24c4469541d8e861cf4323541b8cd2100aa0cc41d0afd505e076935ea82b14f44aa847c928b25144e75413830e48943e785611395504620c8111227d503e2ec9274a81b455c487540b8cda0ffaa04d1e70bf1501e0768f14a80b204442654038822130aa00d2ad10454ffe2d2847aa7fb1f4c3cd53fb80a610029fcc5c309414a8e35e92a2a7ef102c98b53f58d7a1fe29a1c5c90b02138c1f19342a7e71af43f953f183a6043e084810f005d4fbe27d845d268d4e6e205939aa7db4e8c415511589f644529f5c8550faa1fe29f4c73b13454f9e427880527cb1f5442253e385e61e6a9f0c7cf267d4f7e35c8646a7bb0f8c86753db8ce22ffa9ecc94d12d14f5e2689316a7ab1b749e653d38e3e12e425b855d27a3169c0da53cf882214929e6c6930d821dac1658b56a7970f8429f53c9a382251c3ff871f1062156c25c53c78e8a1cfc4d353c58cbe1b3438853c380d609ca9e0c8610d7a1ed43f953bf8af2132a9dec5c110554eee4a689cd106d4ee638c8830a76f014c20153b58f3243ba961d2c3103922062f381850f9e22044e78830a7671cec26153b18966490c41853afa30209ea444c88913854eb62809364a6d7102c076936b126e10c290fc433086214ec90f53578b2e15ec2be845326ae1fda9d5c5d102d21e842a053a98f6a47a29d3c3e102c6152a9d2c55d033d4e8e2e084a2a74308bc3f18690a73f163c3dc83f723d1478e40291e2a73b1b0435c8402a73703b44db5399813a4e5e00f8174a72b272c0c28560a7270ef49c8c811108d4e3e4a688c2a71b4ab42e3538b9016171a93cc79d24f14e263ff8830a70f114c2bc87f8a70b06242bf5261809249829c1ce87032d4e0622f8646a6470edc991537fa6f64df6379882aa6f71f74174879aa6f3169441853778b5220ca9bac29106f149268a691c121f7492487d537390a620143f083b9108d444e2c69112a6e325dc4be536f835a074a9b6c02502e94b163ec818f2589254e21989530a794dae460894b136d4da61c9934f23494d9e2ae842c81c7011c071801d01394d9620884c4a6c749ac9568826a6c306141aa819ea6af1e749ab535f881612d29aec69b12ba25f29adc597260211541f08579259e14f29acc04d08014d5e1f0853ca6ab117c2e353538b2a21b430b534b8bb24d2a5fbc19117ed4d462ca920ea69f273c46281baa69b1654436860ea6971654431860ea693041c26353478e76131a898d1310a794ba604c85970d824ba29a2c3e30a7e11d44aac94312a94d0e29f86a312ca17da95bc5cf07c64adc29f4eb788563adc23a5341831200ba99fc7ff10654cf60818148a6771b8c3b353398b1217f279cc3e31e714cde03d8198a66b1f1c999c6930fed4cc63368402a65f1174261532d881612e2995c5a709694ca632890eca64f17dc898854082c306240b04627910a189a074c0e9000e0c72992c66308054c8e113834ca31b08b48c653218166039a98fc6e30ec522b6113827885af0b5c456531d833e22dc4b385fca637258c2fe5319900a211298bc45b09654c561728344a62716443f991e923de1ae49875311a3d247bc0b98402a61f015c201530d88ba1312985ce870a7d4c262cb86c1260f114c982c5790fed4c0e38f84b2a6031b0422852ff8cc60ffa97bc20d04162ffa975c87d112d4b863ec87f6911b00d40b2808b10f22232914c4110899485e1ad92e0a3f71e7440e519ba5ee12728c0c049009a152a8bdc19122ef01b42bf515987fa47a28a4d14922b23e1c1298fc4a2b3095c1308f82a2933ebc7bf825b1f4d44d633386690fe215e422651138baa183a5fbc18b005d271e26986e3137b11d42598947127d26be3d589ae936f179497545498a5e) (ReplayFast.packedGroup 6 0xc347c0548f8f9e0d1a0e6c1a903120732a46c7cf0665507ea0f83ea82c306a40b0548b850e0a8aa44c3030665521e2ef94858e1620a24c0c8911301520e2608524a903011c070547f88b612daa3ec70110513a3e0b48e8ea8f70a1c1b954798b822122a3bc71f106d51d60d782f6a8e71e6417b5341831a4d02981c4e508b6102c98154718206073aa35c5d728d53d6e17f8f5aa8df06140c18b42a49b1794926546d8b26146430b546b8a261852a34c3a7109550562e783e328294bf617f8f309d1f1744747510d830e443497e5467a2b6225aa32c15503254b8e00992e2a8c71c0414f546183064434959545f80ae2ffaa2ec59b0bf1470e41b91c30bed111e2e785408873111c21c857e8d071a0c340857ea8b7131415d84c2a89f250423d54298cc250a2905c1fd06e30dc41c450a1a1420c0c90550a1a14240daa26d44d289d51663e79437a86e17daa26c30328990876335829b0439515e0c2819aa89f513c7dd5455a40a17e2a29c3e30a7d51460568406a89f0bfc7c4544d861e3e02a25c59d0b36442a850c2ff214151261cc9122a88f0a1c14e54458b26184aa21c4271fbd48263e79209139545f68be88eea8833b4472281251e1d50fe27a85faa87b4c24226543b8f82187a88ac6ff222950e63ec90c4a86f27144b1417f8bbe1bfc24d417982fe005c0bc4af781022bdaa1ac113225150ce2cb86bb089950c62ca9226a85f21c43b253458b064d12a16c05101bd50ae05c802ea853197c30f54278cbe1fcaa12c45d281b044c26553d5874246f29e8c6e308f542ae1cb90aa91071b4c44150ab8fb242ac17287f7068a0c7c18e80550cca09ac10c53cd8a0a1cec3c453cb8b5e183a9c3c16926b70d540cd5357a492258a984c04d17fd4bde1ef85c686cb0d945b9928716fd4bce148802e90bb21741ce873922354a364378764a51725bc4558130a50f21bc1f450c590de471a77bc5c90bed379e39b84c286cb0d94599cb730e3b21c41f4c399079d0d965be8b7307d20d9438e890990ca1d9238ecb33162e21945bd8b7516e2172487e84ef030a258c4b38ef7126e22dc0418de703324d845ab816316de1edc3f983210d2609bc90f8ece8bc71ae43f943e996fa0d941f4856b16662dcc58b8b7b17022dd487e89650d464eac5b790ab21fa258c2958b170bc62dc477b8185022e077c1d48b830f9e256c1cd81ad0816074c0898b78875321641d483ce8e371a4c3b443e997022dec5998b1721fa259435193ab16de0d945ba8b7307d21f6450f8a1b072e0b941b9834506920a4414982350466062c01791d7063e015418e43e9962e43f44b286a327562dbc4b388b7126e258c8e084ef0b92287450c8a1f14362dcc5b881851dee045c0418de703be4b7c5ab890917061ffc3e7883310620e6c0d683250e3a1c6c38f83e916f2044c86292538afa074a484c8590faa24241d487f9108e1eec35691f89def2bcc77b523d844e46341a282f1005d43ee119802e92bf211c42589090ff2203c406853d8cfe198432343e98a561a8c29e895f07d250341c050c58f3a4ccc90f43658b2e0d92855c56b0ad20e5c8dc436586ca2df282bc36116ad240e4818901118a414e4e590fa86cb2dcc1b2905316662c5c5bd85c921fa258c4b286a320ae42aa856c1ad0341415e27a90fd12d226744b286a30b9242b42a0816920ae1edc5b750ad92d226743ce9056a1572dec58b8ef7072e42b42a0816916de1edc85550ad8f3a219491350ab85ca068418f831d02ae4a22851c22704e5419e1148270a0af21943f993d50c3d414e5998b7d162e414c5bd85c921fa2594351854102d22dbc3db8908a0a71e749464ef7a382453477b8b7121f62e0a57ac66712db1b34323436586ca2dea484c85925150d965c08b3306ca2c5c5be942521f90d9658b836516f91cae172869590220dda1b2c72b0d2a174459990fd09ea25944b789690d4622ac4ce8365121214f42a08043083e1f643fc86c1279a2d5c37186e120a6458c1f549098f3a489a1b2c6950e562ccc5b983cb21fa25a44ce896f115625944dd86a312c6470427a832305f2174420f88590fb22bd45c1853d0a821ffc1f08043103a1b8c37083eb125a24bc498890911a222744b6905316ae0d9489986c120ae01ec96f81810abe0d3441882690e9e407a82bc45304f60c549295053859602040988133015203325fac0ed27a212da57ac7d90f3a2bd43fb472b96fa1cac17c86950ba22ccc20f90fd09ea25944b389690d4622dc4ce8b71030a414c29e8bf507c22e0c82b87d506b61fe43608b56a0af067c6f3807b16ae1b049c350538f3a1fcc57ac81b27991cae5be82f916661cac57a4de78102485c5b84af5a1fa25945b9841f10b22fd45c1472b8d2a2dcc599872b15ea2dc40c2879d21fa259c45b89650d460f2c08b85d116661b043fb87d30fae379c0cc8163063e0c8410681f7143e077c32381ad226e410614983789df703b40964de780f606549e5930895eb2d5c1ad8b708e571e7487e8967116e13d43958b570d821fdc3e38b71136b259c45b896311fe06140cd819f02c601ec18f827905b6087c19a472b859602048348e93032e110429d90668d2b2ccc5be90fd12ca1a8c58b869527562dba34acb7d0d2a0be45b990fd12ca107c3958b710fb226d43fa879d17ea2e0c1d188470ffa2bd25fac7ff15e9)))) (q (q (ReplayFast.packedGroup 6 0x30e41f58ced0eb2328424880db18e533b661c85ed0bd60b4c08b8ce918e6136c2788c470e0630f2674c5ed0bd612442904c738bda17c46394c398bda17ac2f8846919420b4c08b8521187231ce6c88c730d963b141428ccf014e548a61cc5ed0bd613ac26a84e7187132862f685eb0be21d343ac851f1b2231cc3658ec5050a333c0538c9d826a548a629ca8318c236542248d910eb20b441e38d868c93187417c8053092e19a4201841f193a330c324461d85f207ec30e81fc8c9319a402984970806192436588c922d2314a64ec2f9083e330c32486cb006e327471f81fa8c9336546508648998719443ab8677292e07f264ec41f05f200dc0fd88d111a622444b08c9d0ca232c63ab8caf8cee1a7264ecc9d1b2a328621f8d910eb204ac1694c9d883e014c14280a70012022c644c11701c1320e5418d8c98a7014c24b840321e2192663084451b29187632d86510cba187430d864905f200c40018005006e0104644828511ca23ec6298cf71c0e0c5c1718dc698a7125c2018c5300163894a7f8c8298a7314c2228cfc98f707a447888ed22b645a40ff81fb03fa000c01b80410c92186c328865b0cae31ec14c8285191336346748d9f092e151ca2f4c7b98f63872576cc952a8e34ac17c82a7193a1d3457688f122b607ec64481fc95db2bb41684c9d85f232bc0fe88d1119624bc4778aed0bda17ac16882cf0eb2045c65085270a4a122c20f8469193a01141f54caf8ca2196c6528caf0fd232c2644c65b195e1944652865d193a00dc0208c4b2aae322264acd012a8e34ac17c8c951b5236dc14f8d8119da23248d191691c0236ec15b82bb1ac23b046614e018d963b141428cc300120ad4aa78d609b6f34046d48c952a8e0be414c8db70cae07f446491a3055e0aa41588cc31ac236ec031954e9b7f01ac0174d018b7216dc1c5912299db07a42b985750aee15940ff81fb135636b40208dbf092e002c6764c7b98f634047168e012aaf151ca88555580c60892a63d4c71191554e33f85ed0bde1b343b6874aaaa32364112554f8cf60892aa6c6cb1a5d551ea9c9546aa971d34a8955498dee191aaa3cd2b0bd617c40f08d0aaa8b018c6eec679044932660a0827095db0f1c64c4aeb8bda17ac5758aed1bba13743818aeeaa7f16e42db953eaa870c541bd55418ff21fd435291d69def160477b553f85ca0deaa9ec7b7105554ee8b484069a5734aca9b95398b7216dca2455378bd617c40f0553586260deaa91c067022937762f685eb15da2bac2688ae89a5f548c1674d2b8b7216dc2f785eb0b56323414a829b1a2634bc68b8ddd0e9a1d746958d390fd220aca2488729bbb345c68e83c70d920b44a6388ec9aa700f40fd4331866237746d382571a8d0ce60c3839312060ce2198c3311b66096c6a0433184a609846a9432f8662157c197553384ae097474955318b2e0282a97c31d0a8e0c6a063c03f07d6458c063552d806e43b2a95c6572a5245768ae86e6aa4b02aca925529807a43b2a93c44122e1549636582d32a4745f4142552185a646ac064519185a64644112551f8c321884373551d81560a127acd51d1eb20c34809551d86020bfc7a25471874a51c2953c865254d546e20584d7096951c60ea9470aa33044c92a55178f2e0bdaa68c047026a534219ec15d067a0bda619c4e91865545626984d9186930ce26e84ef1865544e366870ca75316442ee93a88df71ccc20b84c287fb176c22e84fb0df60ff424d538d8bbe4e32a88c4450cc6013420253078b2e4c1a77dc4d51df550562c19414aa1f197c33387f0aa1b161c26b85f6aa17161ca6055098b0e17f2412c64b1049541e26e871f2a0a20c42aa855b0bee4f642595505939a273c4a691e70966154c2fb55038e3e4c0c3e793baaa031e3c4f454ff809a198c2228402a9fb42cc834875d216153ee369866b052e1c42a7ccff11f661d747f640e7852a014407354f78282051c24e54f5a9ea407c800824d1cfd53d6a7a824104b23a22a7acead04864112a79c99d12d1538e2ee85df17fd037e00c802701bd3a0e334866d0c3d39de74182570496098c73b4e83a9c609741228e82a9c7538c73c54f1802e0382a77c015004a05daa76c013003e05daa75c66b043153a60f9823b0046440a993c581264d539e455896ea9cb13e430754e384a23feaa70c04f02f9537e2ea858d0c25537625b94db8b3217daa6cc5cb0bed535e2e584e90bed535602994d0a9a7047c78d54d1815e0382a67c2ab04e9533602a8550a997015402c854aa6af4d5c2fc54c9a10e051477a54c7a2d243c2a27d44f12c9531635494c38e6a1e22a60c5cd0bed52fe458816c8b4b1694259494588b61c7c23d8945106152f62c685d5296b47a4a5a91eea977440c41454b9835a077aa5bd1ef23d20564a5ac05702e952ce2d885b306f152c6143829ea95f08ac34854ada20a52ac0e989a90b86106426254ab8af6063426294a988ca00baa53c4c9098e15ec2e181d2919b163c46654a5809e014c2a554a381fe05229dac379276a0dcaa50c2290579115e0e681d1039e063422b549fa496212aa4ec0fb01fe00ba9e8c093011a00ba10ec0510439493e27693d0909347e4423c847249e2122a4dc5890bf1526684381251e09525e34e896111a552562e0849aa92706b40e754918832040426252fda9220c0497e54919e6a) (q (ReplayFast.packedGroup 6 0x3b063ea857e9c6b47ac716c3c107863e9a712c3a724c938864328e1d8f6e187a708c86f07a5381e5478a87950e1b8c5464e01939226ec40e494589a625126fbc58d0baa47a26f7c3df07ba141c08384c49bc721c42ca85d70c25376686b907f0ea643626eace7729e9371e4198dbb8abe06da55cc80b105105fe27d817e95632ae426884e315612ae655c84d7155d05fe1ed83df02fd250e4a189689b6f0f6c1ee94329b5b16442a54da982d2291a6d3c18f06992b0655f8ab707c62b026cfc345045a08bc43d913706ed366e102831c9b2b21549f24d918ba24b0c2a04d8d89da4cea6c4c5012451361e2ea854a9b03089c1d5834c9af3151c2024d75850e084414e4d718d5a4f7a36ac67f0daa191a6b6c1df0799359e2cd85a921f1358646389d11069357e43783ce9a9b199c1904d478fd20c82601c0530cd2300a6a0c08d20cd333e39a872f0c8d0cc61988ccf16e534f60fb81f506f50ce63e783389a671b6c3234d2b80c6464268ec06b0135344e4d983c89a1f1b341604d0b80a253aa680c58126ad33f63c782e299ef223c4724ced8d7a21ca66cc66519b1333e6678c3299b309bc0258218995709b46554ccf877e54da660c46f16ed32f629d8b7a996f16e42db912298270a2c1448ce9182608ea64ac2bd191b1a2c3a54c7b8282077a636c289005d318e345823a866316dc2dc94490661318622d87ff2a0d3166a8982c2987330e462c8d4104b2318a62cc25f04a6316261ccda71a8e09546344aa78892027a30ec03d015216ae6278202866316e42db85750aca0a1c1bd8331062a1fdc1438c3905f216aca9b8d13136232322d5c331053654dc2db85ab0b720a1c1bd8331062a20ac63d821118720bb40fb953f0b6a15d42f785eb0aca3304553861d0c8e1b6c3978cce8c3b18743428aa9992a345a553c5ef0bd62a645568aab154e471455443318b6e16e4143837b05da07dca9f861d047a0be42ba85ef0bd61594198829d053e32dc32f8c6d0d0a53a411d80130046191c36286f110e61fd43de8c032a6e32f4685865d008a080c464916921e2360412a8c6098db31b466c4ce98c6e08dc0174cd9aaa633441608cd58d0a08ea668c06b00ce0b02667c8730fe9332614490fa998317c45a24cbd8ae615d42bb85651a9a36b41298dd4996f32dc6d38d410482358265bccb71a7a094c6b34cb7848e08fc6a34cab8d0a3296035823a993b1b241424c959a1e091c68e4c5d98ba358463182431a81317662e823f0492316262ecc5d04aa34f2647c6c70dcd32160208c00990745f416a461daa72187263fc3150fed31ee2d5856506260c548f74c77822e077a639c75705a12be620f851e8c3b2be430e80c3288d314e1158272989f519c0624af995f230e6a9b8c339a2e0f1c68e4c138046191a57cc20516b908e6323802f04720d2a576c0612a9d2bae19282de93230cac8b54649815a0a1230ed5471a560be464a861d0c9200dc0fd88c91196468c8b488ef13222bac1538cab2aa631cc6524aeb9a56551c64a861d0c920be401b81fb1192468c8b488cb11de264414c80b30b6e17bc2f585ab15d60b3c16983bf0e9a30e471a953d10e52bae2f685f1022e047c575811505660aac157805d1af237dc110832b1bc52bae66c8c3905a20f1c664499180f607a414f829d189e2be4629955304ea2bac576811f19a2264465e4aed8d9a554c2f685ef0bd60b4c3a6874b0cea2bb44c887611ada124468781450a492baeaa9807b0bda15cc2f5856518f60b4c3a68aeb01b604dc09c84551a4e30cca8a8c1295d72bac63b4c7b822e04ac15d8c770e9a1dc416883c31bdd31de2f885ed015e045402e86cd0bde17ac3a58675044a35b4248948298a735e403082250c4243c257cc5ed0be22be40578071022a045c15c82b5059e0f0c6fb4af998a62be466c4c538bda17bc366868b0e961d343b882d3023e04ac6674c4f9b36554c6ca89911abe0adc15c8d8919820f0c08f82ce8c93187464a95471a560be4143829f053a19246cd8c7f18a631b466c8ec11af2011c63b8e210ca207f462788c898ef01ac136809f089238440918aea98db17b42f88c828c9317b42f895530c92365463b8c6d19063342636d5531d8235c463d88ed189f45a457c46498ca207f446488cb22d223bc3248c6118da2be46274c6d8bd631b43a687610502124409c948298db0b441e182bb18d9192632881fd119623bc2f685f118f632143248c83815e3272324c65103fa232c477864919060b42642c5ed0bd612443b881430a49192632881fd119623bc32482d319071d846c88ccf1d8235b263dc6cd0bda17bc15c868b0e961d343b882d10c920b4a639cc73055a323a639c679044a018c1598c8498a705046994c398e9a17b42f786d9055a1d2c15986750cfe2bb43ae8cd52aaa35d2576cd712aaa334230ec2870c3919261e38dd90246332230ec2f92a8e32545768c7b1a560a7c30e88c911a2468c8b4892f11221924641865d008a30e46298cb7084a33a42488c7299d32a0c6c84cb78bda17c41f5846918e632dc08b811f0256333c057811500ba01c4aa78d6c996f0b4c045875900123644650c6cb050931ce2f685eb0a3e33a43a6811705a5314e03d85ed0ae617ac2b2841f089e114c248877b0a4a045c0a281390116017c65b4c399906011432e8c7b1872107c6618c529873) (ReplayFast.packedGroup 6 0x53726f3c45d09f6379ab36c4170afd4eee38f93bb262d59ae3498762a6eb21ec9ba56698e3e2ebab15c70b01b658aab33c019005605d294bc503252d599627293030e3e116c205894b276216842b05663a3de15442c79170acc319a45ff565f9f1608fc7cc565d82b2596e02a817c9af3015c6bc565989de17f2b2bc56709895576a3092830b3a5572b2ac91d11b9594e205950912c6251c9eb56518756449aa04d4091245593e1d58e34ac9b0e341c88ba8ac970a1c15e5649830e0e340dd434f83ee07cc1a75647a9e61da2b02c2e52c0959163ac8fc2ac871ebc9f15641841e0a72b1fc24915d958f61648b66a9fb023c0c894fcac772e5c0b48be4a4db3f5c1e18fb6a47707dc0fa83728f871f0c91d485190a2201493653e9820e4fa2b1cc93912d158de20584cf085958d6161963380e208ea8e6c84525864732b18c6690cce47a2b17c04f02ed58b64a788c7036958ae10282a6ac530814a58530d89fa4c32b13cb87287a2d72b12d51b0539588e28783f10939460e0399182a1f3173487c555f8b9a557ab10c067005d587e5f18bc507c62f42b0ec48d27f5586e1c68187122d58662898716a6eb4dd4017514fa29e04c2b0bc3b312b1585628a814cabef2044afb561388ba13f425056118ca2080ab07cbe105922d92b06c3b328f5582e146837aac132c5c1028b14ac0f197410152598fc20ebc1729259280958161d5947aac072efc2678bd4a94b529407055c988ea572440e405b87f24604a5294cb00b5580626793f698370fc42c78c1b011e113aaffc3f108a157f627c8610abf7117c14986daabf317342fc55f78e72573aafac7492b9d57ce0c181b4abe3146c3c555ef9f6e39d412a8f8a85430a1c15055ed87563f5aaf5c6e317cd256614394b28a83150409788ab12b157a677a8ea102323c82af3c3ab044e0b12aefc0ed08b6577aaf2c7e1075e50123e0c66907fd1ec63e087b10c8d578e4e6894d282d5786061829ca5430a7c14e86dd254157568b895d50805577e0dd938f2bb111de26a8476abbb44dc2e355db8e325012aecc4d50969505e273845b282d454e2c69152abaf164c20884ff089d306e1ee8c1aa8fb219ca3e55d58cd20a7a252c80b06f2449425255d3915204c2a1ec2272a7149ee20593b090b7216c93d4ec389fe10442c9943d1d853066aac8c18aba324841e455cf8fc20ee442655cd844e09c2890c71922414cde0b19336ab971b8c40e55c987c21e746fb55c7910a236aae2c503223d570e0289578ab830c3481155bf8b76132aacec68b04f13dd6346823a9ee318a4ace4f559eaa3dd43ae8f70ab7b38142398e2aab77132c3bb84c4ab73470441b53db80b24f6aadbc0831ce956d674183feab67015410d55b192060e4c19955af840a0c82ad6c6310c7e1c42998c58d22a64cc46c3518f83e207d414e447d83ee0bc48c7447988f2166423e55ab81fe08a4160509b840a0a72830c3012135217e1809060873b217c1ce55a9ab4619a42e388150e194c9621f9324ab4f05641bb55a582b20d22ad1c6690da21c32ad0c66b0435567e369870cab3b18cc38654d39cea534c7db559b8ad215ac1a45599882a02442295597845209d2acac0ed0969564e033809aab230a6c38950c184660d3285cd06d21721d5c860558f8cda014c5ff558d844e0af2ac5c62d0c761c32ac4c4ed1fc5561ea828836ab0b105422a55838f3a4a8aac0c4d129b144361c9910caaff041c88f557d851a0de2abdc22f04f155e6337821aa0a7230482955778832132aabac5090e764d22ab9c5ed082221daab8c287057d55be088802eaadb170c262556b861a40c29e1d3c304f555a63788646a7874f0c04e439d873a0f42a5fc39f07990046a5f801099930b1466482c294cb140453253cf88a64f3c228545f8cd2517a898c4e307c644c42fb5567898e132c2088528aacb07c418d4b0389c62c0a2a4c58f0a91558e6b38832aac3172ca4d555fa5065576902949aaab715a42b58d80aab30b241668af09d87164c27f8ec2aaaf54fc8495553aa7a3e9aaa3c2c916ad44360c2819b221a22cc2d491c12349425e84b8fb50c1a4212a9fcfb10c1a42029ffc59b27fd54f6834860d20e554e61d59314aa6f36d470d87571c5154ce1028270aa470f74298857eaa37034406b802ea9fb03fc11994fcaa2b1de410e827aaa0307dc0f9834aa9fb105403c54f588aa113c3318bfea9d7019c023809e961713b427484d3161553a65218a47005d53965138a25005d299639d940294c7298c532802e94e329c4539802ea9530ec4a495365820e140c9b254978b2613fc3085483831e0edc0e854678a0e18442b3856b098a170c0e554538b9e514aa19c63903e607d431f874b057d330e12b8cc2a7bf44f4a7e4e8f8f423a3a9b4c18726d14ade2c192b6a26b197c89a4ce983e633a2993c25b2a650bf617e9500a5471724993472b875e1caa3c8c861254514b629687909af319b46bc53ab8ffe46d299dc5d729c9039e05980e6a15b0eb485641ff8b0a4eaa0f4c1e903fd361e2c68d86a5870bb48fb45a58e3e169441a51cb8ffe0e448e551eb8992131c20c94a89b3f17d42778969133a1daa105c2e5041a082c6cf48778a5e21da8c8c4d7081612ca87dc06d086e10724dec45b1379271e22d85d3138d43660d685f11016177c2e350d7835a072a833c45b2a35))) (q (ReplayFast.packedGroup 6 0x5d660d69758aec31c044308e1caebf08146b88272aebb1f5442b92b8837b17a44a5894f0ac2231c0de575ba6aa191abacc3b122495d5e27c9682a3731f648dc56c18faa478a45fc91f2d8222fc8e093778aaa4ddabaac8270fe61fd434092acaea705540bd5253a4a62132ba8c5d523024cc2ba7c0d501ba00ba8c6d23b10221f841bc918d10f534ce29885330b7616f4699574dae9a3cdc1858f3eae9b0c241888fca8f4f19643d346498d9219228d6c43f07fd34868b489828f4f14ec60291ad0f4d347e6908d1f0afd5d2e31986c2ae9302ac64e57478d0a5d0aba2c703093d5d0e170823b00ea15faba0c01d002a027ab9fc29719b15cf608e8edeae773edc78d811b1ddd5ce63a98c8eae6f02b476280f5114a23a2866c01505120862100c2410401237646e88eb2193089400482849fab43247ea860d21995cd61de87490226529aa2bc35928ad5cce0c381baae631464b97c5930c1d49062c59240ae5b0e4ca81572b8352072ab94c11303ce520a9c1c169270607fa8a5c507229556c63e795b082d7054c0b557278486095481f5019ae4e3d341809018ae4f0c3417f8f5c862f0c5c87757258b2e1654294572388c6132a874c7570eba43a29ddc4d327755c861cc83ccae3f1c7cb85571d83e207cc138571ba342086c3328452a89f116c26886e3289e17eab8cc1d72289539ea73812e880f101c8bf916aae2f012cb8ac66504355c4eb89908f0eaa421ab89c7590eae436aad9c3192b655c4626f96ecae1f495c8a951118aae15742185099835a2044888405b8b1e016a105c397041526461238990a02f5c3c80b830721315c3e17d82ff2045349e6928d270b8d5c362af89c49b031f646c0570b928e4704921437587221ffc41a837525653a3e1af8e8eae131cdc4028d94ae0f421c85b825320615c166d687c4ae0700ec062552984ae54a2b80c06b04d20282b7fd007203e092c7fe54198d1a5062b7ec8050bb2214c41356fb8f9e0cdab7ccccf0f0548a627b9228adbb172c27585fa8b3326644d0894723ce17ec2fe85990aa612cab16c15702e9577629785330f89519e27895dca48712e425b855b26f1452e082946703ae16bc2d984c50af6072a41cc8391066272c4e78561118a06f62d181bc907316a42d0914b037912ee26f967b12c65b74b1641b9837606e42ae855f0b4e16a425d9243107159be26f96d329ba258cb374845902221127b1c42707d53d167b1830f1e895bde2ee91ff8f6a47fab7ac51d26a55bce1c88558ade32014427874927c9473e3d092a290a3473c4284559a38245342ac56ef90c2471ab37c1bb0372155cb37567b928e4534b3d54dd918653744a68553097158b62fd85fd0b3258b2b76c5cd0bf55bae1c896e989be4e3e9958963271d568e0379464a2b31ee42c89158a8cf075ca3351358b2e44d29f1c7dd27c553ae24195a2a8a7160ca2954ab826a53aa609c1f3182548f61d5923ca43f162c90f420b83e2082a8e5c5cd2395504e0c494aaa77f179ca09539b89b64e6a4a9c58312a54afe26792be935f26bc8f6499f8b9a267a425d3bf10955b9e35587f0adcb117c36d56e38f6a47b274fc81b1d3d489e2c89226adc30c54b6fc7970f894ee6204855b2772132a913c8650f6a489ab67c5cd0b12259c45b896513762074b57831125055a561c8871f1b7559c62f79670ab2b061cb4a544b89ea50fca2585fca71f03b426f96cf0bfa16742cc855303724e3caca562d8aae58b2b6ec59d0bf558b6076962d096d5b6e3ea96c4adb31f54b6bc7492d89243607684df2d9e17ec1c58963109a45344a3871912195ae692496b8adab17f42fd944b8aae1554a254e7d872239f2b69c4df265515660dc81bb0b521562b68c4f12a115b3e26f85fb2656258ab66c6ab2d97104c22656c98e8e132aa6dc4df01da161c4cf840b12c6536c4a389b6a40f481c2fe56c78e325b161d99404938b271448f4dbba29a470441a88370b5236eab61c66f0f895b061c8891f124626cc8e091e728ba1562b5fc2a32b420a72b5ec09d04f15aee3eb87f8ad73258c2fd548590162194a4256b79ae209eab5ac22b04f15ace9028198ad631b74a4556af8616207223ec2f308f95ab640591be9dab3b540928f1ead5714d429982f6ad531d24b4256a786ae0f22b52c8370ab61692b51c6bd11595a863ff8834ad3f0a440605697916622dc8a689672d2d5a76459819ead371174abb568f81025a3ab4cd1e7118a5a5ea4d859d2565442e2c4818307261f3c9ab8d670b3a442ab4ac7cf2215556e3ec86bd2ab61fdab49c59123e15a4635d8450aabf1624aaf568f86b6067a995c947229a03b40dd81b90aba4caab46c18303755a2e2c495f88d671acc3538646ad13118406052f78a624bdab43c4f50bf956e6adc8962aacb07dcab25685820e13f4b41c45d098d5a06385882aacff22c4496567d88ba13ec2505679858e2d5a37dc50d0f090ff629785ed08ba13ec37d83fca35317b48d44a6588ba299298ec4f101064c72ab7c491090e130a5fac10d2add2436b3c84df17e9235e48688d6acf703b45fa96798aba12e2b3bc2cb010a3a62b3ac45d09ee500ab39c3b3108d59c622e8743246157760418130a9b7230c8a6894d12c6536c25a43fd87fa5772918c647226e48c2b37c59d0bed06d60da8bf50b3a251c4b192faa9bb230c8a6894d12c6) (q (ReplayFast.packedGroup 6 0x25d40ec8b732696218c1ac851111ee2d5c9698af71d6923de9d483db0f6a2dcc2ca934b10c6176495488f726264fcc99d912b15222a2c4f2926315114aa69d4854d00ae0f6c3da85952696218c2ec96672256506c30f451192ea4d2c0ec8b7306b206142668ad116ea2dec2c58083248222e449c953d059a2dfc288850516ee5e945bc4bf397e62dc2895d3a90f6a4564895848b0d5a5002895d3a90f6a456424587f12256208a435c679080d219e5c092a910ce21acbc44867962e2e045f992a9167e2dcc0ee886716e24dcc5bd8863071a1764b988b752696144c2838b7716f2540c5c1880527ce1f5438c93c52f921edcc0153738bb2202c431978690cf2dfc5c085d910ce4dcaae8c0830b160d64a4bd5d1033d498e166838f246e498a9b9c59525354aa64ba8b809ecf060c9248359292d2fce5c08bf326e62e0a5f9cb81162e605c5b9981906be0d8c5ab88630b2a4aa4bf7930917e65fd40bc839107563d9ac0ec8630b2a4aa2c0dc0a31d6960664318b170b2a4aa4bf797f502f23d92c0bc975077e489c1b253ef82264fbac0ac24120d55eee1f1907cad4b1f6492153f58fb24fd2ac4c5c3093546cebec91b2a3ab0b948ea9314a92f22cc9204903830e240cb7d4333830a16242fe896312ce23fc45b83330602515aa22c38f24920d6493152438b2a21b49fa516d89c245b291cc7bd22a548de8e089470e3e1384b52516d8722426638f924301da06e20e7c1ad24720ed42be9099039d255e4ab8b74a28b044ca544957a2da4b1c91b8957288a525c8a2897516e62ddc5bc8ad1059a2e04bb892e790ae2e0a4abd16d0e9a4b1c2ec87130b5e2e045bb86e31fea1804ac48ad11fc6134c4ab8b78a2db45b45bf523796ea4b1c5bb8593246e2e04963887122da1c4c9738b7eaf6f5eecbdb85d70a454c8e0eb96f4a613063c3ec9322a48f0d7c0b49282a38f165492385170d76471c2ea87f30af24c2290dc58b24355e5e2059796a6d7162c041936aa83307cc0f88272a6131134bcd866d261121a64349418b027444c8a98df70cc6015c992843f0a221b0a88ac5df22290c5e3cb8316b02316c436d580f8fae1a943fc580db01a41a4821823f20396036c069009048e3ffac06c24104a640eac05ce931d0a08fc73d519fa33e0b0a1bec29306f960261af8f36afdf177429793a90f6a15343f988d507b6198c02b96670aea1f5c3e9962d0c8e4ab4bf75245a48a3ee29ccc0492731601e05790ea87a30e5c1e8580587c62ddac01c5372fe93d8e01c8f62b003008c01681932a455ffe1d1834caffb16443fc57fba08a095c81c57f98a1e128295fc3e3257d5fde12a8f7aa78b17642ca88230fe21db42ec859510464f143f8440180ae1002ae9c0812ba55fd6bf98b6ead1f1624a11c1852d1d0ff62ed83fca6c74ea43da85dd1d064d8a743c4eb2845254e2e78952833b3a1c0ce5299a9be4a6488957f382d22deabf8d20528ad5fbe8cb8822afdb197c3b6870eafd703cc45288daafd3123499248a78ea219ec25580f50e4a24744534c0580863012b3fcbfd008614ecb3f57e782a633f2bf2c53b1fb9461633c9184afc70134a0d57e18af21fc2b3fd67f02dd5f7e20f809cad4f0b1cb5357dd821e26a2bedc1d723295f661c88dbaa487231c4e888c3129a03b438f9242afaf164c27f93cb28055f561c88dbb24c55f4e2aa819eaf935f24a2954cd80b25332be8c10329055f3e9a0857e8973102c26d84b89c3f1d4c3ae8e1ea6f34de48c857cd8bbe1c2c55c57cb83ae5e8abe4c951128e5802be3c7d527215f162ea858d0f7a37dcb119310a8f30814a23484ba8f2212abcfc1d92f3d016e0b9805aaf8716448f457c18f7a5a4a9e7c6c1279d5efe023809d2f7b007407057bb8b2a07644388616a7271f5442b9392af730604bd857b790e2165430951efa4ae47babdac3bf2f67079ca5457b187624dbabd7c7b72ee95eb684383c7216d46ee1cc91baaf571c2ca4557a98d061b0abd3c28722a1539ea7385faa78f4f1c9f357a587c658daa30c16928c15e8e08194a8aba322dcae856238cc61fc260dc59725a10fd606c85c30b66143c466962302ae58b40698c1b24ad03662e185b30a1e0fd406c849caf430754bcfc39b07994fb62ef870b27d95e7622e91290822127409a844eaf37165c22a55b38cde56cabccc1f703e60d127b1c64f1ec545460d68811076a0de2864c67b0d964322141d1a322d245443108282a30b461411257978722060caef57958e02218455c57938cbe1c32bc8c5950c2d5e3e1de8113109a17042e284cb0af6074a676c8d519da1fdabc6c29d16e55e2e08782af03995e2640583bf247e0d92bc3c7b5104d5bde43296f687a721941e9578582c6454abc1c1f703ea0df2bc0c4750e9e10aabbfcedf023239828b1d1630199031e23980c68b57195c2d5577d83e607d4160577b8b16515abbcc2cd1f6d110e3408683088657062c88404835706ac0e55421808a50841f54f459e8a0c44ae05013861e404abbbc303202d55f6017887b2af9254e27383e312a550ee37c943aaeeb177c3859116aee7191c89b87ad05da4ff2bb8c71f09c21ffc6c689992edf251c8e093170ab620c2bb6c7d906915dae2c48346abfb175cafe5769872e0b9498a83732c0a08d414991d721555d9e27485faaecb1f143fb57638fa643ba4afc85912bd) (ReplayFast.packedGroup 6 0x1c641668589307216643b48ab50d26165c2264a09902e18bc31e8a9d0e1a17cc2928a3f13be137c5048fe3150e5c84c1d88731fd128262f98a9d0a4a173451f89df09be006c31e80290c6e3c34579874b01c23c6455d8a09157e4bec38f89632e163c0c08d90829e33294c2568a5e9e1b17cc0f34db7957621ccc178abe953b205c9438a3f13be47942e684df07b60f7431b80230bf6258c4b28947238225046808a9d15322a9455693e108b61ffcbb7838b16e61c6414382c3057e03ac11d90670d7a2a8c2cb845304d24a8254ec817147e277c2e684df23ca17ec4b189471a02259c45b91c107b60f7454e950d0b1236dc550818506b23a1c920819f14fe2adc03d86bd1d4b165c2294db789be17342fd845b12de22ac4b191c1128e0f6c1ee863700461ffc9d5976f15021c6414383b105860afc075823b20ce576435e8a9b0aba156c2cb976b08a601ec09883c521e92a7655f93ab1539340651f89df09be17cc00d86410c5e008cae892c524aa16442cb87c501d6148404e955b050260cc5049067140d31860f39194895b172c63041b5836a12b2559c84f257112b625689de86531f3c68041b593fa36dc256801b004602740da8a3f09be17cc194919503ce4c24c198281250e149a194c589147e137c2f996e10bee259c45b8963003636b42568023013a06d42f28f0d0e9a149c7898185156614ac519840b010649044ad83291d492ace9158ab29e27006c016802900465392786c01b005a008c01494e50b12137c2f996e10bee258c2f2801b005a00a4011818529d228cc529852b081647944ad87cf14bd36de0da85972ba236dc1ef853121b2162451f84df0be60f6c00d802d07ba00a401196e10bee258c4b391c1116e294c52d94e5030a5a3c50b86c108a601ec0cf8359145e2bcc52f871f0f9e4e220dac4ad0be628fc00d802d0052008c08a96e11b5a077c0bb93d31b6e284c2c484df0be65b842fb896307b6006c0168029004603b40da96d31e263c3438c838b29d2294c29d871f1e323c6c52f87e528094f4e509818329b628ca9bcc71f0f9e20c26dbc50d1b6d340638f9378895b12b4bd585f330820784c1e96e11a0228fcc1685fb12c645344a38dad077e4f4c9438a52b08707fc51153d394be28fc31e86370e9a4f4c3a580eb2ca20d92c20d7ab0be660f4b708d01147e610426685150bf6258c52f8a532d2a52fc5175841af56340451f863d0c6e61043a5982d14be294c38f8fe4b08360b47f4886f2c9e28ba718c69725293406bd585f3147e006c016802900465b84c1e982d14be53941c987cf1a021ffc71894369a0317ccb708d01302d60fe1618287152560f62568a12af5712b4bd58a12afdf036ca3c57ab9c96213c51f983d2f5536b61ed801b005a16442ed91e92fde36b2c1ec5f32dc20f6c00d802d14b660b44fe85fb12ca287c3519605144605d40ff8a471b5b176c6d657ab95e617ccb708a3f003600b40148023305a17ec4b1914d145e539487f81a3143e585e1d988110bde0f7c29889590b8d12b625697a29c6316244fe44ad895a204497b9617143d12b6bd58a3f0c7a18dc3a583df0a62436452d8a5f07be14c486c81d50be621ccb70801b005a00a401187ff305a27f452985fb0b121c7ca83896321c238c4b8584ad027e220492a94e4af570f6cba28a1eaa1b2834a868a03141e258c8e093aaa9bb036cbd541b5830603b426f94dd036960ee40892f7076a2562a03c4d5280d2a5e3808782952b2a5438f8a96b073535c9ec9600af03137477b8967126e25944a085c90b0e102c22d83e32f02594ac1bc359248160d61ed911321a20f8c523546b83ae51aa4ffd83313fd5d1628a80db2e8958660eb9618b067020c0408a78b0630ae40e951318b0244c2c17ca3f0c7a18dc3a6871f0e961494870582d89ae1374519981f14a560ae0d190f8a8d3258cac050178faa2164a345013a02e404c1859016b053216488d4a7187b6006c0168029004629b49d48a70adc3292c2e696e0b04f075c90758258e3e271aa86d50d0bf6281c26684dd1b6e282ab70c5c9302d071e3ea81c72dc1608e00d802d0052008ca7294e913be28ec519818506b21614920808307c622e449c9636b043145c6db52238b2a21b4911581f8a3636dac0cc40b09ae1ca40cf842d0c9e0d8c9ae5443a8863fbac0bc3db003600b4014802329d24ea452d51e58faa21548f241c7a4ca071c4ba580387b6006c0168d871bee5fbe3de8174afa31f64b7057a590164bdabc4c5910fb2548abc3c81b08e95c5e1c7948ea5ef17c40d692f6adc317ac2ca9522ad8309bcb8b566783aa5f42ae8c7d90be2063ca9152b18b7a16dc2bf47298b0e4ac2393c7270c421ca2ab4c5dd23d150062eb860ea6d7060c9b553c58dfa55a248dc39512360a129b9c91d11d5229e36388a6a6c7226c45280c9000203ca9adc59510ae1fc24e3c40b07c6271a989c099029d4aa633796e0a4ef06149ad527381860a8a0cec583033a514a895c11b1c7112d620583e308b658dc94f84b495ef2bdc1ed93a897e757e42aa933e95ef16449b14979a51e49da0f5c1eb0cf625e2548c253207d2a2e2ef91a895131c7cbb748679702219c28889e583ae25d2288cb8110ce14445f948f7830a5742288c97510c64d2c0ec8b730a2249cc27f8b1706b22b445bf8b7924c65b045c14511962e))))) (q (q (q (ReplayFast.packedGroup 6 0x27f4c0185952ba2294c91184a48abb1654ae8840f036a28fc31e86370e9a4e4c3a58a5f13be1c7c270855d14060e3c1d88fd48abb289c2acc35924c51296c109822881f0f94bcf8a2e87db076470843e580fa292a0dac07d2f46075c52540ef8b2a609a03ec1b5094a01f407783e523ca297a1f2ca3b035a28fc26885cb08b606cc08b85f314be1f5493391f51022585c38c92f71c0e594c2cc85e10bf614dc4b18965128e2504a3f93d708ea11ec20780a9007e03cc451916107da193c3b18a5281df06d4252807d147628fc26885cb08b60f942ac87cf2b0e1f3c1f284d10b96045c38f85e50aba03bcbd145e587ca189c2c3840b09a2172c2f285f7286e258c4b385a1128e419c2b080eb2f71189e505981f140d15763e785e50b1206141ac85f7286e43d44b1896712de168447f88b7124a256c19b94570792102c207963f006a09244454559a3e6289a1f2d1f32f46289c1c780ef83aa28ba03ec1b5147606d4252807d14a60f943ea8a3f14262bcc93496c50e32156437184d10b96045c1ed83dd0bf6594c2cc896312ce1d9c3b18947116e1a4c9eb855d0aa603bc5028aa30b2e114c03d8099033e098453b40ef8dc613442cc876308b6172c2fd8965128211d4327944f007e258c4a393d7081a51fc07787672ca60b2434f897d112a03122acc3b315e617cc55584af83c238d21f2ca530c7a18dc3a58a3f14260f9425784d10b9617ec4b185592d2a297a2acc4d10b9617ec4b1894728fe03ac5569249153259445b944af947e1c7c52f43e58c7a18dc3a58a1314be28fc26885cb095a1c7c1f285fb12c65c2c92480eb153e594454743e58be628fc26883db07ba21942cc8ff721aa43840a381450a3e3c2c2cb84732cd6114a03ec4a5036a28fc00d802d0052008cc0f8ab110ba282403e8a6b14d2116c20585872b02258c4b28967128e47044a0893720ce03ac1f28a632ca229821f2ca8714ea607c53485870b9627541ea928714ce46d49d5880107ca29c203eca3f036a1294c0f8ab110ba28249438a8700fa297c0da84a5303e2ac42578aaf1536172cb5c44afb03e2ac4a84896324923c4a1f2c3e308ea2094215407d950e607c3a685590b12060c539807d095e17f44b183e52de512be55f8ab72b02102c4b1914d128e26dc1f2c0eb2bcd01f60c1807d157e2adc53f85cb010e0d8c87a407d830616241ea87230e420e446b385fd2d325a5c4b1896512ce273cb798e7d128224dcab180eb01e203bc25884af0b3a06943e48a7d14f629e44eb8f03303201f431383e5085529f61b1819f010e59445424a738306162400d862f00462a8c552840b0b9656044b18967229a251c49b89b701d6579cb288a7701420864043929521ea283e130825b1cf115662ac8a04940301ec34992948ab32a1cc0f8a07141e54241c889630ab203acb288a0094132824b298a3a9413607c519485d90ba28ea4ecd5092fb2258a42ed81f156228fc38c981f2ca628ca38dc5872c02251ca3444a5836a28fc014802313be129408a871b13b229f442e8719147e137c50487d510aa4e441c5966f14d629cca3f93d92e21282638c8a3f09be12ec5358a7314ea1ffc537485d89be21745398a87158e2a046af8aab07224e3a42eca0910ba29d4543c7d510aa211242ec85d2dd12a0626f838b271d21761c5885d145e0e3495d8a932ca22a8242ec85d307d282653e84df0ffe28249c796ed26d20e2c1c88963128e2a1c8939417150a2a04a1c8b72950f137c9c78391250e2a9253ec4df01da29ac53992bb14ea1ffc5378719141328245304a6f8b96116ca82976f1062258c2aa85f694130a1c00d802d0052008cb2882c314c60e2c9f089cf23ce5c424ecc71b004600a408a89df0be628fc4ec85210d76284c4308817302e137c77b89632cf61c6454b8a1e93b3137c50980ed1e2a21842f983e903c51c6e51f89df09be17cc1ed83dd0a4a2764504881714fa03b45358a6f14ce29c493482cd2f023bdc53a8a6912d21c7c2cb844d133a1c6a53eca0913b217cc29280230052045451f89df09be18f431b8a871e5a213c3a58f2b0e3e29d453e8abe950f17cc5378abb14fb078ca034a0993b217cc29280230052045451f89df09be18f4317870d14121f544088a7d1e522a1c5378abb0b962432543c4df150e4e3c25d838b2bb52a1e53586e314e529f626f80ed14d629bc5398a672d8a0b3438c85991b192826317863d0e1a17cc29280230052045451f84df1b6e2a7443992ed1e5a03b453749d98be614940118029022a28fc4ef863d0c6e2764579874b141203b45358a6f14ea12b45394a098c5e18f438684df1e523cac7038a0914de2b1456187ff26d259445d24a098ea63c7a4ecc8650be614940118029022a28fc4ef84df15e627640768a6f305e29d24ecc4df1e5912960da8a3f141206b454389d9250e29f440581ad07360de41bb8641005a18bc2528e2124be0bda53ecac7157a2b0c22d85cb2a0e1ff4a248b8093b328bc4ec9759143d27660da89df150e282451f84df0be60f5456389d9157a116c2e585fb12c625944b78947238225044928a9d0e9a340454f87cf071e46d441b96a71002200c3918a7d07621af478181e71fa13c0e9ae864f0c9611d254ecac710e660bc5614a87941228fc4ef84df0be60f6c1ee8af30faa479493391f50a4a2b0c5558abd141a) (q (ReplayFast.packedGroup 6 0x35741a58247064e301a809c13b2b2540066bf8ffd040234fc0f885bf0b7614c429a8ce71b0a0f1c5b98b1d040a06545ae8c5f1a22091c6ae806b005e026c09d80c09fff16f42df95349ffb080469f852f0a6a596c29a85330b7a16fc1bd82f706f20e5c6bf8d85078e339c1848b869ff714bc2b6856308a6115424693da9fab14bc29a965a9e9719bc3fb469d809a5982122c651048a19e434e4f45883e028a78fc65f0ef61b0a4b6c67f12d922462978f4a8ff714ec2398c22840336141008d5d1afe0f1c12987fb1122232c4778f1f059d25b629985310cbe25b2795cb730796368278fcd7f19223c7c65f4c91822e046c08f81231922317c6c7804700d609b45534f1f856a3c2a448cd7f04a60c1c0fd81fd1e3e195c6cb47fb9afe094c1e383071b2619440fe88cb11de22443fd8d9691233c7c4488d109e3f14bc022803d1b16300c6484891840235744488c5f00d635fc12983071b2619440fe88d312c2263c468889b03e614c429785351e3e01347a284412cc2300c0178d8f08d23244053812901913c7e4488c5f1afe364c1e381f90a5e362c78f82011aba07cc781804702823a246738fd5083e108c6c784911e5636827eacd7f04a60c1c32881fd11a224bc1008d5d03e614cc2988cc3152636646ce868b15e922466c98d7f04a607e4297807b04f62d5c448829d084e300c6c54f4b883e109c2148d8b2c3a363a448c037060e094c0fd88d1112208046ae8cc30116366415c8cbe8117017c08f808a9e8b01342979359080a11a43348d970eba547c34d4f2b8b7615b430685212b7614a2794c56f0ac61fda100c3070402233c4888d7f1e4b0f1c1c04f1f853a0d9278cc5bf0b7a0b6c1bd4f1390563c3640d8b8084030804120852f0cba195c6c58d971806354c6484201840200c40208e8919cd3c2e2df92209e07011c2988535015e5882744c52f0a6a05da743ccf3032a31aa73ccc5b032a3392710d1712b6647a2703c1bb16a136462c28d909bdf36346dd89989b6f11bc6ff4c3789e213d461b4d0b8b064942680d6f312c530d661a84ed09d22c0261acaff09ea30d2664c5af0985241e1e4890710693076bbb9012980b3d14184830706163d2a586c61b05092bde110917f13052b163658ac495db1b2c0558ac595da45fc1424ac390e61fa44154abf8fba307255ec15902ed1a560d6869495770ffca0596229563020c75e437186e2080a557c64b0cee265c9b8869c917f0e4445f47a780861e9a555c8112ce516ae01e85aa954b162c98e49f5808a27d22f2c23d0bc92a8e4308af69543172c7434a9f90da471a428c58d2ea105fe0bf8850953b177ca424a9b8b9644c2441c29711052a66431940e952f1f549ad4305860a5f9a54ac6cd2fd92a4e32c8c04951f012cb804a6190262982546cdef00f92a1e14d8d0a950b176c8ac417f82fe01f2540c73d2ce129fe2ef937e94fb20448e64a7baefa332253cc5e72cc929de2c4955c94e7061cad84a718b9e4d12533c5872cb1298e2c4928294c31f74b214a3f8bb251f2506c39f1955282e7e68fb704be28246558e7494133edc7e682471f31281e3a086da940b0b34b0d83c90b3a248c8f3943e940708d41a649ff90264f8a4fac65d283e07a2471c6cb11c643c24f3c9e713ea4024125902c93eb091411f907e93cf412c81d82571ffd094612889e7221e098412f8e8893cf0944742903904c64112128c9e704a209241258eac84a3279c749825120d5279e123824f049a3a624f1c9e713c65bfc123824f2015279e4f397fb04a6096c81e49e79ffa3fec130900093c708fc122981493b7134458649d79fc611cc7ec49d58cae54b24e9d4f9136f26dc3a987571fd526de7d8874f1f5d2256079889f1125222e20f841c90bb3fdc7f487511fe920ee3a4978e904b0ef43a4811310965e3c41d92529003036c38185152e8a1e14a88814a8e4715e4bcd472183ba18522a5d1e90632152a34fc313062a1542313c5dd2f4906d6159915080fb01f40da8a1287cb076cb7a41b587ca1c740da45e5b066021c4f7455d93fe278a207c1db28d906d651781b5081e297a0dac3e500fa28fc2ae81b514a6179428e934b14b51796c109223077e16944fb8a0d157a5e5c55a41b58aba0f940da85e507220eac1ed801b0046294c43698212d4a147486380a121963ae42128a328bcb1ffc2ae8391105e0f940da97d1030201f451f8029004604542f280ed0376231c4e8883506fe0eac792886d151a581454a45e58722006c01189f513b621b4c1096a5013a27bc4f1808707563ae22aec3e5036a0efc03e8a3f22da15742d289f706fe27acb0289e68b4b07744ba455d947e0e441f281b50aba0e444fe92b30346169452d837f143e581451145a58bd60f7c29885d92715157638f859507b60f7c1ee88c3118e25344e89477106a156c3ff85a5099a134c26c934b157a2ad490785d729ee113a0dac1b51e2512962709098881f5d741f241b587ca5d740da43d58bb25e520dac3e5036a296c1c685eb07b6006c1ef8531005a00a401193a910c6176440594e924ea171c4fe85851446068c1ac9460836b297c9d589d1124a273c46289cb116e0e340c383e5147e0f5400d802d0052008c4fe89d330060d6495994e90376240c1e485a3034e161407680f1277e515c0cf840b0492223203ec07d1496103c0da8a3f0aba) (ReplayFast.packedGroup 6 0x1e3c18a8aeb01560be45fe8d0319e233946838ca1078e19ec4728b7311b2337c4c883cb19e52ff66038bfd1bc1301e2978b7b007602ac65088e91136033423493db16762ff61e389b09677379429d8dd28f1f2bac055827d05f22cec6718d571ab602ec6508d4911d20b0444d97031a12045c09483cb03921e3c0f14b3b95d60be401e8af511920e0c0fd823f1ac92bd6055953a95d7283455783c719e237041e38de100760f0c1e380ab04fa0be42978ca111ca23a48ad889b2e0625fc0668129024a0b1c2348d5315d60c549ed8c671bca374c134804b12612bae6a482b519712b1632d8202955f0be44d84a0d84fa3c624f4c1c9027607724cac1f31bea37cc345888f8a6614c457a47fb839207823c7c60d1a9d11c61258d50870700f412981fa83d70984639408987060f8406186650b7614bc2d68471094602240f58c7908e649cc10c8c2300aa14ec62841eb81860a8c06185ad07c216ec251852f04322d5c02a825f19e21fec6ef408988e2038c1c1803f01561e3c09280891bbe11ccba4917301910226071838308e208143c7852f011214ec0ca8b308113038c332826b040a1e3c11e86590f3a00fc1eb81f10b7a14cc29885ad03d619fc32386c501123c4c6b94089824a02ac030951d1a5e239446c888f04420d64044478f8cb231e423986c9132911c607183830cb20f5c05581f10a5e25b4238823d04d608144f481eb02c614ec59881951cf231f462a867b19420d94472835911b245aa0f5c26b047a038c0558b3b0d9632844758a0d18a2316c18981eb0f1e3192506c0ab024a2aba4f4cc671bc22b146b2447183e225b407183830a5e14d423889e9251233c24f4c38301c607c44b68471015628344f4812520020c4c6818aaf878e55324f4c0e301560be463e8c510d96328418983c71a5e2394632811b11f61e3c6268aeb13d231ac15a8c5a941b07c44b680ab05f2097c63e8ca1078e188e4738911070111c63ce853b02c602ac17c852f063e02ec5b28b2508e2319c6f08125194245ccb8144718a5e097c743824706b6316c19d8ba08707038c05581f1009609bc506896d070611c4311846d126300fc07180ab155e24c4549841f17fa5c0c44991691942383c9698d3097fb045c668809e955f02ac44e88eb12fe3284698901319ad188e01f80ab0c4511c629d879d007e11c4311d16317f911c636e86930a5e15bc2b1846908da11c46d784490ef63c7c5df8be10fea3dc44318d9f17bd0e0e0f88a0d12da09bc32c83d701c602ac0f68aaf08d211b41c18db919d636bc36583130892368c78f878f0cea46741424383980e038c0558ca111ce2444137804b05f207c4311831319e233e41e384490ef63c7c7b888170705188e07180ab018616fc2dd85310a6a15bc2b8862300d632ac0178349056a0302311cca111ca236447586cb03da3024311878f1b82358c6e483c7048e11246978225022e017404f4c09a2ae07ac33a8d6b08923c7a603c1f112da2cee2df85bd2a6a340a557c1f1141a25b4137804b0cb2038c7ff8aae9673046c65a4aaf807e02ac6818ceb0d960a1447288e922c2226c1f580c9083e045c08d809f00ce32ca506d27319b12656055881b0dd608064c291691939038e1008d3f0b7e16f47fe95351afe40b44ca82011a7e3ff4071820516e522463a6959081c7038c1008d3f141a3ff42df85bd150e365c40d909881c726545068ffd1afe080469f85bd0b5a038c6cb8d85078e2dcc1028b39105620a418a8c070fd2364c130875d181a2abc7fd8c5f11223022557cd7f1b261d741008d3f00a207c4298852f0a6a15b42b1806b005e546c04f80d5083e563c2268aaf0eee366259ccd7f040234fc0f885310a6a303c130824704be364c6ae8c5f00d63c0ca8d8cbf19222bf259bc2b71a65038e50682011a7e2a1c4ca8ffd1afe15bc2b88d85078e038c18a8d83167209a46ae834b064e2cdc6174b3999ce038c4ca8d7f1b0a0f1c62f819516722cde4108da081c735fc6c283c7141a14bc6018d8b132a339c6ce80e30a762cda4cacce7040234fc7fe852f0ade158c1df9001062a36744ca80e3182e362c29d92a71675305e1008d3f1ffa0c546ce8a0d05f235fc29793db180611a42468d971b1e194c3af86ed131624441c140e39b0a14bc2b78563032a317c0718d8b2a221fda071cd11141a065462f81411b3a080469f80511ffa35fc2de852f0b5a14ec071882b1702081404d8c1700d6091c6ae40e39afe080469f81f1141a065462f8f03197e34440a0852f0a762b7c0918d8f1ffa0be414d849101c6107c3d349959b3a0efc50682011a7e206c6cb829b0b7e16f46888f2b06f10c961929179132940062de85bf06f5283681e82011a7e40ec02590011afe07c429885351b0a4114151904b12da419c1238d5d1956283453d90130799419e81d852f209654446c5903d1ffa080469f85bf0b7a419c6738b650a764266aa18d9ca0cf080469f903b00963a22825cffd040234fc2df85bd2a863ca2822cd7f040234fc66c8b5704c2364a81ed03b1ffa080469f856f0ac60814134826f18fe35746c2856f0ae2360c1a5832716e140ee7fe82011a7e16fc2de953518be35fc6c2825f1ffa080469f8ce720730654b0450019afe3ff41008d3f2002083c5b9902d878e3612800c52f0a6a05dc8004c079b0a360c6bf856f0ae2))) (q (ReplayFast.packedGroup 6 0x866342821918ea098463343cb8a5e457c5bd853b18dd0866314823d0112038c0fa85310a6a012c0358c6d0431080e17c808901c6080c1e58c5104be33c21e5c1f50a6214d4025806b25e5080e0fa85330a6214bc1678ce304ae095467d8c5105561a14a888cb319ea02a408d865d0406234444d80c90506082e3699284816f022407182b3016d030611f8470816f022407180b7079a030410582cf0112038c17c80a9023625fc44b915b07960ab469d85ab1ae50f2e0fa896d0796223c3458d3b04ae35ba1e5c2f9132a0f2a1e6c0b704160b3c04480e305f203044bf889722b6354c1e5c2ad1a7503061568cba816f030410582cf0112038c0fa86d9016e08fc17c81fb11a2226c4bf8cc6816f030c65c897f112e236405b8d51064f092caa240b78b7a16b44b680b7054e20ac6aa8f0d1ab1082e06083271ba20224071852f0786082c5b9838386ca0f32105c1f50db2082c6ed85330a620a5c10282111bbe191c3ae868b1aca092c6678b68864f022415880e2841714cc298867f0cca191a060c08901c60ab4060808901c61b640fa85330a62082c323820d042219941c18b568417022407182f904163394792803b1226226c4bf82b31975082e33f83830cea030404480e305f214c41e582b316ae0f1c1c08b73121e082c46c8b71132255541938ccb06d233121e5c089050e038a1c1c24704c235ba060c08901c61b640fa80c301820c8415380b7111e1a2c13989e30636022407182f905ca0da450683831a7635241958b5a850733fc2398cf48183022407186d903ea0c841568c09016f14cc298853c81130be43c78089016e03043bb80bb056e37ea05bc0c3050624c40fb878f04fa226418a83cb03ee15bc2b18bfd04fa030c05b8b389133030c141893103ee1e3c13e82f906420a74604896d0fd22262604c27313c62d5a44ccd5b1c5e0e0c71f9748818324c40fb878f04fa030c2b785630182226418a8b3917fb25b43fb4b399a0a16f42d68cff10560a8c786489985061e3c055827d01860be46718321053a0e0c4648d0722d223c464e8cfe81830a0c17c80c111320e0c506c8cf12223c92478c6cd0cce208438740c1818624c40fb878f04fa0c5406083cb854625b479440c192620c54141878f016f07dc055827d03da15bc2b183c716e63c2c3fa852f16f6287401d80c30b7e16ec298853507960aec59c80c12e062b4458b88970292059402580b710f92266061827d01760f1c6a4978d1ab60f2c684428399e200ec49881f70f1e09f406182f90a6614c444c829d04220a8c366896d0c8e376c05d868b1ba2359415d824b198e25fc1418892913324c444c8cf101121e3c17c852f1a8a02ec18a8dd116f60aec59d8cc727b645bc08d850f15a12266498878f11e222624cad6110406196c7114899807a02ac17c80bb1ba20aec663811b12fe16ac44b88991bbe456c4889611141923c60fc827d2bc10b3e01e803b19c50806297856d0ac62652044c93103ee1e3c05580c30b7614cc29885ad011233e409482010d9a25b467d8761059e11a424e86690c8e19d43458ce504960b4ca9088f100025542167c93103ee1e3c044820112da33e413e80c30a5e15b42b182cf08da33d44cad6610f82013422a42cf99f207dc4b68cfb0ec214bc2b68563059e0a7410293db19e233d4226826108463042167cc250ede341a100ccf9018616b4055827d0b760a8c67f84a10d9211bc3af8d07184a1dcc67d864b04021b9a044c0c30b5a09f416782a30b7612845bb893105f214bc4ca8bfd062a4f6c6038e0b1c2602246fe4c0788da36da5fec03b015614bc5fe812908da11bcb818d551bfe386c44b951122b631e412a81fa97fb14bc7058e0d1a9e16ac23981251bfa5444638499585f202ec06185ad04fa0b3c15185bb09422ddc4988bfd132a377c2378dd6932b1a4c3c7871904c20c845ab8273056e26542378dec97fb1a4c2b78aeb8ac631fa167c93103ee1e3c055827d05f215bc2b1896d059e382c05d8ded18fe00ec061829d1a9e584470b88d10ede226c5bf9703059a34941e5978c859f24c43c780ab007604a4062889b11e62264488889722b607dc4b680c305f215bc2b180bb059e28343b08b7f0ede1fe2506c1f712da1b3417c8df11c4e1dbc5068d5103f608fc15b8d6e941b0be4335870f1bb6205c1e38388859f07dc4b686cd04fa14cc298829d0422191c3458a0d1bb635bc1e38247059d28363b082d3049609846b249318f1e2834055827d018614cc2988cef126237240949703113623cc57586cd17fa0a7410881f10c8e25b43458dcb1ac61d8412582d297fb286c6e7896d0ede372c3b08b7e95d7372406185bb0b5a37341518aaf89423302498ca0d05f233bc3c780bb1b8600ec05580c3155e5c0c44b889322d22bac6e6864912612bae8b0827d0ee22bac5fe8469091637146038dcb1ec631940a38d18980f55944b64bfd84fa2ff46e5896d03e20a74ad64bfd91b2456c17c8bfd2c22350a5fec6cd0a6614c40f8866b0c8e1a2c6b1824b2a8a24c2575c6cd0a6614c456889dd053a0814108896d0c8e2b3c6e5868b0496358a557c11b12630aec662478f84fa16fc2de837b0f1e2bac055827d0a5e0c545fe8205041e2abc6788de11aca379401d8ca111ca23a446c889b2c7e5c0c0668c67025211a449893db1ba52abe1e38aae97fb) (q (ReplayFast.packedGroup 6 0x2014427882897fb0e3ca2c4b3ba71249c43b14b398ea21d647d84aaf82f22af418e47058e0a128a506c5970faa215496b49e99bee4c3c8a949d78a0a4d4a216c58b126e22dc9d2842c8d2b0ed434a4995862a55e24c8c74f191d25b632a803f07d524c6498812302563912498ce6102423c3a489cfad1cd60494772490f964e13a459448ef8f521e6a469c5df09412266177879a911f16442bf48838bb64b72424c7ff26d1203e4eb8ee4901b01f4424874a8f1f19248be82d28e23141c9a4470f901a203c8ec949e8ceb07cc0fa82be8b57004c9cb453d8e060ffe06d84a0843356cc10c43d7ac621c321e5c01526d90e0e0b48bb0859f198c33091e8847305a459342238d12107210cd1a10cde5c12100c0552e29054e104829d053e1c2407040c1831e040c0e940b986fe2dba05bc3b127e1022605b80c10112038c05c822b050e2d5a05bc201016e15b42b786910173054c05c808901c61b4c0fa85310a663534323420182a6351c11140b984460be40608153059e08040fd88d1113602dc04480e303ea030c1538b57017208e410c83cb070611bc2398dfd0efe2dfa1e5cb570a5e198c1c1846907fe1afc5bf43838a6614c4a9586c51ae1086606185ad0b7614bc3a9875f1c1e08645bb80cf09460494a888c7c8473030c15382cf0a5e38a411c8b7f0eb238341c19511040631e42348125019d0e0e2978b7b0fd20a0a11cc0c30b7614bc2d6877f0d6a1afc70684a107fe301c5bb40b98182054c06182a716ae16b417c82cf040207ec46588ef016e022407181f50b7614c42978535070638a470d95370472330c6698b7b0172533c033802f009a128cc028dfe870703040a980c3054e0be4167820103f6232c47788d3131e02dc04480e30a5e387c11c83cb16e63024154838287970efc32b8b57078e0f0c6f0820b198e07d429885350172533c033802f009a348c4f48dea844702dc17c80c102a60b3c100808901c607ec468889b1192468c719897f19ba0aac1578d7d1bf6088c6f442198a5e11a42398e030407198c8d6420182a6356c0a980b71aae080c6a887570182030c1e58219054e2da43be87031a9e08045b0846d1a950f3622093588433054c05b8d57040635443ab82cf01820224071821919720aac13943cb82a602dc6ab82031aa21d5c16780c10112038c10c8cb90556302211cc11b05a5086608d83cc8407054c10180b71aae35543a98d55018616ec2d682a71ab62dfc3bf8aaf1a9d080e0a980b71aae338c060808901c61b4c10182870cbe14bc5ab83cb16f61aa46ad870f16fe20843ac8d591a9e14ec2458d4a82a708e40a980b70112038c2b6856f0432054c05b83d71c3e54da1ebc239040a054c06080b707ae16f4297856f16f6287450c8b7f248636543c18b7d17062184437858117022dcc1e383c31bbe37841a3864b0d8e19dc3e4935c87af08e410281531c4e2dfc4378ddb078e2dca11cc153018202dc04480e316ae0a5c108820f07ae386c70f823887af02dc06081530112038c5ab8297041e08441eb823983ea14cc298852f0a6a15bc2b88b6516d21e0cbb0885510de21b45b58b6d16ba2d9c1e18581291e2d6c146828f05ca08e21ebc75d2a6d0f364bf91ab05a50a0e67f8e2b0a7637fa10cd4af0799054e061815308e2030405b83d704320a0c60385ab0cea37fc388826f0a791c4663c90391bbd19d623987531c0516ae5b4820516fd14f62978b6508e60f8c706844916bd0f5e061815308e2086460383d71bfa1dfc70443d7818611c460384731c1a1dfc7174219818616b40a985bb08e2128c0608b61040a2dda0a9c08901c60a5c36980c103ea14cc2988d7116ad030605b808901c615b42b781530432091c12480c107ae0f3414b869119b2319a1ebc219047e091c6a243cb8cbe1c443bc8d5a81830864124823f018616ec29785ad0796030462b8d552a22128c6a58473054e2dda1e5c2190496092412380b70112038c0fa80c30a6214d46788de11bbe319c6ed803b009633642388dd30caa082c4c68289113600bc4bf8067198d086610c8153018616ec29785ad07960f5c9ed916f08e212846b7844104c6316a1ebc153079635cc10c8ce5007602dc6bb823d018616ec2d68d6909461954239820b131a226c4bf80cf16ee32ec092820f18b6404c68643cb8432054c672823d016e0224071852f0ada15bc14b83cd22be1a446b48d7d0ef2220c4108cbd1af508660a98d3b04a63592105c7530d8e11cc373420383ea14cc298820a82a7054c1018685043235441308d448433094c12b8dda8407054c2df823d016e022407185bd0ade15c415582a9109a074c101823b00d60864143832596e22e0c1c98b3e8433352412a8c6a8407054c172831a82a702240718219040608f40fa82f902a60f2c18a866f219a14f46328c67078e0c941548c6a87970f340fa85330a620f5c32390cd0a7a320414583ca8a7b14c429a804b1b7d0f5e2d685bd1056030c2dd852f0ce208442518b7b17022ddcade853b103637fa0a9c3cd04be098c29e803b01860c546e08ddb03de054c1558471198e0f5c6e9453d8a7a37921ebc0a900be25fc1eb92ea8a7b16b42de882b018616ec2978ddb08e2128c6e98ddf1676206c2398c4088e316ec29785ad27b645bc21f84a0879b07d429985310da619ac32342198d0a086412f82631bb5) (ReplayFast.packedGroup 6 0x492a6c1c0472e8203826bfc481091e171a6bec29f19ce0a8a6bdc29f2b860a8a434c43910d135de3a4807d23b135ce2d981ca836b20441df81e70faa0ef442681b5292535be2cb87f09ad704149864cff89b233fa6b2c5132801358e27487668d6b1bf435a878a87ab205c1ea88669abb041492a4d5b871e23da6acc7030f09144640b97cb2eb2144206cc18f0182040ca7e80d91351355e269947e9aab036443d493d99fe021c45ec8bd1279354e3ce93329a5f1f741a4437da26e0df43234715a26a1c5254ec0132f79291e3ae8fe090cb21c4bc8416d8e3a05b22f0c4e705010e6e025829c82db05b4432921d02da38945f28b2517be2d348858909174105b60b68a9d164a2f7c5a68d2f251a05b65f18b2517be16240b68bcb0b962f8437194d712c625944b391c1137622dc52381ad073617845d08af317ca1ffc25687cf271220745ea87190f3a51c40898adf26de529ca11857d0a523aec5b245e1948e06b42f88bdf02da2f2c592858917c2535c4b289bb17c61b8c27485e10b9646549ea81d502f22e3c57987d917ca1ffc40e96af0f3a0c446788f5f180a3d84b928a452331291e5ef8b25169a291c697cd2f1741291e5a68bdf02da2f2c592858917c2535c5f186e31486291c5798be50ffe5b3cbb48b8e9aa3559c2924d4f86ca52fa6a0c2051a8258926a6c113290534662e085c3289105b638e816c90b319fc3fc416d88d205b45ef47a3873e5db21d1c18f07461f8442c98290f463464bff4d4b8b62170424e4d49824a3e9a548ca9113c5351e1d188592f8d35160698461036203ecb4f4a458cca3d2a43ac7192ae121be265807c8e471f7cb14960d0e121bdc43a434581ba59020b6cbcb02da0d145d8872317c60dfc5c7960516f51c8e1a285f3117644045f28b25176217cc0f08b4d07225a646b389cf106a202c2ef96ad16f62f8438597cd158626da1a2cb250b121f645798be512122f8c1a2919524aa4b140ea80eb171e2b7cafc89632a324c245ea8b6509be0d8404093c917c221bc862981a868b17cc4848be3068a2c945798be50be62d342c495f90ffe2e3cb6786dd16f60a1cb9082a301b6077a1f4c3af1c690f4e26e970a85171bdc14582a2868b0e5cbcc82e5068a0dcca5f9605052608d415681df21565a1403e91d682db2f2c1e98723164a0fa40b64a418faa21320b6cba10b1205b45f18bb12bf2258c8e093ab17ca5e9c5bd42d781a64a720b6c1850b120be45208a4517c62ec45a695f906b20e34b4b89632506067c87c914d006a06940d3964902da017c16b43e987d22e826a1c28726de0b0c15e818d18c52cc606d8d752a92522a1f4cb250b122f8cafc8d2f169a2cc41f4839b12c647043e787ff10621c644378be126f22f5422e8d3f8226132c69dc57b26dd34be8858b3195e62f92552c11305852a761cd8d5e8e470f4c5e58b25171e2f8c391837f17611c8e5d0818506aa1624afc896312ce470445b8af326c22f9403d87cf22161ffc4188b4d0e3206b4a388adf154a2efcb3a872317aa1c7c5f043d39796177c1e98a9d16622ec45d08d2f1a762f92697d6ad17c234bc16482cd16ca2decb158ade9a5f0e3c1ac85891a5d34ee427927496635ebc5984a9d87a62f2c5928b8f17622e84b568be1153a2d34bac8b7a953b0d541c68a0515be53745bd43d397960f4c1df8a9d06c934c62c491b506b233d40c289cb139e22dc8f3819f025617f2697ccf50792166ca044d25a6d20ce4075821f057934662e2983099eb46d41ac92ae8e471434391454b8a9633d2688c2a7053a58c4acf454ba2e2152a685d4cb275d34263ff87cf030e0e4c8d289c9139626ec480881d2d5e52222cfd3b10b3e2202683c71f0ffe174c371845b2ede24fc4dc95c89a07076c75f4cff8b16021c7184cf5a9963884abc966299e7175c8d4484383ea07dc4214cef8b2a183a66bc1050a12335a673c0512e290e0e1c18b1c99c7138ca844cdd934e187a66cc14f008e053266bc3b10e76529a669c5b306f5333e63182bc8dff0bec1848f5c8df31be437f93a92406015c96c941a9997202c1bd4cc784d61a14b194c2799220afa548ccc7184e32ac5489073047e4122548c2411521331e812901104be091c7408cab2005331661390252022097c7404c27984e3ad41298ea0984f09646134cc187ba0f7c261807c997f0f741ef807d0a124eca65ec7350d4e1e22210c42108e932ee2b397e09973173c68547af8bba201c3d7882699231cec03e8cce991f006401581772ac9217e42f8c8f1ea1217e42f8c8f86120bec7a74c7facbe3eda0bec019005605f263ec10f08ad11e627283e308f12036260880c98f31f641a64c7584be4082639d62d0b8d31c63d487b30d7a5be2636d4991d8d31ae5d18b4f26122d9a538c45b14e13196095811f1da91f7e3a287df2d89317e27a928b21ed316e27a876a98af0094a784af198ae0bec578830706163e04ad98fba98af3ee4922830106063cdcad98fca95e33ee41848f348217042c8964aef93321d9a574caef15d21b8c5784c4d86e651cc1bc4c4198823e0c1868f3698830c1c1848f30985f30bc187830b1f0530be7e583071f1130962ef968098470b941198344982f0bb43cd4c118bb65f0a606cc0d04b2097c8054c0da0d6095480f48a18b2a1842391d0c50d761c8a43cc87911413026274931e980f)))) (q (q (ReplayFast.packedGroup 6 0x27c931969aa57316442cb916e905b16c441652b78b624e8a957c5b327f130862428c20a36319948d8486f8c820f7c6bb886e986b13cc61a52a78156458a447c52f111d1c3e158870e8a9716342a5529d87c628ca947c01d002a0282441d171110645ba945c7ab11a949ce0f892729d1f060c74752898be25f3a942d34103a5400e801827a9a3b012c68e527997ee0d2a6e2cdc50ace4cea067c05100b2128a065c0cb0006033a93ad2e32a61464e0e481e4a19345a4864515da32658fa291c41f0a4521be1ee886e93ab195c8ae89d48807107c2014039884e00e28b9c0ab22e60332939c66f1921498e033926281171124045527199a22a9a695c75f024634ac1698bfb2a3d09b6035826d154d499e1248224996305742bf4c3788da10945dd498196ee13445bc40c78caa031a122c43f22e1022e3ba8b028003095c3288679048a25ec4be91a31196089400090ec807300e4327808b130232c2553c04702862a9a57fcaff161313ac61b49db93b62c2287cd63f2caa43e2657c74f195d458e01f916307d5498e09e809e960719fc13792bc95ff2bfc2748b0295ff2c242778afea4bf19a49db525195ea224a883cca126e6441a67bc08b19ee5142922cacf162a020c5af4521883e148291fc585248d48f60239592a45759a45dc522189ca2c1a4d1d575020e1cec4d185af0ace4a6a90ecb49168e0f8c5a6521980be5cda8fac1690b0a111a4b9cb7f12e6219a8f7cbe92bd62f328b9d1731941467e041858b126e22dc8cf51eb82ea58b4ad35003808e4f0a501c24920051f8e3f18a02a3bf52dca5a818b2ed9476614383ab2c96563411a918a999f0a2466782c2a39b036cb0a51c787265652812c52f204946b620493ba9aaf1c7c6ab4c238fb2218c3da8c22a25744dc895519fa6ce486a8cec4d90b3f162c3e7859e9a0f134c683459f8e3e102c2cf47dd8fba0bcc965518d8d1255c243ac21f10e925ae0c481a912d5372e1728dcaa3170eac143947b224a0bcc8818d7b242502de0d680b68df71c0c37d43d38e3e0f4a8bfc5b3230145e61c79476984f08ac61351678e3237b28acc2db28f5407ea1e96052cf1230e80f88c2a26358145d2512b8c9a0de2891c0eb2951443e9cc885094df134453749038726240a87cc67b0e4943d666091ea9e9f034c7a750d9902a57ea4c8c64b13211c162ef8704908f0f74423496d88e625b260bc813182d23be3e988ee81830edc06048f18ede23c2866c6512a512ec60b68bb0a18f014cbf447378e621cb439b807d0c8d0cce1af8332888718a42215099875e4632833d23b26e9257e3ea895e9073179c41c504bae3a5ada453c063114d41262c39838a08b140cbce503d83ea5e2a81dc4db26d540b6a20977f023e44aa812d0f3294937b6a3d828705d637b416150218d1a309a7c0c3b11f01407e4a68de0837b06f46f04e4f8236393a805c9cb236940061de870e9c674d047194fff8626454a7fec227247a4604a6582709f7727fc78f4f8182261cec28294a69e9f14548b34de188b63d3a423c62f0c823782411c3dd07be21ba387c70f108d1be63da854d0bba218490c880b0df2208a611d1531bee015c2ca8c2286fb0eacbcc837c9847537c88987f103ba144c992437d93fe0eaca9c8c23046a21ec1be4f7787ea3c327b1c0992601298e1af8a6286fb0b94a9c83ab03e60df2502c38d14093d8603e85ed2f113d762c385f89ea332448cf453d8a2a14f26cec2871b393d3e267935e9e970dcca3a83789e571eac3dc8f1e9e4b4b0c78fcd772d8927a674189e899eb07dc947434f871e33d2173c7d9031e0edc1a787bd05ce05cc8a94f198a0a044c9e5934690771f5441d4f1388ba34ee1d881131a761312786c5952232142c1f891ed0f561fa4b658e309d8f16443de91ee9d0f02041b1819e9c6706b41d88e329cf347dc6bb4e3f8e6e3652719d78327e138c62978a850bb644dcbad4e2f8fae480c89b93549c5346a440a9137240659b2713c3f90a9d26be2ed89ae859f1ef498882cf25c1382e3de97849b9f0e3ca814ced8fb2164467646278c4e1ef40d6852f0be2202c6e785dd1c15389629796312331373e40581ad1a7a17c42ee81ad0a5e15349d480570f6a16446e791172836465cb1892030c8e1aac3fb4e21909e201491f4e1f898a01f26b1c6e31ac5383e0f981f505790b9e0c782e69c174ea45fc91169c131f644704e038a1e5b32173c7d905cd37f606d80f908c20a348974dfb8ad6072a6b9cd730c2112d62c184cf096937d68e0933e9be70b6c5394df180fa52726e4cdc9063937b607f949d2a36083ca234deba40655026f4c7d70fa64f124bcc8610f6e5d84172943b12f1378664883df281a01f254fd223153d362635d85971b11377e344913a9bb7468c8c54dd789da3eb2288c9750a2207726e9c7fd23bd3746154827085cf0edc1a4834d05ce08ccbee4dcf90161f4c17688ee9b9b367c24f84a107e64e02577c4e10e3e48dc5774dcb840a366c6e4d2790635371627c932e9b87035406e934127e13706999876a9b7f06b41d891229b7306445fb887b2c1536de11782729b4f3dbc7bb87591ead36860d683b112d5367e38495489b3b58d4ab84d998816133c95b4d978bae13e496e4d93a20a0bda6c7c7e10776369a6c5c3bd03a2073403e8c7c83a30ef441d81130afa07426c2d3190dea) (q (ReplayFast.packedGroup 6 0xe7c579972103be2cb46af8beb15ce2fbc62f825b81d64952052c71d2e42077c1d280a517462b84593808106b6096c1658d5f17cd096e74982871a86404c09a839a814b5c840ef83a51abe5c840ef83a515e60cd45d48ba715aa2e947c38b1b09ea43dc040858918be258c4b7896901d64704455899d0266030c052825b0e320ab443f876684b72b545d28b1b21ee25944dd8c5f01d6162404084f50ffe17347c38289173e1c7ca06906f1d3a096c68e900e85130b845d284cb099250942e18b9d2e4a074c371857d031a207466a92ce814b441427a85cd144e289415e82c505121c649fc940d27122e6c34987c70b2e09444f1804b2682029219ac33515ca50b459543359dc61f3c1d287ff066a2b2459484f52dda34644b191c126f24e2469f8b22866b3b8c3ff858906b657e44b1828711fe47041b982db06693b8e5738bf10b9a3b8aa16d42d17d94b3696697a8a893204443d8378a883093c7c654398dea440c90196e6a657060c26a932b2bbe22cc2a9819ea5b7162404092db21ed50b62c4968f240a5a1a808c027003207c40fa918f01c21c0c14f4f8795aa0b2c5d24ee3965a1624a2a968e9d1713ac27a8bce99d3170c2d9849d0536126a12bcee304ae396c1318f8698b331645b34a039d164044b938a02868b0a1c6ce95711ee20d14674538ba7162e22745d0111d0208fc74550119d425c9c8085209836248229eacbd317de1b8c5f85209804a4f5219ac1850f9e0cd243acbf116a62cac8858ba6866b0cd443a8830a31b061c1c99209244931665b68b15167a442c5ad4afb8052007400a80252859095e771825704aa39b2456d4b715f652d21e7c39910865c8465b8287079e077ca5983730b2252dc3d587b90fca1fa462c88ad05ee3d2cc00815d226e4ac4115918c915b563409d88ac98b30a1ca598d7b0432511c06d813718b150de739881b1cdd50b691d957ca84f16240c192db2935507e2c481832d66526a437c07d020e21ba1cbc397247642aaa09c4e9181253ccb7651df8b22477aa07c6cd0e9537361f891ed1c06143c3d58dcc854f0a9c15182110c995036b2385f8a7f30b2c9fc537d8bbe4df2a04c1df2e4121be317886ea1570e6498a960523a608d415690ab05560a4c41191d6a80f53cc3b154058f760c82052c5f12a46043cbee81d30b7e0292966c7e725994fe62fa84ef0d2e591a9f8c74f21054bc63eb92f0a7c739d47db81251ddd317e04082cb18bd4f561468c4ca7a70ec416151a98d7657c26b5c5df1ad615b48d45167a2ce20c29e1c13b03cd34be1748d2e9513134c544515d84924572965c249259534c61c78d30a6c715bc9b1528b81ca504a91ec0e5295926f626789bc986b045c61a454b8baa152a01cc263007132be3258cae9c07165c7014d858fa6361268ec2691a3904d609a923ca4bf1f4c9454f51892e497a423c645108d23be40388ee9c5317b47144e0f9c1e3d42717c56f1c5d31c64308c709e1b17ac786493d8b1624f253dc82314f503661db80d8a6c7158c3fc495f81524d8a1d3c3a712bd0b3e2c882ce92f31e444bc410f822601f408753b7841e0c84027829ca08320548204d3f8e3234fa9d9c42d12cd4ec62c0858916490b5e22e84fd2c26524416b48bf872222fa9d7c70301b614549574a91952232946624dc78d161e2245fc91f117e45348e0859d0b36371a9d2cb21163e48545914f2583c23f5a2f1c7bb0bc5243e4878b209e3f1f5478f87ad1e494e8e29d8faaa43f021c2778697243d4e663de93978b224b829bdc7ad26f54e561158274a72309841238f929c4f163c713484b877a1d24089884a937b0f8c2e789bca71f421c83e846d1de94e2e5c9982517194c2e9859245010a2c7a97fd40b25fe1fca6c9d2551b254e0697f87c10f154dfe9b38b1906a22c6a9bac1691ed14dc60b1854d17c122f61b1808711794afe2c192bea6db058c2a6963aa6d7058c2a68382a48f0dfc5c448bd8b1622f4b1b4e4f8b16491a4a9c6930f3a254a721ce4f1c854d9e1ac835f17094c2e04092448f034bfc3e08780937b102c4de52478b9e05a41f1930b248d4d76a688eeea5df162c04184e725dd47764599282a077477481d4e578d2e395a915d22b17694d6e03580a0992b325416153598e8e52ba9aac06900da450a43bd43d16e121462f58d8710a210dc43b4ccf9c1e333c01748398f9e20e29a2c2d7093d43662df91829eef1ffc684859d238d3b8e7308faf04ba3dfa733cfa91dc604947334d499cca35247704c7d8bd63dda3edc1cd18f90a863ef83b30cea5b146ce87db1b3e43646cf864704120a8299dc50b2bfd4cce38f8b22a63f0dfc569531d87220e3c5a1531986fe2c62988c2cd15a14c3e16482cd159d4c36270971e9fa70eac7e952bf8b9e4afa980c5e70f9e4e549d54e37824604a471b4ed3824e3b4a8afc29722bd037e88180dea5ef276c58752f39d4a147a975c5670af2543a387c74900fa07d438752ddaaca475a6b7c7d51add1e6e956879b2205387e05195930b2e01342264d858b221eac3f846f383125caa072c3dd07be387a06fc0df0de603925fdc667284d1bb63838d84841719543a9811b04162fec16a46e98dd2186c37652d98282520296bc0b3052a50b2402c805290d14a620f8528a5971d4c8ae517780d245da961c04b2af14af62d99588a4c7012c04584490a4e) (ReplayFast.packedGroup 6 0x5eda1cec1b516f22b4459f83a7073a255c2058b3f01da2e0c4ab8b3f077e21c475f83d1191a2dc41928583030e20e21d3cb7915a203b41df81b510ce287c50d83650b1a21c41d38b830ffe4da43b28b70836b2de45688b7d036a2dcc10b83a9167e12ecb748719202e0c921d4c1b51a820ea45c14d4195a22de45be84df036a35145bf8b73042e2dc43e7871f1a82351c1b2896323824e24b7b8b809a831c7ca548b1701d635026a2d28716e506d65bc8ad116fa137c1df8d45167e06d45c18d4712c647046a7838f275648dc5c083b116fe21840f38fd69a9f2de45688b7d1a8a2cfc5b8818f077e36826a3cef72dda5b44b6e8b7b17022dd4b718b76836b2b445bc8b7d1a8a06d459f4d4589765bacb74871917060e34af28b7087530ea45b94d4189be1624b85931a9a33020cb6884f127650a461488e3290ef21dc5b74c8d82da2dca487c90f13fd2cc65f68b0986fe2e4a580c37f14ad19360fa864c94df034c23088d28eab5c4c84a90e70ec243823a8c75520fe42243a8908a8eab29bc3ad8755212129be9f8908093ff37643ac875f21c5243e3ab876121b92426b428bda919b051c09d80e527a1085e4848217014a2e02421cb0f0585085e10b80a5077e353a1d0c7ff14dd0e7e7d382631cc9085e9468216872f16242c38b1e842f02945bf8217072e02945b780a5162e0e843ec818f069a17c42c8852f0afe01dcbcc95d12cce4c245688b5701020b2c1b08c5f01d626a40e9917f1d25085e6a380a5167e0e7c2f98d6d042e1e741cf9799072e029458b85910fb21734a4d89651376210c6d685db1a8a3ff45b785cd16ae0d84aaf942702c6021c4668b74908717345bf8b8316ee1ffcae54217814a2cfc1cf839723be16cc2d885910fb21fdcbcc80a513fe164482088431ae2085c58b484380360f6c8f5854e842f085c5b78c0502c6415caaf47e38a2a35623eec5cd283e0c24a1340a5a50e02921a9c36106a62c6a29fd04720e208fc124824b20463accb6090bc814b46ec05244ad83620a34665421381b6176c6e640a5814a5e8410943cf8b1253021ccc4d315121c7c4cc8762868b1eac4ff4213868a0294b9081db04262d3c5798a49073242ac5f48beb0ffe1f8c5d1439997d22fac3ff8b2723de2e4443f8b08868b084c052972103b62bcc1a28a5716a62cac43a8bd10b121f642e5956112ca259c35188b721562e541e7816d02d247d429f92830f3a587c1b08ebb16d50d16052972103b62bcc10985cd068a210c1cc8d1921561f742c495f912c6470448787ff095a4d5c3e78a1322cd12b6a3d82eb050e289c5ce8ba51bda3504256871918b22e7ca0993650d2e2e6a487c5cd0fba1624afc8969133a51ec175828714be4f545e98bef175237b46a084e90e32316490b941304c61d9a3eecb13165a243cb5c8b1a868b1734052972103b62bcc10983cf07320a1c68c816d21fa25944b386a3137624dc45b8dd11be21ffc8e283450fba07fc5c58b93095a1b8c5c6881d26ca041c5c4958d243e2d623eecb2916321f745904345960207fc5c242138426029406d918f2fde0e646a2948b288e51ec855820f05da0bac1a28b0f2c96318c345802316612bfe1f8850f1ec5084e57980a501b65c840ed821317222fac5938be915fe2c261e7816c95ff1ffcb58887e84270294b9081db079e2bcc0528c8d01b605b42e490fd12ca1a8c14583991a8a522ca23947b0dba2bfc1098a5b161221d2109cdd1042637c40ff910b16122e1257fcb13165627f45848afe9c070fc47014c8dae422bcc05280db05160e64a2382871a324684a59849d027e13f4b258c8d058537c65a081ff1625374659681ff172d370e3de8c109b23005c016815924f12c3e0838df096032c8457f86e316512bfe58c8b2d1a122c6a437c64510dd23864708aff160248845874d5f8d5a55ea6a1c6ad04f134fe35696b49a4b3d64183830905f63d0a42cc7d710b1347675182ff1cf502968dd80a48b6f16f42db8683255930ee95694ba96130824103847c8b37166c8e348e19612238261ad14f2d19238661a8c3b09ce310a43fc7a102d2364243ec16702ca21f23f1c399050e51ec16d8d248fbb1e84ae547a3abd2390c08f81251db11c7631a86ad0fae5d9237fc205155e4edc0248dd0814b1c7405245518d5a5aea1d1c6ff20c23d921cdc3dd07b6113219ac0912b090b8690482c5a26e21ec017837705ea44aa052d2870149054e190815906390296052839910863464143947b296650240d68dbf2082204c0a9962928f20bac162862f00fa1c342488d3a858b0814baf8d711b86412c11590030e1a52048eb939f29de0c820a9d3091b7e204c2de81ad20820a1ca598cb72412313400f8017005a06240a992311ae208ac11996bc8427610c4fe41df83be15ec20c89a883bf44b426585c3250902960ef839f1abe077ca1780a503be50241d1821316d9077e94380a516d61c74b9081df014a2b3c5ad8b6916ce13d4b76896323822bcc5b687ff26f20e945b181131a850a263de88e10fe61f5cc0942338b2e4bc2052c233285e0292119c0a5073e357c052828904270e7cb9081df031e1f641a682330f461f8c2f89799297249543ee92c51b7e0a1ca8c82f12082042408785b10b7a01f43238213053e0a746cf97932b52199c96a90eb260e1544602816d172a4e2c5c54289814a))) (q (ReplayFast.packedGroup 6 0x2df40d08867102e2dcc389897321020f1c85941d9938e2dea0dacb1702fe2df40858867102e068428381b50b2a0d1c42b8b8316fe452c59f8b7303b20ea416b83d111e22a5498292f887a31174388810a85af2dcc0bf8b7d0342042c283914b167e06d45bf8867102e16541a38857170607641d4845d0bae483c2c585eb143e286c6cb849b05ae04dc1f085352eae44fc38c8409082e36ec1ba89330346168c1bf842b0dae4efc5b7869323ae4b845b843a98b16107c0858867102e16541a3885717062ddc38989731fc60dfc3028b6f07522dec91c82cf02c62dc41ac910c8753107c29b83e3219e502c9ed840106410d1e6b2871312e6437a0dac17f16fa042c8a583a8834305fc5be810b034206d45bc834716fe0ea643689a2868f06d45bc817f16fa5d745c18b7303422cfc26681d909ca2ddc58b858b021605fc5be8b17036a2de4bae8b8316e6068459f886725f25a142bd857908121c641ba85a306fe4efc5b78b7105ca48420ecc10b16ea4ba458b8b572a8e06e61b197d50e3255fa0dac17f16fa219cbae8b830ffe2dcc0d08b3f0216287c50d81b516fe134c26c96950e3e2ddc5ba891f116620d463e89cf16f62c5c462852b247e16140dc84a9277e21dc5ab954706c60f220dac867099a205c085886d24462ddc2678b750d761e248d4872f0e290686be5810a82ff06d45b9817f17020ea45c181d916f226040d084d716ea1ffc0858a1f1436523cafc8b7112c6470441a84ab01b25bcc59f41d987522e0c5b981b502fe2e0408583ed0342523c5b88b1703b2357459f41d982fe2e043ff81a12bf2258c8e088350e32259c45b914d291e2dc41a3855f099a287c50d91cb03760f440ec81a301d62dec5b783fd24ba131c2d782ce87db042c5bf84e909de2ddc90a8b7487532dcc0da87d507525b5c5bc43a9902205fc5c08a1f1436135c26e8b7516fe365450687310e5a475c05c417f94360ea45bf83ed2e1205fc4c043ed943e286c1d48b7f0df22dec1f696ad13010fb687e89631706042c1e88cd7167d0f46266810b23665bcc38c80eb2b8a5a0c5ba84e316ed0ea6266810b143e286c26e84e909de0e945bc8b7716ea2cfc2ef845d0b2e500cb719491208a1c645bd8d5507e646cc5408b82874b042c26e84e909de2de45bb923316e906d65b98b170b1217f44b7892512ce22dc0da8b83074a2dc492c8b6f06fe22ec5c043a596e606141ac9457033e0f2403d83a516de0e9e5b983a72a8e4aec5bf43a7943e286c106c7d51e3e5b1439f862d041a412a1d2d7f306fe38845c043658f3a206c6e041b596e606d41b28b3f162e16242fe896312ce25bc47f91c1116e24941d28835106e1ffc3e78b81215a2dc21d2c10b05f20e748f98b70873b1624a47818506b25bec1e4819f070e235cb1f4365836a0be42f98b7303662c5c0f0910b16e221dc1d58b5706c63efa0dacb7316de06d42aa87cf16e217f44b388b703a22cfc58b81d9a47e298c1bf8b7b02c615345c041d1a3e6042a0dacb6f16e606d45b88333162d06d60d0810b0bfa258c8e091f3167e558c58b41a18b122c5a085c1d116fa06d4568810b167e07645c181a10fb22dc492489632dba5b446a38b7716ea13d45328b7e834307645c18ad103a22df40858b3f03422dcc10b8b712492258cb688d4716ea13d48628b7e834307645c181d116fa042c59f81a116e2077e8858b16834306840ef8b75036a10441df8b81021607440f181d917062cfc1c8832307563f5c439837f0e761aec92e850110ee387cbcd41df9702042c0e883bf03c607645c18b3f07222b445be858709e25b44a4789d912c62dc438c96f3075603acaf396791f51068608581d1077e078c0ec8b83167e0e445be8ad103422dd4b68896324922dc41d58fd710c22dfc9888fa88343042c0e881d917062df459f81b50822077c5bd85c90b0243f48d9935712c6259c38c8b712de622dc1d580eb162e132c91f85c303422dba0efc80b03b22e0c0858b3f03a22df456881b5143e286c37c854d27525b8cab983f916ee3a2c0aa85cb2d722dc41d5819120cd0766b6c81b4821706d4085883b1705042e0da811303a22df45688a1f14360e745b98217074a2dc48828b170f9e07644b18967238222dcb478b5726de52a42b5857b031a0d94b7b8b8127121c640ef84cb02165c8c2d78ec71a1652d43d58d70873b06d408981d12f6907660e88b7d036a2b44b6e96d116ee50d45ba41d1966606d40ec8b3f073a2e0cb9a81d10c1a212a1cec8670ffe076459f81b51f02546458b8b7f16e24c441a741d983b24b9c0ec886d16fe4c440d983bf10ce205c0da83910ffe165458b81dd069e57f45b8871312e63f4a0eccad1036a076439d85051b8a5f5c8898b7716ea2dec27383e30f0243420eccad116fe4c440ec84ed09e62ddc88c8b7483b306d40ec84f9210d076643388170e2625ccaab41b587a22e0c1d3839d167e07640da8b7915a216543ea83a887a30e9c0ec8ad1073a2cfc5bc80ed036a219c3ff936916e216543ec83a9962e077481d8956874f07645b98ad1073a2cfc5bc81b510ae21b45c1916d16fd0e760ec81b516f22b4458b839d074e2e0c5b9886706fe2dbc962886d16e215645bf43a7836a219c1ce8b83162e07645b983b106fe2dbc9628b71071e0d64854439da72606d20ecc1b5073a07644ab841f07da) (q (ReplayFast.packedGroup 6 0x2ac455b437d8036008c0ce832f013a27f405286410c8a18bc5638ab510aa1cdcadb88232326446a16bc07d07b60f7488a8de7158d085e0ce807d07b6085c88a8a5a842f085c29b9816842f17cc00d8023033a0cbc04e89fd07b6085c4f789f713e22b7c16b83e310c205a475e89eb0bca1e442ae4217842e28ea19bd7610171085e10b819d066e211c536433793fa17cc00d8023033a0cbc04e80a507b60cdc04183e31cd20d1e42381e4866f0674519832f80fa0f6c6c4421793fa029451781c78b120e44b4c8d67139e20d438c8cc1104613340758d010bf906764fe80a507b6006c01680290046277c0ce8163066e53a40e385950b2e079c04e8a33010656dc73487eb0a7639ca0e3c0a513be06740b18a53066e36a4511802d0046006c01494e90b0a28bc05c8347038e292c0f3832f12ce22dc10b8a1303063a1cad78a16842f006c32295d1144e06846c58a5e838f0d1c05289df033a058c19b802d0046006c01494e9145e085c1be83a703ba574451383a50bb2218c0e3882714be1ff41a743a5874a296a1d3ca3b14a60f6c31e862f12ea296c38686e32fca3fca1a3c0a513be06740b18a53066e36a4511802d0046006c01494e9145e085c03e83db0c7a18bc3db8a5b068e0df40708a3b0e1a13b437183a503ba203c7ee84ff25390e96ae89393144e297c1cdc7ff069d0df6052807d003600b432283dd2bfa44fc08781dc868f02944ef819d14a6058c19b8da914461edc52d802d0046006c01494e90ba2161410b80b900fa17b41ed853107ba292c0f3832f09ea25944b789690d4622ac4ce834706fa1c643b486932452027451995b70d2e519c3f28a1701d615fc6e597b303250df603e88232cea03aca338a32868f02940f38a5314b601f431e862f14761c343718ff510e61f94b6b4337814a28bc1ed85370b22153cc0b87bd06fe288a0cec0a500fa0f6c00d802d0c6e18bc011819d013628bc5298a1706c602040cb88b712ce0cbcc0195d702ee28cc3618e56865f292cb70858909ea17da0cec07d0bda006c29883dd0046067403d809d0b2e1b041cd84cd09fe292cb7085890bee259c45b8199030206142bf87d9144d0676052807d07b6006c0168029004628bc529832f03ce0774c0185952bae57440bb94e91466289c04184f306b2061472a819d09f228ea197c07d07b6006c016802900460cbcc0185952bfa575c0bb94e914763ce4519432f814a28bc529807d07b60f7452596e10b1250fc4b388b728ae289c19b8a330b2e0cbc2274337803600b4041921b1ca206047b08176865f13dc9e740a5814a02e2192c2a3050f0a1c05c42a3854602e2171c2fb06063f2a16bc9f115be27cc9a189ee854b01f427d873b1981085e51789df059a294a10ac2992641080e15280b883bf117c8cb849a83b70eac8e9416580be059401a852b030a21f444288a311b6017c47f80f503b6256c19b840d24cd076e47e88db0f961f441719267065d076628d969083ab06149c341d190161ed49d4882b2266506a0dac2e5063a0eac1be959b148906862c085c90bf225bc4928967116e258c8e088ff071e1f3ca2b883702d20e720cdc3630b0217242fc896f124a258c47f838f030a5bec1e4824925bd059e1c887ff02cd05fe894967501d61c646b0968c82cf1c7c205883506ea27342d3894d0965042e3ec917a80cb1ffc2c2852b06b2240c980910d24024da4032867d02ca059c0d395c72aa903c680d830f214d02e6078817f16e6042c59f839117060e345b895e5071649945c091d50171042e0bf8b73162e03c41c5810b143e286c0e88b71071e06141ac8b831022040cbe581ad24a64dbc8828b7d104a1c6439c818d0b122de45bf83a50bfa16644b388b7033e01ec1bc9067055a066c1068f1f074e2d5c10a8e770ed1066e0bf8b7301e207445b8838f1706204450f838b0216040c882936f031a419c34a8b17030a5f2c5be858906b206b4929873916fe0e942fe8967116e066c0b1882516f21c64bfa95171c4e5a4c5ba904916ed05fe085817f2f422cfa0bfc0f1036605fc579832482ff042c10b8b7d03b652fa078c0f115e603c40bf8b7d042e2dc45c181d503be2cfa0bfc1b502fe2dfc078810b1a0621c44ab89751bc621945bd840f16ee1c4c4b9850707c6434c5bc940b0406068454b8b8283ab06d4bd1810a836b042c0788b1703b62df410b8b7103aa06d20bfc0f1021605fc5be821716e207640ea8b17036b2cfc88581b483b3384407841b595e62e0a0bfc3e5021503c60da8b7902fe2df44338b73021603c428c851d0a262dd45bf8b7703422e0c42b87d506fe2dbc42297c50e3207620d0c8671a0e1c7c0ec40f182fe2df42ca81b516f206844338b730216045c50f8a1d1432286c16b80ef2446359458b8b3f16fe215c0c18b830ffe1c7cb4a883506ea247c45989cd0b4e069c1bf894d096e12cc078855308162dd463e8b7b068e2dc443b83ab16ae0d8c852434786b24a44a2b888d033d0b5e0bf8b7d0b2a06d45bc81a110ce205c08582d707522dfc1a3871f25cd0ea616b871902fe2df40da8b79162e0684433810b264621b49a68b3f2196444c70a85b116f64f942c28b830ffe0eac5b8936909624efa16bcb7302fe2df40d082d710da432c870886d269a16cc2d8810b26462cfcbae82b107562e0c843837b16e20f1c6f942d782fe) (ReplayFast.packedGroup 6 0x1c2638480b88e0f1c1c05c4209841202e237ec6fd0171084610880b8853b0a7405c40d181a202e206bc0d701710a3614680b89437286c05c4a23850e0dca510cc2501711c2e38580b8943f02e443197cc93bf27940528be713be287c5f647bf90c61efa50fca1d0366045c2d24a1d81ca2d424efcbef13be27dc5a88b2901721ffc1bf8b9314374b145d291b506b206144e58901076245644fe49df814a2f845da8b0901722fbc8988a51149a019459447bf8f6e00b23d7c5e70f9e06148fe921a8a93444c2ea858d0a9a1ed49d487af0f7e478430f80571012122ca0d89df0a9127864f080b88f7f3a0c3df8df6943308d42cc4a139a2202e24f4c7b513d24ea24f2cbe715c62ca44fb89e516622fbc5718b2914265f2c5a84a1393ca2fb45288a4d142650f45d28359231a019416d8be1142f02e43de8d9a942727945f68b69017244c41b18a51149a51144818065249209245f088b31c16065a4f2c5950bb2218c4f297311aca2d445e18bcf14262a645c94a139c9e47fc5f04a11941a2e92032c1830ffe16141ac924912060d3c03288b31421036e06d80b8854f0a9c05c4a118492067a506d605017127f61c7948c93f30eac86049f7814a2ed20d5c1ab005d27ce87e96dd2da22f845e796e3178527c632089ef90461fda11cc239172127b68d190c893d7081418d434d8db210320dac7d90c8e0d3200dc01b03690a4600d82908b6f006c2db420d803608324f0c01b1875193600d864c8427006c10949df803650e2162c01b05890b8600d82e0854f006c15349db80362fd24d7c01b2e9d26a600d937c934f006c4d742a180360a823edc01b0fb5260600d8cce92e7006c63e479b80361e6a06fc01b01bd256e00d92dc92af006c94448fd80364a12478c01b1bd5235e00d91d89147006c8c5488d803644aa442c01b200121f600d8e0e90f7006c7fe4877803637a2438c01b1b3d0b9e00d82e690df006c6dc486780363c32432c01b1d8d212e00d8e2e908f006c7184845803638a2376c01b0dd920e600d8d5481b3006c06c482780363372391c01b0e45209600d8c709047006c90140b7803602da407c01b157d200e00d93c48fa3006c95547cb80364f423d8c01b23b50fd600d83f48f03006c3d8476980364d023b2c01b20791cfe00d8aaa8e73006cbaf473780364262398c01b20cd1cb600d97728e2b006cb7c471380365c3a359c01b0d651c0600d923087fb006c1fe46f9803629fa36ac01b14f911f600d847c8d2b006c825467d8036546a323c01b17ed191600d86d48c83006c6b8463d80364e3231bc01b10f5115e00d84568c5f006c9e345f7803650722f2c01b2559166600d91d68abf006c4d3455d8036495a298c01b245d137e00d924a896f006c8fc44b1803644da254c01b135110ae00d9138881f006c881440d8036191a017c01b005d10065788c2f062e31021fcc01b28910fce331812c87db006c9a243e582ea05e402b956884070a1c10143df860e0c2c81743dd883e1b0a037c01b0aee15c4037887b228e00ba078c0f106160c1c81343db8cce5b7a1e8c1292a490f166d592c919d50ea6828905d0eb2417a1d3c01b301e4f121d2c2ab02910d1e1d28347074e135426f8c42874f4bdc1d2cb0b074a13742708b06874b2c2c582837d89ea30f21a3cc4713b613ac61f4233803608cc4d342a58e0202e20bec0a502fa28aa14fd0fd240a48fa0beca2106fe295c14f82a502fa00ac00c802700422974508880b068e539400d802b003200841d59066868f442c4fd429f83ea07dc14f432fac1a02e216bd46301710a961d9923a82fb02940be8a2a853f06b4665417d949228845808a2103e207dc431901921421ed40be4217a31e02e20f2c29f0171071ebba80b8833b248445b891f238245349599377250504b62d89494813b006c0fa942a80fb16142e485f912de24944b191c111fe14ac0c283590f9e0e3c8da96fb25be0f2441b924d100643e2016c01b0c3e2fec2ec85952ea900a65a88b2917de442c1c88ba514ee058c91a40238b12060c1c683592d2e067a00dc0a5013a01f401184fd0c8a006c0168028804701f40ce8a4b004628bc51d96f1025a294c04e8a5f09d201f400d83df005a19141ee9365161e28cc265871913b2284c072d759017100a658780e4804728bc0ce812d038e21cc317863d0e1a292cb70809d00fa0f6c00d802d0052008c5298a3b14be296c27486e325da1ffc84990d30a060b245198a170b0e17d41f18bfd12ca53a451389bb23f633b20e3c86f01390676546809c825b32fc04ec09d1496277c0ce832f00fa488c282886d146628ec2739834813b06744fe80a505ae02744f681c7108e278204ec0a5145e0b5c05285f30036008c0ce832f013a27f40e3812d108e0794adb8a68825b27f42c4821705ae57e40e3896f1156067419780a5108e01f41ef83dd2b7603ac2f9801b004602741ed81e514d2020c27882a5245a04b47348a6b0efa11cc73742d7842e029416b85cd033a0cbc4fe807d07be0f7455b89f9155a020c278950b12c625bc8a688ab068e56ec0759467108e29d4a1383c52d190d1e05282d713f206741978ab713fa17cc00d8023013a0d1cadb42d7833a01f44088e3e842f067403e821705ae27e4b8489f685af085c2f9819d05ae006c011832f013a27f403e83db06fa4ea4b8488611582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eac2fa896312ce251c8e0893706522e649848b1d19fe2d7207bc1030182088c01480d328d606cc23480f70ffe036c43287cb106a272c4e88937124a225436b84fd0a1e2f5c5e08b270b3e33fc63546d782961b5c84380992c792256069946b02061f2c0608223005207c42668a11112a2e8c1bf9291172208145b34895899a040c06c83b7247a08ca3e5c38f0f9521961118029018203dc3ff810303e211a443284cd09de137450893a52d16258c8e093ab106a0e2c91e9255173d21960f880d3044600a406080f710ca1ffc0818117036611a406d86d711b64cf4b768963238220d41e18ea129923c8402f80a9112a032a46dc1472f451b5e08b81b321c23cb478290870296257c58188db0dae436a432c5cd0ffe040c28780d901b6421c0a582c901322c545ad858917f903de0698223005203040818117036611a406d8865051603da432c2c916da08141bf8b968daf2a3c193904c842717342fa968b163e57e410993b08183088c01480d328d602944328be917e22edc36b85b30bb62f8c47780c1174e43f43e7838f2b7123be38c871f12111b5e069946b0446029436b88cd89fa3c4a36bc2870dad03de77a90951e42032c0548893113e03dc07984a700c61d2c345903e9107195460f46d7835a17c408183b11b420b0c64a85710dad21962ef80d30e16036c30f8aab0b824adcbfc8d790a9a45ba069c0a501a50fb65e3871f1779034e11183ed01a60144400c70b06491f2e92a8ba2846708cc5eb84d9178108ce27784dd1779034e11183ed01a6143c2ef81f10be21c2c06d83ff14de20b42dd845f0ed208cc51043ed81de21ca069c3ed03e217c42ef870b01b6034c251849f256e16ec22f84610ed220acabc87eb0abe1a346a187cb028e04f437947e3872e17f2069c5df0f6e20ac909812d256e04e40a280d30ea31da40e5463d97460d6459345b78ac614cc4f843ed957e088c8b7961910e607c43b483ed0b6e4ae43da85db0e16036c31e882d0f8646822dbc7b52572176c33881f1091618f48d087c30c4e16dc3fb463d803e0814a5a43ed83e245bc111961910e61ed4b4992b90bb614bc33885f110ca00bc10d81a902b223bc1f689f08a7b1d44487875d13fd0fb6319845f0c79088e0f885f10a2a040c3818a8d160a2c0406d8a110ce2052c29e83ed119a023404c826f0ed214d4441916f0fc6176c36b822313d514f6081851501b6052c5468671142207c42f88801251e45bc05087690bb601b429e845f13d7208c44748018e06036c151828d0206145406d8a8d07e2200438182a314222c140f882b111f90fb628a81f1003a00940698f4f07da052c2ed89ea943b1af43c24a1180a2012c0a549eb813245ba4efc6a92b3921ee3ec859110f526d64e5890113f920de039802e8c4f1f4c3eb807d8bca103c4154029814a00a200dc7d9003500a65da8bef14222e943e7883715c627ac4ef89e5143a1edc59483590b1200a43138be1033643f403e8b6917861b044da4a1d97de1f3c41b8ae313d627945f6976b165128465f7883715c627ac4ef89e50be64b14508887314370eac7924a1197de20dc57189eb13be27ce3ec87b700370b9418f831d00aa006a4f5c38f07222e948f98b5093bf2cc45f7883713ca2ccc5c989df174a27ac5a88b29053e4dc453b49eb906e47cc57149df90162ca48858ab716a120de41b8b33142220de4ef8bef106e2e944f58a1b13e6407c1e44a1b87160e448de8b5093d720dc5d289df17de17cc08b89eb072231845a849eb8be627aa4f9c91f124647048f389f317e62fb24f5c11716620eac07281e31f7d20de4ef8bef106e2e4c1bf8bed13e6258c9248a1c906f2fbc4ef82f916520e3c3e7976b17da27cc4b1896712de23fc8e088b7124a0e7441b49df97de2f9c4ef89eb17da1ffc59f8b57174a0dfc1c793ab1726272c4e789d1247222dc46289251652058c0cb83c91436061408f8e0696af2f9c4ef89eb141a2cc259fca1116672e4c1af8b28942328441ac8b2893d7293c2a4c8630a9102e64f580b8874f0e9c05c44ad895a02e21ffc3ff0171193632680b88fc71f8c05c4213842602e237fc6ff01710b1616280b885c30b8405c4b1799d202e2585d011017126be4d780b88a7b14f405c4b09a41202e257dcafb01712c1e9db80b8960b4ebc05c42a1854202e24c0c98101711e6e3cd80b8900b201405c48d791ae02e2580d1cd0171228e45180b8911b223405c46fb8df602e2568cd9d01712b1ea3c80b89583426c05c4abf9bfa02e243bc877017121c643880b890df21bc05c4ab79b7e02e2376c6ed01712ad66be80b8956335ec05c46b58d6a02e2556d7a701712aaea4380b885170a2c05c47238e4602e254bd5af01712a56a9980b89003200405c4803900602e2546d74501712a0695080b894ff4fb405c4a7daf9a02e239cc739017129eeab880b894eb5afc05c4a6da96202e2535d447017129a6b2880b892b3256405c4a65ac5202e251fca3f0171297eaea80b894b729ec05c467d8cfa02e2529cd750171292e6cd80b89477304c05c4a33996e02e2517d1250171289e89380b8881f103c05c46f78dee02e237ac6f501710a6e14d80b8840f081c05c420f841e02e214ac29501710a6614c80b881bb037405c4297852e02e2147c28f0171035606a80b8840b081405c46f18de202e2381c7030171) (q (ReplayFast.packedGroup 6 0x28e606186dd06490ede1db8b9324b62e5c8f98ad3059a2c6492a80eb2a324c245c68b5909c24c34ae943b7876e57dc5cb43b7876e28e45c88a9f244621b40f78b89022e2c64051910f01063ae41e18ea09473063c1df85f31b4128d62e59766924349549e19194922f2f7c2a68be89067060c1c883c9122e247c49085a9238222dcbe988328ac3061c2b045b7911a16da4fcd799036927be44689ee805b218c016429183ea0a424f4c0251b2118e631c8b7e93af1ab46db43d18eb20f420c8c19113f124f607f94a09273133c53841d58b0a075246bc3ab23a9230e09b980691730114b0348b583e62dca1a6c1f50699228e647817c911b33d40be484baaca05f21bbc3ab247612c41bb904105e61032412c1f70f2e1032403c17d11451f4611e8a908f371c1c3cd47c184de498a3d7ca0d11ad179e91d888c8bc7489c61145a38aea212a23bc4d912790f663e093db27f6080a1e6c3e3127e2544bc38cb881472a7c0f7886d2446165440383cd164227ec1ec8b2b014611dc2d140a3814611de1d39318879b2a7c0f7886d24461ebc23b80a32d4a178c04184e71ab63a848438ba1079a5eea051c1171702028c75045e383de045c43683bf2d4a2e6c7db838f03ba0ec483b447783de2a7c40387af0b465a942ca886d074e11da2d1c2c716be2d8c5c085a316c911de0f787af100e0efc06985e3010611dc5cf85a31741178e0f7811716160b1c54f886d16be491c5e287d1054a209223bc185071e1ebc0f7886d0b16178c92088b3116a22e44a391c1128224e42f393e108ed1ebe0f788070b2a2a7c436922317762f2c5e4840b0b1614ac46182c716c25a941d38b9d171605a43d748c39776020c08b8d5b173a4fd40518b6106c63ad2403c1ef022e21b41df89d705be07722f3c4e7216d0b7e282811305bd173e5068b9a87b316542ec87d10f521eccc0785e683df07bc1ec851715b227749118adb10da2b242e78ae513d256d43e88adf0f6e0f8c569817926e9173e0f783d90a2e2b64564858b0a0a2b74205922315b6165443685cf15be14ac1f1930115aa4fd497f8acf06c642ba2e7c1ef15920efc1ec851715b2141456e922310da175494c85cf15aa0b3c98f45cf8b16102c1c79301076237e2298c37f15c90f660f7934d0b5e21b48898adf24462b6c2ca8a9f15b20f641f18add0e76130c2bc8abb215e0f1c83e43d995be2b6c56c9381118507be2ca886d077e488c991851d2536444c9a585b10b66268c4038a9f03de1a94a6141ef83de1ac437e878a83df173c1c887ff07b21e1c38c8835139a25342988d3d03dd14c65e58bd5177e580c9fb43d98b9e34f40f78b2517962f545df96030b160dfc2058e15171e4efc401937b174107be2e793810a6228d40f7806507b1173e5818b4a87b32c8c4618b1e83df2e6c4618b9e80cb16142e78359231a0f640f78064946b2c845a48a35147201945ce48c387c62c02403ca5717b6201c65e86bb23521e2489a86cd1922208c5bb87f1050e0f6c5fe480797a24e045e2961f16011cce461968c8c4b1ccc31247d18b2a478430f926b100e1f422f3c7d10bca20a22f1c0830b1606141ac819f1166374c51f45a3896a046c95f45a181d62fba2b0c5610b4616848e345618bce1f3c2b09052874f1af42f193f30f5a50641d387148b9f48042d19300854f200c153447797c6173c91184cd0a0a145c5ed8bc52c3e116c9af9637023211da5fec5b119a52fde1909261155d2fd614382c097df141416fc73b05bd2e0e0ce83c896eb03745ba4b81822e4c2a5bfc6350c52309a5bec079005d2dee6028c1d02f20564a5e4b7996d60dfc5ae40d987565e644fc80d906e52dbe3428dc6813b019c04e486590ca2dbc76881291e1d2dbe091973c823b24c47d68f15023e39aa07bc0f7000e2dbc08e4b778b32305a08ec11d1c8d2dd61038202921f3eb47d8846b1f55178604285e0908f03dc140811d108e391a354ce4902463a4a07bc0f7121d189620b86a9274108fe72e8e61047e396a16fc4c9098e159c9e542dd8e16127a007d169135a0b7416f800f0c4a0a125b9c0af00e200ba5b8c63706f52dbe4238c65000d2d5e6248c4b0b8d2cfe6d88db30b8d2cce69f855e908f319471b434d8cfe0d3236bce030dae0fd44234b0585ca02e2581cb47169248749c08b01899e434255fd06b0e9e41ba552c7d51e55028620f80a0951b54c49704a6f896e2132508d07d0846421a4ffc4231d5527c61298e988a87150c0bd495f97962b7c27584d518890e8609280c482432ee45db8bad17660e845d7411d8246047471d40f7824203da487ced502563b4a131cc4f21d90976606826304ba401a484d2fb240a0752406c2bb101923be3cb970491b719fc34282be84c7098c60648958e762a92432cfad1dca046c78a47cb8dfa408440142a1abca0a8238ec4e909ba2f2236bc7ab23d9167e3f095e50f623eea194c6290e39088e5348b8483f743f45c74037806e07ea07bcc651daa046477940d985e200ba069d37f163a2e1c1aa8b988183030438c81030762289a060c2230052034ca3580a501ee2ecc06084ef09ba2eac90a8bae8183030405280d328d603dc5d98bb901b22e643e79389139e479c1e78b1c81b3034ca358223014a00a407b8bb3177203042e6832921c207c406c930917562d748d8869721b50ca627e850f175e) (ReplayFast.packedGroup 6 0x34141848de494370c2c1888cf0875b16fc2de85330a6a0de41bd83ad05ed283eb078bb0931b1dd43538d32843b0294028856d0ac6087422986c12e35087610e85bd0ada15bc2d685632d8211340a1898d04123ca4aee8c072dde20a4014886303ce34b468a875d1a512636028821b0ade158c52247c18b7616b44c684a303e214cc43880a5141e142c286850f083e15b42b186ab0f82114a4c6c29501c60a6c0528a0f0a1614342878469083e14bc29a856d0ac6079cb1787c11a5a348c66f8c5508a6195401a83eb125e2634441881b1a6a1fa469b47c183ce348c23481f10a5e14d402587c102ee34a466f864f00860fac494916914360a6c96b8f031a5a038c3248cb49437348c23485bb0b5a128c6458297254e038a507c5bb0b5a126c14d849c934f13a427a8ada92ab22540a98159183a0fd249ec15f02ae0c7a491c5d317d11d169998b2c8d2318cc3148744846f08dc34848e184ca283a44ac32110cf30141fa436d86da0dac615480582b200ba3d7c53502ae2fe23a2c59113dd18e66918cdf0a7634d21a3c4cd068e447c470411188320444262462f90363f2a2d2c5710ada14d45be416d82da30b223cc77b04050fd605283bf81de2e1a1dbc4d125c90dd61c783c9123e248c8e091e728ba46d2111c6390961084e2c497f12d1506e61c89249123e5a9a0bfd45312aa11e2077c0ef17225d740b340ef82fe2b4c0b380ef168206e45c2838d2dd25b645c641b990221f84ae796d70e3212ec5c6417f82ce05fc95d8b92834305f4317417f82ce05fcbae8b9082ff059c2f7817f034206e45c58963229a036c0b3881101de2d040be8745050e0ecc192837306f221c40d182f321fe2e120fdc84f100906e60b385ef02fe06844b4899d0e3213a40dc8b8f0b9225944a087d503f6358c5598b9483f7059c0be82c916b21d2414383b3171a24f422d83f9040e2a020dcc16702fe20440be85910f620a1c1d994b3115906860be90fd14ce28d45c78b8917160fd470189a682ff5b6c0b3c0ef16822e5c0d08b9302ce05fc5c484ef14ce27644b1871924925bcc1db8b8482ff03bc0b381a117262e5c5a0817f15a65bac5c684110372258c92496f32fb22e14075871909960eac2e085c303770a1c1bc41b98722512a0bfc16702fe258c0fd81a11726059c0bf8963146a2e2c0be96e304262e520bfc0ef03422e4c5cb8b412de65a54bec80eb252e2e320b3cb1902ce2e440d08b93172e03bc5a081b922da2e3427f82cd022e16945ca87ff07220efc0bf81dd1bae2e2a0dcc223170a059c5cb85a5172a1ffc5c881a1172603bc5a0839115a62c640c181b9171a1c7c41a8375139e068c1d58287118a41040dd80eb192906e628c81a117262e5c0778b4125d22d6416481b88447088c5c58b970b4a2e549d589d1124a27344ce87cf02ce1ffc5c881a1172603bc5a0839126d24a440758b590f5e2b4c8b682cd1b1a44845c647af8d8214649748099171a46b4bcd422382ce2e5c2d28b95172203bc5a0817d2402068c4338b8f00ca2c620b3c16701de0efc5c8859503422e4c5cb8b4115a645b45c6822303ba57f206cc28701b1088e0778b4102ce2b4c5cb85a5172a06845c982cd07222e2c11187191bdd088e5c48ad3163206845c984f3059a03bc5a08b9707223d9c0418b85076e30d20b3cb89172206845c980ef16822e5c0b387190e3e2e3408385070992102458c858b0ac2088a0b3cb8916322e5c2d28b950ffe03bc5a08391106a273c46289cd133a272c45b89c912822e440d08b9302fa060c1ba968d034616742d380eb0f5e2e2c06d8895171a13640b348958bae165489f8d970af615b438488448f5f162c37184e50ece1d8c23a83c7084e067a2d2cb9103422e4c5cb80ef168205f42ec85a5171a45b4569859512ea218c9a58d652e6204fc5c58b892e5a1ebc5c245a59722225407783bf0b4923361d5958c912b2e442abc507269506865cb81a116311376afc8bf30aae4d3a1cec0eb0e3229a20d0c0ef16820e440d08b911ace5a6488589cf170a20d438c839d10c22e54b4589632de60ede0758a68873b03bc5a081a11722442c5c283bf0722286a0d0c0ef077e21b494c80a281df0e745c8817d01de2e4c26e8aa3171e2c641db8b8523ca06845cb44dd873a2e445ca8b1901de2e4c1db8b852d16258c8f291c127562e5a1cec39d01de4c8c5c9439d95a62ab45cb80ef17260edc5c281ad07622adc07282870ffa2e5444a93b5189a46d45c68017139e479cb888b91153e488c99880a281df0edc5c283bf1632034c0778b910b1213742fe896f124a0e7456981e7059a0f241c781cf172d0e760778b91119a2e2c2e58b19076e2e142c484dd0bfa25bc4928967116e258c47f8aad172e1f3c1c7839d2385233658c80ef17220edc5c2858909ba17f44b191c1119a2e3442b8a9091ef036c0a548578f9e45e226ec4e909ea13bc26e8b8b14e22b4a077c8f7099a2c641db8b851576215c569914b01de2e342698b8a90af0b3442b4abb8b2a1334bc8940103ae2e2c2768ad291ef2aec5c6914b15a60b341db8b19170a23dc56e8b8909fe215e42b934b172e0e6c5ca48f7859a2c645c28b0109fe2e246ad88f7172e0e2cbe34b01877e034c85b4add859a356c42b8b9695772c641db8b852f962b4c2ac8a91955a2e5a1dac3b5292529c65c492331719))) (q (ReplayFast.packedGroup 6 0x28c5f28b2d1d1e2d52548c5510abd29c62c89274948b3fd47f7875d1f6d286e1d881cc87272ee45cc83931689107620e857e8c8b198432249db93b6095463a49dba0da0964806498d862659724b8d3db258e45ba34fc5db0d3d25b66088aae92bf1624903492d88ca00ba374cead264e39ea2cec5910fed12fe25f86e88b375ae42ce859a92572d1c56c8bbb046606b46b546558caa11cc37384bfa2ca032a20ec073087212fc20e48d391a64682485cb4f09d22d2247ec7d90695234e360916e916307bc573483782c223f441b895687331ffc371839886ab0d545d740bf82fa00bca8b87d9032102f605e80be91072aac38592b6805b17642ca8551005a1ea44f047c58f8a409c18190148f8b0c3c17f909c8f8307c40fa81e48eb709a465246fb976a2eb42698bae8db320440528ab72eba0782359cb4b09c22d4231cc9db2aee00ba2d2c205064215be0a9962f158d158e2e08ab688ef2e045648ad9010e4912238c9db21e911ae69283ff86360fd21b0c7d904390d561bf8bda866b16bcc084319876252ca141c31d07e908762ca87f8832b1764603416f8db21b340f240e785620792071c0a515ad02de0c1858b0f9e0d5492691dc811315f405b407986c211da01dc03b011201e42df915f0b7a0dec2b7803b0112038c2228aeb2341038e01d80790a5e4f6c0f8853310e2122c2b685630d56115203cc0890076029402c852f27b616fc2de85bb0a6a16b4071848d01b6039ca88807902ee079c6938cdf18aa345468d812b032a097c5654079807614bc073951101c60a549ed81f10a6a26bc06d80a500b219c496385bf0a6a15c40ee8079116a1a1459b81d280f316fc2de856d0ae201e40e4837881cf00ec071852f27b607c429a89af01b6123405284690b7a3fec781806b01ce2adc0ee40e78b7e16f42dd85ad1a4e343465a8d151a5a346c1238d2a81c700ec29793db0b7616b4bfc84710942110428580a501c502260448817007614bc33885330ade08143e28eba81c7079c297803b27b615b42b184550a1a122c02c853502ee345468d8c551a52337c69681950eba2ca2044c52f00764f6c0f885bb0a6616b42b1816f011210fc05287e90d56500443883ff043902260b7803b0a5e4f6c0f885bb0a6a158c14180890e16234c4d783350f6e570a044c16f007619c4299852f0f8a0be42b68563050611549ed81f10a6a02246018a7125ae038c07385a517d9039e23580e71c3502260b7803b0a5e16fc9ed8283255216f42dd85ad01121282141c16f0a5e00ec9ed86710a661104287850b06321f14052820505050c66297803b27b6142c28784410c720c6405281e71a3631546948cdf04ca40e231cc52f00764f6c220848d03e246841458b328b4b324437d446b88d61d743b08e0c88d736bc3ad8db48507079c62a8b6b15ca0204595421d83ce34da0b7c03b0b7e16f4794816f06f214bc01d93db03e214cc10e86ab10e1087601d816f0a5e4f6ca8880590ce207c423880d50d5634cc15d82b70b4905be14a829708e1039e1c38d21121500ee01d80551d1100ee10e816f062a16fc2de803b01130a5c1bd403b811208740b7831505f21f0420f80a5040a0a0c07180e71b4a33ac6d58da31b6a324c01d847312da2d845d6892d06c622c40b54283843a05bc18a85bf0b7a09f41bd4089843a05bc18a85bf0b7a0dec141821d011205bc33780e7192e321c2358297194d11ae64d8043043a107c299856d0ac619541028639089a327c1a6846b19520fac49597388c7302941e38449194609845ae4283843a02242df85bd0b7616b414180e7192e321c5ab825f078e06540528205165d0f163bd94fa850716f42df821d2a8605be1418dbd043a08140528d0502de32046f2825f032a0f1c597416f850638140b780e701c636f414d8e2b0caa3414021841f03e23c0c66d864911ca45a48b088ed07d611ac70984491c461d746f2830584c225c2141c16f05060f142de852f0b5a0a6c41583051b690a0e0b780e701c6014410e87c103e216f42b685ad0ac60a0c052829b040a08444158dff0ca6206c359863912be44244c291690c9233347818883089d257e3a6955912be0b2c60748838a6a15b42b18f03116a114c6378d69131a286a141c65902de039c0718051043a1f040f885bd0b5a029414d820504221acc41582830a76206c3648639148a3c0c659864911d6263c44186e508d61d7467c844919f5291629a856d0ac6114c2278c51131a257c08f8cb3116a339450dc2491832303a4afcae915fa0b2458846398a6a15b42b18a71089e051431c40e78f82039a359c16f043a1f040f885bb0a5e14d4052829b052a08141088a451e0629c456f8a1b275a1acc2248f288d6716f42dd85330a5e15b42d68563089a1acc36d87730c1e257c70b4a71811e19f2522c52f0ada158c229844f131a283a50dca1b058e0b2c6184a1b98160b3460a430590362f8a0b7c21d083e05bc1e28a1b011232b20b7c52f176205bc04483c7192d05be2978bb105f2324c6de8ceb1b562a4c01d8929125a26b4458830502de368c1728da506b22e8250dc3c50112321c29d8c9a843b286cb60804b043a07c429a856f0ac6291433795dd25861fe4acc8821005e0a341514a4594365b047944a1b814a158c2b684530cca07c429985ad143657743f486ab13c1286e7ea83bf1436) (q (ReplayFast.packedGroup 6 0x4da42d08b6282ff0294bae8b6d16ba2d6c200817f288a2c52200c0a52eba2db45b58b5d167a1c545ad93ab139622dc3cf8401229614e23cfc0a516ba2d5c54f8b5f162a0614c1b4715aeba4b14bed84010a9721b40ec417f814a2d745b684010a72452c59e8b6b020e05fc88e85c10b860dfc1e380ef050e0dec50682db231a2d6a0bfc4010a721c5408385070fea100406b80c316d214e438a8b6116be13945b586e3020e141c2f5828714be152c536817f16ca17542c693311bee38943de962c82ff139437183e3282a05fc793905920520c3c3cf8c848a972d7c5b0854b150e4f745b247f5850e052c1928a6b151e19aca8982c08e2b041c28385d7242a036ca08845d233623da29cc0a508022dac5b687ff16d22d7450a8b630a72144c2eb88a1162a075c59e837f01de28345ad919d00ca2d7c4b98b648a7302945ae8b690e2a2d8c2008b6b16da1ffc5b085d30dc6341c269845b15120f1c5b288b3127e26e4be58475103a2cf429c853b25062c5238ac0a516da2dac3ff8b5d162a0d3c2f0c5e116b5100620086a196d602945ae8a0d0bf30dfc5ac45e18d42153e50680ee880302945b48b5d261e2dac5b687ff16b60d3c58a43a39f6a4e8c79942d7808e012c10142a5814a2eaa11bc0a5175e13845da421d883608da10ac2a503b221b41fa817d050e0a740f287790dfa1dbc378821d19a25344023863714d20b0416183b118f60b5c10a895505fe08ac20042ff904a10aa16bc17d18ae1004617951718a610aa10ec0a5050e07940ec876f0ef20a7443683f52a2a087453482c307620784200421d814a0764436821d026e079a10ec1d910c20fd48a486a0842b1df43b78cd9029e053410a8cd10cf907660ec821d054b1c0c536421d83b229ac10e86a505fe07641fa817d05ae0a9435042d785ae087435281d907ea05f4152854f07460dfc5e8454f87ea1aec60543a383b2087416b86bb05fe0e8c6c18cc4874705f40ec821d0d4a0a9495d83f5022e0e8c28e932322262a4a1d1c17d03b2087435282a507ea0dfc5368be90ef6138cb8342d7814a2eb410e82ff03b229b405286bb17562d7458e80870eda1dec16b85e105022b5c27184cf17662ebc99189a285af2fbc023935a854b0a9416b828f104d08760be854f10ee0874052854f054a0fd40ec8287053a030c38186fd0de21b7495d871506fe2f445f88be90b962cac1d185890f1217e4266896312ca47044a093ff08f646d42d3845b174e39f45ed8b530a125ca238ac0a525762ee42a782a5176e1ffc0be88770dba0fd458e887f2ffa2ec2350c0a516f1153e0ec8a6c85ff076453686bd047a07641fa817d0e9a0a9437886fd050e088c14e83a30d420bfc186854f20ca30a47ab46a1a066401481a86cb0cee43c447288f90d421a6c20f864f1ea240aa2a7c0a507ea0c34187854f253207847fb8fef00063e8a2a7c17920325b7c7bc43a383b20fd40be8735192236140bc9019104a2e4c5c840038ca2469c4bd897d22d2232c65080032651076638a81d9074605e4052820907ea05f411181e11e820c247e641d983b205f42c887f50d7a1ac43528ab523420804147854f0f5610323fac1d90f06361493987f28e2b16540ec817d07461af410487830e2a1cd439787d30fe2209411180a5172a4a6a1d1c1d9050e2ac455a87f283b305f443b86f10dfa07642ca83f52486603c3fc87f5104a08041d14a9383de2a4c5f841d98dfa0a6c14b8bf32b420154025803123420fd460780a518260a9438183f5180a1dec3b881d903c2079c09f93d283b3304c1fa853103b2510c6054531814a14c456b4c13814a045c0f393e2981f39641848eb4980b5a446028f051e021094605c0a51756301e1bf8bc4980b301482d8c3720b93016055898711d2226cb8180c91ed211b47b74bf3814a1af40be874d044607847f78fa31f6e3bbc4c3916911da0c147e64bef853252ac1604bbb84e62e5e15681e4972b0a1c5fe4b93861e0c347bc4b91a06e0c447a6422387620a1c1118ab6971f0da495483db03c922fe1c888bf079125b64b68320846708cc5e18bd909ae2f9a5c6c18324812e2e26592f2971318acba547d78fe61fe43eb8598970f06b41d88378970b0a7424881e49703105c9ac4b7f96fe3d1c180901496ff0c347ad4b7d8e1607925bbc30d061240725b9d2a317612bde1958af696af07bc5b648b1814a5d7445843498c8e0d22458c8b115ad018e05480632fd60c9a5a0c2b724792cde20f8d78966705740aa831e95e7198441249b38c1e0514309473f876648ec39f43e995e62b240f38ad715c2392c0e78acd13660fa456a49b3830616244ee8359071a008c4d9807b079221544278ae315ca4c3c1bf820d01dd2cbe1bf83f494e3307414146e9809229c212ec25d0dd12c667578ea908e638f21d0c4ed09d62f9a019c0ab00660e82588cbf92cc12c0e9ec8ce296031da486b43518d92098433c835121e12bf62a381788e4f3b1425593730e4d1926641864886a323948b488d911da45ac1a882d095d71d7c7db4ae995d2439c8728753211d098e01e8262921317242c089088183078406081e695d343a4849874f0eba425256ec8630e16187a56dc6350c5a2b4e2f28a2095971664174831c95774dec20646318c6218fc38687c09567525cb8683c8805b218c1b09429005919ce35c86729527) (ReplayFast.packedGroup 6 0xa493283b3005100462828b2913ee2fb408b8233179e174c5288a4d030617a45f680292eba2f9ca4d858912c6453459882f90bfa06dcb4681a3034a069c3958ba504260d640118539006a017c0b280108bfb00a4408838b071a290446b8ba480b7016c0cd42338466167ebae8028846727dc119850596a22ab40144233846600a42f78a4f0a0a1b5c5f0450597ce08cc87e896312ce453445b8505174a00a4527859f07ea48fc594459f875e46e4395931500ea20e2282c02905bf204487f81a3076606ea119c233174a2f9c4fb8029155a2d4416f8be116520a7c92c83f485bf293c0148a850b3d08ce4fb802905be5aa45f38029155a2d440cd858717b208cc2fe8963229a251c87f85a723210b7e38c96db005100ce9288032821b24e42e989b281c30a1c07082df03c9038607082df0649038691185050bfe16bc0289347021a0382060c2b30545029605280c0872702941c946fb814a1bea1aac0a506a9248605289208243029409040d3814a034a52fc0a526d528c6052922a8ff702943fd496b814a25aa516c0a51b410e0e0528382945702945614a29814a4a6250bc0a52c4d0cc6052833083c702940f14a15814a28aa0eec0a503b9284e0528bae93cb02945d949b5814a2e624d9c0a5175926a60528b1c934f02945db49a3814a2ee2439c0a514591c860528a288c2f02944394615814a2d122ffc5052699038608380e085bf029428286170ef21db430a82df0bfe16bc78c957503b90b7e05285050c2e1de4307856705be4fa4390461790da4f3230ac6170c2a159c664497983e607c413acdd504ea05fa4b9c2ed16e124e63ff8e01271124ae0ab962e91ef0ab413847f58f82125c10b47e38b2e57023efc7350d4a1e1201dc52f007645ba1edd2fd07b61e7e3cf8f8906223cc23cfc30f061a3cfa2d0c8610b411e4601786370cfa5a7a3a7c9392f921d3c6cc43bf814a3f343c88f8b060e0efa3c8c79106120fd23c8c0a502fa3d042d583cb00aa00bc0ac8fbd05f60efa394c59925c11c56228819a8df316bc2e088288ddf3fbc7f484231fbd1b560ae815508d51a86a298311197117e6963819a8bc30aac14e45a989e612be22e83eda806066a1cbc5d711410dd64f1817e86671f7c1d995e515a10a96b1c872884b70a8c14e866b0e19066e052819b054a2f1cbae881107662adc257419b87da096c4ba80a5054a066c5e18bc10b520efc1f6880b04b62c7c1cb835f0bc22d1c8ca8b9b0f9e0e3c1ba8333059a13a449545e1854a0d7c5e083ed07220a7c53b9293177d16a61f68b1f0b522d1c2f08bc1221627cc5cd45e187da096c4ba45a981ca0fb658f8bc5054a17845cd93ab13a224941c785a907da2f0c1dd837f25220b6c0778a1702fd17861528bc50a9f0dfc2a745a9963e0a945e2825b0b522d1c8ca8b9b0bbb0eec16d85cf8762288a2d4c2a5177e2f141bf80ef00ca173a1f6c2a50336096c436920c874f17548a0425b854a096c1f681d715b203945e28c0b0ffe03bc1528b1f0b2a4b145cd834f059a0b1c5e1817f10da0e9a1f6c0a5054a2d1c58f825b03ba045c0f78bc314620fb45cd835920a6240ca2288b7043e0b240bf8557077e302c0ea8549177d155e1028c99158d0fb6152811703de2f0c2ab854f054a045c0f78bc3105e302c1af934b2faa141c1f64557814a0a9451882c902fe50f4016855684b70a945e0825b17361f3c1c781e1163e5dac0728bc483c302940f0425b814a0784152819b2a32096a1dec3bd1481168619b81d88b3b1af41e9c20504f5066e0cd8bc1178a0f4c42a8bc70b3a02942d092c503c2593a2d0c0a5077e066c60343d383b2392c0cd8bc517822f1c1e98bbf1c1216761cb971717350f4e5e0819b178a2f1c2c095f912c647049d585ce83372f045188aa310c22efc1e987b70f2238744bc943b163e05fc3778b9b1046066c36a8bc687a721840ec43bba7560d640c289b484b7063c5de8bc317820f4c4b1825b178e0eec0d689a526dd0f4e5e082330fc5096e12d83d28aaf302c1df41e7814a079a0e8c391105e4f0401481d114ce5b5427a89a72dc62b620e8c0a50a9a058c4b18967249222dc2ab85a1077e298c58d880b0a9a4ea402b87b50bba1f64530859d03a21ab44d445a1905e4f04014854d2752015c3da85dd0b22202c88b86dd0b421f642ce81d10d5a1be22d0c969133a258c92491c107222b5458d82cd18b64cd4ab1455783ea05f40ed8a2488ef0294880417f962a029423b855716da05fc2d080e5167a078462c8391075628345ac835f1f7d16860bf8b670b1211dc2ab8b6d16d657e44b191c1275617822abc4770aae1f84b6288bb11ae17e45b5455788ee05fc5b38b5b155a2cf458a838d10220ecc143926506f260ac5b54539830e16241ac8d1288ef02945ae44018b1a17544d98a1282ff02942008b6124462da40bf8b5d0b2a218c9a589751aca446498792d308ee3a82200c17f10c61004bae8b6c8a23045c05285108803029420081170a2205fa200c17f0802155c5674401814a20bc0bf85d916ba17cc5b1840116ae2b3c4f297310e3e2c545af96011b9e253c4a68b5b118e2734bed8b3d07224acc2d4883488032d8c052817f10162d7451f8ab716d245b459e417f8d4202942008b6b2eba2db43ff8b5d16b64eac0c389cd139e2534462817f16ae21b454f8b5f2736)))) (q (q (ReplayFast.packedGroup 6 0xa7401b80df092205140a185192f2610040cd93fb0071037e14e80db0022005c14e81e52f26037c0a0804081bf079400b9793006e004413a8755056e1654a59860e806f005c14e81e501b60344bc9803725b2238201bc1e5002e0a7406d870d0cd25e4c06f8143006e140c0cd8039a88639d201bc29d01b6005c0f297930e1a19a47b8803701be050c09c874b1e363edc7fb8e751fde00e47ef40df802201067db8fe90ec23fba01bc1e5002e0a7406d9793002200dc3aa87490f2100de14e80db03ca005c38686672f26050c09c80370e9235bc28f40378cd24f9497585c11715005e0b78017006e0ecc16140378c5618cc31f8017053a037c06b80d101fe0ecc162401781be05bc31f829d002e00dcad5867c806f037c18d8011006e005c0f286d102de18ec31f86330c560a740bf804102ce1b0c9b28871081e19f438e861719a20a0484382552061059e0b7863b0c7e18cc0f28755081e185a020c04101be005c0b7863f053a19f466888e080830c6c01b80170672037c0b7863b0c7e18cc315829d03ca1b0c2ca88710cfa035c668841529ea454c3f49112806f0794378863b0c7e18cc1a380df02de0a7409c82c10286051400b863f0cfa08a40bf80370a320bda01bc17f0c2e57ba00bc0df03ca18ec31f8633053a007c00b8535081e1bc40088637006e465c43885eb0bda185c38e8e19028a34e201bc1e50d9e007c00b863f0c6e0de45b882eb053a18cc31d840f0de20ce406f8a4b0da205bc3628167028a050c09c82c1047608f41d480410baa18045c78fa321e2239401b915b1d0226ac767403791ca456c7c583db006d010614e81e50932185c28f841f1e363edc7c58fa31cea3d040208cf68753045c25387110c2e3c6c7fb8fa3243239d20b3c0df03ca1b440b79349053a079431f801f002e1b3c5b884990c6e0de417586330c76103c37880df00220ce408b8a4b02de1f44160823b047a129430b871d1b4e0ea484390e12ad6059c47147d1853a079424c86cf003e005c31f863706f22dc417586330c76103c37880df00220ce409b84a50c2e1e4638e8fe8894b17545c7886686730794367863f053a013c19c801f02b22dc219cc63f02de0a7402780df06720ecc4214347881e079219cc1e50c7618fc319840f02de0a74027863f01be2c3c1608a4b03ca1b44319879119a201dc03a822902fe0ce42f588e10fa21f9c4478176867305bc14e804f0c7e037c58782c103ca1b4418d8791045205fc52586330c2e1f4218dc6f103c90bde5c4825c81bf07943678b87053a0d1c62b81e501be292c0b782f7057e0b0c52688b503ba23842ca81e514c22c1c3f494b30c250bde0ee834702de0bdc14e8a4b03ca29341608cab043e01ec1c580df0de2038c367862b0dba0c6c16d83b30052165452097bf1d860ce42528b5517522cb44d18bd306b24caa252caef094a0b3430a433996962e7c19c8bdc8a8b13b42708bc880073eb47f28fe11f3e000c7c242f783ba079414e8a4b01be0d1c17b863301c615143e8817f04e20ad4a69454581be16542a2829d03ca1b3c06f83471482315c5838177064115163f488e08637079414e8a4b01be0d1c17b8a9d0d9e18fc5b8804f06350bde62b863b0d9e0bdc1fa85eb18ae4bf4a2694e10b2215148124a418bd6175481243478dee079206fc1e50dee079414e86f10c7e18ec31980df0d9e05bc1a38617076629021a3c1e50de21b3c368816f14a235441a38fe9170e078a528c29d149629440f286cf0d8a535415a8a6105f22e1c0f18fdf1f163e8ca6388b894c31b3c31d8f4a94a30a7462b8a4b02de18ec1608a51300e0bdc80c83f494a3079414e816f058229345018a9502fd10e6319862b0d861f6421c4a4b82de0a740f28a4b149a0eac1614a4d8dee5342525d5cd149605bc319862b053a0ddc1d581af057e0b0c45a804f1129292e470817f0fd233124f8c28f03c9238613d817f04bb09744708c0d13e239fa4fbcfe31fca1d4c7d649f3878e3f0a4eecfe915d63fd24b8c09918fe05fa1bac27306e924e6752819a884f41e4213907e92371d24b7e852488a7114c0cd471d8e3a2f342698bd68a1b14340cd4919907a185a458c64b00c24612432cddb2a9d20e688993da8e57053443280e28daf1df430b42af855e0a722ffd4a301c505260a485fe874b0e9415585ffa05a038a2fec56d0a5e300c22645c98ad6191cba345818a36066a0d5c6f3035514e61878ac4872b1c5c4b84221872a246446c916b04421884004891a8a63109c0cd44118406567c14e40918122066a1f4c5470fed07468e4933881df10440cd40e381c6074429c81dd03a203bcbae8ae681df03bc572897503a103be0e888b1036e1ffc1bf80ef15920fa456f87bd141a2b541dd834f05b6292c98743e9941a2b541dd806505b6173c56641d187d2038c57381d115ca2b84564968b12c647049d5853083a3038c0e881b710c216041d881e724d916064ee81d1036e2a8c2c08ade83a30fa40718ae115ce0394566858115be07440bf930f117e0d8c5644581959a0fa40718ae715c217242c0935715aa27cc564829f01dd17a660d819a8b2708440f2453987622b24bae8ae7156e202c5728a2305b60eec298cad5141a14c407745058b26066a23ed72f033508ce26684e507d9084e147828d08f906de0088ae282cb0acc14e40118022) (q (ReplayFast.packedGroup 6 0x10d40cd45578d7e066a298c6bb0335026604c819a812f025c0cd451f8d5e066a28dc6a703350fde1fb819a87f70fec0cd45198d56066a21dc43b0335112e225819a8a2f1adc0cd4445888a066a224c449033510f621e819a811f023c0cd450b8b1e066a20ac4150335104e209819a89ff165c0cd44e782fa10320f1c36112a650c20d0c4172d910046008884f005100460d0861f0e16293c00881b700522f3cb7e86ed0742078c48d8fe8834300a40d087b707e9068617c81a087cb0a1c1bd4399873200d2178c3ab14460bc4506854d0b221ed41f244a992ea4d2c28381dc859f066cb8c80e28147175405182ce894b15b4adf44998b82118c55d40a3831e1f642ca84ff25a216b42dd88a12806447415c80a288a31b040cd442d83361464071402d805a60740be44298a2e066a213c5a1006910963fe87ff147e00d2200c81b00690fa6285819a87b7204448696d717b10ea63d4817d13c10e3e1c78fb2837b4f6c3da83a900b206f49ce91a0837b4f6c02c867129c6598c1d4917103e20c4c0de882b0c4e1aac3cd41bda2e20ea433881f103790ea69ed91710b1e016433894e303e20ea21ecc2ab01ed0ee685c8abf0ea61d7485d40f781ee052e0a580e287531ed431387f6871f39c40928eea85bf2ddc16f83071e910b7e5bb8f5e853f0b7c14f8a6c86430c7455e832085bf5f8c34e94ff0b1e1c1c16f429fa9fe19c49ed91710b1e0a7c16fc6f50f6a27ba14fd171009a19c4a7193db29fe1ed42c7882b101227ba10fc5fd033616fc2de8dab1b5e108c59f41279cc2244c0938ede843b16ec01d849a8387016431b8b10837f11440cd81bf0386109c74b41c3884610a474a41bf88a2070c0cd41a7837e069a0e1d07f03863a620edc25102fd0756128827902fd070e212907a837b1aac2f241a78382070c254419d83e207d45be4197936613ac4f2418789e2139c5e6412f88a214c2076c0e3026e0a8a051c1c9038a31e200dd5390036076a01ac0f5006a4aec5f8403581ea00d44d380ed17d221b4a6f80a281db269c0978ba7165603b45a9818701c6065c698418781da08745a940ed825e06cc0ce80ed10ea2fa2076c12f174e06745f887cf134e0e340c380f501c2488c0f78a9f17b62f4407695df0336154c0de419da57603d2097c9a7006a593a07ac9a7006a03d4b278ba681eb069c071819d17b62fb40978bf1006a269c1c78857139e27448e088c5124a4a440bf821f16a65ccc07580f517d24d445e8972d03a9087e0d380e3043b00d4bd141d58336146498941a7825e2fc40ce8bdb17da269c0d38ba70ab22caa0d3c19d17b62fb44d3812f17e245b45a98035232904be097819d17b6075407181a7174e1f84bae8be92d8e12ea0d3c9a7071a5ba40d341d5934e2fb4bae8be9155a2d4c0ea8ba7071a03d48a682de83ab269cbae8be9155a2d4c52b83b91022579446b8b2b07ea0a7c5f185910f622564456419dadb206740718bed03aa087c01a8be9043a06cc43a421f97e206740718bed006a269c6a68b530722075430b95ec83ab00d428393510b2a1c5c3088bd10b5e4d940cd961f09ca0f647ec419d97da269c166819d17e2075459580351a9a2d4c10f89a6868f05fc19cc227040a0c6c39c89d71595087e1c883ab06723efa0eacbf1006a075410ed14516a507564d38ba7288a2caa0cec19d034f5d745f441a589fe066a0ced6d917da17cc4d382cd006a185c7db41978ffa2ada097caad16a503d64d3891f12c64a4487e8a3514ce05fc5f18bd115fe066a01acb2b006a2e9c0c289a706b203d45a983b1050e2adc51191510ffa0b6c5f889fd1202402a07ac1b303ba045c0f08035174e269c1c68b2b06b203d41d98bf103de240c82987cf17da5114539821f116e0b240bf855707ea07541808be325065dec0cb8553033601ec97486c126762f6c9dd8bd081eb06cc0f08b2b134e00d45d3835914460b6cbae8a7317e100d659583a9025e2d4c0ee80352eba2fc201ac9a7022e0d1c5f6833914b229541c8821d2d1a4acc07581a5034e0f6cbea883307921c7c02f819d01ea00d443c43db87560b24143958d02fd08764d3839106720eac52b88c1229a22dc48f83c9141a0b241fa828702fe48fca59958d17c603ec43d412f87522cac4d381d724aa06b407180eb067254644d28bdb17e208745f6871f261a13844548999059a1d9c51c812e843b2cac4d39223153e028c5e8819b0b1a175426a80831bc208744a543a983c247cc0f3434783de216c5f8433986c60d7c0bf943d07e90c6e147801685ef09bc53642938fc60fa4a2f42578d7a50641438a65040a08443788c530e59006e00d82931431087645b842d274e065a078cb7f001603c20bdc15902f61fdc970976282f716440bd41bd881606f2108c2110dfa07920b3c1f10cca1a9439640df881a12c44b9403783ca00dc37e8b0b002e076406f81d9053a2c2c00b88230e5a079c3528735043a314c0bf92d504ad037e2ca88f0806f00dc0ec81e50dfa037c00b82f70d7632f439681f3247625e40b3897085ef00dc0ec81e50dfa1c0c06f801703360bdc39681f7146e48ec5fe8167269a29242718fe885ef0a740f28b6f298a1cd40bf8bef1405059e14e81e5026e05040b3977c858b48ec16241678eda0adc13a40df853a050c0f280370a363d443bd819b028a00e201bc01703ca) (ReplayFast.packedGroup 6 0x8660078685047a0364100814919ce0b94028899505da0a5408e81f30cca05b416194b310fa35dc03e801107ba0b2c2168617141508060b6800f01b2199434281f3047a0aac15a963306e6474c519839f067e0bcc6738ab5081a200c00884390596038a0b6c00f01b208f4132816d1e1e0524543829519ce3ec47cd82f9015a32744738911070e003c40d8fb70fd23ed20b6c00f01b2199434281f3047a01c415582b52c660dcca59837705e60b944038e350c6e08048d08219299a5d341d1816c84cb0364007825999562834b6040d9801e07cc11e84271a2e34547bf8fa704b23984655806b04ca079414e80170cbe011c407834101b2034404f844b0f510d06023864704db026c0684265884e08f40078f7f1f4e0964730826d1f5a32ac15582ad1f661cac14c826516720042136c68504da0d02213c00f0d0a0a1c0f2865f03e608f42138509023a005c2068cab0a7a004c57982e9185e0fd229ecf9d04a63df2284c00f050e079432f823d0d0a07cc15a963306e6005c19f8af3081a30bc69783f4884f003c14381e50cbe0a7411e868503e609b43bd801107ba0b2c28184ff01a2035caf787e718720e7c2e48868873f315412f8d1a868311e42244265855a0aa414c800f055609b40238a5b001e1e1c3f48954823b04740a74261874a0a8a127c4270021092e2d0801084171424008400f847a4524125820b1f5e3e9c1328e6100961924035824f150e568476f82f9052e3e6c055800f18c63ecc365828511d2226cb818f3306260d041b9400f9f3602ac0258323151a2654ad98fa51e66003c4499702841708f41059149073e098412f8e6d0096568417c8a871dce0a5c7d0824b0c92195479e831306e60ad41d5853c8cab02acb8180bb11263f448b482b719423fb21cfc23d2292082c543824b03e23f14770839f0096192403582972b421b6c32a87571f921a2c63186cd0b322a3232ac0110caa0b5236dcf9d15ea23b232ace35241a0ad43be814c849719549c88fc504963e3a32acfaf28823e9a324d149047a01ac025809a86830ad429e424fa292082c7d78fa704ca3984025824f1f1a01ac11e834113a6082c7d78fa704ca398411e824f1f1a01ac8a4804b068209540a18edf1f623ecc36380110a2a549c32a8faa86830d04631420ba29208f436d820b04c2092c3ae839f1f1e1e1445682b9056e0ab47888e350c923e72456c01104aa3f240a185150d8e3b84a9386551f811e168a4823d041609841cf804b04961e147c7487b91f21a62105c6db22923f141e3825f048e39b47c9806b009621ec11d809b00963f141e3820b06830adc156837305460d0419f80d101b1082e4e982551fda082c008487b80961a2c4e982551fda00443c2820b827a050c28a8f171dce549c1058fda8f0b01ac04d46db9f8e09847f5453d83e60a6c0a4806b194a012c5b8880b013602840a6850f0a3a3dc212ac53d0f09004e1b983ab056e0ad40f9868519563354009814915e221ec12f82551f065c543328a87085612c42e186db0e5921ee7228e6528a2094c4738e5b12222a1c1c394370fd239d23c2c785002111e610184790cbe0f7243cc0ef0a06113a43ac5310021219e28c860e90b74b0440e48578e0620b2421c44d053e066a23ec3e908f917de28283e90c21130e2fb84c28c87191c3214833ad42109a3f0c45d01e900a601481132ad91f4606d82dc8f63079c08b820500d60dd23d4c43b0afd1e6e4ba814726951e4621687168e2316342ea807b01060fa41f8911323d21fa438a46eda4460042362d1770afe027c21b46c3a7b650145ff46c181de140c26446bf805e191cad246bb81f603fc2ae46b78b3a0042357c51d0e291aae28e80108d4f1cec008469d81b6038a33ec70300211916008836926a5190e20a857e8c7f4aec008462b95660f242aa89c48c1f104c226459f8d2611322c0c14b01c6040c0f043db89fa041c0a541cf88a206de27f80ef033500a608992f4802306dc2cf8011005207740e740f581de1312008c0290022167c5f38b5101ea06dc3ea85cd07b5045e08b97de813f045c04f4523822e148a290c1170a4114a608b852888ab045c22a409b822e026a292c1170a49045608b811483cf045c7a241dd822e079a0a8c11703b9038e0a880e2829b0534071414f829e038a287c50f01c5140e28180e2812b0254071451d8b02038a04cc09901c5023e04780e281b7036c07145158a2a038a289c51301c513f627e80e28a13142407145078a0e038a09cc13901c504fe09f80e2828b05140714137826e038a1b4c51d01c504f609e80e2828f051c07141438286038a049c09301c5041e08380e28207040c07141d783ae038a046c08d01c503fe07f80e2820304040714105820a038a07cc0f901c5034606880e281af035c07141418282038a07ec0fd01c503ee07d80e2827704ec07140378b4200da109c369042518062b98dde879b174c1e645fd8c862b2a2cbc2f916f5018e08d8062876f172c1db43f9a4760fe2148c291170d163e01589e8843b16b410e45598d7a4faa2a4c7950c89149e2e58922883f2a8c2a4409f883e027a22ac41f0a4d101620f8404833711540cd444d889a066a227c44f033513de27b819a8a0314040cd443f887e066a220c44103350fc61f8819a8a1f143c0cd45038a06066a04ac095033510de21b819a886b))) (q (ReplayFast.packedGroup 6 0x5fa006c01302fe00341388149002605fc2f0800d9cc238e40a48205040e04ac14b8e5f01560034736805d1cba0ae41c78d490eae32848be8304801b38e4730812b052e397c05581ed040e0814093801304d6352472e83c704420e3c33d86cb1942239446c822522d600341918e63049239a4129878d0f2e455c32c8e7284a743bc728830913610926245932484431dec0a484c105761b348e88e67105e0cac110412b9cea39bc1518e61024e052409582b30efe0e3c3a9801082570a8c1d2827880bb39b47308e39024e004c14b8e5f1cea02ac33c8149042e1df40088757071e130415d8987080e239419188d91612377402e802f039a0452093c12f04a6049c09580e2830f1cec23841358f3e0564a2641238cfe0f72000c187025e004c7db824902fe00442ab81350002048c126c09901c509260c380130082091e228817e830f5e440978187002213cc27784d909ca2f5c5e680db0483041c0a64187830e1c0c009878b04331af40bf4187af2204bc0c3801302fe1ad435e86ef0806035c10c413580221c0c3c54001825e3edc0918011026a1bf4009817f0f123fbc14d80d71f16090400080991f320ae408e424188061bba091c12b024604a473a935d1e350806082814e82db19a4226412f9fd2000e00980031f59018645086168007000c0308287053a3e140b68fd903d223248b491a30cba01147cf8247025e2df406e82411fca0924420820121e2300402e86211e2a0ae41128f9084930e5c30b424180c23e140b68fd9050e07a4464916915063e7a097c9f3048201847c2816d1fb20a1c0f488c922d23e7c0978a831fc904be0308287053a000c0f2816d02de09346448047025e0924bc9424d80c20a1c7c28f9f014e2452124c0611f0a05b47ec865d008a205c4108371061e3f9a120c0611f0a05b47ec827f03d1000e0308287002607941208fe90ede000a120c061050e07943bc8fe882db0184143816d03fb079424b829c82db05b41438061053a022c029939c82db0a1c0308f851fc219440098fad03ca0a740458c030cd2125c029840302da330c0fe8fe91fca233c3b7951322ea0a7c13b8fe90a1614dc0308f851fc2194440b86f51042210c7f384130f4a1e342064201850e0fe20f5c41522ee066a0b6c0611f0a0c3c1868fe700163cea097cfe11cd604bc7ec40618116004c1438f9f03d6018414d8ee50e56090405582bb057209bc7e78f911fc23f0c195886a80c33eb40458205050e3e7c7f1806104d209bc7c88fe102da3f0c1a883f480c30a1c7cf81eb0026047473582bb05723f3c7c8806115ee3f0a0f5cfad011608147f281eb0536080412a83f504de09ac7e191891f220f1c8ae41eb9f5a022c1438f9f1dca0904055826f19423f847e19169078e23b40f54247860e3f0a120c91301c5086607180990126100a0b6c75f148d04d6020878b002103262ab8010811705fc009c08b00260324124825f1f1d032604580131f1a09347d3408b82da003c11e813500220964064808b03ca0a8c332824102862a9c10c82cb00d234549668fb68483091c00781350022004c12082650fd23eda123c08b00263e547d882471f8d09960078259026a08f40b6808b03ca199400882010cfe0f742228ab505f2004c1208f8d1f363e9c7da8fab121e1b24329881b0f4e1bac7998985062626b417e8fa484831d7c7c882471f8508064fb8b391f661d7c7f8408b847a022c543824100260c7c7c740c980262aa2045c259047a022c0f3816d001e0a74025823d08921cac033809a8117022c76f800f04b2080422480c91f59080668a825904320802064c16d1f3602ac00784451f5611b401f80c9112e224c8b09169161a0faa045c00f04b205b414e96c10662012c10b865f026a0044009823d0596099419f808b0cfe1b3410c872b07ba10344118067087615fc174833506e50ba60ae82e9005e03e40c9433f802604d400882cb067e0e1c1238f970eb23e421c3d6451f910cfe12c816d002604f4160426584ca3432100c00f02da0a74b6083310096080219ac08b05761caa12cc01304b104d6009813504b3398472e82471cc904d611e816d0026003c12c87790ee60a8c09a82c084873344050423f847a05b400787750ef61dfc15192711ce905b6009800f02da08fc14a81490486398414b8e6f04a60acc738875300221dfc73a42539c72398407181291cd5090e0b6800f002608fc14a814904863e3476d8125052e038c7ca82b31f2e1d4c008877f1f31090e12682491f4d049e09380e2847f08fc129824304923dfa129c0132fee3e320b6c16d04a60c7e12092811f0502ce0598c8884a705b412080131f1d090600982411f1a094c7bd4241848e09047bf416d802608640b68d0d1a2a09961238d1a84b3004c50442198026003c3f78a0882db003cb608331009605b4100c00f047a02848bb87d90fce282a0b6c00f2d820cc414a804b2e7e1994224872b013a08040aa816c8403003cb60804b052a1124395809d2e7e1994100815d063e14c43f487ad00220d3442e4201801e5b04198866502db003c224823d0a624b344ee801081b345dc0504013801e036412c823d001e03641008149052a05b410c80131f3a097c72f4219847a003c06c82010292339c14a8a8700a205b4332868503e60bb44ca840d04320adc19a807d006a50dc12f862f1f8d) (q (ReplayFast.packedGroup 6 0x2034429862d065223a444d8e931c7a128c72482b31d1a0a740558245018a00fc75444a3894625fc754803126490c76a89882106390fe67498e3d1d5604a40a58eb505763a9c1e183f88c5b0a5c314c9871d190fe636682bb1d561db4159816501fe041c8e8883d0df60fe41bc8059162d0c7632f876d099a0c7471e86290296544c0b28297037a3a3475480ab08da00fc92880cc863b3aac749867f1d6622343138eaf0cbe1b3414d840d1cf60c3c1fa82ed063918a674981291c7a18b414d86288c5b3a4c0948e3d1d6639ec32d830f0c5a197c3b6829900220b2c16684f309da27d49058ea9102e07f4a89462d9d2618a675786278ebe16e400845bf856e3a9a2dcc7731d6916863bf8eb48b1b05fc0ee82cb095b10a400844a3807e25fa20ece491d1a3b1475843e5911a1fa46ea43298652149414043a18fde1f9c341841c86fb1d5c008432980220e84270837c83f7211c0a541b5864a1f7c00880db036a1ab412a86890d160fd49ef8375061207ec27983291eda3dac3ae8f52865306d419486ad04aa1a240fd8295166e04b495e8c2906f50ca63ef8011065204b495e849f07ca0fd406e8a6d052a0dec9ef830b0612461c7aa43e58c6a06d40be86330c810ca60da86350c6605f432086330c5229b495c89ee85bb0a8c12a82b301ed08e6282858d080906d60da862901ba086c53641fb838e13fc22683f1065106d60da849e824b136c09241c78b4201f20dad1a1040501f603e934b03f600443858817036a0b742a681c70f660f9411c80db0132080c12fc0a504bd08e61fa81dd025e13d44f28917164e08e4c0443e587ca07741b7800087cb1c2c3e88b7508090dbe279836b83ba000a16ec5df0e160b7488b41b580fa06d42ef870b222e570c1f242dd8f6a05e20dac2dd23420f92067c2ad06e902fe431888280fb0a1c03e409183ba003203ec5df02fa2df404881b515b6288440480bf041206c456e85a102fa01f422a86270c822e0205fc5df0e162df40da82fd019e024405f821b2e2a468438280db07ea05fc316836b0596092a1b5d08d0606418a0dac70b15620dac5be866f036a02441038405036202fc2ef870b06de218c430845508ba128c06a83ad87ea05f40bc81dd05c2034c323822711f90dbe0be8aab10122a421b5c1b10b2a1fac18bc1dd077d06d62c881b485c33ee41808f36836b1c2c3da9569091a0a8a0d8c70b01b60a8a048c4ff0a1a0fa45be80bf0bbe1c2c0be880b038e29f42568ccb0b8606bc067802f2af2105404882a3091a114c1978a2a817f29f40d884ff07ca20040e3881f0362143c50f80d501ba0fd40da87b5131a0b846bf8535017d0b862f88c771866297c67041b581ba03540be85bf0b72057ca8b89af0fb2190a0d8c1c70bbe1c2c0be82e10b86057ca8b81b106de0dac5be80cf2af218dc11681b485c3202c0e382e10f6a071c336840500b20f92170c1c7062e0fd40e38a1f0bbe1c2c3d982e10b765aac25180db01ba084c1d68c7719be0c2468d42e1a37e287c3858a8b08aa0b82317c77709821152316c69704950f961438b7c862f28bc1f283ab062d1786958857f0b7e0de22c9d34b028a25d22b7c051191114f62eb853782a217da284d75d16a913c69aa81168897081418d8a970f5a256c3208c52887728345d4443990da0042213c217050e283452980df053a1d6c687416d90da05b2203c0db0a261aec0a54401a69600d21d1c107050e0e8c1e387f50c610f1e87a87410e8e1cb21d1d6310b250e7e5068b9e872f0ecc1fc40e181c200421c7c09901150e1e0eb86110b5e0414262857b1ae50dc6081814c86cf039401a43518c1a3a8219fc2050add0cd604d819a86570c6c62988e10b3249843d842a78c5218b41534027804e006464482168647044c3f0431f8c2204bc2798504861b14d42dd85bf2d3e00ba182d6d70c2d0bf62d793bc85d31c2c170c0db064909fe0bf827783ba004a130c3b10fb5097e287869c84a711740888116821f0ec451182eb050e06b4820820f021e3252124c3132f8108960eb81ed820652a20b6c1d90b2a10a4298878b0f121b3439a85990fe232ec0b68822824f02144ea412589e22f5a060c413033501760298730801b07b40938013001a0894060838f00ba04947d88f8d0e9a4f8c3bf88b11f5d0496009874d024a3ba476d92cb241a1dfc12f41ed80ba094c093405d80ba00449f18249052e07b2124c01302fe0034060838f002209847d8805d0412274c12493e3024e085c22887e90d5a14a47da8ad30801092600880c1071e0174009817f001a049c26693e312ea07b414b89d304c2081422887e92a7e425c6a4808310360c2c59a41ed81820e3c112801302fe00341248125059a07b476e8edb08a21fa44f68d4901063bb4482830b06cd09968c1811484c304943a98ee88493004c124425f91623b9a129c77d27c509267cd8f8d15da3b7a060c22500ba004c0bf812702920304103829727c6094c12c84ff05761dc436684c1146609248e8874b0d12114a12cc7710cd6122c0de951284a705243b88297040e130422a85eb0c0e0aec3b886cd098209248e88278849320f441f83f921b20de2060c0c102910896009817f00ba09843358205040e05240388217056a08ac11382e08443122c20141ed824a1d5c773412b95d21e0c008405d82920a74155801304e2) (ReplayFast.packedGroup 6 0xf600486651d26031c7588005047a0b1c10d82f90c462a0a005c66500a202bc342805480133a4c00280091d5604a43548e3d00160974128829b05720952005c009007a3a4c0028eab025238f43548ead0ec2002c12a8053015e00440bf827b041209e44ef805580e20ad4162403d9d563ab475484230e29002e47080051d2600247558129053638f2004cead1d260014470800b0012004414b87571d1a0a6c7588eb51c7a352412c811b015618347548e490c9e1304317852508d2458a005c8e11d5a00f40058e93047a3abc3ae80110c963ad43bb8eb10cee015428680a7132e21ec4c440a78cee3abc325875d10363acc34c897b12fa45a44bb9739014e3a8c18a91a12b862c62053d5b31ca60c0454183f51d1a083c3de82950d862c6202aceaf1d261d740088eb50eee3ac43638677000a0b1c11e864b00aa14842538725132625dc3728eaf10363accad98e53103225dcb9c86c71d6a001442a88730e4227944d1895d133e2a6c3e48963176214b43de830107e9015675786c708d21b9c4c5891100aa0be41c040559d5e071c01a828710362ac4759403d9d263ab4757875d0022192c470817f040a0fd401e837f1d6a1ddc7588055132d00f67498ead1d5e1d74470817f0412081c008800500163ad43bb8eb1007a02ec29084031366129c58c829519123a34053910681771b1c325875d08d21b9c02ac98911f2469a01eceaf1d623a4c3ae8caf12c223d4168400b863a3ad2004c77d1d6900160028e8d00163abc14b88e1017638f40028e8d00163abc14b8e7b1d26002400880c71d621d647558eb50fd23acc32d830f0c3a392409f8e6480173a4c00480110ea61d7475880c71d59002601e81d50e9a002c0028e8d00120a5c75780bb1c7a015425f403d800a3a3400480bb1d6a00f43bf83d8807b02ec71e800b019622744c780051d1a002414b8eaf1d6a3a4c756864b2e723ac43bb83d8801700147468009052e3abc05d8e3d08d211bc58c8eab0ce20164201851c801302ec71e82030e06002401e846b14e2031400588d11d52226c065846d1d561dec47040098176080c73d8e930e9a38f4742980b1d6a1de43b78ead1d621944432800904c500f60028e8d0176080c3698e3d1cf600f474980cd11a2226c4bf82ab1c91033605d8e3d007a433429c8ead1d661a1457940bb800a3a3414780ba818b39ec68e8a711172002c75440bb800a3a3414c8eaf1d260a5447080c71d621d4c3638e7b0cae02ec40b86e5131624440188685019a0e241e182a91d4d02ee0028e8d052a238414c8eaf006a015640d82851d6900c6138980b02fd00160028e93018e3ab447080c51d6600c406d829b1d5e1d7440d8011006a187c0de87771d5227fc3574031800a031c0ea8005018e238471e80c51d663a4c01880551ca60c4405d85be80ab0154189817a8063001413e8030818b09f400280c711c207c46348c670cde03141e9820704f21a2c0ed82a30d9a139c41287930f2a3a8c2158b71035e0fd403b8075060215fc2a18e5283b7001406388e1018a08f47568e9305363abc3ae82b30f1e3922062c0c51d5e0014063829b2b6638f472980ab2e06224c8b481db0572514472440c5800a031c13e86dd03ca2ac418a817f04a200c615b8372800b09147558eb104fa3a4c3ac801103f238f414e82a307a202ac381823d1942239447488fb11360314b818031000a00fc7298a751d52002c17c83131d6633f475141f9848a3aac7588e9304fa09ac0fc829b1d5e09543498267083a0ace09b8e6484cf3ac41228eab0eb21b2c4759169131e247447682d505a60f0c73281371c9202b42558727114e1c9413386190f9a237c6fa86e484d709ac47042459d620acc749827d1c7a0a7415180ab0cd63284474889b018a032c018803f08d23aa412284031d5a14741be426b84fa3a4c0f28759002207a63bc8eb4819b39ec1878d1d15e63aca063c0c7019a1dd4008826b0652431c7548e7b1d260b2c0f488c922d23a4c165817f04e20ae41568e4928a23a32194c0c705660332135c0cd018e09ac159c1451cc909ae063829b1d5e0a5406687750022014413582b2863b183473242b39d260b347468c891366029c3718c9d11ce24441c2426b819a1dd400880c71d26124475780db1d6a0b2c0bf826b040a071c01a881b050b1fa4759426b91ee2e12066c0c71d263aac2dc80110ebe3abc14d8e7b019a11a406d8497059613cc4fa8ea8819b3a4c75585b900221d7c757865f063a3ad2063ce931c7a033475782a30406031c3138eaa818f199433f87750566392408d80a905623a9c1e1826b0946091444d8ea911e6031c8db823d07b909ae08d84690a1e032c1ee889b047a23cc8db40cd9c7a0fe4314826b1c920acc1948e8d170a122c0558ea90c5a00fc474889b019909ae31483f90eda1b3432f8e931c7a19fc08d80cb113623cc135850f09fa0f748e8823d1d6a46dc42083c31d4d09ae7498e3d0c52046c065889322d2225c8b088d922b602a41fc876d0cbe19fc1e28e8d053a09141428ea90c36188401f83eb07ba08f413595551d090f1632f876d078a544a314c3f90eda197c7498e3d08d2544c1948e490946225c8ad8629078b0f1473d803d0a723acc4108eb48c533a4c71e84690946224c8b486288653197c3b6951307f21b3471e82170cfe130415991d1053a))))) (q (q (q (ReplayFast.packedGroup 6 0x176c0de80110c2e13bc26c913d0fc61f543fb8bd709061eac261841710e106f606d83f50e0659f41bf89e509ae284a0d7c09b01fa00d41fa91a1047a01643388317038211a406d81af04de06f40ea90b7217e3bf4839876106fe032c8d582d883ab034c3f192a483871d5400841bd811a02640de83be835f026c18b81c101b619c40d781f101c6078444280a48383026c8d0831701fa00d41fa823d00b219c41f08403013207040e185570f160a6c2c041c3806a00441bf89e513664bb427482972a26421c82e88e321c10706266851d0a0600441bf89a913ca26cc509858929821b8c4a183b6837b045c0a341b1891a06be2458324831b0fc45d8417b8be216d463b80db094104a60da84a108be139a085c22d045e18dc326842b0676179a07ec1c7037903e62808010818b1d244d140bb86fe279204dc059013608140bf80c704ee02ea051c5dd0069026e00581bd040a00d40bf867100b2100c9ed81f1018a5d7491c8163051221b4008809b0f22075c05180f913662c845e98b490592042a07cc1f10ce2016400593db080608140bf81bd006a0314144886d0022026c051879103ae48e40b1975d01f20b24aa984d301fa2c8c5a58bdd02170e445c140fd80164f6c10285d5051221b404d867100b2100c0de842d247205c428583a281f3002c9ed867100b2100c21682050baa0a244368011247205c4bae81bd006a142c4d18d070746284a074c0ef066203e2051c42d2eba0cc40b580a31a0e03a44d48a1306b603bc4da80f98fb24e6444785190c8e126407e84c481d30cc41b1835716462c6c07787d92732223c28c84b110dd026e00593db040a0a2443680112eba06f401a817f059603e4094816b0136341c051c9b306c62c8204dd3db051221b4008817f059603e43de867100b2100c28583310076028c4d48a1301020d6c0d280e9136a042c04d40a38ce2016420193db06c60d5c5918b1b034a028c0a8839482d7268c1b18b2c82530b2caa940f9aeba06f401a93db099a13b42a2839513662c845e981510736028c5ce40cd9366135450940c783c2004a062c3151ffd02ee50680a7876228b4081896b031a260203fc1e10ff6070407c883680ef56cc18a816080e71fdc21a857e80df0c544f74041885e154c219403daeba268a018c82322ed002e018820502fe002c9118276801700f4018800b040a05fc02082770bf201b655b8150808300440bf82cb00b219c420284f3010a001c2458e9b0f861ef474f8034807b081401881e7088a002c55b853d18ee003c0bf40318082036c00582050662016401d81f10062122423f8513007a171c0d6863703c217fa018c0db0062052a020c20502fe010409f8012808300c406d800b06620164338803b03e201042d981ad035e18dc957806f00e61bdc07181e10472208c2bf403d828e022a018c20502fe00c40a38012806300c419880590ce207c4020863700d201b401e404181b60cc401d800b17f20c9201ec0db03e24abc37b89ea8063036c005833100b219c401d81f1080a023c0e183248017081419880590ce200ec0f885b10ffa171440884b100160fc4209803d01b600c4287882d052e01042fc850503ae05fc2d185190afe066c0f5818100f604ecb44913f005e191c17583730716014403f8077014e0d8c1ab8b1a814f241c5968be50b0a525a03bc9a30c2a26a403b8bb080ff05fc00882c9141e268c30a89a900ef26d42c28dbb06b65a72028c0110e8a28c41648363292e18ac2c28be48083002c01e88110082111412f40419016204401e80310c2e002c008850f014a010201ec67103e212c40058413040a0cc402c803b00a200f4381851b04aa1a1c3f18076807b014433881f10962002c20985c50b6208141988059007600f428285a30a3201de0f58334807b19c403b92b9007901de33881f10962002c28c406189ea13845eb403d9016204401e4051801619c44058811087a10fc28683e9007b185c2e285b103e2168c3fc400b8b8a081402c867103e210140bf800b007a488c1fe8031010a0494003848d012100f60f8867100b21014005803d040a202c40897c109621a043de88d50c2e05fc008803500a2021427980e909161834a1b40559d3e3a6a028c1f1080d00f6102880b102217140bf80110d2e09240f884b10b6200f430b85950b461ef43fb403d840a05fc23482f91d92427c042807f010e036c78480cb112e22bc0b58f732b661a42018c0db0a2a215a005c67103e212c440a82050ce2016420281f10662028420d806913d5002602c867103e209f48d083f5047a002406d81b1054600d4381849306e60dfc1c5800b00622dc431b881113465ad403d8099135210142c585910b461fe4348861700c2151c0eb885f0c2a238c6dd8183116646ba018c08d046209e2005c37309622dc40468279056a052a004d1a100b219c40f893db0806142c04c80c1033612c413c807716e100167498009018e3ac40058eab000a3abc3a985a1002100160058eab1d6a0c74749800900163aac3bd8011000a0b2c01884910a52091a018ce930012002c7558eb5000a31a46338e3d1a92046c72483a1038a31da005c009018e3ac47498759002207a400581e5000a1aa41558031001700240638eb11d5e1b1c7498759002200140948e3d0d52014414a8e8d00163a1433d803d11ba247439284db0a61) (q (ReplayFast.packedGroup 6 0x14cc0d781eb015e0a3414c802f03d205540ab80f1184212542b285eb0aea15cc0bd8d1e81e300bc0ac8bff01e215741fa40af831a07cc20681fd058602bc45a8c89026e0dcc41282ef026a0fd20f5c00914d507a644a882516fe0ffa0edc0990295075602e817f076208ac048818d00120c6c0f9840d035e2ada0e0c109051a0b0a0d8c28d03f906be00487990f2a1f14141405d80ba08ac0bf405d871607cc048818d00120c6c206817f04520a1c1b984b105ea017414e41a789be29ba0c6c6690cc609520b0c9b314265dc44d141298cd217ac20880531806322405885d51c4903f62ce83f4817b0794601829c81230024048843f0882238204dc3a5053902460048287013602440f2409b850e0024029829c812319a4110407f80a629aa02cc20303ca014c059403b863608542ca886d0d7a1f5a004c67100b2002401d81b1080500ee004801d013603f41fa83e9085206949ed975d002200d41bf801f934626cc6838a12801319c400e85eb013603f48d0803b072a01fc302800902a204a405e94bd035221b4008801f07e211448cc93970121007e00e807f10da004404d8129017a52f400f800901fa00d41fa80590ce2100c08b84f3000e1c440b040bd8252151c004801d00fe026c07e803507ea016443687e90fca004405e84f302c2020c278800682c30dfc4d440bd802204a400e83950012054403f86050ce2016411c85eb013603f401d81f107e207ac0d39199017a05842bf818f0121058620984b0817b17ac8cc81f10b8e02f4644876910a20b7205ed0f308ce02f412d4129803a0e54004815100fe18143388059047217ac04d80fd234200ec0f893db080a05e422881290fca4aa4b6181eb02c21e540d3927d005d04a602c809b234219c42028451003a4f6c9118011047227bc97086f70123034c9ef40638c6e10aa004c01d072a01fc302867100b208e404d91a100c609bc0a080990806101400480c10c760242060c9ef0f56139a004c01d072a01fc031813b0ce2016404d91a10132100c060913f080a21b4008826f2eba17ac1fa80fd03e218cc31a81b513d60a5c64a833d119a034c1aa84d900124152060c67100b2026c8d0801d00fe018c04c840508060e540a0813b04d209bc302823903e215e43fb87ab02520a5c4388689058101fe33880590472500441c4063803a026c8d0867100b208e42f5803b00c64e7422888d30fce1ab43f480db297a070400f81550afe0f6c44540638ce2016403181b70806036c1ed406380c6034407d80f680c700741ca860503ae026c8d0867100b208e40f880630336100c20280db01ee01fc41187d301231bdc094407f90da00448a186472b46034c8a987ab1a7e21c49ef4063803a21b41ca86052eba026c8d0806300fe03dc15a827880ff15e43388059003a08e42f5803b03e20a6c06d825508061a2489d81eb0c6d018e2bc801d013646843388059047217ac01d806301ee0a6c06d825508061a240f582c480c715e42f591831a7e0b1200ec18d003a06bc04d80fd2342018c30b86bd04f201fc50e809103ba0dac15c8930812300740c680630136468407e81af0c2e01fc50e86bd0122016433887e30076036c9ed8403033615ec2bc857300e61eac93940918122160203fc09b234203f40d780630c2e1af402c86710fc6063400e803b03e20a6c38186f110ee024407180f708060a4c4f7807f01822092031c0590ce21f8c0c6801d035e026c8d081f10ab21f5400881d50fd2018c06993df05360a5c04880e322a207820eac0590ce21f8c04d91a10ab200443ea88110bde06340d787f7273a114446985db2d260dbca5a94b701b61ebc8fb8128831b026c0ea8afd03e2026c07e84cd031a07540ed81e903e2026c8d080fd003a13340c681d5035e1fa40ed81dd028a04fc13c81f9013603f48d0805903e208a4017828d225e0a8c3be94ea83f30ec488241e981a60fd41708a1b2a2d076e01a83f506fe26a44f28615136a24248858bb1154a268a0eac09b031a034c1fa805903aa0784171974d230e3ee20eac0590ce21f8c0d7809b01fa468401d85f103aa185c40887d50fee4e74228848908fe31cc0e041d5813619c48d081f10445070602c8671080647c4202418d813603f40d7801d23420634b518616831b0164338809b0fb246840f880638e6e0a3410983af0691007604d80fd2342016433881f104de018ca93848b091a11041518405003a034c9cb8b371242034c0f083f506120bec1098f34803b01ec01a83f5003a0dfc4d489e50fba185200ec18d03ba045c00e80671601063628a8147027a004422b82b10771018e338809b234209a413781af01fa00d41fa823d00b206341b58099080611a406d81bd036607040698ef9208642c4834837f0196018c4f2889b1e46542c479810512c60b6450989470eae4cb20e0c0db1b1e02941b841bd83c2000a0c6c6710136468413783f500b2063406987d90fc61fdc0de80990806101406d85db0f5604a4381801109de27941af8b26837b063404d83f5037a065c1af8b2709d62c820dec09b031a034c3ec867100b21f8c8d0826f0fee06f41298124837b026c8d0826901fa01640f883f12d864aa43ca886f0695063604d807b01fa00d41fa83e1037a0dfc4d489e5032e4e0c68c818c837b19c404d91a104de06bc07e803500b207c404c8403080a) (ReplayFast.packedGroup 6 0x39b4008817f05961a5c04287e902461f9c8f4800502d639cc3ff8365134224ec8888e7100a20f0451840319426268c9bc89b480330fa400e81e700320c9437b8217015a208c2ca83e90bd602d400e401980320c92010c0210061006637b870b07d200740f38019017614cc438822b0e72029205dc6f7003a0fa400c88230c0e17ac05ac09d0067012c01940198042006408b40ad8a6619049b1407d822a0994010882280670a1c5c2401d803a1454019807d01b60244054c7b714fd00ce01980a88127284c4f282a52a1500ce01980b5003a02b406d80bb027a024c02fc28700bd02ee0a4809b01fe0c941038297072d026e04d8274815b007428a85130c2e036c01980b5002213f428784691f6e3fbc777875701963fdc048828b112e00e43a588d9027a08ac78d83271f3102a60bf8033016a003a052d5dd0b6d00ce01980bb003a144c0524033817600742878515002200cc34b817f028a04fc1038325052e017e1cb83b3294100ce1438469003a143c28a8513016a0514151870b0066423c36c86d68067051409f814700be393476b80331e39017e01a814505461b740a38011099a02a47788e411e1202b402f86d701e63b1447488a5017903ce7848f070ec621044d08eff23ce0f0ca8589e48153051c065889322d202a4a288e908153227c054805f017b03cc0d981e08177007405a814711c102d617480db0516085c00e84fd0a2a143c01a80b50cfe474405d8203170a11e432f828d0e1e0ab43f48271112a024c05e40bb85d200d405a871901b61a4c00e85150022144c28784cd0cca048c10283f5050e0a8c36e87631342479ca8580ba816b036c1928693003a1454008851309fa143c26686dd2db602d41fa837f01f6279205ac01d050e2e1406d821709fa14542898205021e02d207dd50b1462501a05ac0c702fd01de38180ae80df031c0f0824d02fd0076080870b006a1c2406d828b0e06007403b80031a96047414b8b17156e0de4150837b07560b6c01286170b2a02d41bf806f07e902d630a89a3136a26a48c6835b01a62b1c0bf407781b6007403b80cf053901de06d8101052e002458b80b50326352c10b87090516208c3818ab706f20dec15d83b30296053402581e10bd6175c2ca8cf30c0245dc2bf815d005d007606d8a6b01b6056400e804b0b01007606d8101052e056400e8b17016a0634381865f00ee13fc09182430b0102d607d968880ef036c10b865f0dee208c14b8a75066200740c980b51a9600bc0bd817f00ee031a0c9c5ad0b7612720bdc0db14ea0cc405a817a831b036c0ac826f0b01056606d821702021c0c37b865f0bd6175c08e8009052e2c5c24e8d4b0b76118422e88230b2a5d7405a8611280247443f4815901ee063410384510d5a1904017888b19624ff20c6c0090fd237dc2ca82170cbe1bdc41182970bd61c2c0bd820f031a331c3428376831b0fd40bf87e9006a0afc1d583530a7e1e841bf8bb082f7085c53a802f113221c4599868282b309bc02592cd027617241604157912a165c02483f5026a4d5438941378bae33ba09acaaf1129047606d8a6a8203036c057c0af093d03c6508908e817b474433f870f07ba1fa404688051cf102d68bb9183029502ce27f88668163106408084c4815f0024101409da2ee045a03acbcd095e2f5a039cc77025d014e279853d0a89000e04880090006015c039804d00a63752039c09100ae095400480b1013a01cc2f585ef0662009410a861680e7002402b800313c60244058818d0fc6000c11e800903e601ac0398635046a02bc7ba8287053a1b54136802e80e702440c68003047a1f8c0588009063607cc411807500d6103411d85330afe01cc0d8864680eb15ec2b6868f00e902c602b800300120972057c0090a6a14bc51d80bc813b1c2c14f407f8f12004203ac57f0d8a10dc87d8403020e5a0a039c091031a2ffc201850b00120c6c0f9840d0a66015c001823d0aee15ec2be80752e86066c1a1834103160a7404e8a5a80af002402e8057012206343f1800300120c6ca7f8bff080614bc28c807f03e6208c20687ab112a07cc28c823d00120c6c61c80732e8e17242fe83ca80ff015c048818d080614c40088bff0a5e53fc3f1807f0006002462e8a030fce1fa41f2980d00e622540aa84710e39015e00180910012013402b805314061fa444a407f801201fc2ca809100120c6c0c68003047a02bc41185eb0162100c20281fd24465004297828d07ba1fa422185c90ed2191c8a98bf523065192058c59501224d2c004831b031a000c11e80af104617ac21a851902da1034299857f0162562c5ff841103ca1c5c3d5828d22a617244618bf48163002402e40af83ee07d40be952f0179018e14f8410804b1e240e14003800600240bf8271001229ac004802500bb0a1c0fe4025809a02440c6840329a2026405982c0800702440c68009063607cc0ea805300ba0aa40f280bd053a07f429784030a16018c6688445053e10dc386878902fe089c04c815119121c5c00180251046065c0c98c330afd018e004809100a601740ea817f056a0244004805305520c6c11582290122063400480bd053a07cc03180b101a202d405785eb0baa1c02057cc770239018e0c681f3081a00bc17a806280a7014c026829d055607ea02ec05d03e602440c68009063605fc1158229081a))) (q (ReplayFast.packedGroup 6 0x5f460887ab150a00340b18033006a123c06e84cd02ea58b41bf85a313ca26a42e685fb0b12259c45b9277136a042c2c74019801a01a400280dd0122007400c8c7700860b340bc892b29da05dc17c820502aa054c3dd822b022e00ac3f687eb007100ae29a802b003a001424788450491010e002800d02c600cc01a80dd012213340214019801a058c0028033006a037404884cd0032010e4f28bb116e6473c3ce83f5040a25b200cc033006a2cbc0068163099a0064524888d2b06290a00cc01d00d20b340068005006600d406180dd01aa13343b480190b9a539c07594ed03ba06aa00cc00501ba03543b48205003a01a4166800d006600d406184cd17be17440bb81630352054c0ee8b2703961e742c280eb0a81003600e81dd001a07dc05c817c801b007403580690066003412480192db2014200cc069003a09240028033006a12447fa8fb710361d4c3ae82cd1ff23fdc7f789e51352185400c874101061f742cc83f4801b024c0358069008600740028491006601a427b8451013a01442f784ff0902123c06e89d31a2a096400685c7082a18da04ec2cd136e279450984bb0c29010e0028033006a08f4248809108d23fd47ef8f410dbe1b844fa804307d63e2c494829522d243c47d14093803a001403480330922037406a80910ad615c42bb857b0afa212c049845108a645dc017815b1afe29144088050812700d4124809d01265b5c02840939cea020c01f89a880d7001406e80d509221f043b48a2c80d3001412d8231020200cc01a848f01ba024400e81dd018a01ec08b806b0126045c03485ab00d607741fa82092e9a23bcb8282e10fa60d2c06940c5800a00740ee825b07ea08c401980350922024423480c5052a03cc01c80cb06fe26a40418e5f1cda39c4737898322aa2642079c0f3077d0316002801d03ba08c4248846904f603140798ff51f163fdc73a86c7024d096e35b8005003a077406e803302020814118803500f6045c0358093899a09cc34980f3241a024a115c0050922024400e846903ba3dfc7d88fab0cae5082019c0050922071c10289f1033a00cc31a822b0e71006628f800509220bdc00c40778e9a503a008c077002109663a6891880c71d3403141298e9a04a207ec0fd002100ee01d801084af1094008425390660042128c74d07ad09363a6852884931d3422a42458e9a2be2121c74d0a4505b60b68010847f152c0084187830e004211dc74d0a4908e611f8010846f0a9c00842318a1a0042117c6af002108b61b4801082cf059c0084037806e0042114c2570021088e3a6841084431d3412d42118422004210dca93002108661d38010842b1d3411b41d983b20042109c2150021080e3a6863083f31d3437d41f58e9a1aca0f7c1ef002107c6312801083d7287400841e98f9600420eac8770021070e1ea801083631d3464a41af8e9a4f520d3c74d1461066e6488010831b4fbc008417ba3ca00420b5c80300210596514801082bf1d34bc9415d866e00420acc74d1ee105163a694ea82471d3489d411d8e9a50ca087d34d0021040627d801081ff1bc400840fb90aa0042079c77f0021036e3be801081971ddc00840c58eea004205fc773002102f63b7801081771db400840b58e5e0042056c6bd002102a639a8010814b1a94008409b8e9a1d2a04bc7870021021637e801080cf1ac400840558ef20042028c74d0c2d00fe1bf8a6507e9006600a8219000a05fc24887c101ba120406a8091003a11542f68019010600fc35c86ad00a21fa430b8c11096e1d2431c85351afe057c49e83ac80a3004400e81dd2ef226a201fc005002a05fc24887c1007d006600a8219003a1154002817f09221f042668019006a00fe0e3820506361ab4019c1c7040a001424880910f0219cc569401980221a4c40b8019059a27942e685f50b0e258c4b391c1126e10c42ad80330fce0c12019c0111d961d4c40c8ecd1062031200ac01d002a09dc0028491003a488c1f48011010a1a5c1659677143e00d400cc0550fd23a8200ac23d003a079c00e83e904ed00362f78ec0800b00143848324800b024400c80a5000a024400e82170516005400681492e7611243bf882300a25b5c22a400d814a001404884690066003427d84c100a23f7c7778ff7007e45cc1438fa2801b003400a4033802a00cc006c0a5000a00740068013089205fc22a870305ed00ce1458217014a00743a4800d002605fc13782af0d5a069a00ac033014a00740028097064a1c0c00880150c2e3edc7f782cd0eae279430a8ff7097613045094015814a007404b800d0066019c145821709be0054b6b8115051a0e5a00ac28b042e137c052801d001a019c009817f002a012c08a82af02ca2e040d34033864a1c0c052801d000a004c0bf80912e760034028803300bd025e10b80a5000a0074054809b170a080c38180b508aa025c6c58765015902d641d8113015b185cb9d4097812e09fa054c0a5042e004c0bf820704c1029600281dd0039014630b80198152071a002c091099a007491183e909f2006400280510c1a220c01a80110f460c9407586dd0e7e2b1c1fa837f1426268c51884b90ffe4f244a68999139a1d8c018869306c1014600c800d0039001604880bf003a488c008817f05960fa4042801909f2175c04884cd06a200d4008817f0d2e0214bae85950c26) (q (ReplayFast.packedGroup 6 0x50410b81470276002c0ec8237050e0a8c56080ff002202a4396400b82820c9409d80bd0282051c0058141028e04ec14380118006085c0ea829d0582334402595a10eb60c34a98833101b202ca005ca6b04de09a412a82970581001e15682b1051a27e2002c0190072006401980190022002c002801d000e010c03985a90041001e005801100a21f540128007000a000c6a5884c804b1d24010c0190022001400e806100e500460038005002100660038021003200140048d4b170d00860038a6a801b163ca80802e800f001c0108497001200ac0064021804a5d74022805300ae05fc022804f00ba035406e80070e120a647858021272a565c162405d804a001409b40218e120034022816f004a175c00288a1009e17ac06a80dd0c16008402e87470589017601285d7000a1bb4450860b05321c2402785eb001a035400e811d013606c441189af0d124e1403e4057801a01140b780250bae001437688a10bd60374003801d047a0b2c0df80570c16014c3848487043e008404f8015016603bc03b4053801a001c0154045800a013c14a829b162e0112027c0250dda175c2f5800d01ba001c002801d05760adc027817f0596014c0738009043a2c5c0df92b500ae210409181b50f6202ca02bc0250bae001c00280f108f9014e01286ed0bae00340038005003a0a6c37b849713ce13cc23e85050fc22104307809a809f003415b82bb000e0dd401286ed0bae17ac00680dd000a002414d821d040a2c5c0ef92b5036a017c04d4025801a001c002801d004a19f43e0804f0d4e02a405a812509fe09dc0bf8bbb00120a541048b1705fe27ba027c005003a013c1d88072809f001400e8073004a19f40d68287008b00141bc81e5001204b2012c00b000a00740128051008a01cc8a88295001a001c067404580160094028800d003a1d240304025804a48ec01980dd003a07743ed4025801a002c0038005003a010c0128061210e436c3ae82b721be0a6c1ba40258016003402180250065010e4208050804b11740028d3a801b0014003825505360034b418375056a0014006800704aa4cbc20b84190e12035406e82c4801b001c00282550cfa002c012800d2db60142006c007000a095433e800b004a003424b86f705360a6438480d501ba00740218675057e0b0c41188b500e2045429a8189039a06a4615860b0d1a255c438888b0f2a055c38a4043876200e637685d7000a00740a8831e801b17ac2f78050800f007400386ed001a31dc00980ad02fd00ce002803900390036003818d035a001c0028033001a212c4468d3d166e19f4096400d800e010c022804f000a19f4008812d001a0a54b7281eb02ce339a006c033000e1bb400e8045024a19f40f2800d051e0fd4052872c809f06b42f88005001200440fe8485092a0a3c0528700808b001433286610cbe198c4aa8895025a127c02782908087001c002867f01761f0455b83f3096100ce43a8007800a007400384f3050e00cc33f8045008617c40d68b8706460c642de8122808700cc00e8007050e011427a800b008627940288c772419010e0218005003a001c27980ef08ba516c14394b30a6d010e00380430039011600e91510e92010e0298060807331dc0004033800a007400384f3095e0a1c27084f508d201d410a8a3d0bd6175c01981f500720b0c00e83ab07662e7c5ee81b9048d00e614380390e1219940f24039803a001c279828709c200142578a3d08d213d403a85eb0bae11f401985f70db203ac003801d03ea138451e800b006a13cc5ee87e70a321ffc2589369173e0eac0c88afb022900ce0d68b870b82205428b85190e0100660028009052e127a006c005001a42dc80e830f0fd242d2006c005060e0f7c3f49030800f0a1c0028019000e0b7c00681e50dba00cc17c800b006a00741668c2906e6173c19783ab0c2a268c7bb89b4800f006417c800b001a00d4002801d0536002414a8b170cca5b0409681b506f2001c01982cd023e0ddc55b83b3136a185442489a280670014834908706161fa484240198016003401a80dd000a00741fa80190536002414a8b17040a04b41bd817f132a0b2c842881b2101006600683f5001600d406e8693000a007402e828703ca1b7432f84870dee006416582cd141a05fc50a89b50e46268c3e78b3b0e32069cab78111082e037a00cc6dd07ea0cc40058035000a11a46d7900920d241e43b5865d11720114a10899b119e23443518911125e0e041f783c10ba2160c83a836d1b910036349800d003229ac1fa86dd000a0074234829700122c5c10782051a960dec0bf899506260b9434f82cb1ea63bcc827876b20f2421429d80ab13421964b3f8ba122c60cb42c5942280330034002801d05f229ac14b8009162e5b040c98d4b06f203dc6368913039231dc2f585d719e61f9c305927f04c9003600280ae80171c2c2ef81c7000a003412a8019105604b4005802b972e0dd200cc7b7038d0056282844c801b071c006867f0f6e1c2c2ef819d000a20ac1f98ad2801b001438581c70bbe015c24d87b705f90016002801502fd0016006975d0dda0fa427c8005006600d424880dd01aa1f0400c83f506fe26a450989a30ffe46744da86471b01006600284910f8200341f480dd012200741028dc3089627c44b694ed0f5a045c34a400d800a024400c8dc307ea) (ReplayFast.packedGroup 6 0x26a404194a901d612d410c8bb08033001431f801d134626cc0038037142600ac01980190c2a00ec4f285cb00721c6422d800101ca0ec401a96dd12ca25044dd81c1050e29ec54080210586331c36e80db10b500ee3ff83668073092c002863f003a268c01589b50f9e26cc01b8a1308b600cc000803502421ffc93d84ac8057001c01c802b18ee283411f402b807600ac01c403b800a00e40198001003a26cc00384ad0c1a26a4041823f05ce078c5d84039a32a001401b863f003a092c01c80c7024205fc38c83ab044e29ea01cc01d0066000425689a9000a001c00e89b3006e284c30a9417129e22ac4a588b7126e25244dd863f1346092c01a87ff0ba600cc000858b01062e34b1b8efb0472285c23996ae806f092c01a801d006e00cc00080f9000e26a404180e103ba279450a91950c2a1f7400d83f4806f038400381dd003a00cc31f9145001900ce002801d000e065c07080cc8003007400389a9000200dc04182810066079a01bc007003a000450a816c800307741b58000803b00741274033800a001c013823f040a00ea00ec007003a05fc0098033006e0ec40a84037800e05fc1638a23006e0bb45974037800e05440028287000e009c0d68b870b7a00dc0c78189038a31341618211033500de00285eb000e009c0e98109004202140f4816b03361824282860b11b6000c0784033802600ae0ee8006804300140f2856f054500761148b2e80230eac5114007803a03ec0088007241900760028011003a0084075803317d62f340158b4f072200dc5938733020e2f5a01bc0050d56004400e803317d600ac5a78391004203ac59380c700de5a340bf94d1118e03244e8822f04a61c64001402b8206008600e8007004219145f54021800e52a401040258b8602c2010c01d002207bc5a7801103de001c009817f005600845eb820b0d4e13242048b270b161584af38ba28043001c009817f005600440f7840b00422e8c2b0858b164d0086002801103de2f341c88007002605fc01584cf025e001caf383ab01963f5a00ec0050022001c00e8bd300422f2401280371692004c0bf802b09ae27642cd87192bce2e7201bc025000e52a2015c0070d5602640a7402581d6040c002801d17a600445a48391005500860838005041600745e98a370022001c0a6814f008e01ec009817f013202342c38b2100422d2401183912d2e5a640c18d67173a273c0cc819f106a07c40b1835f0e3207ac1fa84c70da2166491a4021a51606aa00ec007003a082c010814f002604bc0bf84e301310086083801d804a00740088b4b17ba0e4401080eb00575bcc4b184dd049d00860038011002605fc01084e313b2166c38c95e7173d009600381ec80431aac003838f029d0076012801d01d6001c010814d0d56052403d85870be6338c4b389372c6e0f9c26892950c9e102c22d8963128e12cc33b80c702fe1a6c4bd897d12c2468c46588f52a8a43b41698f7f04d23e32010c4d108b6172c2f98007018600843558ce312ca250423d86dd004a031c0bf8011049600fc01a4025800e448c00ec4d1000e009400e401983660032008c03313ca00644da89a900221854885863f13450076355812e802300ac0038011027252a2008c005006627944d485890056030c50a89b3000e004401b8a13020a00743798047030d00de6718967126e25944a08963128e138c2e5845b004a580423d80eb0e321b740a78a0104a9004601989e5000e00440158a15000e041400e80f50de6011c047892c8067001c322402b800e191400c80070056038c0a680eb006609045094033800a27944d9802501320254053806e805700144f28019136a26cc003820b0d56284c671802512c603ac8e0824f0c7e268c91294a90c290046008812e804b2c0c6f0402189a204ba00ec0070416080200cc005000e19141258035232a18544d9852713ca28544d480c72ac205fc4b280ad0d46006403d80fd04f609e40ff8209040e2ec41a2810a8033507c3ee8163160a0fd2008c0050031001e0088a0d00220be4003801d0be603f4010820f014e0782010c00700220be407e817f050e079401b805504b90076002801d0042070c0eb975d0872059410d83f503de2f942848b2d030603845ee8bd314ba001c0b686b707c622f40bf402183c20074593817b04962fac23b80a31745007600e81d713c9007630a89a90022057401a863f0022001c1438a0d0d6e2794116810f134626d40bf8bfd06b60b6c8c64019936613445094011801608fc0f0400b8b9e2adc3cc800a801b268c30a89e50b3626d2005c1030b9e0ec46c94007828e050409d800b0022006400e8007046a02a41608255052e084a003c01d028204ec0a3800b042e004400c800704aa003414e82c10096089c53a400d8fb20a5c36990a300421fac3338825018211ac146804925c65d4c00682a90d7d008697086e9112900760a381410016004400e8007817a001a00ec1410276051c00580110032095400e823505820a5c1ba401d828204ec10b81470016004400c8255003a0a741608cd10096089ca9880ff0e5100760a0813b042e051c005801100324e6414b86d30b322fda00cc0bf14d1004610b8011014a21d403380ad0032025c07f81d90b32103493085fd01420a5c66840198176001e15182d7000d00460ec807f0fe602d405485988017)))) (q (q (ReplayFast.packedGroup 6 0x30c0d680e507620a1c82080f88043002c8ca89b50f9e039401d9145006a284c03385d300fd002e01c800b006a03940148023001600d400c80bf01aa015c0c1804b00562a6420f84a9269600b41fa805d009210b4010852b02d202da025c00b015e00d2016c00b006a00b4c0e84a9269605fc1fa804900f210b2011c029001600d402b80230042442c934802a804700a40058035004622ec0154023801600d401182f100b9008e87e896323660e74b79400b8072153c01c8019001600a440b802300420e3436c802b06fe49241fa891f014a05fc5638a65040a050418d80a904f5002e01c80190b9e2adc0058a0d05b620440258020804700e440b809d00520194011837f00260fd40bf80c9840a29b418d8061004e19a46fb833e813b00e41d88e3480cb02fc02b803900520dfc1fa80232eba48e4015805d00ca00840098346804700e440b8023006e4832011c03900ae0354b45896f124a0dfc1fa80bf24b20084011838d014a01ec106817e812701ac01f817e81135d7421681a500e6048202cc83b1345012e02b83bb0055000e33480850005005601c805300a2038c00a89e480670dfc56383f4804f199c030401581de005200ed095210618347d940198032032401a4019803200cc349801d00862cbc0bf89fb2c120caa00ec027006600640258b2d102e015c03780a716461a4c0d280ef002a002402c8669013a02141f64019803a009cbae80d3003210ec037802706b2554a00cc01d003205fc1b1802700de554a00cc019071601bc064803500661a4c069811f014e174c033839b0ffe009c04485a50f3a20744df899d141a024c5cf931d0e32044c5134089871648ec2ca92390f7a4e640b881730fee022498e401980de032401a80330d26034c08f80a70ba6019c1cd87ff004e165400e8019103a1e749708b9f01b605fc54b87f702c61f1c99f833f1392272c4e68df7128226741f080910126467c23a871908b20fb206dc06f06c602043154019937227044df89c32382249c4ce8925267e0f243e3855506c61fdc06d817f0f7a228c5068ba10032111a08fc06f0736283401040d381922cbc01a40cf8f7e0fd2038ccbb08261edc3d983a88067032401a8b2f141a009c037801d2aa6009c064806f003a01c4bae80cf0066266c4dd8035165e16541b1835902fe2ea40108a25040a1ffc2e9881d0f3a2994563844b02a658bc08f8df6819f00d403780cf00ce0e6c01040c98a22009a057d6fd032a214c333873e80e3009c2888057003a01bc01a8067006626648e0804b165a4eac2a78b1a80975d74013c1dd024e012c097810d228a049c03780af004e015c58980df12c6593c58d9249071a2cb41d98fa8804f009c093804b025e0454037858900e2259c45b8fa706be0fd4228833908960494a379336815f049c025812f02fe04a40648357015e00a45508b128193045408680ef024e04b43a4813701920d8c06980eb28de132c2e095f4826f579458d412d824e01bc0968b2d16262c6c45f8a0d06ba0fd2096c115021a03bc2f68127009601bc1b180d303a20604a37838b09fe1f6414385e08253049c025812f228a0432093c1dd00de38b40938fa907622d3a093cb271f520eac5d1944507662faa092c115021a02440778938824703bc08640778dba0112018ca9907e90006018800080c701dc0004005800200140314121800200140b0411f800a04a40004059800a016200fc005003e000208ed24f0001045e000800504a10456002824d0001044600080050489043e00080050485043600080050475009e002802682170e640004109800a210a080c005053d03fe119800081fb001408640fb8002001411140f9800a088400040f78002001438e40f38e9e0002078c001000a242a073c001000a080a03cc0790001038e000800503f103863a2800081bf28d400040dd800a4b6206dc365000103560028bcc81a74b6c00040cf800a06bc00040cd98b60002065d4130001032662f8000818b069c00040c19512000205fc005146d02f66ab80008177467400040b99b9e000205accff000102ceb9680008163302400040af940a0002056c9c7000102ae00293da815300140af8000814f5dc400040a5a5220002051d6950001028653c8000813f00040028158813b0514000409b80020014448409782460002049cd8d00010236a818000810b0004002954a80ff2514000407da606000203ad43f000101ce165800080e343dc000406f859a0002035c2c9000101a638f800080cf1b8c0004061800a221c000405f800a2ffa02ec0051795015e0028b2080ab134c000405389ca0002028c4e90001013e2768000809713d40004049800a2f22023c763000101163b3800080871a5c0004039800a26ca01bc051000100ce3b58000805700145e94029800a2d22010c005173900760028001003a15140a8883b000a000427984ed09ea2f342668bd3164200740a889b3059a1514077934b006a0e6c0148b9c803b000400284ed099a13d42798545179a03bc18f85af28b6256200cc1630895001e0b18a9680030014003863f003a26cc4d18033000200dc509802b136a006412b84ad00421854af191a4804300642f580390e3200740038033000228541d880430c122adc14381c10b7a204c01082c3038a07a2021c0050066000400c84ad000e00744d980371426) (q (ReplayFast.packedGroup 6 0x430c1bf863d258a0fd2010c81717f601843678ab6803f4834000401b80320002006c0010016205c2f98051155a00dc00d806f210e002c0008067003601bc02885d300ea25a44ce80450e320334349896f115617cc006810d024a01ec09880eb0041006e40b85f3155a00dc5168103050e2adc1d8856b0afa49bc07382c30a921fe2008c29d05821d6c0fd400f81be002a003c00b00a204ba002c053025d000600089a32eba002c00389e500a2003c0088005006a007c00d83cf1351007e00580110002268c3ea8a1313ca5b1c38d401b8016019c50989e512ca25041db83e112d2267400089a309fe006c2268453021a04f40a383b48037002c00089a3142a1a4c28c8517016212dc38c83bc802b157c41387f10dba1a4c0234011800e000402c400d822a048a003c00d000e003e2bc80011346003cb6b8a12801f27942048579001600044d180df12c6251cb6393d6801b000401e40078002268cbae81e10016001c4f2800113461f54028812f2dae0442003c00b13ca037c4b289410002268c3ea8051000a00d403381e1025e001c2818a13076e0f84b62871901961a4c0078939013205fa003c00113465b5c0864005800249a44d140019352002c006800103ba07844f280510b1253644b191c1000a251c003882f00221c6401080c4802349544da87cf007620c2003c00b01d6041405e8a12800b000400681e10af628b2000c00b105e001400380c5142600042b3857908124c5c4a489bb0022002c2ec8409262e25243518a1510c6107c5d880150dba187c70e879d23ea0fd200ac00b08124c5c4a38999008e26f434980708023002c01a810b00ce174c3ff8d531039000600580071426116c41780c5000a00342ca80010c1a218c01a810b00ce174c3ff801f0d2603045d8893f015a11d41f0844c8003002c4178005000e031400d85951426003400a80eb027e02f40a8894d007607144e6883100021f1c98492b1002205fa00dc00b0b2a43849a5803500ce216403190de802b003400d802b005201b40058007142600340eb842d0c2a02cc1438014805300ac0068603000e284c41780c50bd628542de87fd0b8a025c7978029085a02ec53489b48053002c3fe80c1127e043c0148451006a04ac38385e48057002c0068603000e284c41780c5000a17ac0bf80110b7a1ff42e28097018224cc4548999016a10b42c68081008a0244099847321a9006e0058595000e284c006855102fe00443fe80c1126602d4216808906ce0542008c00b000e284c008842d00fa4a7c05a4011801600343018007142620bc062800502a2043c039803b0112030401a899900ee20a2003c00d000e004428381510226006c010c5630995006e0068151022600340a8857b2f610046003800d0022054408983b1294d0046003800d03ae041c30a84c9098e1b0425285670af615e420485af08b2162c2b089b5000a17ac9a580351b02002c2e980670b1605fc043804305023adc06c83e323022ec2003c00b0e32001400687410b2a00849a5803500ce174c3ff800703ae041c30a802b0b1600444e489cd128226ec4ce881d008e1e7434987f725c215e44da84c50ac211642104011801600d438c87ff00ce28548d28835136a0e2c00d83f510fe0a1c0088bb1057a5634a5980f9022e52dcae18b968057002c3ff85d300ce03bc07a84590b82170c0158835071606ea015c00b139227344a0899d08ea011c1f0859e800f00340a88113000e158c07a4007801600340a880350ffe019c2c580830502079c98489b5030a1f3c41880fd13961e7445b93610332001c1fa402180161c642ca87470e82001450a800d0c1a141c0d284bd098205442c5803b00562ec42958021126624d48e086a3277232e4440879d286226d2010c00b1762020c01092ef12a247049dc402ba4be024420687b91bed00860058a1517620f8ca29804107061a4c3eb83f4802b23344da4005899a4d2c00580350ba6019c006804f03ae1854071805301de13342f58021222600ac1fa8d09136a1f64447818b297a1fa43dc8015036e00240a080048057175401a8615142a48e402d87bd02e237dc1fb80e9136a212407583c68043002c01a87ff00ce00345d8887f07ea00ac3dd80208057002c0718053142a00ac28c872d0016014c02784cd0c76118c07f80f5010a0d34076402b8016038c02984cd002a06dc026805e8043002c02984cd0a2e005405583fb0641003600680210016013c02980e30a0a041c0154021801600844178049136a0e4c016803500ce174c3ff93e11392272c8e08941137622dc40e800b0f3a174c033800d004218540c1812f240221242d3847b08ea0f846fb8bb10b0a14ec1e68199023210b2024c00b001a008430a8a15105e00b401a80670ffe006c1fa887f00921c5c5d840498016174c033818310fe02445d88df71b0e007c3ce8163034a141c40e8889243500b64ba800d8016008430a8a15105e2794028858929b200344b183ab229a00b40248035145e00e40d180eb2be5012600580510b12536403387ff00365b3c1fa40398756202c5178a23050e16cc2e182f30342103c4158a070abd00b6005882f13ca014400680c514265c2c0758287018e23340bf402b834a18442d780f48047041401185c30a0e595c1c340298016116c2e980a702360472011c507020a37ec1c340218042) (ReplayFast.packedGroup 5 0x27ec2668b2d0b3600ac58d80eb0071002600d80090a0e000c028975d03662cb4591803d00422c6c4a4981d0bc61a8c1fa800b16490146001801b085a4d2a01ac507000900060e880008007000c01a400b8d42002a027c0f30015013631e8000809727f40004049a88a0002023d1f5001501169b3800080870004727800a80834c74000403f801602e4000403d8166002a01bc34f000100ce91f8000805f515c000402d81460002015d6f3000100a6050800a804f593400040259c6a0002011c08d0015008603e800a803b172c005401986c6000200bc06b0001004e029800a80230144005400d87220002002c00100320014003c00306cd00160018005006a4d2c0f040058016001408380f50b5e0044167800d029a001c009400d820e03d42328017001a03740e78003006a041c07a80170df20044006829b08ca037406b86c102fe280c0f98b40801b000c00080350296076c080817f00d6003200bc0030022041c07a85bb01de00d400b82170296025494584ff0bd21f9c08440178022041c07a84650b7603bc06b80dd036e13fc3f487e7111a255a008c003006a4d2c000801100d6005c0bf4011802203c40de9086802700445a780d701a2008c3798a49005e00943a84011800600440bf803503664d2c06340118006004c008801b0b2600d2009c0130036005e04c81ce8027002c00080532f5a002c0d980530379004600d81b30012041c0f0814c801b4e3c00540098802000e000800306fe0fd401b808a80070044192800b0002000c02780530012205c1bf83f50276023c04a809f0022109a004c00b000200440108003009e014c2828055099a003440b814b01d6004c004866b10f2113c0428b4b0af25b145ee837f10920e7c1fa401381f6197c47040118016000c02788170282004404d8299002d00460008093001600040108003009e014c282805500ce3a6c836801102fe276c1b1800910f22c8a008c03f0001000e001800b0002019c010803f2aae01ac0bf40038042205c001801101360c6c0138df70036035c09a401180260004143837f102e027c07c86cd003600cc1fa817f0666283403580112106041c021812e8007205c0014013805a00ac000810f0052008402083f5007a0ccc0bf806b003a004c021c00100d60084a9e836301c101061bf8000807b205c1438ac1040a050c00bc0170152238201bc8170042039c064844a805700040158020805b00040108019085900a60008817013e00840148063005700642834029aeba008600681e10002205c9068e35076600da006c001001a0064112400d801a205c5568036801b002c000800d00ce006c00f81d70042))) (q (ReplayFast.packedGroup 4 0x1600d8001000a000c004800f001a060c9a580912752164c10b879b10c616542c58013005a01a4011802915322ae449988b313321f1c1fa86f5016a0054019817f1abe2e82007c00300020024003934b2eba024452e8b5527522f9402180ce8017006c01a8000800b00042ec80028003000c0048011001600140078beb009a2e8c00083f501ca07845a7812f14e64924048830312a24ea40238bde801f000c0048017001e258c47f80050022000402283f500321534072946f12be0c040b4804b17410066004800300220004022800f12ce22dc2c48163005e4a0c0728b428003000c000817f000a006407281e08033000c3db8a97025e009404893a90dfd005e0048003001e259c45b8589000205fc008800b14ba2ea4017816308964db2000c0030022002c00b80190002009c00e80e516a9007600180e500810066004801100162fac5d18049006e00ec5a740118006039400e40018012004400b8019000100760f083ab00490016266800501ed002e00187d5109e478c0f0801e8013000c00480e516250026001800b00122c9c591800f12c600b49348b2c8017006c002850300122c9c4fd801d1eba25a44ce800b0042000c00284cd27ce213c3ea87190e7a1d0c00a4021801615a4b6b400b80060024593801d003600142818f5d12c6) (q (ReplayFast.packedGroup 1 0x10b2002c00b0012001c0018001001e4d2c04893a9000a2d345a5804f02d200fc1fa981d168500160058009000600049a58091275200145ea80430061) (ReplayFast.packedGroup 0 0x14001934b0001001600280010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40392 : (runProg 6 (evenMask 217) (s40392,get4 s40392 0) p40392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h76 h78 h87 h88 h92 h93 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3117 45),Z7406,(R u1 Z3 1)⟩,⟨Z907,(R (R Z4064 u22 22) u76 76),Z907,Z907⟩,⟨Z1779,Z5346,Z1779,Z1779⟩,⟨Z2475,Z6640,Z2475,Z2475⟩⟩,⟨⟨Z158,Z3323,(R Z7674 u88 88),Z158⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4324 u22 22),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1973,Z6022,Z1973,Z1973⟩,⟨(R u113 Z2603 113),(R Z6792 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3575,Z333,Z333⟩,⟨(R u30 Z1313 30),Z4871,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2081,Z6220,Z2081,Z2081⟩,⟨Z2775,(R Z7021 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨(R u30 (R (R (R Z1540 u14 14) u22 22) u29 29) 30),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u30 (R (R (R Z1540 u14 14) u22 22) u29 29) 30),(R u30 (R (R (R Z1540 u14 14) u22 22) u29 29) 30)⟩,⟨(R u43 Z2243 43),(R Z6404 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2887,(R Z7296 u16 16),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3195,(R Z7449 u92 92),(R u65 Z26 65)⟩,⟨(R Z957 u23 23),(R (R Z4138 u14 14) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1840,(R Z5469 u22 22),Z1840,Z1840⟩,⟨(R u49 Z2495 49),Z6680,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3384,(R Z7732 u64 64),(R Z191 u76 76)⟩,⟨(R Z1144 u88 88),Z4512,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,Z6080,Z1993,Z1993⟩,⟨(R Z2653 u60 60),(R (R Z6828 u64 64) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z360,Z3616,Z360,Z360⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z4913 u14 14) u76 76) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2097,(R Z6264 u16 16),Z2097,Z2097⟩,⟨Z2801,(R (R Z7117 u64 64) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R Z591 u16 16),Z3831,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1604,(R (R Z5132 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u45 Z2307 45),(R Z6446 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2965,(R Z7327 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R Z7524 u92 92),(R u1 Z43 1)⟩,⟨Z991,(R (R Z4165 u14 14) u78 78),Z991,Z991⟩,⟨Z1876,Z5826,Z1876,Z1876⟩,⟨(R u113 Z2518 113),Z6726,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3463,(R Z7763 u92 92),Z244⟩,⟨(R (R u87 Z1197 87) u88 88),Z4692,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2032,Z6120,Z2032,Z2032⟩,⟨(R u124 Z2674 124),Z6870,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z390,Z3672,Z390,Z390⟩,⟨Z1401,(R (R Z5060 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2178,(R Z6304 u88 88),Z2178,Z2178⟩,⟨(R u87 Z2829 87),(R (R Z7187 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z752,Z3878,Z752,Z752⟩,⟨(R u30 Z1626 30),(R (R Z5160 u14 14) u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2325 109),(R Z6494 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2990,(R (R Z7355 u16 16) u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3301 124),(R (R Z7633 u88 88) u92 92),(R u1 Z91 1)⟩,⟨Z1007,(R Z4196 u22 22),Z1007,Z1007⟩,⟨(R u109 Z1925 109),Z5980,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2550 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3517,(R Z7841 u64 64),(R Z295 u78 78)⟩,⟨Z1278,(R (R Z4763 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2059,(R Z6172 u16 16),Z2059,Z2059⟩,⟨Z2745,(R (R Z6922 u16 16) u92 92),Z2745,Z2745⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨Z1427,(R (R Z5080 u14 14) u78 78),Z1427,Z1427⟩,⟨(R u43 Z2225 43),(R Z6356 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2859,(R Z7253 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z3984,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1731,(R (R Z5179 u14 14) u78 78),Z1731,Z1731⟩,⟨(R Z2381 u78 78),(R Z6558 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u107 Z3044 107),(R Z7383 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3139 109),(R Z7428 u88 88),(R u1 Z8 1)⟩,⟨Z922,(R Z4092 u76 76),Z922,Z922⟩,⟨Z1784,Z5373,Z1784,Z1784⟩,⟨Z2479,(R Z6650 u64 64),Z2479,Z2479⟩⟩,⟨⟨Z162,Z3339,(R Z7678 u88 88),Z162⟩,⟨(R u87 Z1071 87),(R Z4342 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1980,Z6036,Z1980,Z1980⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3585,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1319 30),Z4879,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2085,(R Z6234 u16 16),Z2085,Z2085⟩,⟨Z2779,(R Z7030 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z3813,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),(R (R Z5118 u14 14) u78 78),(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u43 Z2249 43),Z6420,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2891 u88 88),(R Z7305 u16 16),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3208 u94 94),Z7468,(R u65 Z30 65)⟩,⟨(R u87 Z968 87),(R (R Z4149 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,(R Z5504 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2506 113),Z6690,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3392,(R (R Z7747 u64 64) u92 92),(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),Z4572,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2003,Z6090,Z2003,Z2003⟩,⟨Z2661,(R Z6841 u92 92),Z2661,Z2661⟩⟩,⟨⟨Z369,Z3632,Z369,Z369⟩,⟨Z1364,(R (R (R Z4917 u14 14) u76 76) u78 78),Z1364,Z1364⟩,⟨Z2101,(R Z6274 u16 16),Z2101,Z2101⟩,⟨(R Z2812 u23 23),Z7159,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 Z657 109),Z3843,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,(R (R Z5137 u14 14) u78 78),Z1608,Z1608⟩,⟨(R u45 Z2311 45),(R Z6464 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z2973 124),(R (R Z7335 u16 16) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3261,(R (R Z7530 u64 64) u92 92),(R u65 Z63 65)⟩,⟨Z995,(R (R Z4170 u14 14) u78 78),Z995,Z995⟩,⟨Z1882,Z5954,Z1882,Z1882⟩,⟨Z2522,(R Z6738 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R Z270 u22 22),Z3488,Z7805,(R Z270 u22 22)⟩,⟨Z1219,(R (R (R Z4733 u14 14) u76 76) u78 78),Z1219,Z1219⟩,⟨Z2047,(R Z6132 u92 92),Z2047,Z2047⟩,⟨(R u49 Z2688 49),(R Z6877 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3682,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1409 u92 92),(R (R Z5065 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2202,Z6318,Z2202,Z2202⟩,⟨(R u87 Z2833 87),Z7196,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z758,Z3882,Z758,Z758⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5165 u14 14) u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3011 43),(R (R Z7359 u16 16) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3305,(R (R Z7646 u88 88) u92 92),(R u65 Z116 65)⟩,⟨Z1018,Z4220,Z1018,Z1018⟩,⟨Z1943,(R Z5992 u92 92),Z1943,Z1943⟩,⟨(R u113 Z2554 113),(R Z6772 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3524,(R Z7850 u64 64),(R Z299 u78 78)⟩,⟨Z1284,Z4791,Z1284,Z1284⟩,⟨Z2063,Z6184,Z2063,Z2063⟩,⟨(R Z2758 u22 22),(R Z6928 u16 16),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z475,Z3761,Z475,Z475⟩,⟨(R u93 Z1503 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2229 107),Z6374,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2865 u64 64),(R Z7277 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3997,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,(R (R Z5185 u14 14) u78 78),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6566 u64 64) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3089 124),(R (R Z7387 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),(R (R Z7433 u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z927,(R (R Z4122 u14 14) u78 78),Z927,Z927⟩,⟨(R u107 Z1815 107),Z5382,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2483,Z6664,Z2483,Z2483⟩⟩,⟨⟨Z177,Z3357,(R Z7682 u88 88),Z177⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4366 u22 22),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1985,Z6050,Z1985,Z1985⟩,⟨Z2626,Z6813,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z345 87),Z3602,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1326 30),Z4899,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2089,(R Z6242 u16 16),Z2089,Z2089⟩,⟨Z2783,(R (R Z7058 u16 16) u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z558 107),Z3818,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,(R (R Z5122 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6428,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2916,(R Z7314 u16 16),Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z35,(R Z3232 u64 64),(R Z7478 u64 64),Z35⟩,⟨Z972,(R (R Z4154 u14 14) u78 78),Z972,Z972⟩,⟨Z1862,Z5775,Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z6705 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3417,(R Z7754 u92 92),(R u65 Z225 65)⟩,⟨(R u87 Z1189 87),Z4596,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2015,(R Z6100 u64 64),Z2015,Z2015⟩,⟨(R u124 Z2665 124),(R Z6845 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3641,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1382,(R (R Z4960 u22 22) u76 76),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2818,(R Z7173 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3854,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z5151 u14 14) u78 78),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 Z2316 109),(R Z6474 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,(R (R Z7339 u16 16) u88 88),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3292,(R (R Z7577 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z999,(R (R Z4175 u14 14) u78 78),Z999,Z999⟩,⟨Z1886,Z5962,Z1886,Z1886⟩,⟨(R u49 Z2526 49),(R Z6748 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3495,(R Z7822 u64 64),Z276⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z4753 u14 14) u22 22) u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2051,Z6152,Z2051,Z2051⟩,⟨(R u113 Z2713 113),(R Z6885 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3707,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1414,(R (R Z5069 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2206,Z6330,Z2206,Z2206⟩,⟨Z2843,(R (R Z7228 u88 88) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z775,Z3886,Z775,Z775⟩,⟨(R (R Z1674 u92 92) u94 94),(R (R Z5170 u14 14) u78 78),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u45 Z2335 45),(R Z6538 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3019 43),(R Z7372 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3309 124),(R (R Z7650 u88 88) u92 92),(R u65 Z126 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4246,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R u113 Z2558 113),(R Z6776 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,Z3547,Z318,Z318⟩,⟨(R u93 Z1292 93),Z4797,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R Z6194 u92 92),Z2067,Z2067⟩,⟨Z2764,Z6966,Z2764,Z2764⟩⟩,⟨⟨Z495,Z3765,Z495,Z495⟩,⟨(R u93 Z1510 93),(R (R (R Z5090 u14 14) u22 22) u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2234 107),Z6384,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2869,Z7285,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4020,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R (R Z5192 u14 14) u78 78),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6610,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3099 124),(R Z7392 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u30 Z3167 30),(R Z7443 u64 64),(R u65 Z22 65)⟩,⟨Z932,(R (R (R Z4129 u14 14) u22 22) u78 78),Z932,Z932⟩,⟨(R u107 Z1828 107),Z5413,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2490 49),(R Z6672 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3376,(R Z7695 u92 92),Z186⟩,⟨Z1131,Z4476,Z1131,Z1131⟩,⟨Z1989,(R Z6064 u92 92),Z1989,Z1989⟩,⟨(R Z2649 u60 60),(R Z6824 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z354,Z3609,Z354,Z354⟩,⟨Z1353,(R (R (R Z4908 u14 14) u76 76) u78 78),Z1353,Z1353⟩,⟨Z2093,(R Z6250 u16 16),Z2093,Z2093⟩,⟨Z2787,(R Z7066 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z3826,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z5128 u14 14) u78 78),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2299 45),Z6438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2937 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,(R (R Z7502 u88 88) u92 92),(R u1 Z39 1)⟩,⟨Z982,(R (R Z4159 u14 14) u78 78),Z982,Z982⟩,⟨Z1869,Z5797,Z1869,Z1869⟩,⟨(R u113 Z2514 113),(R Z6715 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3436,(R Z7759 u92 92),(R u65 Z232 65)⟩,⟨(R u87 Z1193 87),Z4624,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,Z6110,Z2021,Z2021⟩,⟨(R u124 Z2669 124),(R Z6862 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z383,Z3656,Z383,Z383⟩,⟨Z1386,(R Z5019 u76 76),Z1386,Z1386⟩,⟨Z2169,(R (R Z6292 u16 16) u64 64),Z2169,Z2169⟩,⟨(R u87 Z2822 87),(R Z7181 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z748 u16 16),Z3873,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1616 87),(R (R Z5156 u14 14) u78 78),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2321 109),(R Z6482 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2986 124),(R (R Z7343 u16 16) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3297 124),Z7612,(R u65 Z71 65)⟩,⟨Z1003,(R (R Z4183 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1890,Z5972,Z1890,Z1890⟩,⟨(R u49 Z2530 49),(R Z6763 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3501,Z7834,Z286⟩,⟨(R Z1227 u22 22),(R (R Z4759 u14 14) u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2055,Z6160,Z2055,Z2055⟩,⟨(R u113 Z2720 113),(R Z6900 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3715,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R (R Z5075 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u43 Z2221 43),Z6342,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2850,(R Z7238 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z813,Z3966,Z813,Z813⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5174 u14 14) u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6548 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7377 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3319,(R Z7667 u88 88),Z139⟩,⟨(R (R Z1040 u88 88) u92 92),Z4280,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1966,Z6014,Z1966,Z1966⟩,⟨(R u49 Z2579 49),(R Z6781 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3555,Z328,Z328⟩,⟨Z1307,(R Z4809 u22 22),Z1307,Z1307⟩,⟨Z2077,Z6210,Z2077,Z2077⟩,⟨Z2771,(R Z6995 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3774,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R (R Z5095 u14 14) u22 22) u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u107 Z2238 107),Z6392,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2877,(R Z7292 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z883,Z4048,Z883,Z883⟩,⟨Z1772,(R Z5321 u22 22),Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6625 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7397 u16 16) u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3119 45),(R Z7410 u64 64),(R u1 Z4 1)⟩,⟨(R Z908 u22 22),(R Z4076 u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1780,Z5348,Z1780,Z1780⟩,⟨Z2476,Z6642,Z2476,Z2476⟩⟩,⟨⟨Z159,Z3324,(R Z7675 u88 88),Z159⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4332 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨(R u113 Z2604 113),(R Z6794 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3578,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1314 30),Z4872,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2082,Z6222,Z2082,Z2082⟩,⟨Z2776,Z7024,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z519 43),Z3800,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u43 Z2244 43),Z6406,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2888 u88 88),(R (R Z7297 u16 16) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3205,(R Z7451 u92 92),(R u65 Z27 65)⟩,⟨(R Z958 u23 23),(R (R Z4140 u14 14) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1849,(R Z5482 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2496 49),Z6682,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3385,(R Z7741 u92 92),(R Z192 u76 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4556,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1994,Z6082,Z1994,Z1994⟩,⟨(R Z2654 u60 60),(R Z6829 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z363,Z3618,Z363,Z363⟩,⟨Z1360,(R (R (R Z4914 u14 14) u76 76) u78 78),Z1360,Z1360⟩,⟨Z2098,(R Z6266 u16 16),Z2098,Z2098⟩,⟨Z2804,(R Z7131 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,⟨Z1605,(R (R Z5133 u14 14) u78 78),Z1605,Z1605⟩,⟨(R u45 Z2308 45),(R Z6450 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2968 u60 60),(R (R Z7331 u16 16) u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3252,(R Z7525 u92 92),(R u1 Z44 1)⟩,⟨Z992,(R (R Z4166 u14 14) u78 78),Z992,Z992⟩,⟨Z1877,Z5828,Z1877,Z1877⟩,⟨(R u113 Z2519 113),(R Z6730 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3464,(R (R Z7765 u64 64) u92 92),Z247⟩,⟨(R (R u87 Z1198 87) u88 88),Z4716,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2043,(R Z6124 u88 88),Z2043,Z2043⟩,⟨Z2677,Z6871,Z2677,Z2677⟩⟩,⟨⟨Z392,Z3675,Z392,Z392⟩,⟨Z1403,(R (R Z5061 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2197,Z6306,Z2197,Z2197⟩,⟨Z2830,Z7191,Z2830,Z2830⟩⟩,⟨⟨Z753,Z3879,Z753,Z753⟩,⟨(R u30 Z1627 30),(R (R Z5161 u14 14) u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2326 109),Z6502,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2991,(R (R Z7356 u16 16) u92 92),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3302 124),(R Z7638 u88 88),(R u1 Z100 1)⟩,⟨Z1008,Z4206,Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R Z5984 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2551 113),(R Z6768 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z3519,Z7843,Z296⟩,⟨(R Z1279 u29 29),(R (R Z4764 u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨Z2748,(R Z6924 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1430,(R (R Z5081 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6358,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2861 u64 64),(R Z7255 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z827 u78 78),Z3988,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,(R (R Z5181 u14 14) u78 78),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7384 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3141 93) 109),(R Z7429 u88 88),(R u1 Z9 1)⟩,⟨Z923,(R Z4108 u76 76),Z923,Z923⟩,⟨(R u43 Z1789 43),Z5376,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2480,Z6654,Z2480,Z2480⟩⟩,⟨⟨Z164,Z3351,(R Z7679 u88 88),Z164⟩,⟨(R u87 Z1072 87),(R Z4354 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1981,(R Z6038 u16 16),Z1981,Z1981⟩,⟨(R u113 Z2614 113),(R Z6805 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3598,Z341,Z341⟩,⟨(R u30 Z1320 30),Z4884,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2086,(R Z6236 u16 16),Z2086,Z2086⟩,⟨Z2780,(R Z7035 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z554 107),Z3814,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R (R Z5119 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u43 Z2251 43),Z6422,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2892 u88 88),(R (R Z7306 u16 16) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3209 u94 94),(R Z7473 u64 64),(R u65 Z31 65)⟩,⟨(R u87 Z969 87),(R (R Z4150 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1858,Z5609,Z1858,Z1858⟩,⟨(R u113 Z2507 113),Z6694,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3399,(R Z7749 u92 92),(R u1 Z200 1)⟩,⟨(R u87 Z1186 87),Z4584,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2006,Z6092,Z2006,Z2006⟩,⟨(R u124 Z2662 124),(R Z6842 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z372,Z3635,Z372,Z372⟩,⟨Z1365,(R (R (R Z4919 u14 14) u76 76) u78 78),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2813 u23 23),Z7160,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 Z659 109),Z3845,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R (R Z5148 u14 14) u78 78),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u109 Z2313 109),(R Z6466 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2975 124),(R (R Z7336 u16 16) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3262,Z7552,(R u65 Z64 65)⟩,⟨Z996,(R (R Z4172 u14 14) u78 78),Z996,Z996⟩,⟨Z1883,Z5956,Z1883,Z1883⟩,⟨(R u49 Z2523 49),Z6742,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3489,(R Z7807 u64 64),(R (R Z271 u14 14) u22 22)⟩,⟨Z1220,(R Z4735 u76 76),Z1220,Z1220⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨(R u49 Z2694 49),(R Z6880 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3683,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),(R (R Z5066 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2203,Z6322,Z2203,Z2203⟩,⟨Z2834,Z7200,Z2834,Z2834⟩⟩,⟨⟨Z772,Z3883,Z772,Z772⟩,⟨Z1661,(R (R Z5166 u14 14) u78 78),Z1661,Z1661⟩,⟨(R u45 Z2331 45),Z6514,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3015 43),(R (R Z7360 u16 16) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3306,(R (R Z7647 u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z1019,Z4224,Z1019,Z1019⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨(R u113 Z2555 113),(R Z6773 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3525,Z300,Z300⟩,⟨(R u93 Z1286 93),Z4792,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2064,(R Z6186 u88 88),Z2064,Z2064⟩,⟨(R Z2759 u22 22),(R Z6929 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z480 u14 14),Z3762,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1504 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2230 107),Z6378,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2866 u64 64),Z7278,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4000,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z5186 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6602,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3090 124),(R Z7388 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),(R Z7434 u92 92),(R u65 Z19 65)⟩,⟨Z928,(R (R Z4124 u14 14) u78 78),Z928,Z928⟩,⟨(R u107 Z1818 107),Z5398,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2484,Z6666,Z2484,Z2484⟩⟩,⟨⟨Z179,Z3372,(R (R Z7684 u64 64) u88 88),Z179⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4368 u22 22),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1986,(R Z6054 u88 88),Z1986,Z1986⟩,⟨Z2628,(R (R Z6819 u88 88) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),Z3603,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1341,(R (R (R Z4904 u14 14) u76 76) u78 78),Z1341,Z1341⟩,⟨Z2090,(R Z6244 u16 16),Z2090,Z2090⟩,⟨Z2784,(R Z7061 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R Z559 u76 76),Z3820,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1591,(R (R Z5123 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u107 Z2273 107),Z6430,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2921 113),(R Z7315 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3234 u64 64),(R Z7482 u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z979 87),(R (R Z4156 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1863,Z5789,Z1863,Z1863⟩,⟨(R u113 Z2511 113),(R Z6706 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3432,(R Z7755 u92 92),(R u65 Z226 65)⟩,⟨(R u87 Z1190 87),Z4600,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,Z6102,Z2017,Z2017⟩,⟨Z2666,(R Z6846 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R Z379 u16 16),Z3652,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1383,(R (R Z4961 u22 22) u76 76),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,(R (R Z7176 u16 16) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z724,Z3861,Z724,Z724⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z5152 u14 14) u78 78),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 Z2317 109),(R Z6476 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2983 124),(R (R Z7340 u16 16) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3293,(R Z7590 u92 92),(R u65 Z68 65)⟩,⟨Z1000,(R (R Z4176 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1887,Z5964,Z1887,Z1887⟩,⟨(R u49 Z2527 49),(R Z6754 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3496,(R Z7829 u64 64),Z277⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z4755 u14 14) u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2052,Z6154,Z2052,Z2052⟩,⟨(R u113 Z2714 113),(R Z6889 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1415,(R (R Z5071 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2212 43),Z6332,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2844,(R Z7232 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z776,(R (R Z3902 u14 14) u78 78),Z776,Z776⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R Z5171 u14 14) u78 78),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2337 45),(R Z6542 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7373 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3314,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4248,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,Z6008,Z1962,Z1962⟩,⟨Z2574,(R Z6777 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R Z321 u23 23),Z3550,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u93 Z1293 93),(R Z4800 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z6202,Z2068,Z2068⟩,⟨Z2768,(R Z6976 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z505,Z3767,Z505,Z505⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R (R Z5092 u14 14) u22 22) u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u107 Z2235 107),Z6386,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2871,(R Z7286 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4032,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R Z5209 u22 22),Z1769,Z1769⟩,⟨Z2435,Z6614,Z2435,Z2435⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7393 u16 16),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u30 Z3176 30),(R Z7445 u92 92),(R u65 Z23 65)⟩,⟨Z933,(R (R (R Z4130 u14 14) u22 22) u78 78),Z933,Z933⟩,⟨(R u107 Z1830 107),(R Z5433 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2491 49),Z6674,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3378,(R (R Z7696 u64 64) u92 92),(R Z188 u76 76)⟩,⟨Z1140,Z4480,Z1140,Z1140⟩,⟨Z1990,Z6074,Z1990,Z1990⟩,⟨(R Z2650 u60 60),(R Z6825 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z356,Z3610,Z356,Z356⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z4909 u14 14) u76 76) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2094,(R (R Z6254 u16 16) u92 92),Z2094,Z2094⟩,⟨Z2789,(R (R Z7067 u16 16) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R Z588 u16 16),Z3827,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1601 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2300 45),Z6440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2942,(R (R Z7320 u16 16) u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3238,(R Z7506 u88 88),(R u1 Z40 1)⟩,⟨Z986,(R (R Z4160 u14 14) u78 78),Z986,Z986⟩,⟨Z1873,Z5807,Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z6719 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3437,(R Z7760 u92 92),(R u65 Z233 65)⟩,⟨(R u87 Z1194 87),Z4636,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2022,Z6114,Z2022,Z2022⟩,⟨(R u124 Z2671 124),Z6863,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z384,Z3658,Z384,Z384⟩,⟨Z1397,(R Z5045 u76 76),Z1397,Z1397⟩,⟨Z2175,Z6294,Z2175,Z2175⟩,⟨(R u87 Z2823 87),(R Z7182 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z749 u16 16),Z3874,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,(R (R Z5157 u14 14) u78 78),Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R Z6484 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z2987 124),(R Z7351 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z87,Z3298,(R Z7617 u64 64),Z87⟩,⟨Z1004,(R (R Z4184 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u45 Z1892 45),Z5974,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2531 49),(R Z6764 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3505,(R Z7836 u64 64),Z289⟩,⟨Z1254,(R (R Z4760 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2056,Z6162,Z2056,Z2056⟩,⟨Z2731,(R Z6918 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z443 65),Z3716,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1421,(R (R Z5076 u14 14) u78 78),Z1421,Z1421⟩,⟨(R u43 Z2222 43),(R Z6346 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2852,Z7240,Z2852,Z2852⟩⟩,⟨⟨Z823,(R Z3976 u76 76),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5176 u14 14) u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6550 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3037 107),(R Z7378 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z141,Z3320,(R Z7668 u88 88),Z141⟩,⟨(R (R Z1041 u88 88) u92 92),Z4284,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1967,Z6016,Z1967,Z1967⟩,⟨(R u49 Z2588 49),(R Z6783 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3557,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1308 30),Z4834,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2078,Z6214,Z2078,Z2078⟩,⟨Z2772,(R Z6999 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R Z509 u76 76),Z3793,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R u93 Z1517 93) u94 94),(R (R (R Z5096 u14 14) u22 22) u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u107 Z2239 107),Z6394,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2878,(R Z7293 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z904 u22 22),(R (R (R Z4050 u14 14) u76 76) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1773,(R Z5323 u22 22),Z1773,Z1773⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6626 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7399 u88 88),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3134 109),(R Z7422 u64 64),(R u1 Z5 1)⟩,⟨Z920,(R Z4084 u76 76),Z920,Z920⟩,⟨Z1781,Z5350,Z1781,Z1781⟩,⟨Z2477,Z6646,Z2477,Z2477⟩⟩,⟨⟨Z160,Z3325,(R Z7676 u88 88),Z160⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4336 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨(R u113 Z2605 113),(R Z6796 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3581,Z335,Z335⟩,⟨Z1317,Z4876,Z1317,Z1317⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨Z2777,(R Z7026 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z522 43),Z3810,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R (R (R Z1543 u14 14) u22 22) u29 29) 30),(R (R Z5115 u14 14) u78 78),(R u30 (R (R (R Z1543 u14 14) u22 22) u29 29) 30),(R u30 (R (R (R Z1543 u14 14) u22 22) u29 29) 30)⟩,⟨(R u43 Z2246 43),(R Z6410 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2889 u88 88),(R Z7301 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3206 u94 94),(R (R Z7452 u64 64) u92 92),(R u65 Z28 65)⟩,⟨(R Z959 u23 23),(R (R Z4142 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,(R Z5484 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2499 49),Z6684,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3388,(R Z7742 u92 92),(R Z193 u76 76)⟩,⟨(R Z1146 u94 94),Z4560,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1995,Z6084,Z1995,Z1995⟩,⟨(R u124 Z2659 124),Z6833,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z365,Z3619,Z365,Z365⟩,⟨Z1361,(R (R (R Z4915 u14 14) u76 76) u78 78),Z1361,Z1361⟩,⟨Z2099,(R Z6270 u16 16),Z2099,Z2099⟩,⟨(R Z2810 u23 23),(R Z7151 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u45 Z631 45),Z3835,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1606 87),(R (R Z5134 u14 14) u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2309 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2971,(R (R Z7332 u16 16) u88 88),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3258,(R Z7526 u92 92),(R u1 Z45 1)⟩,⟨Z993,(R (R Z4167 u14 14) u78 78),Z993,Z993⟩,⟨Z1879,Z5838,Z1879,Z1879⟩,⟨(R u113 Z2520 113),(R Z6732 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3465,(R (R Z7768 u64 64) u92 92),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4720,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,⟨Z2681,Z6872,Z2681,Z2681⟩⟩,⟨⟨Z394,Z3677,Z394,Z394⟩,⟨(R Z1407 u92 92),(R (R Z5063 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2200,(R Z6310 u92 92),Z2200,Z2200⟩,⟨(R u87 Z2831 87),(R Z7192 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z755,Z3880,Z755,Z755⟩,⟨Z1630,(R (R Z5163 u14 14) u78 78),Z1630,Z1630⟩,⟨(R u109 Z2327 109),Z6506,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2997,(R (R Z7357 u16 16) u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3303 124),(R (R Z7642 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1009,Z4208,Z1009,Z1009⟩,⟨(R u109 Z1931 109),Z5986,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2552 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3521,(R Z7845 u64 64),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z4766 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2061,Z6178,Z2061,Z2061⟩,⟨(R Z2756 u22 22),(R Z6926 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z463,Z3759,Z463,Z463⟩,⟨(R Z1435 u60 60),(R (R Z5082 u14 14) u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2227 107),(R Z6362 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2862 u64 64),(R (R Z7256 u64 64) u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z828 u76 76),(R Z3990 u22 22),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1743,(R (R Z5182 u14 14) u78 78),Z1743,Z1743⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6562 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3079 124),(R Z7385 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3143 109),(R Z7430 u88 88),(R u1 Z11 1)⟩,⟨Z924,(R Z4116 u76 76),Z924,Z924⟩,⟨(R u43 Z1801 43),Z5378,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2481,Z6658,Z2481,Z2481⟩⟩,⟨⟨Z173,Z3352,(R Z7680 u88 88),Z173⟩,⟨(R u93 Z1076 93),(R Z4356 u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1982,(R Z6040 u16 16),Z1982,Z1982⟩,⟨(R u113 Z2616 113),(R Z6808 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3599,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1324 30),Z4885,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2087,(R Z6238 u16 16),Z2087,Z2087⟩,⟨Z2781,(R Z7037 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z556 107),Z3816,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,(R (R Z5120 u14 14) u78 78),Z1578,Z1578⟩,⟨(R u107 Z2269 107),Z6424,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2893,(R (R Z7308 u16 16) u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3210 u94 94),Z7474,(R u65 Z32 65)⟩,⟨Z970,(R (R Z4151 u14 14) u78 78),Z970,Z970⟩,⟨Z1859,Z5611,Z1859,Z1859⟩,⟨(R u113 Z2508 113),Z6696,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3412,(R Z7750 u92 92),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),Z4588,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2009,Z6094,Z2009,Z2009⟩,⟨(R u124 Z2663 124),(R Z6843 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3637,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1371,(R (R (R Z4920 u14 14) u76 76) u78 78),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2815,(R Z7162 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3847,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1610 93),(R (R Z5149 u14 14) u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2314 109),(R Z6468 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2976 124),(R (R Z7337 u16 16) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3263,(R Z7556 u64 64),(R u65 Z65 65)⟩,⟨Z997,(R (R Z4173 u14 14) u78 78),Z997,Z997⟩,⟨Z1884,Z5958,Z1884,Z1884⟩,⟨(R u49 Z2524 49),Z6743,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3491,(R Z7816 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨Z1221,(R (R Z4751 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2049,Z6142,Z2049,Z2049⟩,⟨(R u113 Z2708 113),(R Z6882 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3684,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1411 u92 92),(R (R Z5067 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2204,Z6324,Z2204,Z2204⟩,⟨Z2840,(R Z7201 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z773,Z3884,Z773,Z773⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5167 u14 14) u78 78),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2332 45),Z6518,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3016 43),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3307 124),(R (R Z7648 u88 88) u92 92),(R u65 Z118 65)⟩,⟨Z1025,Z4232,Z1025,Z1025⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨(R u113 Z2556 113),(R Z6774 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3545,Z309,Z309⟩,⟨(R u93 Z1287 93),Z4794,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2065,(R Z6188 u88 88),Z2065,Z2065⟩,⟨(R Z2760 u22 22),(R Z6930 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z484 u14 14),Z3763,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1505 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2232 107),Z6380,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2867,Z7279,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4012,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z5188 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6606,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3092 124),(R Z7389 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),Z7436,(R u65 Z20 65)⟩,⟨Z929,(R (R Z4126 u14 14) u78 78),Z929,Z929⟩,⟨(R u107 Z1819 107),Z5404,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2485,(R Z6669 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z180,Z3373,(R (R Z7686 u64 64) u88 88),Z180⟩,⟨Z1127,Z4456,Z1127,Z1127⟩,⟨Z1987,(R Z6056 u88 88),Z1987,Z1987⟩,⟨Z2641,(R Z6822 u88 88),Z2641,Z2641⟩⟩,⟨⟨Z348,Z3604,Z348,Z348⟩,⟨Z1342,(R (R (R Z4905 u14 14) u76 76) u78 78),Z1342,Z1342⟩,⟨Z2091,(R (R Z6246 u16 16) u88 88),Z2091,Z2091⟩,⟨Z2785,(R Z7062 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5125 u14 14) u78 78),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6432,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u113 Z2924 113),(R Z7316 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3235 u64 64),(R Z7487 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z980 87),(R (R Z4157 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1866,Z5791,Z1866,Z1866⟩,⟨(R u113 Z2512 113),(R Z6708 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3433,(R Z7757 u92 92),(R u65 Z227 65)⟩,⟨(R u87 Z1191 87),Z4616,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R Z6106 u16 16),Z2018,Z2018⟩,⟨Z2667,(R (R Z6847 u64 64) u92 92),Z2667,Z2667⟩⟩,⟨⟨Z380,Z3653,Z380,Z380⟩,⟨Z1384,(R Z4989 u76 76),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6286 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2820 87),(R Z7177 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z746 u16 16),Z3866,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1614 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2319 109),(R Z6478 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2984 124),(R (R Z7341 u16 16) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3295 124),(R Z7591 u92 92),(R u65 Z69 65)⟩,⟨Z1001,(R (R Z4181 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1888,(R Z5966 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2528 49),Z6758,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3498,(R Z7831 u64 64),Z283⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z4756 u14 14) u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2053,Z6156,Z2053,Z2053⟩,⟨(R u113 Z2718 113),Z6895,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R (R Z5072 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u43 Z2213 43),Z6334,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2846,(R Z7236 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z811,Z3906,Z811,Z811⟩,⟨Z1678,(R (R Z5172 u14 14) u78 78),Z1678,Z1678⟩,⟨(R u109 Z2356 109),(R Z6544 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7374 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R Z7661 u88 88),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),Z4252,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1964,Z6010,Z1964,Z1964⟩,⟨Z2575,(R (R Z6778 u16 16) u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z323 u23 23),Z3551,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u93 Z1299 93),(R Z4801 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2069,Z6206,Z2069,Z2069⟩,⟨Z2769,(R (R Z6981 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3769,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R (R Z5093 u14 14) u22 22) u78 78),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u107 Z2236 107),Z6388,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2872,Z7288,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4036,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z5210 u22 22),Z1770,Z1770⟩,⟨(R Z2456 u64 64),Z6618,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7394 u16 16) u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3179 u64 64),(R Z7447 u92 92),(R u65 Z24 65)⟩,⟨Z934,(R (R (R Z4131 u14 14) u22 22) u78 78),Z934,Z934⟩,⟨Z1833,(R Z5439 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2492 49),Z6676,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3380,Z7710,(R Z189 u76 76)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4484,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1991,Z6076,Z1991,Z1991⟩,⟨Z2651,(R Z6826 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z357,Z3613,Z357,Z357⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z4911 u14 14) u76 76) u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2095,(R (R Z6256 u16 16) u92 92),Z2095,Z2095⟩,⟨Z2792,Z7102,Z2792,Z2792⟩⟩,⟨⟨Z589,Z3829,Z589,Z589⟩,⟨(R u93 Z1602 93),(R (R Z5130 u14 14) u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2301 45),Z6442,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2946,(R (R Z7322 u16 16) u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3239,(R Z7507 u88 88),(R u1 Z41 1)⟩,⟨Z989,(R (R Z4162 u14 14) u78 78),Z989,Z989⟩,⟨Z1874,Z5818,Z1874,Z1874⟩,⟨(R u113 Z2516 113),(R Z6721 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3439,(R Z7761 u92 92),(R u65 Z237 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4644,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2025,Z6116,Z2025,Z2025⟩,⟨(R u124 Z2672 124),(R Z6868 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z386,Z3660,Z386,Z386⟩,⟨Z1398,(R (R Z5057 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2176,Z6296,Z2176,Z2176⟩,⟨Z2827,(R Z7183 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z750,Z3875,Z750,Z750⟩,⟨(R u87 Z1618 87),(R (R Z5158 u14 14) u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2323 109),(R Z6486 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z2988 124),(R (R Z7352 u16 16) u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z88,Z3299,(R Z7622 u64 64),Z88⟩,⟨Z1005,(R (R Z4186 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z5976,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2532 49),(R Z6765 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3506,Z7837,Z292⟩,⟨(R Z1275 u29 29),(R (R Z4761 u14 14) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2057,(R Z6166 u64 64),Z2057,Z2057⟩,⟨Z2734,(R Z6919 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R (R Z5078 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u43 Z2223 43),Z6350,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2853,(R Z7247 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z3978 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5177 u14 14) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),(R Z6552 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3041 107),(R Z7379 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z156,Z3321,(R (R Z7672 u64 64) u88 88),Z156⟩,⟨Z1042,Z4308,Z1042,Z1042⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨(R u49 Z2591 49),Z6787,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z330,Z3560,Z330,Z330⟩,⟨Z1311,Z4866,Z1311,Z1311⟩,⟨Z2079,Z6216,Z2079,Z2079⟩,⟨Z2773,(R (R Z7000 u64 64) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R Z510 u78 78),Z3794,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1518 93),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2240 107),(R Z6398 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2880,(R Z7294 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R Z905 u22 22),(R (R (R Z4052 u14 14) u76 76) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1774,(R Z5325 u22 22),Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),Z6630,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3105,(R Z7401 u92 92),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 Z3137 109),(R (R Z7424 u88 88) u92 92),(R u1 Z6 1)⟩,⟨Z921,(R Z4088 u76 76),Z921,Z921⟩,⟨Z1782,Z5353,Z1782,Z1782⟩,⟨Z2478,Z6648,Z2478,Z2478⟩⟩,⟨⟨Z161,Z3328,(R (R Z7677 u64 64) u88 88),Z161⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4340 u22 22),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1979,Z6034,Z1979,Z1979⟩,⟨(R u113 Z2612 113),Z6800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3582,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1318 30),Z4878,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2084,(R Z6230 u64 64),Z2084,Z2084⟩,⟨Z2778,Z7028,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z531 43),Z3811,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R (R (R Z1544 u14 14) u22 22) u29 29) 30),(R (R Z5117 u14 14) u78 78),(R u30 (R (R (R Z1544 u14 14) u22 22) u29 29) 30),(R u30 (R (R (R Z1544 u14 14) u22 22) u29 29) 30)⟩,⟨(R u43 Z2247 43),(R Z6412 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2890 u88 88),(R Z7302 u16 16),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3207 u94 94),Z7466,(R u65 Z29 65)⟩,⟨(R u87 Z967 87),(R (R Z4144 u14 14) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,(R Z5494 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2505 49),(R Z6686 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3390,(R Z7746 u92 92),Z194⟩,⟨(R (R Z1147 u88 88) u94 94),Z4568,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1996,Z6086,Z1996,Z1996⟩,⟨Z2660,(R Z6840 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z366,Z3620,Z366,Z366⟩,⟨Z1362,(R (R (R Z4916 u14 14) u76 76) u78 78),Z1362,Z1362⟩,⟨Z2100,(R Z6272 u16 16),Z2100,Z2100⟩,⟨(R Z2811 u23 23),Z7152,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u45 Z633 45),Z3842,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1607 87),(R (R Z5136 u14 14) u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2310 45),(R (R Z6456 u88 88) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2972 u60 60),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3260,(R Z7529 u92 92),(R u65 Z62 65)⟩,⟨Z994,(R (R Z4168 u14 14) u78 78),Z994,Z994⟩,⟨Z1880,Z5843,Z1880,Z1880⟩,⟨(R u113 Z2521 113),(R Z6736 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3467,(R Z7802 u64 64),(R Z269 u14 14)⟩,⟨Z1218,Z4732,Z1218,Z1218⟩,⟨Z2046,(R Z6130 u92 92),Z2046,Z2046⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z397,Z3680,Z397,Z397⟩,⟨(R Z1408 u92 92),(R (R Z5064 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2201,(R Z6312 u92 92),Z2201,Z2201⟩,⟨(R u87 Z2832 87),Z7194,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z756,Z3881,Z756,Z756⟩,⟨(R u30 Z1636 30),(R (R Z5164 u14 14) u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,(R (R Z7358 u16 16) u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3304,(R (R Z7645 u88 88) u92 92),(R u65 Z115 65)⟩,⟨Z1013,Z4216,Z1013,Z1013⟩,⟨(R u109 Z1936 109),(R Z5990 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2553 113),(R Z6771 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3522,(R Z7847 u64 64),(R Z298 u78 78)⟩,⟨Z1283,(R (R Z4767 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2062,Z6182,Z2062,Z2062⟩,⟨(R Z2757 u22 22),(R Z6927 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z474,Z3760,Z474,Z474⟩,⟨(R Z1439 u60 60),(R (R Z5083 u14 14) u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2228 107),(R Z6364 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2864 u64 64),(R Z7271 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z3992 u22 22),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1744,(R (R Z5183 u14 14) u78 78),Z1744,Z1744⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6564 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3083 124),(R Z7386 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),(R Z7431 u88 88),(R u1 Z12 1)⟩,⟨Z926,(R Z4120 u76 76),Z926,Z926⟩,⟨(R u43 Z1802 43),Z5380,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2482,Z6662,Z2482,Z2482⟩⟩,⟨⟨Z174,Z3353,(R (R Z7681 u64 64) u88 88),Z174⟩,⟨(R u93 Z1077 93),(R Z4364 u22 22),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,Z6048,Z1984,Z1984⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3601,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1325 30),Z4894,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2088,(R Z6240 u16 16),Z2088,Z2088⟩,⟨Z2782,(R (R Z7056 u16 16) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z557 107),Z3817,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,(R (R Z5121 u14 14) u78 78),Z1579,Z1579⟩,⟨(R u107 Z2270 107),Z6426,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u49 Z2902 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,Z7477,(R u65 Z34 65)⟩,⟨Z971,(R (R Z4152 u14 14) u78 78),Z971,Z971⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨(R u113 Z2509 113),(R Z6698 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3415,(R (R Z7753 u64 64) u92 92),(R u65 Z221 65)⟩,⟨(R u87 Z1188 87),Z4592,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2012,Z6096,Z2012,Z2012⟩,⟨Z2664,(R Z6844 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R Z377 u16 16),Z3639,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1381,(R Z4942 u76 76),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2817 87),(R Z7171 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3849,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1611 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2315 109),(R Z6470 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,(R (R Z7338 u16 16) u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3291 124),(R Z7572 u88 88),(R u65 Z66 65)⟩,⟨Z998,(R (R Z4174 u14 14) u78 78),Z998,Z998⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R u49 Z2525 49),(R Z6747 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3493,Z7819,(R (R Z273 u14 14) u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z4752 u14 14) u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R u113 Z2712 113),(R Z6883 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3688,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1412,(R (R Z5068 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2205,Z6326,Z2205,Z2205⟩,⟨Z2841,(R Z7227 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z774,Z3885,Z774,Z774⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R Z5168 u14 14) u78 78),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2334 45),(R Z6530 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3018 43),(R Z7371 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3308 124),(R (R Z7649 u88 88) u92 92),(R u65 Z125 65)⟩,⟨Z1031,Z4240,Z1031,Z1031⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨(R u113 Z2557 113),(R Z6775 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨Z1290,Z4795,Z1290,Z1290⟩,⟨Z2066,Z6190,Z2066,Z2066⟩,⟨Z2762,(R (R Z6931 u16 16) u64 64),Z2762,Z2762⟩⟩,⟨⟨(R Z485 u14 14),Z3764,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1509 93),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2233 107),Z6382,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2868,(R Z7282 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4016,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z5189 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6608,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3095 124),(R (R Z7391 u16 16) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7442,(R u65 Z21 65)⟩,⟨Z931,(R (R Z4128 u14 14) u78 78),Z931,Z931⟩,⟨(R u107 Z1827 107),Z5406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2486,(R Z6670 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z183,Z3375,(R (R Z7687 u64 64) u88 88),Z183⟩,⟨Z1128,Z4468,Z1128,Z1128⟩,⟨Z1988,(R Z6062 u92 92),Z1988,Z1988⟩,⟨Z2647,(R Z6823 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z353,Z3608,Z353,Z353⟩,⟨Z1343,(R (R (R (R Z4906 u14 14) u22 22) u76 76) u78 78),Z1343,Z1343⟩,⟨Z2092,(R (R Z6248 u16 16) u88 88),Z2092,Z2092⟩,⟨Z2786,(R Z7063 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R Z586 u16 16),Z3825,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1599 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6434,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u113 Z2928 113),(R Z7317 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3236 u64 64),(R Z7488 u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z981 87),(R (R Z4158 u14 14) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1867,Z5792,Z1867,Z1867⟩,⟨(R u113 Z2513 113),Z6713,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3434,(R (R Z7758 u64 64) u92 92),(R u65 Z231 65)⟩,⟨(R u87 Z1192 87),Z4620,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(R Z6108 u16 16),Z2020,Z2020⟩,⟨(R u124 Z2668 124),Z6857,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z381,Z3654,Z381,Z381⟩,⟨Z1385,(R Z5015 u76 76),Z1385,Z1385⟩,⟨Z2155,(R (R Z6290 u16 16) u64 64),Z2155,Z2155⟩,⟨Z2821,(R (R Z7178 u16 16) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R Z747 u16 16),Z3868,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1615 87),(R (R Z5155 u14 14) u78 78),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2320 109),(R Z6480 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2985 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3296 124),(R Z7595 u92 92),(R u65 Z70 65)⟩,⟨Z1002,(R (R Z4182 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1889,Z5970,Z1889,Z1889⟩,⟨(R u49 Z2529 49),Z6759,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3500,Z7833,Z285⟩,⟨(R Z1226 u23 23),(R (R Z4758 u14 14) u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2054,Z6158,Z2054,Z2054⟩,⟨(R u113 Z2719 113),Z6896,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3713,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1418,(R (R (R Z5073 u14 14) u22 22) u78 78),Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z6338,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2847,(R (R Z7237 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z812,Z3910,Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6546 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7376 u16 16) u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,(R (R Z7666 u64 64) u88 88),(R u65 Z130 65)⟩,⟨(R Z1039 u92 92),Z4276,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1965,Z6012,Z1965,Z1965⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3553,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1304,(R Z4804 u22 22),Z1304,Z1304⟩,⟨Z2076,Z6208,Z2076,Z2076⟩,⟨Z2770,(R Z6994 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3773,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R (R Z5094 u14 14) u22 22) u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u107 Z2237 107),Z6390,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2874,(R Z7291 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4044,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z5317 u22 22),Z1771,Z1771⟩,⟨(R Z2457 u16 16),Z6620,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7396 u16 16) u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3185,(R Z7448 u92 92),(R u65 Z25 65)⟩,⟨Z936,(R (R (R Z4132 u14 14) u22 22) u78 78),Z936,Z936⟩,⟨Z1837,(R Z5450 u22 22),Z1837,Z1837⟩,⟨(R u49 Z2494 49),Z6678,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z190,Z3382,(R Z7726 u64 64),Z190⟩,⟨(R (R Z1143 u88 88) u94 94),Z4508,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1992,Z6078,Z1992,Z1992⟩,⟨(R Z2652 u60 60),(R Z6827 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z359,Z3614,Z359,Z359⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z4912 u14 14) u76 76) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2096,(R Z6262 u16 16),Z2096,Z2096⟩,⟨Z2795,(R Z7112 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R Z590 u16 16),Z3830,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1603 87),(R (R Z5131 u14 14) u78 78),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2306 45),Z6444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2963,(R Z7326 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3242,(R (R Z7511 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z990,(R (R Z4164 u14 14) u78 78),Z990,Z990⟩,⟨Z1875,Z5819,Z1875,Z1875⟩,⟨(R u113 Z2517 113),Z6725,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3460,(R (R Z7762 u64 64) u92 92),(R u65 Z239 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4648,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2029,Z6118,Z2029,Z2029⟩,⟨Z2673,Z6869,Z2673,Z2673⟩⟩,⟨⟨Z388,Z3671,Z388,Z388⟩,⟨Z1400,(R (R (R Z5058 u14 14) u22 22) u78 78),Z1400,Z1400⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨(R u87 Z2828 87),(R Z7186 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z751,Z3877,Z751,Z751⟩,⟨Z1625,(R (R Z5159 u14 14) u78 78),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z6488 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,(R (R Z7354 u16 16) u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3300,(R Z7631 u64 64),(R u1 Z89 1)⟩,⟨Z1006,(R (R Z4188 u14 14) u78 78),Z1006,Z1006⟩,⟨(R u109 Z1924 109),Z5978,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2549 113),(R Z6766 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3508,(R Z7839 u64 64),(R Z294 u78 78)⟩,⟨(R Z1276 u29 29),(R (R Z4762 u14 14) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2058,(R Z6170 u16 16),Z2058,Z2058⟩,⟨Z2736,(R (R Z6920 u16 16) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z449 65),Z3722,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,(R (R Z5079 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u43 Z2224 43),Z6352,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2856,(R Z7251 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z3980 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5178 u14 14) u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6554 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3042 107),(R (R Z7382 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z157,Z3322,(R Z7673 u88 88),Z157⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4312,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1970,Z6020,Z1970,Z1970⟩,⟨(R u113 Z2602 113),Z6788,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3572,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1312 30),Z4868,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2080,Z6218,Z2080,Z2080⟩,⟨Z2774,Z7011,Z2774,Z2774⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3795,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u30 Z1532 30),(R (R (R Z5098 u14 14) u22 22) u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2241 107),(R Z6402 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2883,(R (R Z7295 u16 16) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z906 u22 22),(R Z4060 u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1778,Z5342,Z1778,Z1778⟩,⟨Z2474,Z6638,Z2474,Z2474⟩,⟨(R u45 Z3108 45),Z7405,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40392 ok40392)
