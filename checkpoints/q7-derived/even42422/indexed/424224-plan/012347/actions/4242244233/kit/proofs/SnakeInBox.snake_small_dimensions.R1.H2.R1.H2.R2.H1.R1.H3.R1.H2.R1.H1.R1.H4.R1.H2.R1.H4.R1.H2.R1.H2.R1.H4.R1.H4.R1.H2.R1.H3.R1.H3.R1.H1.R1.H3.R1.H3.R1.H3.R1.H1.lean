import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34874 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34560932601) (lf 8177094309748804) (lf 3589)) (node (lf 26147) (lf 33860679696) (lf 26147) (lf 26147)) (node (lf 67470013) (lf 33339535436) (lf 67470013) (lf 67470013)) (node (lf 124651) (lf 8597237677450252) (lf 124651) (lf 124651))) (node (node (lf 4758337233296296964) (lf 203051) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31855037069) (lf 88092) (lf 31855037069) (lf 31855037069)) (node (lf 8177095005538440) (lf 16797520160782) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 6909076073117716) (lf 62772907) (lf 62772907))) (node (node (lf 27824824975) (lf 217431) (lf 27824824975) (lf 27824824975)) (node (lf 32930883237) (lf 8951007962242078) (lf 32930883237) (lf 32930883237)) (node (lf 21273161) (lf 28369779768) (lf 21273161) (lf 21273161)) (node (lf 16271067733) (lf 9023576535522340) (lf 16271067733) (lf 16271067733))) (node (node (lf 14433815) (lf 25812566056) (lf 14433815) (lf 14433815)) (node (lf 50157211) (lf 66672766) (lf 50157211) (lf 50157211)) (node (lf 31765065) (lf 7329637663262728) (lf 31765065) (lf 31765065)) (node (lf 66976507) (lf 8386823738390578) (lf 66976507) (lf 66976507)))) (node (node (node (lf 83595) (lf 206083) (lf 9023585662327912) (lf 83595)) (node (lf 15692243223684) (lf 39866392) (lf 15692243223684) (lf 15692243223684)) (node (lf 28641168005) (lf 15346759126024) (lf 28641168005) (lf 28641168005)) (node (lf 26511909) (lf 8317824282959884) (lf 26511909) (lf 26511909))) (node (node (lf 3938827) (lf 220471) (lf 3938827) (lf 3938827)) (node (lf 50682513) (lf 17068231524380) (lf 50682513) (lf 50682513)) (node (lf 10891856397) (lf 29973573668) (lf 10891856397) (lf 10891856397)) (node (lf 31869737645) (lf 6696460157996068) (lf 31869737645) (lf 31869737645))) (node (node (lf 10876099081) (lf 205711) (lf 10876099081) (lf 10876099081)) (node (lf 5588619561984091174) (lf 13768073439272) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108179) (lf 15972898492476) (lf 108179) (lf 108179)) (node (lf 33484548789) (lf 6697972254930982) (lf 33484548789) (lf 33484548789))) (node (node (lf 5047131659050690568) (lf 51216448) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 21732014455348) (lf 17482160576558) (lf 21732014455348) (lf 21732014455348)) (node (lf 114397) (lf 8597237140579336) (lf 114397) (lf 114397)) (node (lf 6849983639570135100) (lf 16243057784888) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 39129733) (lf 197903) (lf 39129733) (lf 39129733)) (node (lf 5513169417) (lf 7190826466705432) (lf 5513169417) (lf 5513169417)) (node (lf 52792967) (lf 14519710525452) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 15962004811790) (lf 61197991) (lf 61197991))) (node (node (lf 10342373893) (lf 220481) (lf 10342373893) (lf 10342373893)) (node (lf 63793843) (lf 12528165343262) (lf 63793843) (lf 63793843)) (node (lf 31864494733) (lf 29974097958) (lf 31864494733) (lf 31864494733)) (node (lf 34154075366) (lf 8175028430464036) (lf 34154075366) (lf 34154075366))) (node (node (lf 13381139) (lf 215971) (lf 13381139) (lf 13381139)) (node (lf 8739122741) (lf 53516328) (lf 8739122741) (lf 8739122741)) (node (lf 7755433910044820) (lf 16246167885892) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400503) (lf 9023164487094310) (lf 65400503) (lf 65400503))) (node (node (lf 8194897421) (lf 8736188997316624) (lf 8194897421) (lf 8194897421)) (node (lf 8740695599) (lf 27696077876) (lf 8740695599) (lf 8740695599)) (node (lf 24422989) (lf 7331424369671176) (lf 24422989) (lf 24422989)) (node (lf 9024618898766012) (lf 17623358165048) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 43848327) (lf 203041) (lf 43848327) (lf 43848327)) (node (lf 10492233332311050) (lf 14039999593500) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5912387943877871624) (lf 16385202773004) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17073763371208) (lf 6625951826855956) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14041896524426) (lf 216397) (lf 14041896524426) (lf 14041896524426)) (node (lf 8202250789) (lf 41442334) (lf 8202250789) (lf 8202250789)) (node (lf 32132931271) (lf 14527771484202) (lf 32132931271) (lf 32132931271)) (node (lf 25305976199272) (lf 8386821859342372) (lf 25305976199272) (lf 25305976199272))) (node (node (lf 4974933053048890372) (lf 219519) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8739115545) (lf 14042977572916) (lf 8739115545) (lf 8739115545)) (node (lf 126681) (lf 17624188387438) (lf 126681) (lf 126681)) (node (lf 6777925770114281528) (lf 8316453919946794) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 15281266961550) (lf 37769232) (lf 15281266961550) (lf 15281266961550)) (node (lf 50163359) (lf 7191381591232576) (lf 50163359) (lf 50163359)) (node (lf 52837) (lf 7328538688497676) (lf 52837) (lf 52837)) (node (lf 9024756340341950) (lf 8317830725410876) (lf 9024756340341950) (lf 9024756340341950))))) (node (node (node (node (lf 9739) (lf 34560669944) (lf 8389849811308612) (lf 9739)) (node (lf 91811) (lf 12389920552984) (lf 91811) (lf 91811)) (node (lf 101059) (lf 8951426721556558) (lf 101059) (lf 101059)) (node (lf 124579) (lf 16374054809612) (lf 124579) (lf 124579))) (node (node (lf 27015844487) (lf 210223) (lf 27015844487) (lf 27015844487)) (node (lf 14910510631) (lf 27669322780) (lf 14910510631) (lf 14910510631)) (node (lf 104011) (lf 15349983509524) (lf 104011) (lf 104011)) (node (lf 121453) (lf 9020138414176276) (lf 121453) (lf 121453))) (node (node (lf 14175577117830) (lf 220075) (lf 14175577117830) (lf 14175577117830)) (node (lf 32932981397) (lf 34132786206) (lf 32932981397) (lf 32932981397)) (node (lf 28105874065) (lf 31197024312) (lf 28105874065) (lf 28105874065)) (node (lf 6705586425683814452) (lf 12254361707558) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 48050839) (lf 88227) (lf 48050839) (lf 48050839)) (node (lf 13081980261530) (lf 13218583964718) (lf 13081980261530) (lf 13081980261530)) (node (lf 65385173) (lf 11425701448712) (lf 65385173) (lf 65385173)) (node (lf 66975475) (lf 8176267260102706) (lf 66975475) (lf 66975475)))) (node (node (node (lf 6836920372497540) (lf 222127) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 13838868007) (lf 13217264861208) (lf 13838868007) (lf 13838868007)) (node (lf 30791797381) (lf 28355620872) (lf 30791797381) (lf 30791797381)) (node (lf 61196965) (lf 9023573314296844) (lf 61196965) (lf 61196965))) (node (node (lf 40704651) (lf 207161) (lf 40704651) (lf 40704651)) (node (lf 98448) (lf 53516316) (lf 98448) (lf 98448)) (node (lf 5984022775292528652) (lf 15350793013284) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16317982808236) (lf 8596416264948772) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 38084237) (lf 216433) (lf 38084237) (lf 38084237)) (node (lf 5588619561848556566) (lf 47737896) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 6128138514200037396) (lf 16385215355964) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883537143515348) (lf 8316453383075878) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 14863981684872) (lf 54101582) (lf 14863981684872) (lf 14863981684872)) (node (lf 11126791401138204) (lf 55617582) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 113307) (lf 14311925772296) (lf 113307) (lf 113307)) (node (lf 34560407277) (lf 15968447265848) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 43326085) (lf 199957) (lf 43326085) (lf 43326085)) (node (lf 14103629321) (lf 8738938850148376) (lf 14103629321) (lf 14103629321)) (node (lf 8106588688450694) (lf 14522663326732) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64868007) (lf 8175712672446478) (lf 64868007) (lf 64868007))) (node (node (lf 9434638162336266) (lf 202053) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 8527149196461202) (lf 41439262) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 7754883078391948) (lf 16246160021542) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17486886587598) (lf 9019453366887460) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 47000211) (lf 199555) (lf 47000211) (lf 47000211)) (node (lf 8739122729) (lf 17070915889192) (lf 8739122729) (lf 8739122729)) (node (lf 45651) (lf 15972903735376) (lf 45651) (lf 45651)) (node (lf 66973367) (lf 12254898578474) (lf 66973367) (lf 66973367))) (node (node (lf 24394253) (lf 13213483677712) (lf 24394253) (lf 24394253)) (node (lf 17062723119) (lf 34138553396) (lf 17062723119) (lf 17062723119)) (node (lf 24418845) (lf 8317823746088968) (lf 24418845) (lf 24418845)) (node (lf 6886012574028586078) (lf 17624163474488) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 52240007) (lf 204069) (lf 52240007) (lf 52240007)) (node (lf 45438629) (lf 17338547059740) (lf 45438629) (lf 45438629)) (node (lf 31325523593) (lf 15346492262414) (lf 31325523593) (lf 31325523593)) (node (lf 33347193032) (lf 11427312061460) (lf 33347193032) (lf 33347193032))) (node (node (lf 6316368399) (lf 216399) (lf 6316368399) (lf 6316368399)) (node (lf 15718443557) (lf 24469072926) (lf 15718443557) (lf 15718443557)) (node (lf 27836386959) (lf 16247771682858) (lf 27836386959) (lf 27836386959)) (node (lf 124531) (lf 8598065532402724) (lf 124531) (lf 124531))) (node (node (lf 28635900563) (lf 42803216) (lf 28635900563) (lf 28635900563)) (node (lf 5622748059043647512) (lf 14044588185664) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 108183) (lf 7327988395808776) (lf 108183) (lf 108183)) (node (lf 34559356649) (lf 8177090820087850) (lf 34559356649) (lf 34559356649))) (node (node (lf 17055261) (lf 12388846820368) (lf 17055261) (lf 17055261)) (node (lf 17480567057566) (lf 8880506341988416) (lf 17480567057566) (lf 17480567057566)) (node (lf 58983) (lf 6274107029604364) (lf 58983) (lf 58983)) (node (lf 131713) (lf 8319479992864828) (lf 131713) (lf 131713))))) (node (node (node (node (lf 75397) (lf 34560667840) (lf 9023443391535172) (lf 75397)) (node (lf 10280713976038404) (lf 10878088920088) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 11428729413) (lf 33878505556) (lf 11428729413) (lf 11428729413)) (node (lf 30724709) (lf 7331287467587596) (lf 30724709) (lf 30724709))) (node (node (lf 27017941637) (lf 220463) (lf 27017941637) (lf 27017941637)) (node (lf 8468057615) (lf 47212572) (lf 8468057615) (lf 8468057615)) (node (lf 54368971) (lf 16383594257428) (lf 54368971) (lf 54368971)) (node (lf 28625485) (lf 8389843368857620) (lf 28625485) (lf 28625485))) (node (node (lf 74257) (lf 201065) (lf 74257) (lf 74257)) (node (lf 16792832795796) (lf 88104) (lf 16792832795796) (lf 16792832795796)) (node (lf 28105611408) (lf 34415116344) (lf 28105611408) (lf 28105611408)) (node (lf 33484564149) (lf 13078997004326) (lf 33484564149) (lf 33484564149))) (node (node (lf 48053911) (lf 99886) (lf 48053911) (lf 48053911)) (node (lf 17205148865690) (lf 17479207775278) (lf 17205148865690) (lf 17205148865690)) (node (lf 65385113) (lf 8174200038640648) (lf 65385113) (lf 65385113)) (node (lf 128747) (lf 9023166097707058) (lf 128747) (lf 128747)))) (node (node (node (lf 18092549) (lf 204041) (lf 18092549) (lf 18092549)) (node (lf 5299825683971458054) (lf 39869464) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8036632260609156) (lf 15349980363784) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 11426506755086) (lf 64342725) (lf 64342725))) (node (node (lf 44899979) (lf 205117) (lf 44899979) (lf 44899979)) (node (lf 10770135703634962) (lf 17482429013020) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 28105348805) (lf 16247770109988) (lf 28105348805) (lf 28105348805)) (node (lf 33349199) (lf 6626366291203108) (lf 33349199) (lf 33349199))) (node (node (lf 54862479) (lf 200053) (lf 54862479) (lf 54862479)) (node (lf 33199842983) (lf 14044563013672) (lf 33199842983) (lf 33199842983)) (node (lf 32940337861) (lf 17622165946428) (lf 32940337861) (lf 32940337861)) (node (lf 8883330578753716) (lf 8386959566732326) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 29031213192) (lf 65111672) (lf 29031213192) (lf 29031213192)) (node (lf 49638061) (lf 66649134) (lf 49638061) (lf 49638061)) (node (lf 108235) (lf 16785836371976) (lf 108235) (lf 108235)) (node (lf 34560400093) (lf 17617720998968) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 51726981) (lf 211225) (lf 51726981) (lf 51726981)) (node (lf 14107824649) (lf 28494047256) (lf 14107824649) (lf 14107824649)) (node (lf 14112034313) (lf 15349712975884) (lf 14112034313) (lf 14112034313)) (node (lf 16267922985) (lf 9020275047824398) (lf 16267922985) (lf 16267922985))) (node (node (lf 27552717451) (lf 213321) (lf 27552717451) (lf 27552717451)) (node (lf 7664330261) (lf 14041900161054) (lf 7664330261) (lf 7664330261)) (node (lf 8318658068973708) (lf 14523744937002) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 33873513) (lf 15964957601828) (lf 33873513) (lf 33873513))) (node (node (lf 76309) (lf 213919) (lf 76309) (lf 76309)) (node (lf 16255315497) (lf 17350626701352) (lf 16255315497) (lf 16255315497)) (node (lf 45591) (lf 16386432490600) (lf 45591) (lf 45591)) (node (lf 17345866345) (lf 15965762908202) (lf 17345866345) (lf 17345866345))) (node (node (lf 81439) (lf 10877016751120) (lf 81439) (lf 81439)) (node (lf 17062194719) (lf 8879680366084150) (lf 17062194719) (lf 17062194719)) (node (lf 66435789) (lf 8319473013542920) (lf 66435789) (lf 66435789)) (node (lf 6885977045520137278) (lf 8316593774820412) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 70153) (lf 200999) (lf 70153) (lf 70153)) (node (lf 31855040165) (lf 25786601500) (lf 31855040165) (lf 31855040165)) (node (lf 31329718981) (lf 29967806478) (lf 31329718981) (lf 31329718981)) (node (lf 29152811) (lf 8597238751192084) (lf 29152811) (lf 29152811))) (node (node (lf 10615537167) (lf 212309) (lf 10615537167) (lf 10615537167)) (node (lf 15719492117) (lf 7472302250819614) (lf 15719492117) (lf 15719492117)) (node (lf 8389164252632206) (lf 17620550615082) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64349875) (lf 8599302482993188) (lf 64349875) (lf 64349875))) (node (node (lf 28635900549) (lf 51195928) (lf 28635900549) (lf 28635900549)) (node (lf 5624718865319612440) (lf 53565516) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 126663) (lf 10188750858248) (lf 126663) (lf 126663)) (node (lf 34559349465) (lf 9023439901874218) (lf 34559349465) (lf 34559349465))) (node (node (lf 7614993) (lf 6415944567515152) (lf 7614993) (lf 7614993)) (node (lf 17071673) (lf 8881056097806400) (lf 17071673) (lf 17071673)) (node (lf 120549) (lf 9018488072980492) (lf 120549) (lf 120549)) (node (lf 33881721) (lf 8390123615475772) (lf 33881721) (lf 33881721))))) (node (node (node (node (lf 75399) (lf 201607) (lf 9023445002147920) (lf 75399)) (node (lf 30783396517) (lf 12527360036888) (lf 30783396517) (lf 30783396517)) (node (lf 28642218693) (lf 34157427836) (lf 28642218693) (lf 28642218693)) (node (lf 28625477) (lf 9020137340434444) (lf 28625477) (lf 28625477))) (node (node (lf 13764332424324) (lf 212277) (lf 13764332424324) (lf 13764332424324)) (node (lf 10633247847109670) (lf 17066889341980) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 54367883) (lf 15347303339044) (lf 54367883) (lf 54367883)) (node (lf 34019333805) (lf 9023986704902164) (lf 34019333805) (lf 34019333805))) (node (node (lf 4464137) (lf 204141) (lf 4464137) (lf 4464137)) (node (lf 8470687283) (lf 23592) (lf 8470687283) (lf 8470687283)) (node (lf 42515) (lf 14526165583932) (lf 42515) (lf 42515)) (node (lf 34022484693) (lf 16240104992806) (lf 34022484693) (lf 34022484693))) (node (node (lf 6564361) (lf 51211318) (lf 6564361) (lf 6564361)) (node (lf 16794286645) (lf 17480549957678) (lf 16794286645) (lf 16794286645)) (node (lf 42571) (lf 6626362533106696) (lf 42571) (lf 42571)) (node (lf 17346910781) (lf 13081949796408) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 9710085) (lf 199949) (lf 9710085) (lf 9710085)) (node (lf 30913938566) (lf 8738114216421400) (lf 30913938566) (lf 30913938566)) (node (lf 27038279) (lf 16247762769928) (lf 27038279) (lf 27038279)) (node (lf 29150759) (lf 9018900658279438) (lf 29150759) (lf 29150759))) (node (node (lf 7118946179815563) (lf 211265) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 48065203) (lf 66123804) (lf 48065203) (lf 48065203)) (node (lf 29717011141) (lf 17622159654948) (lf 29717011141) (lf 29717011141)) (node (lf 17074789935) (lf 6626916047021092) (lf 17074789935) (lf 17074789935))) (node (node (lf 54862473) (lf 203659) (lf 54862473) (lf 54862473)) (node (lf 16930540709014) (lf 17343110479912) (lf 16930540709014) (lf 16930540709014)) (node (lf 29718055573) (lf 16385215880254) (lf 29718055573) (lf 29718055573)) (node (lf 33353271) (lf 9021515219640358) (lf 33353271) (lf 33353271))) (node (node (lf 81563) (lf 66668158) (lf 81563) (lf 81563)) (node (lf 34007775917) (lf 25817022516) (lf 34007775917) (lf 34007775917)) (node (lf 104091) (lf 8175711867140104) (lf 104091) (lf 104091)) (node (lf 34021423805) (lf 17620136927288) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 10228231) (lf 213279) (lf 10228231) (lf 10228231)) (node (lf 20484589372426) (lf 21218475036) (lf 20484589372426) (lf 20484589372426)) (node (lf 14114132489) (lf 15350786721804) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 9023436143777806) (lf 16267907625) (lf 16267907625))) (node (node (lf 27560059533) (lf 206155) (lf 27560059533) (lf 27560059533)) (node (lf 15719492147) (lf 17477874023454) (lf 15719492147) (lf 15719492147)) (node (lf 6020685853485732878) (lf 15349720840234) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 28627537) (lf 17614231334948) (lf 28627537) (lf 28627537))) (node (node (lf 7121152517) (lf 211867) (lf 7121152517) (lf 7121152517)) (node (lf 16257413685) (lf 27693980718) (lf 16257413685) (lf 16257413685)) (node (lf 6165082517612825622) (lf 16799286225004) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6777925770117435480) (lf 17615036641322) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 25677344399) (lf 8736601314180112) (lf 25677344399) (lf 25677344399)) (node (lf 66945727) (lf 28501911606) (lf 66945727) (lf 66945727)) (node (lf 48671) (lf 9023572777425928) (lf 48671) (lf 48671)) (node (lf 34560925375) (lf 8176268602279996) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 9808654857) (lf 214313) (lf 9808654857) (lf 9808654857)) (node (lf 62216869) (lf 33855393820) (lf 62216869) (lf 62216869)) (node (lf 29180138121) (lf 15352397864974) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 15962810118164) (lf 62248651) (lf 62248651))) (node (node (lf 21378702987) (lf 221525) (lf 21378702987) (lf 21378702987)) (node (lf 25414690469) (lf 26885001246) (lf 25414690469) (lf 25414690469)) (node (lf 10892384841) (lf 16797529598002) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 8600951750447140) (lf 125557) (lf 125557))) (node (node (lf 14592727393412) (lf 99868) (lf 14592727393412) (lf 14592727393412)) (node (lf 65896125) (lf 17345002141774) (lf 65896125) (lf 65896125)) (node (lf 111193) (lf 6274106492733448) (lf 111193) (lf 111193)) (node (lf 17144231350488) (lf 16379155083314) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 19795243184144) (lf 25807585296) (lf 19795243184144) (lf 19795243184144)) (node (lf 33849913) (lf 27432884296) (lf 33849913) (lf 33849913)) (node (lf 120551) (lf 9018625511934988) (lf 120551) (lf 120551)) (node (lf 17346916929) (lf 9023992073611324) (lf 17346916929) (lf 17346916929)))))) (node (node (node (node (node (lf 5637) (lf 34560932545) (lf 8388200543854660) (lf 5637)) (node (lf 84643) (lf 34129116176) (lf 84643) (lf 84643)) (node (lf 34410429628) (lf 33876408396) (lf 34410429628) (lf 34410429628)) (node (lf 120515) (lf 9019450145661964) (lf 120515) (lf 120515))) (node (node (lf 4758337233298133510) (lf 204075) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8316454338906252) (lf 24441805852) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8177644761352328) (lf 17622153887758) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 8175713477752852) (lf 65918635) (lf 65918635))) (node (node (lf 27824823947) (lf 218455) (lf 27824823947) (lf 27824823947)) (node (lf 32930883221) (lf 28495620126) (lf 32930883221) (lf 32930883221)) (node (lf 21273105) (lf 29980392504) (lf 21273105) (lf 21273105)) (node (lf 16271059509) (lf 9023988852385828) (lf 16271059509) (lf 16271059509))) (node (node (lf 40185491) (lf 83496) (lf 40185491) (lf 40185491)) (node (lf 65896107) (lf 17488078240888) (lf 65896107) (lf 65896107)) (node (lf 23368217) (lf 8174062599686152) (lf 23368217) (lf 23368217)) (node (lf 66451187) (lf 8597929972496434) (lf 66451187) (lf 66451187)))) (node (node (node (lf 99979) (lf 207763) (lf 9023997979191400) (lf 99979)) (node (lf 8034429470852228) (lf 17062862802968) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 30791801541) (lf 14522662278152) (lf 30791801541) (lf 30791801541)) (node (lf 62247653) (lf 9021511729979404) (lf 62247653) (lf 62247653))) (node (node (lf 11278859) (lf 201017) (lf 11278859) (lf 11278859)) (node (lf 98476) (lf 17480549957660) (lf 98476) (lf 98476)) (node (lf 14651005453) (lf 14525085546532) (lf 14651005453) (lf 14651005453)) (node (lf 34019318445) (lf 7329778860313636) (lf 34019318445) (lf 34019318445))) (node (node (lf 21242381) (lf 211313) (lf 21242381) (lf 21242381)) (node (lf 5588619561984091158) (lf 47212584) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109141) (lf 16246165788732) (lf 109141) (lf 109141)) (node (lf 34021427925) (lf 6909078489036838) (lf 34021427925) (lf 34021427925))) (node (node (lf 20574972553) (lf 52512328) (lf 20574972553) (lf 20574972553)) (node (lf 11126791401138204) (lf 14596199980078) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 113363) (lf 12937530994696) (lf 113363) (lf 113363)) (node (lf 6849983639568037948) (lf 16380497262648) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 43324037) (lf 206095) (lf 43324037) (lf 43324037)) (node (lf 14103629349) (lf 7261195211407384) (lf 14103629349) (lf 14103629349)) (node (lf 60661447) (lf 15344344246284) (lf 60661447) (lf 60661447)) (node (lf 64872167) (lf 16786641678350) (lf 64872167) (lf 64872167))) (node (node (lf 9431338016052228) (lf 222127) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 48064147) (lf 13215362732062) (lf 48064147) (lf 48064147)) (node (lf 31867640517) (lf 15349719791654) (lf 31867640517) (lf 31867640517)) (node (lf 32139496654) (lf 8315765919867940) (lf 32139496654) (lf 32139496654))) (node (node (lf 4938833749578622995) (lf 217465) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 7664855593) (lf 17344989535272) (lf 7664855593) (lf 7664855593)) (node (lf 8600134121530516) (lf 16247778498628) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973427) (lf 9023439365003302) (lf 66973427) (lf 66973427))) (node (node (lf 7612941) (lf 10877012555792) (lf 7612941) (lf 7612941)) (node (lf 8740695583) (lf 28501387316) (lf 8740695583) (lf 8740695583)) (node (lf 32815701) (lf 8175849306094600) (lf 32815701) (lf 32815701)) (node (lf 8918858818762940) (lf 16386939738168) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 52236935) (lf 198949) (lf 52236935) (lf 52236935)) (node (lf 45438603) (lf 14177439071260) (lf 45438603) (lf 45438603)) (node (lf 31325523653) (lf 16795909023756) (lf 31325523653) (lf 31325523653)) (node (lf 33347194084) (lf 8174064210298900) (lf 33347194084) (lf 33347194084))) (node (node (lf 14041895736452) (lf 218445) (lf 14041895736452) (lf 14041895736452)) (node (lf 8202250773) (lf 17475986545694) (lf 8202250773) (lf 8202250773)) (node (lf 28105870991) (lf 15971283161130) (lf 28105870991) (lf 28105870991)) (node (lf 25305976199248) (lf 8597928093448228) (lf 25305976199248) (lf 25305976199248))) (node (node (lf 4974933053049678340) (lf 221567) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 16257413673) (lf 47274036) (lf 16257413673) (lf 16257413673)) (node (lf 111255) (lf 17624993693812) (lf 111255) (lf 111255)) (node (lf 6777925769845846072) (lf 8386822664648746) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 7824008685366414) (lf 17336668016656) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 66944695) (lf 26893914176) (lf 66944695) (lf 66944695)) (node (lf 54885) (lf 8172963624921100) (lf 54885) (lf 54885)) (node (lf 9024756338244798) (lf 8388199470112828) (lf 9024756338244798) (lf 9024756338244798))))) (node (node (node (node (lf 4650039322884967428) (lf 17695063011520) (lf 8600956045414468) (lf 4650039322884967428)) (node (lf 84517) (lf 13214557419544) (lf 84517) (lf 84517)) (node (lf 102083) (lf 33340059726) (lf 102083) (lf 102083)) (node (lf 8530729332999330) (lf 16786373242892) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27017941639) (lf 215343) (lf 27017941639) (lf 27017941639)) (node (lf 8468059663) (lf 23580) (lf 8468059663) (lf 8468059663)) (node (lf 20748875) (lf 15971277393940) (lf 20748875) (lf 20748875)) (node (lf 32823915) (lf 8386957150813204) (lf 32823915) (lf 32823915))) (node (node (lf 14177456430730) (lf 200035) (lf 14177456430730) (lf 14177456430730)) (node (lf 32930876053) (lf 8883525435584542) (lf 32930876053) (lf 32930876053)) (node (lf 28105872017) (lf 31730751544) (lf 28105872017) (lf 28105872017)) (node (lf 6705727369733253172) (lf 6626916315456550) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 41758355) (lf 100012) (lf 41758355) (lf 41758355)) (node (lf 17205419926698) (lf 14043220831278) (lf 17205419926698) (lf 17205419926698)) (node (lf 56994457) (lf 6626087655197704) (lf 56994457) (lf 56994457)) (node (lf 66975467) (lf 8598479728314418) (lf 66975467) (lf 66975467)))) (node (node (node (lf 68101) (lf 198921) (lf 68101) (lf 68101)) (node (lf 5298136284355380230) (lf 45166616) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036632798268098) (lf 29966233608) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64346853) (lf 6274107298039822) (lf 64346853) (lf 64346853))) (node (node (lf 44898955) (lf 198973) (lf 44898955) (lf 44898955)) (node (lf 50419856) (lf 17069842143260) (lf 50419856) (lf 50419856)) (node (lf 5984585725245949964) (lf 15352403632164) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17349179185324) (lf 9018628733160484) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 28089589389) (lf 218023) (lf 28089589389) (lf 28089589389)) (node (lf 25683650215) (lf 17066889341992) (lf 25683650215) (lf 25683650215)) (node (lf 6128983214411523092) (lf 16795921606716) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8883537143515316) (lf 8386822127777830) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 29031214228) (lf 55658068) (lf 29031214228) (lf 29031214228)) (node (lf 50690741) (lf 17483234322478) (lf 50690741) (lf 50690741)) (node (lf 114379) (lf 15961199505416) (lf 114379) (lf 114379)) (node (lf 34023009005) (lf 16243326221368) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 51714693) (lf 202005) (lf 51714693) (lf 51714693)) (node (lf 7661177353) (lf 8879676339552280) (lf 7661177353) (lf 7661177353)) (node (lf 102985) (lf 15347297047564) (lf 102985) (lf 102985)) (node (lf 60657319) (lf 8316450161850382) (lf 60657319) (lf 60657319))) (node (node (lf 9434638161548292) (lf 204101) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 92725) (lf 17063668109342) (lf 92725) (lf 92725)) (node (lf 8317833031813260) (lf 16247770634278) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29153897) (lf 12941289091108) (lf 29153897) (lf 29153897))) (node (node (lf 47001235) (lf 201607) (lf 47001235) (lf 47001235)) (node (lf 8739122713) (lf 65073192) (lf 8739122713) (lf 8739122713)) (node (lf 48729) (lf 16246171031632) (lf 48729) (lf 48729)) (node (lf 64868023) (lf 8597241703982122) (lf 64868023) (lf 64868023))) (node (node (lf 24410653) (lf 37763088) (lf 24410653) (lf 24410653)) (node (lf 17062723103) (lf 7190830493237302) (lf 17062723103) (lf 17062723103)) (node (lf 32815645) (lf 8388192490790920) (lf 32815645) (lf 32815645)) (node (lf 6886012574028577854) (lf 17624968783928) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 43855495) (lf 207141) (lf 43855495) (lf 43855495)) (node (lf 49633963) (lf 17475986537500) (lf 49633963) (lf 49633963)) (node (lf 29180138181) (lf 15346760698894) (lf 29180138181) (lf 29180138181)) (node (lf 120427) (lf 8314939138657300) (lf 120427) (lf 120427))) (node (node (lf 10611335695) (lf 218447) (lf 10611335695) (lf 10611335695)) (node (lf 15718443541) (lf 8949358694788126) (lf 15718443541) (lf 15718443541)) (node (lf 32132402831) (lf 16383600024618) (lf 32132402831) (lf 32132402831)) (node (lf 30729779) (lf 9020278000614436) (lf 30729779) (lf 30729779))) (node (node (lf 24333593221) (lf 37783056) (lf 24333593221) (lf 24333593221)) (node (lf 5624718865320142888) (lf 50419776) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 114375) (lf 9776433994760) (lf 114375) (lf 114375)) (node (lf 34559355625) (lf 8388197054193706) (lf 34559355625) (lf 34559355625))) (node (node (lf 8139281) (lf 12526286298128) (lf 8139281) (lf 8139281)) (node (lf 98881) (lf 27699223616) (lf 98881) (lf 98881)) (node (lf 58987) (lf 6625950753114124) (lf 58987) (lf 58987)) (node (lf 17347443321) (lf 8389848737566780) (lf 17347443321) (lf 17347443321))))) (node (node (node (node (lf 83589) (lf 34560143552) (lf 9023580830489668) (lf 83589)) (node (lf 5263726380768838660) (lf 21246262296) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5840188786643076100) (lf 34146942036) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576901) (lf 8175712404011020) (lf 27576901) (lf 27576901))) (node (node (lf 27017945737) (lf 197939) (lf 27017945737) (lf 27017945737)) (node (lf 14914706983) (lf 13218583964700) (lf 14914706983) (lf 14914706983)) (node (lf 61709003) (lf 16795911120916) (lf 61709003) (lf 61709003)) (node (lf 32823885) (lf 8600949602963476) (lf 32823885) (lf 32823885))) (node (node (lf 2285640201) (lf 209257) (lf 2285640201) (lf 2285640201)) (node (lf 8597930391455892) (lf 24441805864) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 28105609360) (lf 34418262072) (lf 28105609360) (lf 28105609360)) (node (lf 34021435093) (lf 13491315437606) (lf 34021435093) (lf 34021435093))) (node (node (lf 48049799) (lf 47269428) (lf 48049799) (lf 48049799)) (node (lf 17205417301146) (lf 14044563013678) (lf 17205417301146) (lf 17205417301146)) (node (lf 48733) (lf 8385306272746504) (lf 48733) (lf 48733)) (node (lf 129661) (lf 8601228507404338) (lf 129661) (lf 129661)))) (node (node (node (lf 5511685) (lf 206089) (lf 5511685) (lf 5511685)) (node (lf 31052353159) (lf 6415945641256984) (lf 31052353159) (lf 31052353159)) (node (lf 8036632797480068) (lf 14527762571272) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 6626088460504078) (lf 64342693) (lf 64342693))) (node (node (lf 53288587) (lf 207165) (lf 53288587) (lf 53288587)) (node (lf 10774259140945442) (lf 55617564) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 31864494795) (lf 16385209064484) (lf 31864494795) (lf 31864494795)) (node (lf 33349167) (lf 8596691142857764) (lf 33349167) (lf 33349167))) (node (node (lf 38083209) (lf 202101) (lf 38083209) (lf 38083209)) (node (lf 25683644055) (lf 14182002491432) (lf 25683644055) (lf 25683644055)) (node (lf 29181184661) (lf 14527776727102) (lf 29181184661) (lf 29181184661)) (node (lf 8883537139837108) (lf 9020690585913382) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 8141339) (lf 66143868) (lf 8141339) (lf 8141339)) (node (lf 66419381) (lf 6767930561817652) (lf 66419381) (lf 66419381)) (node (lf 128723) (lf 17610473238536) (lf 128723) (lf 128723)) (node (lf 34560400061) (lf 15969252575288) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 6907426824589445) (lf 213273) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10421728490834980) (lf 33325903896) (lf 10421728490834980) (lf 10421728490834980)) (node (lf 14114132549) (lf 14525347691532) (lf 14114132549) (lf 14114132549)) (node (lf 31773257) (lf 9020687364687886) (lf 31773257) (lf 31773257))) (node (node (lf 27560057483) (lf 214345) (lf 27560057483) (lf 27560057483)) (node (lf 15718443571) (lf 45169694) (lf 15718443571) (lf 15718443571)) (node (lf 106063) (lf 28364533802) (lf 106063) (lf 106063)) (node (lf 29151825) (lf 16239836557348) (lf 29151825) (lf 29151825))) (node (node (lf 7121154581) (lf 215421) (lf 7121154581) (lf 7121154581)) (node (lf 16255315481) (lf 17488066179112) (lf 16255315481) (lf 16255315481)) (node (lf 60999) (lf 17623383081064) (lf 60999) (lf 60999)) (node (lf 17345866297) (lf 16240641863722) (lf 17345866297) (lf 17345866297))) (node (node (lf 16530959) (lf 6414432739015696) (lf 16530959) (lf 16530959)) (node (lf 17062190623) (lf 27428165686) (lf 17062190623) (lf 17062190623)) (node (lf 33880910028) (lf 8389841758244872) (lf 33880910028) (lf 33880910028)) (node (lf 34560931567) (lf 8386962519522364) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 9808646661) (lf 202023) (lf 9808646661) (lf 9808646661)) (node (lf 31855040141) (lf 26862440476) (lf 31855040141) (lf 31855040141)) (node (lf 29178038921) (lf 14525079779342) (lf 29178038921) (lf 29178038921)) (node (lf 28087851) (lf 9019451219403796) (lf 28087851) (lf 28087851))) (node (node (lf 4865508142411944966) (lf 214357) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 15717386773) (lf 25811255326) (lf 15717386773) (lf 15717386773)) (node (lf 8389164252630158) (lf 17622161227818) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64874163) (lf 9021514951204900) (lf 64874163) (lf 64874163))) (node (node (lf 12389946041476) (lf 42749980) (lf 12389946041476) (lf 12389946041476)) (node (lf 50166451) (lf 17482172660812) (lf 50166451) (lf 50166451)) (node (lf 102039) (lf 6624850704607240) (lf 102039) (lf 102039)) (node (lf 9024343486091480) (lf 9023577340828714) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 17054233) (lf 24196966416) (lf 17054233) (lf 17054233)) (node (lf 17070649) (lf 33336389696) (lf 17070649) (lf 17070649)) (node (lf 124645) (lf 11426238319628) (lf 124645) (lf 124645)) (node (lf 17347441217) (lf 8601229849581628) (lf 17347441217) (lf 17347441217))))) (node (node (node (node (lf 83591) (lf 201987) (lf 9023582441102416) (lf 83591)) (node (lf 12392634598532) (lf 13214557425688) (lf 12392634598532) (lf 12392634598532)) (node (lf 30789702341) (lf 15343269451784) (lf 30789702341) (lf 30789702341)) (node (lf 28625445) (lf 9020274779388940) (lf 28625445) (lf 28625445))) (node (node (lf 13764334260870) (lf 210231) (lf 13764334260870) (lf 13764334260870)) (node (lf 10633245832530958) (lf 14182002491420) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 8247326714725514) (lf 14523743364132) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31871310509) (lf 6274247689784356) (lf 31871310509) (lf 31871310509))) (node (node (lf 10876100105) (lf 207213) (lf 10876100105) (lf 10876100105)) (node (lf 7664854567) (lf 33855396904) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 14527776202812) (lf 109267) (lf 109267)) (node (lf 34022484661) (lf 16377544470566) (lf 34022484661) (lf 34022484661))) (node (node (lf 14955029) (lf 50364451) (lf 14955029) (lf 14955029)) (node (lf 16794286621) (lf 52465710) (lf 16794286621) (lf 16794286621)) (node (lf 63059) (lf 7330049980126216) (lf 63059) (lf 63059)) (node (lf 16807942717) (lf 13494268229688) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 18098693) (lf 203021) (lf 18098693) (lf 18098693)) (node (lf 15829951136902) (lf 6767926803721240) (lf 15829951136902) (lf 15829951136902)) (node (lf 19172871) (lf 16385201724424) (lf 19172871) (lf 19172871)) (node (lf 62771943) (lf 8597237945885710) (lf 62771943) (lf 62771943))) (node (node (lf 72205) (lf 213313) (lf 72205) (lf 72205)) (node (lf 24609384083) (lf 66649116) (lf 24609384083) (lf 24609384083)) (node (lf 31864494789) (lf 14522670142502) (lf 31864494789) (lf 31864494789)) (node (lf 6597710727469374510) (lf 6697284791723044) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 14313150027912) (lf 211321) (lf 14313150027912) (lf 14313150027912)) (node (lf 16929599868054) (lf 17480549957672) (lf 16929599868054) (lf 16929599868054)) (node (lf 32941386389) (lf 16797532743742) (lf 32941386389) (lf 32941386389)) (node (lf 65400563) (lf 8319477040074790) (lf 65400563) (lf 65400563))) (node (node (lf 79507) (lf 66684542) (lf 79507) (lf 79507)) (node (lf 34006723245) (lf 8738942608244788) (lf 34006723245) (lf 34006723245)) (node (lf 128667) (lf 8316449356544008) (lf 128667) (lf 128667)) (node (lf 9024618900871388) (lf 16248963387448) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 10231303) (lf 215327) (lf 10231303) (lf 10231303)) (node (lf 20492643227170) (lf 12528165338140) (lf 20492643227170) (lf 20492643227170)) (node (lf 5912387943877872708) (lf 15972885909516) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489412817325690920) (lf 9023573582732302) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27560057477) (lf 211277) (lf 27560057477) (lf 27560057477)) (node (lf 7126927893) (lf 12528165346334) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853485730830) (lf 14525355555882) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33872465) (lf 7331290688813092) (lf 33872465) (lf 33872465))) (node (node (lf 11422415381) (lf 213375) (lf 11422415381) (lf 11422415381)) (node (lf 7664325145) (lf 88110) (lf 7664325145) (lf 7664325145)) (node (lf 111315) (lf 17623916806252) (lf 111315) (lf 111315)) (node (lf 6777925770117435448) (lf 6697972791801898) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 15277104901262) (lf 19339431952) (lf 15277104901262) (lf 15277104901262)) (node (lf 25954184863) (lf 33333768246) (lf 25954184863) (lf 25954184863)) (node (lf 114383) (lf 6624438924614668) (lf 114383) (lf 114383)) (node (lf 34291441343) (lf 8317006091683900) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 4757210232804084740) (lf 216361) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 49633933) (lf 45112348) (lf 49633933) (lf 49633933)) (node (lf 31327621769) (lf 15972886433806) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 16787446984724) (lf 62248619) (lf 62248619))) (node (node (lf 27821153931) (lf 210263) (lf 27821153931) (lf 27821153931)) (node (lf 25414690453) (lf 8739489411272734) (lf 25414690453) (lf 25414690453)) (node (lf 21274189) (lf 17622163324978) (lf 21274189) (lf 21274189)) (node (lf 16271074901) (lf 9023164218658852) (lf 16271074901) (lf 16271074901))) (node (node (lf 14592728181380) (lf 41436702) (lf 14592728181380) (lf 14592728181380)) (node (lf 49637019) (lf 55662676) (lf 49637019) (lf 49637019)) (node (lf 23374409) (lf 11288262494216) (lf 23374409) (lf 23374409)) (node (lf 17625670865112) (lf 16791473516594) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 18979) (lf 8879675265810448) (lf 18979) (lf 18979)) (node (lf 11267803901884472) (lf 27701320776) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 124647) (lf 11701116228620) (lf 124647) (lf 124647)) (node (lf 33880641) (lf 8177093504442430) (lf 33880641) (lf 33880641)))))) (node (node (node (node (node (lf 5639) (lf 34560930497) (lf 9021519246172228) (lf 5639)) (node (lf 85667) (lf 20411594776) (lf 85667) (lf 85667)) (node (lf 35395) (lf 34144844876) (lf 35395) (lf 35395)) (node (lf 120483) (lf 12938067865612) (lf 120483) (lf 120483))) (node (node (lf 4758337233298133508) (lf 207147) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8468059687) (lf 25786604572) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663880) (lf 14522665423892) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 8316450967156756) (lf 61707947) (lf 61707947))) (node (node (lf 27824823943) (lf 212315) (lf 27824823943) (lf 27824823943)) (node (lf 25414683285) (lf 33327476766) (lf 25414683285) (lf 25414683285)) (node (lf 21271057) (lf 28374507576) (lf 21271057) (lf 21271057)) (node (lf 16807930421) (lf 6626366559638566) (lf 16807930421) (lf 16807930421))) (node (node (lf 41759383) (lf 99880) (lf 41759383) (lf 41759383)) (node (lf 47011483) (lf 17488615111804) (lf 47011483) (lf 47011483)) (node (lf 31765017) (lf 8385168833792008) (lf 31765017) (lf 31765017)) (node (lf 66451179) (lf 9020142440708146) (lf 66451179) (lf 66451179)))) (node (node (node (lf 83603) (lf 209815) (lf 9023586199198828) (lf 83603)) (node (lf 85543) (lf 12392631134232) (lf 85543) (lf 85543)) (node (lf 28642216581) (lf 15347295998984) (lf 28642216581) (lf 28642216581)) (node (lf 64344805) (lf 9023160997433356) (lf 64344805) (lf 64344805))) (node (node (lf 11279883) (lf 202041) (lf 11279883) (lf 11279883)) (node (lf 88208) (lf 14045636759580) (lf 88208) (lf 88208)) (node (lf 14649952781) (lf 15349719267364) (lf 14649952781) (lf 14649952781)) (node (lf 17349179197644) (lf 8174203796737060) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 21242377) (lf 213361) (lf 21242377) (lf 21242377)) (node (lf 5588619149531696150) (lf 17066620905512) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 15725791765) (lf 16247776401468) (lf 15725791765) (lf 15725791765)) (node (lf 34021427893) (lf 7331290957248550) (lf 34021427893) (lf 34021427893))) (node (node (lf 29165431433) (lf 52528712) (lf 29165431433) (lf 29165431433)) (node (lf 21732014455324) (lf 54041646) (lf 21732014455324) (lf 21732014455324)) (node (lf 113355) (lf 13074970472456) (lf 113355) (lf 113355)) (node (lf 6849983638762731580) (lf 16792815695928) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 51712645) (lf 220435) (lf 51712645) (lf 51712645)) (node (lf 7661178377) (lf 7472301445513240) (lf 7661178377) (lf 7661178377)) (node (lf 54365831) (lf 15346491738124) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 6697969033705486) (lf 62770887) (lf 62770887))) (node (node (lf 4830534739116168196) (lf 198981) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 63794867) (lf 13765120643102) (lf 63794867) (lf 63794867)) (node (lf 31863442061) (lf 15349988228134) (lf 31863442061) (lf 31863442061)) (node (lf 34154075342) (lf 8386134664569892) (lf 34154075342) (lf 34154075342))) (node (node (lf 39660179) (lf 219513) (lf 39660179) (lf 39660179)) (node (lf 7664855577) (lf 17482429013032) (lf 7664855577) (lf 7664855577)) (node (lf 8599858840176788) (lf 16795923703876) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64874167) (lf 9023576803957798) (lf 64874167) (lf 64874167))) (node (node (lf 16005653) (lf 19337852944) (lf 16005653) (lf 16005653)) (node (lf 17062723127) (lf 33333243956) (lf 17062723127) (lf 17062723127)) (node (lf 24422941) (lf 7331836686534664) (lf 24422941) (lf 24422941)) (node (lf 9024618093459644) (lf 16799258171448) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 39657095) (lf 199973) (lf 39657095) (lf 39657095)) (node (lf 61692587) (lf 14589757504540) (lf 61692587) (lf 61692587)) (node (lf 27030030985) (lf 16797519636492) (lf 27030030985) (lf 27030030985)) (node (lf 31333140680) (lf 8596276678510612) (lf 31333140680) (lf 31333140680))) (node (node (lf 14041896524420) (lf 210255) (lf 14041896524420) (lf 14041896524420)) (node (lf 15719494197) (lf 24200636446) (lf 15719494197) (lf 15719494197)) (node (lf 32132931215) (lf 15972893773866) (lf 32132931215) (lf 32132931215)) (node (lf 25305976197200) (lf 9020140561659940) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 24333593235) (lf 209281) (lf 24333593235) (lf 24333593235)) (node (lf 16257413657) (lf 14043246008374) (lf 16257413657) (lf 16257413657)) (node (lf 108231) (lf 9638995040264) (lf 108231) (lf 108231)) (node (lf 34559356661) (lf 9020141366966314) (lf 34559356661) (lf 34559356661))) (node (node (lf 8141337) (lf 17474107494416) (lf 8141337) (lf 8141337)) (node (lf 66944671) (lf 8739493974675520) (lf 66944671) (lf 66944671)) (node (lf 51779) (lf 8313701114325004) (lf 51779) (lf 51779)) (node (lf 9024755801373886) (lf 8599305704218684) (lf 9024755801373886) (lf 9024755801373886))))) (node (node (node (node (lf 69253) (lf 17695063011520) (lf 9023168513626180) (lf 69253)) (node (lf 10277415441155076) (lf 39860248) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 104131) (lf 34145369166) (lf 104131) (lf 104131)) (node (lf 117349) (lf 17611010109452) (lf 117349) (lf 117349))) (node (node (lf 20573393541) (lf 216367) (lf 20573393541) (lf 20573393541)) (node (lf 14914706987) (lf 34124356636) (lf 14914706987) (lf 14914706987)) (node (lf 28088907) (lf 16246155302932) (lf 28088907) (lf 28088907)) (node (lf 28628557) (lf 9020275853130772) (lf 28628557) (lf 28628557))) (node (node (lf 14177456430726) (lf 204131) (lf 14177456430726) (lf 14177456430726)) (node (lf 12943601780884) (lf 8953894180286494) (lf 12943601780884) (lf 12943601780884)) (node (lf 28105347729) (lf 31733897272) (lf 28105347729) (lf 28105347729)) (node (lf 34022484723) (lf 8597241167111206) (lf 34022484723) (lf 34022484723))) (node (node (lf 48049811) (lf 25812566062) (lf 48049811) (lf 48049811)) (node (lf 17205419926682) (lf 14180660309038) (lf 17205419926682) (lf 17205419926682)) (node (lf 65385161) (lf 6696456399899656) (lf 65385161) (lf 65385161)) (node (lf 130811) (lf 8599304362041394) (lf 130811) (lf 130811)))) (node (node (node (lf 3412485) (lf 200969) (lf 3412485) (lf 3412485)) (node (lf 5299825684777029154) (lf 12527360039960) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 7473132551373956) (lf 14525078206472) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245573) (lf 11289067800590) (lf 62245573) (lf 62245573))) (node (node (lf 53287563) (lf 199997) (lf 53287563) (lf 53287563)) (node (lf 91699) (lf 17344721098780) (lf 91699) (lf 91699)) (node (lf 5984586550283113484) (lf 15971281588260) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17349177612460) (lf 6274522567693348) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 38084233) (lf 219505) (lf 38084233) (lf 38084233)) (node (lf 25683650199) (lf 17479207775272) (lf 25683650199) (lf 25683650199)) (node (lf 6128982939130169364) (lf 16797532219452) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8883537143507124) (lf 9020140830095398) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 14863981684872) (lf 55674452) (lf 14863981684872) (lf 14863981684872)) (node (lf 50690733) (lf 65073198) (lf 50690733) (lf 50690733)) (node (lf 128735) (lf 16236078460936) (lf 128735) (lf 128735)) (node (lf 34560404205) (lf 16380765699128) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 43330181) (lf 205077) (lf 43330181) (lf 43330181)) (node (lf 14107824677) (lf 27420301336) (lf 14107824677) (lf 14107824677)) (node (lf 14112034373) (lf 29967282188) (lf 14112034373) (lf 14112034373)) (node (lf 8671741968485542) (lf 8386818906552334) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9434638162336260) (lf 206149) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 8202250803) (lf 17338547064862) (lf 8202250803) (lf 8202250803)) (node (lf 8318658068976780) (lf 16385209588774) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 33873517) (lf 13078728568868) (lf 33873517) (lf 33873517))) (node (node (lf 47003283) (lf 211325) (lf 47003283) (lf 47003283)) (node (lf 16257413687) (lf 66123816) (lf 16257413687) (lf 16257413687)) (node (lf 45639) (lf 17620560576592) (lf 45639) (lf 45639)) (node (lf 8953906156129462) (lf 12942094397482) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 8194894349) (lf 17336668010512) (lf 8194894349) (lf 8194894349)) (node (lf 8470158879) (lf 25817546806) (lf 8470158879) (lf 8470158879)) (node (lf 58043085) (lf 8599298724896776) (lf 58043085) (lf 58043085)) (node (lf 6886012574026480702) (lf 7331431348993084) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 52252295) (lf 208165) (lf 52252295) (lf 52252295)) (node (lf 45438605) (lf 12079132) (lf 45438605) (lf 45438605)) (node (lf 31327621829) (lf 14522663851022) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 12251945788436) (lf 29153899) (lf 29153899))) (node (node (lf 10615529999) (lf 221519) (lf 10615529999) (lf 10615529999)) (node (lf 8201194005) (lf 7050089782607902) (lf 8201194005) (lf 8201194005)) (node (lf 8389164252632262) (lf 16385210637354) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64875251) (lf 9020690317477924) (lf 64875251) (lf 64875251))) (node (node (lf 28628560517) (lf 51191824) (lf 28628560517) (lf 28628560517)) (node (lf 5624718865320142872) (lf 52516936) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 126687) (lf 6624438387743752) (lf 126687) (lf 126687)) (node (lf 34559355609) (lf 9021515756511274) (lf 34559355609) (lf 34559355609))) (node (node (lf 17055257) (lf 37772304) (lf 17055257) (lf 17055257)) (node (lf 8740698681) (lf 8951012525644864) (lf 8740698681) (lf 8740698681)) (node (lf 6381115388755739682) (lf 8174063136557068) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 33881725) (lf 8600954971672636) (lf 33881725) (lf 33881725))))) (node (node (node (node (lf 99973) (lf 197891) (lf 8319482677219408) (lf 99973)) (node (lf 10280715586651140) (lf 20413173784) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 5840189336398889988) (lf 33887942776) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576869) (lf 8316449893414924) (lf 27576869) (lf 27576869))) (node (node (lf 10464723799172) (lf 202035) (lf 10464723799172) (lf 10464723799172)) (node (lf 14910508559) (lf 14592978742300) (lf 14910508559) (lf 14910508559)) (node (lf 53843595) (lf 15346766466084) (lf 53843595) (lf 53843595)) (node (lf 12815647313021004) (lf 9023162071175188) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 4464141) (lf 199021) (lf 4464141) (lf 4464141)) (node (lf 16792832788628) (lf 25786604584) (lf 16792832788628) (lf 16792832788628)) (node (lf 28105085072) (lf 14525360274492) (lf 28105085072) (lf 28105085072)) (node (lf 34021435061) (lf 14315952304166) (lf 34021435061) (lf 34021435061))) (node (node (lf 6414433838244998) (lf 51210292) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 96829) (lf 14182002491438) (lf 96829) (lf 96829)) (node (lf 47691) (lf 9018624975064072) (lf 47691) (lf 47691)) (node (lf 17346914925) (lf 8601365946358834) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 9705989) (lf 208137) (lf 9705989) (lf 9705989)) (node (lf 24471487622) (lf 6767789364766744) (lf 24471487622) (lf 24471487622)) (node (lf 101959) (lf 15352396292104) (lf 101959) (lf 101959)) (node (lf 60132005) (lf 8385307078052878) (lf 60132005) (lf 60132005))) (node (node (lf 44906123) (lf 208189) (lf 44906123) (lf 44906123)) (node (lf 5516420680164066322) (lf 17345794844700) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31863445189) (lf 16795915315236) (lf 31863445189) (lf 31863445189)) (node (lf 29138479) (lf 9018903611069476) (lf 29138479) (lf 29138479))) (node (node (lf 28089588361) (lf 205173) (lf 28089588361) (lf 28089588361)) (node (lf 13081309170838) (lf 50364456) (lf 13081309170838) (lf 13081309170838)) (node (lf 32940337813) (lf 15972899016766) (lf 32940337813) (lf 32940337813)) (node (lf 33354359) (lf 8177090283216934) (lf 33354359) (lf 33354359))) (node (node (lf 41760403) (lf 66160252) (lf 41760403) (lf 41760403)) (node (lf 66419373) (lf 24474840116) (lf 66419373) (lf 66419373)) (node (lf 108187) (lf 6909074462504968) (lf 108187) (lf 108187)) (node (lf 34021432029) (lf 15970863194168) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 69127) (lf 220441) (lf 69127) (lf 69127)) (node (lf 10421728490834952) (lf 33862776856) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 10890807817) (lf 15349981412364) (lf 10890807817) (lf 10890807817)) (node (lf 31773225) (lf 9021511998414862) (lf 31773225) (lf 31773225))) (node (node (lf 23257750149) (lf 216393) (lf 23257750149) (lf 23257750149)) (node (lf 8201201189) (lf 17065557159966) (lf 8201201189) (lf 8201201189)) (node (lf 14919441935) (lf 29975146538) (lf 14919441935) (lf 14919441935)) (node (lf 33873489) (lf 16377276035108) (lf 33873489) (lf 33873489))) (node (node (lf 11416121877) (lf 219517) (lf 11416121877) (lf 11416121877)) (node (lf 8739121705) (lf 17488603052072) (lf 8739121705) (lf 8739121705)) (node (lf 36375) (lf 16386969361516) (lf 36375) (lf 36375)) (node (lf 16271069753) (lf 16378081341482) (lf 16271069753) (lf 16271069753))) (node (node (lf 5155429569463331854) (lf 6766276462525456) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50691767) (lf 8880504999811126) (lf 50691767) (lf 50691767)) (node (lf 48719) (lf 8600947992350728) (lf 48719) (lf 48719)) (node (lf 34560929519) (lf 9020281221839932) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 9804456457) (lf 204071) (lf 9804456457) (lf 9804456457)) (node (lf 49633957) (lf 20508) (lf 49633957) (lf 49633957)) (node (lf 31325522569) (lf 15349713500174) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 12939141607444) (lf 62773995) (lf 62773995))) (node (node (lf 4866634042318787590) (lf 217429) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 5552520258781471764) (lf 8879677144858654) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 8389164117101710) (lf 15972895871026) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65922739) (lf 8319476771639332) (lf 65922739) (lf 65922739))) (node (node (lf 14588969297028) (lf 24445217820) (lf 14588969297028) (lf 14588969297028)) (node (lf 50166443) (lf 54089806) (lf 50166443) (lf 50166443)) (node (lf 126615) (lf 7328538151626760) (lf 126615) (lf 126615)) (node (lf 17625670871272) (lf 12943168139314) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 17054225) (lf 6767925729979408) (lf 17054225) (lf 17054225)) (node (lf 17331157561) (lf 33873262656) (lf 17331157561) (lf 17331157561)) (node (lf 117443) (lf 6626088192068620) (lf 117443) (lf 117443)) (node (lf 33881665) (lf 9023442317793340) (lf 33881665) (lf 33881665))))) (node (node (node (node (lf 99975) (lf 203659) (lf 9023994757965904) (lf 99975)) (node (lf 15692245060258) (lf 14176633770008) (lf 15692245060258) (lf 15692245060258)) (node (lf 27567426181) (lf 15343537888264) (lf 27567426181) (lf 27567426181)) (node (lf 30722629) (lf 9020687096252428) (lf 30722629) (lf 30722629))) (node (node (lf 13764334260868) (lf 214327) (lf 13764334260868) (lf 13764334260868)) (node (lf 10633247847109646) (lf 14594320924700) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 105037) (lf 15348377084964) (lf 105037) (lf 105037)) (node (lf 34019330765) (lf 11429459545124) (lf 34019330765) (lf 34019330765))) (node (node (lf 21242383) (lf 209261) (lf 21242383) (lf 21242383)) (node (lf 8470687271) (lf 34124356648) (lf 8470687271) (lf 8470687271)) (node (lf 108227) (lf 15352409923644) (lf 108227) (lf 108227)) (node (lf 33484557013) (lf 16789862903846) (lf 33484557013) (lf 33484557013))) (node (node (lf 7656974857) (lf 50415168) (lf 7656974857) (lf 7656974857)) (node (lf 16793233949) (lf 53516334) (lf 16793233949) (lf 16793233949)) (node (lf 63051) (lf 12250335175688) (lf 63051) (lf 63051)) (node (lf 6849983639570143324) (lf 14318905096248) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 18106885) (lf 204045) (lf 18106885) (lf 18106885)) (node (lf 15829951136902) (lf 24467500056) (lf 15829951136902) (lf 15829951136902)) (node (lf 54366919) (lf 17622152314888) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 12938336301070) (lf 64869095) (lf 64869095))) (node (node (lf 10342373899) (lf 215361) (lf 10342373899) (lf 10342373899)) (node (lf 32662973107) (lf 17350626701340) (lf 32662973107) (lf 32662973107)) (node (lf 28105345677) (lf 15347303863334) (lf 28105345677) (lf 28105345677)) (node (lf 34288293583) (lf 6908391025828900) (lf 34288293583) (lf 34288293583))) (node (node (lf 75283) (lf 213369) (lf 75283) (lf 75283)) (node (lf 16930540702870) (lf 52465704) (lf 16930540702870) (lf 16930540702870)) (node (lf 32939281045) (lf 17622166470718) (lf 32939281045) (lf 32939281045)) (node (lf 66974455) (lf 8389845784776742) (lf 66974455) (lf 66974455))) (node (node (lf 79499) (lf 10464695169040) (lf 79499) (lf 79499)) (node (lf 17343127578796) (lf 8739492364062772) (lf 17343127578796) (lf 17343127578796)) (node (lf 8811378329097370) (lf 8386818101245960) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024618900871356) (lf 16386402865208) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 37556871) (lf 217375) (lf 37556871) (lf 37556871)) (node (lf 10492233332311050) (lf 13215362726940) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5912387942937561096) (lf 16246153205772) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 33481412297) (lf 6274108103346196) (lf 33481412297) (lf 33481412297))) (node (node (lf 11839114384516) (lf 212301) (lf 11839114384516) (lf 11839114384516)) (node (lf 15717393957) (lf 13215362735134) (lf 15717393957) (lf 15717393957)) (node (lf 6020685853350202382) (lf 15349989276714) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33870417) (lf 8175715625236516) (lf 33870417) (lf 33870417))) (node (node (lf 4973805503337735172) (lf 215423) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 16255314473) (lf 33868019758) (lf 16255314473) (lf 16255314473)) (node (lf 114393) (lf 17623919951980) (lf 114393) (lf 114393)) (node (lf 6777925770117427256) (lf 7331291494119466) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 15281266963606) (lf 13213483683856) (lf 15281266963606) (lf 15281266963606)) (node (lf 34276212407) (lf 33870641206) (lf 34276212407) (lf 34276212407)) (node (lf 130783) (lf 5850795049756684) (lf 130783) (lf 130783)) (node (lf 34290392767) (lf 9020693538703420) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 4758336132710927364) (lf 197931) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 62225069) (lf 27425544220) (lf 62225069) (lf 62225069)) (node (lf 8177645701663940) (lf 16247764342798) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 17612083851284) (lf 65920747) (lf 65920747))) (node (node (lf 21378702983) (lf 213335) (lf 21378702983) (lf 21378702983)) (node (lf 32932981427) (lf 27421874206) (lf 32932981427) (lf 32932981427)) (node (lf 21274185) (lf 28369254456) (lf 21274185) (lf 21274185)) (node (lf 16808995413) (lf 8601226628356132) (lf 16808995413) (lf 16808995413))) (node (node (lf 77335) (lf 42810398) (lf 77335) (lf 77335)) (node (lf 50161323) (lf 65099896) (lf 50161323) (lf 50161323)) (node (lf 31765077) (lf 6625950216243208) (lf 31765077) (lf 31765077)) (node (lf 17625670340824) (lf 17616110383154) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 20003) (lf 28491950096) (lf 20003) (lf 20003)) (node (lf 50691773) (lf 27702369356) (lf 50691773) (lf 50691773)) (node (lf 118467) (lf 12250872046604) (lf 118467) (lf 118467)) (node (lf 33878593) (lf 9023442586228798) (lf 33878593) (lf 33878593)))))) (node (node (node (node (node (lf 9735) (lf 34560406209) (lf 8319481066606660) (lf 9735)) (node (lf 87715) (lf 23125309464) (lf 87715) (lf 87715)) (node (lf 38467) (lf 28508203086) (lf 38467) (lf 38467)) (node (lf 124611) (lf 15961736376332) (lf 124611) (lf 124611))) (node (node (lf 20573393543) (lf 208171) (lf 20573393543) (lf 20573393543)) (node (lf 6319525391) (lf 27400363036) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701662856) (lf 14525081352212) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 8597925945964564) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10877042234502) (lf 207763) (lf 10877042234502) (lf 10877042234502)) (node (lf 32932981413) (lf 33864349726) (lf 32932981413) (lf 32932981413)) (node (lf 28105874121) (lf 29985120312) (lf 28105874121) (lf 28105874121)) (node (lf 6705727369736931380) (lf 9018903879504934) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 40185479) (lf 27425588812) (lf 40185479) (lf 40185479)) (node (lf 65889963) (lf 47212590) (lf 65889963) (lf 65889963)) (node (lf 56994505) (lf 9018487536109576) (lf 56994505) (lf 56994505)) (node (lf 129787) (lf 8598067411450930) (lf 129787) (lf 129787)))) (node (node (node (lf 99987) (lf 220075) (lf 9023998516062316) (lf 99987)) (node (lf 7394316839) (lf 12530070088728) (lf 7394316839) (lf 7394316839)) (node (lf 30789700229) (lf 15348369744904) (lf 30789700229) (lf 30789700229)) (node (lf 61196997) (lf 9023435875342348) (lf 61196997) (lf 61196997))) (node (node (lf 37558923) (lf 205113) (lf 37558923) (lf 37558923)) (node (lf 50419856) (lf 52465692) (lf 50419856) (lf 50419856)) (node (lf 5984586550283113540) (lf 15349987703844) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17349179197612) (lf 8385310030842916) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 19499129481) (lf 215409) (lf 19499129481) (lf 19499129481)) (node (lf 5588619561984085014) (lf 13218583964712) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 16383604743228) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34021419701) (lf 8175715893671974) (lf 34021419701) (lf 34021419701))) (node (node (lf 20574709896) (lf 53577292) (lf 20574709896) (lf 20574709896)) (node (lf 21732013664284) (lf 17482429013038) (lf 21732013664284) (lf 21732013664284)) (node (lf 128733) (lf 13487288905736) (lf 128733) (lf 128733)) (node (lf 34560407285) (lf 17617452562488) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 39131781) (lf 198933) (lf 39131781) (lf 39131781)) (node (lf 14107824679) (lf 25809682456) (lf 14107824679) (lf 14107824679)) (node (lf 60657287) (lf 15346760174604) (lf 60657287) (lf 60657287)) (node (lf 62770855) (lf 7331287736023054) (lf 62770855) (lf 62770855))) (node (node (lf 9434636550935556) (lf 200005) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 63792787) (lf 14177439076382) (lf 63792787) (lf 63792787)) (node (lf 8318658068976836) (lf 15972892725286) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34154073294) (lf 8597240898675748) (lf 34154073294) (lf 34154073294))) (node (node (lf 40708755) (lf 221561) (lf 40708755) (lf 40708755)) (node (lf 16255315509) (lf 55617576) (lf 16255315509) (lf 16255315509)) (node (lf 8600133718083732) (lf 15970863195728) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66973415) (lf 9023989120821286) (lf 66973415) (lf 66973415))) (node (node (lf 16005645) (lf 19339425808) (lf 16005645) (lf 16005645)) (node (lf 8740691487) (lf 33870116916) (lf 8740691487) (lf 8740691487)) (node (lf 32815693) (lf 8177086256685064) (lf 32815693) (lf 32815693)) (node (lf 130687) (lf 17623895038008) (lf 130687) (lf 130687)))) (node (node (node (lf 43851399) (lf 202021) (lf 43851399) (lf 43851399)) (node (lf 16103487915146) (lf 41434140) (lf 16103487915146) (lf 16103487915146)) (node (lf 31327621831) (lf 17622153363468) (lf 31327621831) (lf 31327621831)) (node (lf 33347194056) (lf 9018489146722324) (lf 33347194056) (lf 33347194056))) (node (node (lf 73231) (lf 215375) (lf 73231) (lf 73231)) (node (lf 7664323093) (lf 6767927609027614) (lf 7664323093) (lf 7664323093)) (node (lf 32132404935) (lf 16246161070122) (lf 32132404935) (lf 32132404935)) (node (lf 25305975672912) (lf 8175853064191012) (lf 25305975672912) (lf 25305975672912))) (node (node (lf 28628560531) (lf 37766672) (lf 28628560531) (lf 28628560531)) (node (lf 16255308313) (lf 47798326) (lf 16255308313) (lf 16255308313)) (node (lf 126675) (lf 6624300948789256) (lf 126675) (lf 126675)) (node (lf 33485089513) (lf 9020691122784298) (lf 33485089513) (lf 33485089513))) (node (node (lf 8141329) (lf 45162512) (lf 8141329) (lf 8141329)) (node (lf 34275683999) (lf 27430787136) (lf 34275683999) (lf 34275683999)) (node (lf 54887) (lf 9017388561344524) (lf 54887) (lf 54887)) (node (lf 8989227831901374) (lf 9021518172430396) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 71301) (lf 34560669888) (lf 8390124689217604) (lf 71301)) (node (lf 10280715587439138) (lf 17062862796824) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 100933) (lf 33341632596) (lf 100933) (lf 100933)) (node (lf 28627557) (lf 6909074999375884) (lf 28627557) (lf 28627557))) (node (node (lf 27015844485) (lf 219439) (lf 27015844485) (lf 27015844485)) (node (lf 14910510607) (lf 13218315528220) (lf 14910510607) (lf 14910510607)) (node (lf 5948486421909898250) (lf 16247765915668) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32823909) (lf 9021512803721236) (lf 32823909) (lf 32823909))) (node (node (lf 14177456166022) (lf 207203) (lf 14177456166022) (lf 14177456166022)) (node (lf 16792832795812) (lf 8954169058195486) (lf 16792832795812) (lf 16792832795812)) (node (lf 28105611464) (lf 32002333752) (lf 28105611464) (lf 28105611464)) (node (lf 33484564181) (lf 12941557526566) (lf 33484564181) (lf 33484564181))) (node (node (lf 41758343) (lf 83502) (lf 41758343) (lf 41758343)) (node (lf 17205419922586) (lf 47737902) (lf 17205419922586) (lf 17205419922586)) (node (lf 56988313) (lf 7329775102217224) (lf 56988313) (lf 56988313)) (node (lf 128755) (lf 8600953629495346) (lf 128755) (lf 128755)))) (node (node (node (lf 9703941) (lf 201993) (lf 9703941) (lf 9703941)) (node (lf 5299825134215644166) (lf 14039194295320) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036082504795268) (lf 15349711927304) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245541) (lf 6625951021549582) (lf 62245541) (lf 62245541))) (node (node (lf 40705675) (lf 203069) (lf 40705675) (lf 40705675)) (node (lf 15449483827) (lf 54041628) (lf 15449483827) (lf 15449483827)) (node (lf 5984586550283110412) (lf 15972892200996) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 122479) (lf 11704337454116) (lf 122479) (lf 122479))) (node (node (lf 28089589385) (lf 199029) (lf 28089589385) (lf 28089589385)) (node (lf 24608853655) (lf 13769684058152) (lf 24608853655) (lf 24608853655)) (node (lf 6128983214008076308) (lf 17620555333692) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 8742593090398388) (lf 8175853332626470) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 29031214216) (lf 65095288) (lf 29031214216) (lf 29031214216)) (node (lf 66421437) (lf 66123822) (lf 66421437) (lf 66421437)) (node (lf 114331) (lf 16373517938696) (lf 114331) (lf 114331)) (node (lf 34560404157) (lf 16793084132408) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 51718789) (lf 206101) (lf 51718789) (lf 51718789)) (node (lf 14103628297) (lf 27688737816) (lf 14103628297) (lf 14103628297)) (node (lf 9816541705) (lf 14525079255052) (lf 9816541705) (lf 9816541705)) (node (lf 119401) (lf 9020137608869902) (lf 119401) (lf 119401))) (node (node (lf 23257750155) (lf 209221) (lf 23257750155) (lf 23257750155)) (node (lf 7664330277) (lf 17475986542622) (lf 7664330277) (lf 7664330277)) (node (lf 8318657665534092) (lf 17622160179238) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 29153873) (lf 14315683868708) (lf 29153873) (lf 29153873))) (node (node (lf 7400970914441363) (lf 212349) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664849433) (lf 66649128) (lf 7664849433) (lf 7664849433)) (node (lf 61017) (lf 16248993536104) (lf 61017) (lf 61017)) (node (lf 127609) (lf 13491852308522) (lf 127609) (lf 127609))) (node (node (lf 5119330265992800268) (lf 10877015178256) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062194735) (lf 8738942876680246) (lf 17062194735) (lf 17062194735)) (node (lf 66435797) (lf 9021511193108488) (lf 66435797) (lf 66435797)) (node (lf 6886012573489609790) (lf 8175856285416508) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 6977933276680327) (lf 197927) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 62216875) (lf 24441802780) (lf 62216875) (lf 62216875)) (node (lf 28104297097) (lf 15347297571854) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 6626913899537428) (lf 28628523) (lf 28628523))) (node (node (lf 6316367371) (lf 211285) (lf 6316367371) (lf 6316367371)) (node (lf 15719492133) (lf 7261196016713758) (lf 15719492133) (lf 15719492133)) (node (lf 7825252091006094) (lf 16795916888106) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65923827) (lf 8177090014781476) (lf 65923827) (lf 65923827))) (node (node (lf 28635902613) (lf 42807320) (lf 28635902613) (lf 28635902613)) (node (lf 5624718383880622104) (lf 14183637752908) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 114327) (lf 7328125834763272) (lf 114327) (lf 114327)) (node (lf 33484559065) (lf 9023165023965226) (lf 33484559065) (lf 33484559065))) (node (node (lf 17055249) (lf 17474107497488) (lf 17055249) (lf 17055249)) (node (lf 17071677) (lf 28504533056) (lf 17071677) (lf 17071677)) (node (lf 118501) (lf 8596275604768780) (lf 118501) (lf 118501)) (node (lf 17347443265) (lf 9023167439884348) (lf 17347443265) (lf 17347443265))))) (node (node (node (node (lf 71303) (lf 199555) (lf 9023170124238928) (lf 71303)) (node (lf 24338844293) (lf 12389920559128) (lf 24338844293) (lf 24338844293)) (node (lf 5840189336935760900) (lf 34156379256) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30726757) (lf 8386818638116876) (lf 30726757) (lf 30726757))) (node (node (lf 13763258682500) (lf 205107) (lf 13763258682500) (lf 13763258682500)) (node (lf 14914706959) (lf 47737884) (lf 14914706959) (lf 14914706959)) (node (lf 61710027) (lf 14522669618212) (lf 61710027) (lf 61710027)) (node (lf 34019333837) (lf 8390118246766612) (lf 34019333837) (lf 34019333837))) (node (node (lf 10876100109) (lf 200045) (lf 10876100109) (lf 10876100109)) (node (lf 93751) (lf 27669322792) (lf 93751) (lf 93751)) (node (lf 43603) (lf 15349993995324) (lf 43603) (lf 43603)) (node (lf 34022484709) (lf 15965226037286) (lf 34022484709) (lf 34022484709))) (node (node (lf 78361) (lf 47793718) (lf 78361) (lf 78361)) (node (lf 8740170269) (lf 50364462) (lf 8740170269) (lf 8740170269)) (node (lf 63069) (lf 11700579357704) (lf 63069) (lf 63069)) (node (lf 17346914877) (lf 9023990731434034) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 18094597) (lf 198925) (lf 18094597) (lf 18094597)) (node (lf 30917873314) (lf 24199063576) (lf 30917873314) (lf 30917873314)) (node (lf 20746823) (lf 15972884860936) (lf 20746823) (lf 20746823)) (node (lf 27577895) (lf 6626363338413070) (lf 27577895) (lf 27577895))) (node (node (lf 53302923) (lf 209815) (lf 53302923) (lf 53302923)) (node (lf 10774258872239122) (lf 65073180) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 27567950477) (lf 16797525927972) (lf 27567950477) (lf 27567950477)) (node (lf 17074804271) (lf 12254093272100) (lf 17074804271) (lf 17074804271))) (node (node (lf 54862477) (lf 207221) (lf 54862477) (lf 54862477)) (node (lf 16930540709030) (lf 17068231524392) (lf 16930540709030) (lf 16930540709030)) (node (lf 32941386437) (lf 16247776925758) (lf 32941386437) (lf 32941386437)) (node (lf 31780407) (lf 8388196517322790) (lf 31780407) (lf 31780407))) (node (node (lf 41760395) (lf 66649123) (lf 41760395) (lf 41760395)) (node (lf 34007775925) (lf 8738255413472308) (lf 34007775925) (lf 34007775925)) (node (lf 128715) (lf 7331286930716680) (lf 128715) (lf 128715)) (node (lf 34021431997) (lf 16383181627448) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 3936775) (lf 212253) (lf 3936775) (lf 3936775)) (node (lf 87595) (lf 34131213336) (lf 87595) (lf 87595)) (node (lf 14112033289) (lf 14526153000972) (lf 14112033289) (lf 14112033289)) (node (lf 27562537) (lf 9023161265868814) (lf 27562537) (lf 27562537))) (node (node (lf 27552717445) (lf 218441) (lf 27552717445) (lf 27552717445)) (node (lf 8201201173) (lf 17340435068958) (lf 8201201173) (lf 8201201173)) (node (lf 6020685853485732934) (lf 14525087119402) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33872489) (lf 16789594468388) (lf 33872489) (lf 33872489))) (node (node (lf 11422413333) (lf 210303) (lf 11422413333) (lf 11422413333)) (node (lf 8739121689) (lf 27425544238) (lf 8739121689) (lf 8739121689)) (node (lf 60951) (lf 16799283079276) (lf 60951) (lf 60951)) (node (lf 17345860153) (lf 16790399774762) (lf 17345860153) (lf 17345860153))) (node (node (lf 25677346447) (lf 21244165136) (lf 25677346447) (lf 25677346447)) (node (lf 50691743) (lf 27696602166) (lf 50691743) (lf 50691743)) (node (lf 65119) (lf 9023160460562440) (lf 65119) (lf 65119)) (node (lf 34560929471) (lf 7331843665856572) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 9808650761) (lf 207143) (lf 9808650761) (lf 9808650761)) (node (lf 45435533) (lf 33317474332) (lf 45435533) (lf 45435533)) (node (lf 31329723081) (lf 15349981936654) (lf 31329723081) (lf 31329723081)) (node (lf 65919723) (lf 13076581085204) (lf 65919723) (lf 65919723))) (node (node (lf 4866635141830415366) (lf 218453) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5552520258781464596) (lf 8950045889560606) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 107089) (lf 16795918985266) (lf 107089) (lf 107089)) (node (lf 8813030826419378) (lf 8389845516341284) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14592728181394) (lf 83484) (lf 14592728181394) (lf 14592728181394)) (node (lf 50166427) (lf 17070124232782) (lf 50166427) (lf 50166427)) (node (lf 8670640303869078) (lf 5851894024521736) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17625670871256) (lf 13080607617074) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 17052177) (lf 24465402896) (lf 17052177) (lf 17052177)) (node (lf 33849917) (lf 34141699136) (lf 33849917) (lf 33849917)) (node (lf 117411) (lf 6696456936770572) (lf 117411) (lf 117411)) (node (lf 33880697) (lf 9023579756747836) (lf 33880697) (lf 33880697))))) (node (node (node (node (lf 75403) (lf 205711) (lf 9023448223373416) (lf 75403)) (node (lf 15691169481860) (lf 14588952203288) (lf 15691169481860) (lf 15691169481860)) (node (lf 30791799493) (lf 15346490689544) (lf 30791799493) (lf 30791799493)) (node (lf 30722597) (lf 8177086793555980) (lf 30722597) (lf 30722597))) (node (node (lf 71179) (lf 217399) (lf 71179) (lf 71179)) (node (lf 10633247847107598) (lf 50364444) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 14651005509) (lf 28362960932) (lf 14651005509) (lf 14651005509)) (node (lf 34019330733) (lf 6626091413294116) (lf 34019330733) (lf 34019330733))) (node (node (lf 4463113) (lf 201071) (lf 4463113) (lf 4463113)) (node (lf 5586648824694721558) (lf 13218315528232) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 124627) (lf 15971287879740) (lf 124627) (lf 124627)) (node (lf 33484556981) (lf 17614499770406) (lf 33484556981) (lf 33484556981))) (node (node (lf 14955017) (lf 50366016) (lf 14955017) (lf 14955017)) (node (lf 21723960600604) (lf 17069842143278) (lf 21723960600604) (lf 21723960600604)) (node (lf 6237280849675981850) (lf 7330599735944200) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6849983639570143292) (lf 15968178829368) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 37032581) (lf 206093) (lf 37032581) (lf 37032581)) (node (lf 7661178405) (lf 8738251655375896) (lf 7661178405) (lf 7661178405)) (node (lf 60658375) (lf 15343538936844) (lf 60658375) (lf 60658375)) (node (lf 61198023) (lf 14312731078670) (lf 61198023) (lf 61198023))) (node (node (lf 10342375949) (lf 217409) (lf 10342375949) (lf 10342375949)) (node (lf 47539859) (lf 21218480158) (lf 47539859) (lf 47539859)) (node (lf 31867642573) (lf 28363485222) (lf 31867642573) (lf 31867642573)) (node (lf 34288291535) (lf 7330603494040612) (lf 34288291535) (lf 34288291535))) (node (node (lf 13380115) (lf 214393) (lf 13380115) (lf 13380115)) (node (lf 8668436843023510) (lf 17069305270312) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530564) (lf 14527778299972) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400551) (lf 8600952018882598) (lf 65400551) (lf 65400551))) (node (node (lf 16005659) (lf 20438855696) (lf 16005659) (lf 16005659)) (node (lf 97855) (lf 8880504731375668) (lf 97855) (lf 97855)) (node (lf 113245) (lf 9020136803563528) (lf 113245) (lf 113245)) (node (lf 9024618900863164) (lf 16798721298488) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 39654023) (lf 218399) (lf 39654023) (lf 39654023)) (node (lf 20492642436106) (lf 13765120637980) (lf 20492642436106) (lf 20492642436106)) (node (lf 5912387943877872648) (lf 16247763818508) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411273) (lf 11289873106964) (lf 33481411273) (lf 33481411273))) (node (node (lf 14038137640068) (lf 215373) (lf 14038137640068) (lf 14038137640068)) (node (lf 15717393941) (lf 14177439079454) (lf 15717393941) (lf 15717393941)) (node (lf 32132931275) (lf 14526160865322) (lf 32132931275) (lf 32132931275)) (node (lf 12956659814027344) (lf 8316453114640420) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 4974933052512019460) (lf 217471) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16255314457) (lf 34136456238) (lf 16255314457) (lf 16255314457)) (node (lf 111303) (lf 17624185241710) (lf 111303) (lf 111303)) (node (lf 6777679273082794040) (lf 8175716430542890) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 15281266963598) (lf 14175560028176) (lf 15281266963598) (lf 15281266963598)) (node (lf 34276212383) (lf 34139077686) (lf 34276212383) (lf 34276212383)) (node (lf 114335) (lf 6624851241478156) (lf 114335) (lf 114335)) (node (lf 9024756340350174) (lf 8177093236006972) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 4758337232222555140) (lf 199979) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 62216845) (lf 28499290140) (lf 62216845) (lf 62216845)) (node (lf 7614145052117128) (lf 16385203297294) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 6697969839011860) (lf 62772939) (lf 62772939))) (node (node (lf 27821153927) (lf 214359) (lf 27821153927) (lf 27821153927)) (node (lf 24340417173) (lf 27690310686) (lf 24340417173) (lf 24340417173)) (node (lf 21274129) (lf 29979867192) (lf 21274129) (lf 21274129)) (node (lf 16808995381) (lf 9023439096567844) (lf 16808995381) (lf 16808995381))) (node (node (lf 14430743) (lf 51199006) (lf 14430743) (lf 14430743)) (node (lf 50161307) (lf 66148476) (lf 50161307) (lf 50161307)) (node (lf 23374361) (lf 6696318960945160) (lf 23374361) (lf 23374361)) (node (lf 33356411) (lf 8175717504284722) (lf 33356411) (lf 33356411))) (node (node (lf 22051) (lf 33323806736) (lf 22051) (lf 22051)) (node (lf 67470015) (lf 28507678796) (lf 67470015) (lf 67470015)) (node (lf 118435) (lf 8175025209238540) (lf 118435) (lf 118435)) (node (lf 13519680638611520) (lf 9023580025183294) (lf 13519680638611520) (lf 13519680638611520)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1809b3e18d87aa513401348a82c20b1400f6c7922a6ba82c26d4840615a9b3e003863a6e086e66db80126e38c525b7843e6e280922929ad20e6a0ca1ff85452a3d0fa41b40130b0856a6cf9b5218e9b821b99b6e48a80123cb9b9e1ff82c76d4815a0d387e651440136d4856a6cf863a6e086e66d48eaa308922a6ba848e31b801232d88962438e1649b9046427926a40f919637c9b6e0b190922a39b89424c8120288c6a2174a8f48a9aea225890e0b09b523aa8df2619881e5bd8a8e2a28b9e2c4838a55e42c748a9aea24e82c66e2880a01d882d0b1db6e6d4863a6e0922a6ba986620480a231a88622e68a862c490926e4898a6b480660e6815a0b1509336b8d966e79b962f5c7fe3ec9021243ca462929b8a1b5c8120288c6a21840130b09b523aa8c2215a9b3e48a9aea101922240c9072424915a48b92623858e0e2918a4a2f59b8a20480a231a8866111893a17c801234a9b91004db6e24e898a6b4839a1d19b6e0e680666d487d61a582ba004818a088854d003db1e48a9aea0b09b525b79b8a2028c3a01d8a4a8399b8e3aa952a3858f2600390de40b918a20b893a3498d566e4400f6d4848e0fe890e00386d50afc15a0af46d76ba9b5215187d61b5815a45482be411909d54ac48e498903245186d61f58545356d22a6ba9ad20e68c5e6e28a4a30e8df20b098663c98f2e6e7952a3569b3624e814683b60e748a9aea0b096de6e28a4a30e856a6cf8df21019866314843e10e809217c9ad26db839a83294fa54aa0e66cd8f260518d5a24ea0ed53edad26ba839a53e9b89839c2c25b79b8a48a9aea2928c5215a9b3e101843a17c843e0249ad26db839a8328c3a37c83fa619952a6cd814683b893a3548bf23358cea3319b963a7851238584ba49790fb4a490f954accf63538f6215c8a8e54a60cb6db8c3a6d49b9e8328f2e3a98e16499903a457875153edb92265894a53e456b0fe922a6ba82c26d4827e375863615a912640b918a49796de6e2880a30e80762928e1220a8e9e3aa88963339b8d48ac2c2101809a48a9b92317843d48ac09a0b09b52101922a165860a17f86166db9b3e6e68f361008dd630b843e2f78c526e38eaa383925e40b90de449a0e66c7856683cc62e11b60e7100848e18d890e0038569838c47200b84cd48ac09a0b089a31018435265c9a22d289950b0c40613c84ea13b84d26e49b6e6b49b36839922a6e28c6a110922a6e28c6a13c9b9213a9b6e13b9ad21349b36839814633785968389aea0b09b3e1809b9a30b9b9a3cd9aea019839a0518cde619a0f283dcd2a065923748d907f483907d83cc39a204893a21788662c38a862e795710b0c0660e6881205183fe09f84be43e902e41b908e06582c224e8a4621960e31658cde0ff85fe1859b526cf9b9a30b8f3637584be43e910240b903a455925e44a8742383869a159522b13b9ad21349b3605184f26e48cde0ff84ea6db8c32252806e83884be43e902e41b922a0658d2a0e68f366ba86166e660ef01b880a17f86026ba9b9a0e68a4a065882e83ad076464d27246460e313b9ad213c9b922528c3213a9b6e1349b36839814633783fe10184423199b9a3cd8d2a8389229839c14633783fe01580a20269b8a6ba894a0e6819641ba0e340b90fa12f60df0269aea0249ad2015801e20284062f88c1a3178c666e49b9a2528a4a20b918a40b90fa1339b366b7c3fe337814612f56df10180a231a843d5b2c14a6b781466b4825204f96af13b95a302481b94c3d6ae1449b363409b965ab930e6c785266e086fa6cf96de56896c95b7c6366d456d349c90cd568c7aa1f096d256883d253e530f3408d0a5ab96de2fc930e5b9c0ce11c56df6e5986a6b789e214b96de6e08d7207896e61f295a1836dade6e5816234084cd355cd562f88d59086c3fe02d850e1174217085802e08660d7378860239760d31b1869a1b29431833c6a21b39475832db6e6e787ea6d45cc78329cc61789db9832c5de1799d05831c0b231b845d830c16e2de60bf3788c4a39460bb2ae8ab605795f70598b79562d27e4a09179334ccd25628caa57d55974a191ab49591a9334ccae3299595333ccd22f78ccd81dcbb681d60b705584da06e60b323888c62bb60af3408d85629d8a662a8aed82acfba1c54d0734184cd829c722828cf223c78c15827c36e014490f31b8461240c90e2af8901826c81229e8c6221960973eb9021824ccfe33e8b79823cb1e0d6608b2c7835d821d2a247851d724c89e9413d04e47560831f0971d81fc2de0d6607b2ed887a2488a0e277607721e89e5363cf1a3f14d8b3c38f851c5cd8e2fc8d890d8cb220d7434f0d88ac60d347131c58b761c4607310f801e133606f3128cc181acd2e34e8c15819cd3234f8c15818c3720ee605f2c286a63ae605b3698d9e7f44b275f9960a0f694a52a5ca2e2a58b26295576f816976e5e7868a5dd605b524947e1a094715dbc6ae1a5976d056daea0cd9b51054c1520568b79815c29216460530fd8421) (ReplayFast.packedGroup 6 0x875cc5210e61cf2efa1cd874cada2baa1cf1eba061872cb9e2a1513b4a09139871ce7e39d8c1584bcf0e3df52af84b92ad499d2724994f133c58f1230561c328f8f1237b61bf2ee8f1a1f28fcd86ec20227761b728d8b9a2a161b328d8a8586bc83229f61ab284892226461a73118d4d04eca3629f413704d801a04e61a331da19f3118cc9866ce2238f8c15865c5721c661932c88355863cd663e6618b2ef87b60c883b9861cb2284f61830db81f20ed5143461914185fd2b24ab61271cda12585ece820c8a17715c867185ccbae39c878a3e5616f0dc8bbe818871a0c58322164616b2eb8e721e88f95859ce721e2a14d858c87a242615f4a8929d856c8c2855d1e2468d2a246861472c8a145854c7c20c8a061853cbae3bf8fde8498f964a792a24ad50a747892a2429614b3c68e7a2ee900a1ec8fc1851c30a0d5614331d8fbd84fc3120d5613b28d8e3a84de09230561333868e2e30550bf48490bd42bd2a242b612f4ac917184ac3123a48671849cfde848cefe3d0611f0c2a061846ce42845cb123bb442301e8421844cb9a20c8a81437c0fe4379292415610f3258c922bb610b3408d81841cf1a840ce923f044771028c9611d60ff42a90c583ecc6229e8e6583ccc4633160ef3128cc5839cc4635441bb09481b9149c63a31c8525836cc8283651973238d81072cc563df41c3070801e07250cf46590cd838cb1a2bb60df2c88359836c0ce11e60cb2ba835940bcc4640b609b2c88e7a3bc5b9f1048656320846d6e6cf361d05b9733a850512ecce2147814a12e5b9332096e543fc0b614383f643f845e2f08bce1079ad26cf50ff0fd90de43892924a590c643f841e2f19b3d6e2c0ca2bb516349091616e0cc763605b3f052850e12e5b371ff8551149c3f611f85261165b1f05884cd6bac09e0bc496f2de815225b81c56b4d0fa431519b4839199619d03a43156cb0e381855b0c87e242557b1219b1d54ac88201454fb051819520ac80a292882953dca720bc54532c38aed513cc4a332544b0278a7a0bc447703684753bec09e8264eeb3ba8ac23be530f33a8d4d49bc37a0dd805141cd29641c526b4ac9275498d1022438219497c7ba360523b3008d8140ad02a00552330dd871948bcc7644a522b0fe863615952233178d4d465d272457515b0ec820d219c812262886520bc80a30e8a4a20b51572c38a85449c98625a8b7942ad292449505341490a93e2cb6e2664f7b3de8b4e3e2473f0e3873d454c81221951470368aed44acfb2360509f48c903f40f909d439cc76332509f458838e1d4508f31d8cc5412d1964909269411d04a48e503b4a490dd40cc4060288c6a1104e1330b880a01b894a20b8e0a34a4d5b31d8ed6331490f40e90e51d1c81603489d6322889118cccee33c8b7917ccc16014846630580523a5832619e456b3788e550afcf5e3b58e55003c00e16582bd0b0d0e2056d29643f400f0b0800e10d9b360569b82101863210f801a11c8c8e6e58ce211a86566cf80926b4814618b85f248a9aea15a912a40e910212f415b00385f205682bd18cc00e2f7840611b862e48a9aea3199b9a0b0800e5b78c52240890e6d49b8e3aa8c1a17c82be0569b82195874510dc40610d843e2f78be283845f30af82c210183fe1009b366cf843610f8bde15c846d10dc01a00784722fc84cd0afc2c25b79b8a101843a8378435056d22a6ba82c25b79b8a4119b9a2928c3a6d484060af809210f8c523179b8e6e48eaa18c815a6db85f21d1db3e375856a38491264a4925d056daea2928c3a6d487da3cd8e164989032451815a1b646332f7800e101a0f10afd22a0b0800e5b79b5210182be18b86326cf85f26db94fa317843e00684690afdad248a9aea0b0800e5b79b8a4119b9a2928c3a6d482be17c9b6e1f694fa0e68c5e3568746457903a4998e163a78eaa6e3902f3208cc50afdaea6e68a4a01d9b3e09f856a449902e42382bd411d22a6ba82c26d48406319843e10e8092180860e6b49b3e6db839a09f86321f68562449902e455873d004ccf6133400f0b084060039b9a31980126db860e10e456b09f8561004c2c26c7801215a9b3648a9aea4119ad20e6909d44bd03e44b509f1019b8253d8526148a0d9411c2c20039b9a3198c231018c2115ac2c26d480126e087da6c7800e6e68c660fe922a6ba8406142856a6b48c23024843d15ac39a051873e12c82c743e9155004c00e6e69b1e0fe922a6ba82c26d480126e482c66db856a6cd8c2201580920289ad26e289960e6814630c894a5b0a0ee0659b3e41b827e18d902e4498561308c00e6e680126e4856a6cd8cde3199b1e0fe922a6ba82c26d4840611186026cf827e18d856244a903a44096ca12f456b0039b9a0048c666c782c2101843e6e48406007809202884ce6b49b8a2658d02252930e6e542c76e48c660b08406183844602480a26b49b8a265894a5b040130039b9a0b080126db860e3db87fa1de40130039b9a6c7922a0b09b52004815a0d3944a)) (q (ReplayFast.packedGroup 6 0x2e5a125461c3fa6cf45671b1a0cd158c49283144570fe8455100c40215944b31008561117c3fa117445b0fe84590ffc3fe12c44bf0ff84bd12dc3fe12d44c30ff84c1209c80a2094a5b28b8a59107c3f6107442b0fd8429295ca2e2954a4f28b8a4d297ca2e2974f972eb8f950eacbb20ea4f9b2eb8f993e4cbae3e44fa32eb8fa126ecbaa26e49b72ea89b526bcbaa26b49b32ea89b1109c3f6109441b0fd84190a1d1860a1508b484908946bd21246b401749c8015425d272425505f49c905d452d27245251fb4a591f9463d29646350cb4a590c9470d25647050f749590f546cd28246c50f34a090f1481d28249f4b3f4a88b3d46ed2a246e51334a89131444d2b2444516f45b92c9480d16e489519f45b919d247d20e24750874839085419d20e419514f490914d426d242426502b4a49029420d2924204bdb4868bd947fd21e2f651fb4858bd92cfd20a2cf4ab34808ab146cd1fe2ac508b4818ab140dd1fa2ac491f46c891d0a1d08a0a1401740d80158ddcc6e118c3fa11842bf31282bd86bcb0e2e6a1ad8dcc30a0ee4f9f2eb8f9d817ce6e81762872e7a285850cbba85062f32c8a2f18c0cb1e8c0482f01d882d836c40a83644bb0ff84b96c7c40e6c756e710296e5835cc668354d071038d05363cbba36351d72ed91d5111c40611144431018441215c8122154863204886137bca3e37b429f290829d10ec40610e443f101843d11ec40a11e4473102847111bc40a11b446b10284692a0ca362a04a8b28d8a8924dc81a24d485b2048859217c81221749df2ed89dd224c81622444cf10384cd278cbb627849db2ed89d9279cbb627949eb2ed89e93f3cbba3f34fbf2ee8fbd3f1cbba3f15b030039b01164c4121646057104a0558dbc3120d843c32ef83c10edcbbe0ed43bb2ef83b93f0cbba3f04fcb2ee8fc9891c7c289162833c0a28187ec7ba87e61c33a1a1c16e4c40a6e4443713484358dac3060d443c72ef83c58d9c87e2bb636321e8a16242635f24889990efcbbe0ef635b8818eb98d5c07e04a635328688fd8d3cc4a394a34b2fd8cc58a1ca36391a285850ce8e85063472ba83558b4cbb621e8aed860c5d61799d954aac3560d782ce88451ef2efa181479c8d22bb51c7049830a82251bf37291a78b491a5294caf628b8b9634988224718a5247b91e648492824aa91be3d1838e25751c72e5838a0e18f4625792aa48491c58abe2ae4aa63433278df23ba51a346891b98cfcc52332633b0c483598cdc44e796633385588b58cbcb0a37ea2268cae2163af632707c81fa01462272c28b96889632324088fe3128c7e3314f4339a8fd63bf8b961ce8dfe4a78f418c7c2de88d558b56287f5875c406875631b4ab87f58c5cf0a3c18c158c4ca12263630f2d48b763e1630b4a091a58c1cc1684c8e763b963030c281260d462ff0f495a58bece828bdce363bb62f33a08ef58bbce363ba62eb2908aed86ecbbe21e8a1686e62e71a8a2e339b8ec12a1cb162a161032ef87ce84041af06b80518b7ca2e2944a7f29fa1ae20f8d51806c82280662db21b88bd446d256446853d8b5cdce49fa2d34a0924d872cb1287262cf3bd8c7e2bb62cb400a2c739e8eed8b0c82222d62b7187a2b61885043005920e410612b1f1a1292a1ce4e2a162bf0de892a2de61072eea1058aec4a26c362b7026843d8accae60d462938a492858abd21247b62ab6e99b0a1219b25472d2b247262a73c3876638d8f7d8a8cf0e1d9a1958a6cbae39aa299004c40e004629f1e7a2698a6cd663728f9e85f9245872ca368724aa32a88a9e193629728b8afa0ad8e062e28a5586bca3686b611328da1118a4cdca494d256494628f2b18aea3bb628b32a8ec184ac57284a628720f8a7d8a0cbba4008e7a3f0515728d8b9e3939155847c7ca2eea11d872ce32872627f2efa11d818cbbe818627b0f9945589dde522519be92a1ca362e78a8589bc30a2ef83b60d7835607ca26d89ccba23e0626f0b2a211448d186448626b113864d899c53e898d2be897d256446625b12b8721895ca362a1529f3ae866f19b929d894e15e45d624f8858eb9889ca2e0aaa225892c2e20b48051891cbbe0c883720f162432e78f8588fc9222de623b0b38051478cb86478466f4a8927919ac66a2ba866d478cefe39a8a2e2be8dfa47861fb3a4a1f988dc31288ccb160d561fb2ee900687e622f2d38b521c6622b28ba22737e8a55841c7c684162232728215887c7c685d621b049a089478ca5647891ee4a8921249e92b64aa8eb23e48d963ce62178219279884c11a0438051854cbbe854620f28b8822293620b3bfa16944dd2b244d526b49a9135881e17e49d51f74ac91f62ac62033a18e8e3055183461918187fd2be474d25647461fb3c08fc187dce4e2e78f7d15bcafa2e58a2e37e8f420e28a550a0c642193828215b61f30c2a1cd87bcbbe1f2a0612a1c2de2a161eb2c08ca63b0618f2eb87a686361e728f8b79878cc8233261df0548051876ce823bb612f1d7a12d) (ReplayFast.packedGroup 6 0x6c8e62611f84966c866276d5848278b66232e78ba24545d7775d83a67155bff3168c623de564332996416f1dbfe8159bc5987cba234e8f81986c08204c66172778d85984c25209b89dd983c01e00f82e9982c01a00c82e9981c03600ea201975cc5e975843d980cc5e10f65ff4f094ea0f8944110ecc6610e65fb93d8cc597dd00697cc75e20165ef54ba54f953947997ac3ce57265e700f82f1978e5e29799d8e1759cb9979c5d21739ce1978def673685e675b65df3178439976c08e0bc65d7009802a8806443323a441974c09e0144fc73f18fca3a38f11973c20a0818051972c09a0288a81971cbfa3018d85970cbe236165bf11e8e8e3238fcd96ecb3226b65b72ce89ad96ac13a96aa1b196ce0663e065af86c813a0a4a5ab02782e5969cb4e2d4871d968cae60c789de967c932014659b2dc83c5844cb0e844659702380962a0632795aa325964e3163e04ab34748ab18c9e326827e56a0f083be0c7a09d963c14e084658b2db898d961c7ae0dc8719960c3720ef657f1e7970d95ecac62b9890595dca1a240657322281fe277656f3008e5d95ac36a0c583b9745cd921e78d72745656716c864592be4ae209613b0daa139958c316873466f3ae866e3d2655f2e88d463e0655b0da8b79955c9ca288655324589b1953c3e24fb654b3f894ad951cfe2501638f0f893f9604c31e8e34a532808a515d5d81235a9755422d08a3b0632f39ba32d8cacafa8ca8a5593ac1e293a83a9926cb82208a4993c5cf163f365435b490758e8cdfe37e97850cac28a0ca528f2fd8e5d111c09a319844547dcca648650a352b96120f59405226ca2e22691de47ca08647d905249e83422288ebd2a5c09e4544a5b2e089168cc8dae8e8489f3e7a2063b0489b28b8a96296889e0d090a241491f64a38899227c89e22b91f649d8ebd94fcafa2c294a194ec8ee2338aed94dcc7e31e8aed94cca02856652f8c5a4f7312a4f594ac41e433d0ce1d4652708083b5948cfe25e4651f3818b82893651b6ae8f366b16517208a2dd8abe2ae848651337fa35b3bfa35a3e5650f0f59609341c71a3418711139c4e6004650b1328c15450d1424b142f743e84c10bbc2f600882ed941cdfa3ae65032bda3a193fcd663e764fb3598dc993dcc463de63c71ed87560dca24615c87128f1871993cc9ca28964ef1d5a4ed488ccf648864ef3a0a4ce15c8ef2188861e0268c5210f64eb8f789b5939c1561336357030a355938c81a2de640737fa405226c89a3af64df31d8f11936cc763128c15935cf123ef64d33f89701933cac62b087aa85d62a30dca2a1932d00a8b151ff47f919a20964c73a48d7e92e64c315ca4bf3c6871992ec7ba3c48fc192dcfee5bf64b310aa4af46790d992acd7e35e8c15929cc5a21751b30db82060ed4b373298b0239a8bae245886e35889ae47391d246c92be2cd8f91928c8922bb649f0ad9d11926ca4e8e7895d91dca4e8858eb146ce30a46c88be0bea4754a2ceb2422d08a4a264970c0a20a39c91b24ae6493312a06e923cbf6395648b3188855921c92a26764833778e5591fc30e04b647b3c68fcd91dc0e20d7647321e89d991bc3120d7646b47b9225256cb3a2566467481a30a8336463049834d917ce7637b60cb2b0a0c9916c09621664572dc8999914cc62218644f21ba071912c1fe01464472188c5a2666443033847990fccb28b9643b8fc8f8590dcf0e1d98f8590cd0023c0a42f39e8fbd90ac58a37b62b32afa2b1909ce728e1642331a915182fc61a82f8629907caea0d7641b0c2835d905c87a288641323f881e8b7640f2078df204e640b1f383b9901c6be3ae64032db8f85856c8222e0a15a8b7624f8938a558ffc09621763fb2eb82fe39c908a4b08f918fdc9ae87f8f918fccb6e26763ef3a487ce3f363eb03889058f9c7ca8f8cf1a3f063df47490b98f6e3162de63d73598f998f4c08a01f89958f3c926305457b3a2857a37b63cb2ce8f918f1cf226c763c33bf8e6a3e4470f1c38b7940dca2e242890221a881e40da08629363bf00f82e5855cbf63944577230a156293431b0c685758eecd0213362e31a9a2e18edc87a27763b38c58f7d8ebc92a26463ab02288598e9c9262de52570c992558e8c8228b7894e8e7d1c247a63332e088228cca2dd8e6d04e496639722d91a225363930a383b58e3c316014638b39aa3873bf8f958e0c3720ed637f3498dc515dc5760a7637b318885d8a7e216293629b24889d9399cd6a26d4e5b3998be6396618330aa05184ec3160a7504341091fd849cc4e21760cf3ac8aa622d60c73c08fbd81cc91626b5b3f15c86694b2c09e21752b324889dd4aacd661e78f9d4a8cefe86352973a08ef1031c0ba03189dd4a4c0820228a814a0c0c62bb527f07d8051211c84604e52733158c5a3b98ae223e52570c6805146dc94e26b91ca46d5243387a139489cb164aa4a7f28d8a7d487ccea354521b3f8a299485c54281c521339ca29d478cfe2478520f178a181108cc42108520b))) (q (q (ReplayFast.packedGroup 6 0x5cb53871fc81d668b938643f571b68b84de69b8f326259a794e1cf262ed8bba1c59a7214a851e66299ba10d84de6539a6e3cd8f3269d9a7a4049a063b5849a69a41d72ed8bba075852e145871667684da4e157132ef97121e487a61e7938e57357132ee8bbe5c495ee1e0938e57557132ed8bba1e381e25f641d71fc8b5e2d68bba2ef871e4e384da07595be57197221e1973156fd3d656e878a56d53d71e587a25c441d72ed85424f795be1e8971a07593d556fcbb62ee871615093de2ef95be3589385865dab266256873f797614e3cb5e2d6a1951fcd38e5a198ca13484de62587f161bd86e1288496657586f61b849a60f651b020812d1fcd8ca43f84de2ef8bba1f485722b78ada19da51a12684969b487f23f697ed5a1d38e63284de62595994e3c7fe5a1a6c243f87aa4e3651b946997158dd63661766d36a9962e61e668f03084714e3c5424e3988f9b499729a39a254e3c4de13fa6e6623988a64c994a4e399659b9d9fe68799aa4e39899623c49a11f84966ac999a661988e65e938f0e3822a147938d9b4e51a9a3959b56699fd9a3c49a11f84966ac958d946d94a3cc99616acc46e11a8c82030986d696c0c211a568713c84d22d78b5a3ca86021c8563761c8f3261e562f0308f2f32084713cacf2e6969a623ca9a49566da1a3cc9a253cbe51a3cc8f2e6ac558f661999e3cc99954f2cbb62ef96365a181e256653bf2ed8bba58ba6f258e539f5a68fd65a550ff9b4876243f8bb62ef8542085939e4efa6e663a53bf563a68d4e7cbb62ee87162ef82164f293b64e793be58b81e263f66f32ed8bba58b8d6a5a2562f3598d6258b66ef0e39a51596c22602b80f5560d582567879a59655831e9879e56066eb2ed8bbe1508215563cbb62ef81da074958d146c51a14598fd9b9c38e53a66e32258a1d9b7d86664766d39b496699b6c3ea4eb66d70f783d24e566d32efa6b256466cf9508185100d0c642a84019aacade2aea6a99b2cb5e2d68ada2ee8ade2ef871a19d87d19b1c47200e8c159afc46619d66b30f494e99a8c0b25d3669b030a693323847194acbb62ef825a08550ff1d890fd6a1c51605284c162fcfea3fd983162cc0b211858a72ee8fe6628cff260c58972d68bba2d0901e4088e363e1562708881bd43fe6b262885962b58ada2ee8ade2ef8aba58998b2431903a43f84de13698be6299896623a6ae6308d9a63387fe1f48656187901e38d9021625c4da2ed8bba625987e6478716630591f02d852a5d358971368bb62ee8bbe0588216087854202a87d21c5862e6308c7211850ff165a6b262c90c643e96262ed8bbe43f98aa66ea6c269c84ba9ad98ed43fc5969ac98b243190fa2ed8bba2b78bbe2ae98ca1f585421ff821662587166b098fe63099da69484fe43fa69a6aa999a9a88c363cc840a0d783560b2a69294a589762584ba641987e13f8d9a63e589762599e613f8d9a67458cb2ee8bbe9a587d1589cb5e2d6877e1c685722ee9626632991e1e99659647d8ca2ef9581632cbba2ef879e1e6959d589cbba2ef957f589957e1e8963962cc3f6108841a107805e01c8c2a30f8c369af991e13f98b260d98869b198c9647d8726479ab26a1a6c729ea6459b0cbb62ee87159afda9e13f98b59adc25208566b3628988a9aca6b59aec33e03d66b79ae84f69a5a6b59aed9322ed8bba2ef854208587166349966147a68e4ed574f31c845d4f7cbb62ee8bbe571974e07593dd9adcb5e2d68bba2ef87d21d8871d4eacd3630553934ea83ca4e466b362884da62266af2ed8bba3408c8e36466972d78b5a9a56633390a6319a5c5721c8668f2ed8bbe55f81d658b58a39a7a68e2d68ade2d08aba628872a0d586169a5989663284e262f8f863cd9699628cade2ae98a20d5668f2b78aba9a398a29aac3569a7e69a9a794e9628c60a628a6979a594e99a9d5929a8d4420f593c19a5e6969a6a69f0f294419a6cbbe56466971018ade2ef8aba0d782ca564a6930f3930a4f0819e884668f12b872a2d78b5a2b78aba1c885fe0d584ee621989a0e2a68b0cd94099a1cc8e5b9668301a84194e1da526308bbe0e9822a0e387de4e1854252e667f2ed8bbe05880ce0874aaf2c88ef5190c5c61739dc518fc6422ab863d99ec3460ca667701b882683a818999cc05e814666f03680ce277666b33d84de6c7666733a8c8e2728d85998c06a814665f2379091736e65e73685da75b665f16b85aa72f665b403a2f53e4ce6a3f88f91199caea3ef8fc2323866611e66573788591196c29619685915fcc9f627e97f1994ccea352664f27689ea0978a29986c0be0d1a619992cb122e78e3204e638b3f5a3898f6cba28f6664723a8c4e022886198ccb220b7a1b698c8a89926caf692666430a3815e014663f033a5bd919cb02329a46598ecb1604682da0d46637375922998cce820c48ef20d6a62f0228c4e23a885d98accf631784e2354567b32a8ca659e6627113879e7885d4b32a86a21139e2d6c1db227689d4a1229b05) (ReplayFast.packedGroup 6 0x687aa10f9216588971a62393865c28d725bc44e7075854a1399a1a6838b420758b5a2d58ade2ae8f2a4f28cf61be84ce186861e00799b2315835e88682de354827221889914f2cbb62ee87162d68b423e09216588971a4e1990236699954e1d6ba3f696bd485d9726679a2611f96213cacb420758b5a2b68ade2ae92163e093860d5835e17f861662d86763bb8f2a5ee958e641999e6899aa612393c9563d75e563844e6658dae663558f2ee939e5aa53872d08b5a3e093869a7959a5638f2a1228c666219635485c40e3178cf64855a1b1ff9a0f1bea6c9139c6fa67a84e61ffa6c967acbb62efa6b5139c1d61be8ada2ae84e63bd98f61869986662c26615259872b78aba0d7998660fa69d139cb4205584e62d68f8207584ce3018c022f8840e1be8ad62b78aba8ad8e52965843e662861a09980de89259b33158cf613399b235359d30cf940d66cc03e87d82e9662c6fa1869987023a0b5660c1561395963104840e1c8595f3438c15655c3d24bf45630fe8561654c5721f4594f099a355652cbf213359434ab8f9d60fd83e09999826508482615592b652992a657847e663592b123849a64a594b6609a12121994163ec09298058f73148c2160fc26660f9843125847e61058df0f49611635c3e650958d30758bbe8bf9501633cc8211b58c301a84b162dcc5262158a741c818d621c08610f586f61b9886650588b435906603d5887615849e684587703f987341990d5613cbf235457132ee901d5a1c38e0e298854e1d5722ef960e0f294a9459c8f643950ff23d812d146c06a05084b39b3842910cc3ca5234403030847909eccde13041d71d88ada2b78432146938663286fa19da6ae0759a1e1379a1a366989668941d710c938663284d209e84324e198ca1468ade2b686fa19da6ae10384ca07590fe1879966137996210084b23208d9665744b311ca6c60308c4a61b44032ee8e2a388901a459997109ec51a2b78ada10c938663286fa19d840e13284c618b90fe16584161268496186861e13784da09e986e61c984e60d8c823128c3601aa6c610a8dd2100427b030808211c8bfa32080526a798b667a827a30d806a12ca0fe10a53874e3851b10c81d643f85962d78b5a2ee8bbe1f493864f7871e13784da5a187de14687425c4915e5b498766509a1a6268c3601a842961dd876634a52a99f983f60f848a64a587711f849a1259ab2635a52a610568767f994a11f849a1259ab266153df681994e11f849a125a1954e1cb5e2d684d21c751675fa98a660a5107323846d10cc1d643f85962ed8bba9ba843263a85421c59a5244193de66c51072ed8bba1c59a5267f84d213784da652910611f9985427c752061852f41f916510cc52e102a6ea07590fe1658bb62d78b562ee85421c5909e5a19386687996610b84ee10c81726a884a261d80c211a847204a8bfa01482ca0c6538714b859643f81d6427988a6304433320847200e8bb62ee87161028b5a2d5843213c8cc6343a19a4e1a6c5630e6ea14b968616590fe075909e15098c213c98ce63e8d9663d58cf16590fe075a6ea14b8542427968663084f2662851e6728d9667458c32ed99324f7903d5a1c59643f81d64278bb62ee8716150841640f986a5a18bb666a93df14793dd622cc829a5846d61ad86a687509f2ed8bba1c5854213484de136909e687996661ac49a1259aa258b9875427c7d64419962622986a4278cda365995e3208d2a3678c1a30c995633288da654586b2ed893a2518a2265551072ed9106686989a3368c3601a842a436904634a893a2518a2268351072ed849a1259106030847232098b66a7806a3368c3610a90da4118d2a24e89462889a91441cbb660d987201a8cda30d842a436904634a893a2518a2261a503f63898d2126849663d962e60e452f9ba90fe2ed8bba150871614b903e134971a66298e263398d540fc59643f8bb62ee871614b854207598c266298e26378ce240f98d611f987e13b98d140fc7d605184c240f9105662cbb64f758c31f598fe66699da5c684ee13c98c26aa8cde4619106458a6ee1d4452f14b997a63f999a14399d965ed97a14a8512637597b635851e65e452f13484de5c69902635999614b998a1ff8d9a667590314a98e2633c47e634571b6669a1e11f99650bdcce214482f556fc0ce11a53872d68ada1fcc58237b451b2ee8bbe5cc938e56f41d707590fe2ed8bba2ef87161fc9386150821663a98fe14699063cc98fa13c84de63498de14498d6638968712684969a59ab1146cf262ee87fe40498ee638851a63784d213798d263e849a3cd98f63b599014e1cbb62ee87163c9901e15493866419ac26988252633838e3598bb62ee956335a95614e1cfda2ee8ff65fb47f33c98bba1fc901e15493862ee96854e1d9066988252633838e54547f31508bb62ee87162ef821663f87f235897611fccbb65d241d72ed87f207593869b09a725c685424f7d3de5c8cd625d2571b1fc81d62d78b5a5c6871d5a1d686)) (q (ReplayFast.packedGroup 6 0x8b8e2e251b86ba5106417318a40b02591512aecaba2de637f2f98c02352636b821a2298d5c1f69126347131871d8cccc6611062fb39aa5118b8c6be1b396458b5cc5639462b711394418aac88a27a62a33c08f818a7cbb621e945168bccb22e0882268b62871ec8d8d894c7b2201621f1eca3e187fc906905890187dcc5a2a5619721e893185cc0c204b615b27889ea21e8a29853cc563c5e6523c58d497e2cbba3c6a0c21c75f032f8a56d29fcb0e29f5ef3815a6562f98c023548f8577bd2920d45a6b3819a69769c7f68948f3d71acd6a9544f97006801e0834b2f8b58ec1256d246492a17e46e8f962cb895947ecdfe3498f3d348cd2234691f96e9c81628e8aed6e7c19e06a80516c8cb160b3a36968bcafa68b5ab39b594cd6aac57e0a75aa32ad8ad20d4429f0c1829d6a7cab62b483556a4cac28d15a7b0c380dd69dc41210286753adc90a23f8c4e454410b954a39a372410704180020424a9f3ad8a9e3b15a7339a9a6f3588f9e87fa55169acb822be8ca62089a2f8a78ec5687c30e0458351686ce6a1e5a14d683ca168ed5a073a48e8616459ff2e0a51567ac3ee4e559e750983de4df59db102a6c5674caf694c59cb2bda15966ecaf68cc527331192715acccf65ac44330f484314f5c7a64f54d5b3128d5966cc5a698d52ab39c92a966ac3160ed464317586414a8c7c69304a333f692a1247cb0a8b8428728c8285203c80e24759032ee990163cc76e63c55af31895ad56acefe56a599f31da0f1199c0d6199599b02fa679665c086268598f0c8a409661c7c28a844230fd8421379cde63008bf63618dea3f34447185844565ecb0e8a15967358a5b63e6595739a8f9564cc9e6278888a967545328d945164ace92887529f39a929e84851b724591b5644c3722ef8f0e2e88b79641c30a0d791ee884590328e88162c88e7a2bb58ff7d09c0a2529f3563cd00e63bce363de58eb63a98ee17285de76958ef7d09fe61749dbd63adf8a77e85c27f958e32fe8bea33158cb4ada15e848584b8aa984a128849e76a58ab2c8a4c9626c3462bb58979789cf61679cc9623cd8227a587f2dd8f8161ac75e618c7aa201584b6e99e7a1209ded60fdb22768583b60e85424c5583b4bc83ce4b658370f892d91c0c7022de571b3c38f815c2cbba28e88165aece925ae57071eb88055bccb122a056ef2c88a3a2058e825aec3122bb56b31378d514cacc165ac93624ca93423fa937639e8bba4d08a3a20596ba2c88aee0c296355aed2e20f992f158dd9564bc532b30596ba4ca96ee1d596b24d88fd2011803a201a14a4dd8fda4da8e365bc8eea1508d826e7930a33293222c68d668bea65a4cca1d211392fe083963671a56f338d8f7a3548ba28a956ef30596b24d896ba4ca8fd285287564dd8fda4da8e368ad8e3618784f23de56bb30596b24d8802a16584425ae56bf5af96ee76a85aa7d156ef167859a77056bb3f4a14a4dd8fda4da875e2019376165804e00e87aa4c88d8211e93321648d665ae96bf7629ef21709f015aed3764c88d8235996ba16685aa76a56bb7d1863679556b33fe93423f893763fb936a5a1c7b297d5637206881607381e227a935124cc1f624c89dd33be6523528cee3ef55b3281a37d56bca7a21855ab3f7a1713d2cc7633e8c153cfcf3e2cb8f49566cbb62ef95a65ba81e25ad558f058a3b9503cb0a39b82fe8b886a649d913619253df56994564f2c3ca54048670258c5a21944e723a8991075cb5e2d684e60758f2b1df871d075cf2a07593de4f2940e66299ea64198e22b78aba60e835e0cf958e2ed8bba2ef90a2518949e35ca6c263f558f67a8bb62ee826e63c871636a98fd503c1d62b78aba566940e61f989a94a958e60d559b2b78aba63a99fe94a985e563c35e0cf9455503c1d60e395014f7cade2ae9a2e68198ee94a99ea61898aa0d7838e67453cb13987fe632538f1ff871d485d7623f897593cac4e663481d65b58f2a1ff96b60738bb62b68bba2aea6c2485851e65e99aa679938e3bd99ca3ab96ee35c97054e3cc824e18472588993203084966125217676850e66692164e1996661a96214e1cc82314843e0068471485da1e6b08bb62b68bbe2ae9aa23bd8eae5bb81e256a4f2b13999ba075a6c23ca851e69c4f2b9b09a722ed8bba5ac8d625af44e713981d62b78aba3ca93860d5921668b9a0664496860cd940d485d38e07592154e3c4e64e35387139938e13981d64e1962248593dd4e1cb5e2d685fe1c652172ee8bbe5b396b61e6879e56c4f2b13981d62d78b5a05584ce4e3871a2fc8f2a17f808e82d826611b99853cac1d605584ce2fc84e64e38f2a11ba6aa63d983e1524f2b07581561338bf22f8846e9aa8c2264a44e71398f2a1ff9895139c4e60758cf6133802e11a87aa1514f2b139843663481d62d68b423e08f2a5b596221ea988d3cac4e610da67e0758bb62ef96225ae95ae5bc81e240f44e70758bb62d68bba2ef8b426869a0e139816299a9b1e0878f822f88d02) (ReplayFast.packedGroup 6 0x3accafa37e8b863ac97c63298f3d3accafa37e8b860498b1e3ac456f9418e9e409a7864a78bb240d856e5dc50370ad91e295d456f941929e9e192a615b92b69ed456f821a15e84a97ee3bf856d3acd0363278eb20d3927a0a8a3693cfceb291d927a207a086857a79688a838a3cf529f94192a65f78a923a7a4824a78e9e409a506333a7a659e9f814a7e7862e58e9e2a4a482409a5068c797c62c0977259a8dfe1ce86ba4a7a57784197ed920ca1a84482da0b7a1ae95da482312a70d920cb162e68a368448832049a4820b388fe2b5952a054892a9c451fb833927a85791f93d0c6ba3d04a939e3a5062a4948e9e197ce5f78b9637e8afa35d97c60498b1e9f0979a39b834e0a8a22a477a086472927a5cb8eb29c68c9e8d897d59f0cdfa35da7bf5f1a7bb0c4a2199ede12a5fba38a1e9972d4a9e78e94184325054a939418a929e197ce5dc873a37f91fa4a9920683396699ece71a5cb67af6c880512a4e5069e184328c7a7a659a979a39b8a929b9e7ae49d4a939e184320b7a5065f3a31e9e9966a5e69aaa32a8d264ce93422c58b960d98e9e4098bb290fa2e62a797c62a48df20499a1e86c8a8a832a2b22d3883e21080529b997ee3bfa20a4ad8b3e24597d628589319b9ccee9b9a03d9ebd1365cba26b0c0879a89a67ab3168c5604e67a75e686a259a67a327ea79f21ba39b0788d6a8e6679b02382e99e5cd12265a79306c96d59e3c3ca9e1678b2c286a639b90899e1e50654f52b328492b19e0c3020ea62fb1aea2f99ced0322674e6721b8e659c4ca1a20c89916e2c0d26e266ab4048805945ca029454d1b32a9a2e9aa886e9c78df6346660302e8051941e7122e3e7829ce92b682183da0f48b8e506a5060b7a601941e73a4ae913a4818e6a53a86c6941952e0c0921254565078c7a13e5598af294166ab2c0a6a99e0e7669e083d254b957639b869a1e183029e183d29e395520c087861a68e6e2e382de84494ea553a43e9e292759e3c3021e1869a39b83d29e3a7875598afa37e8eba49d91369e194e99e3c3021e1869a39b83d20e89ab22e387d63a782de53a8f1a9e1913e44d925249da43e553812683290263ef8d2632a8d5e370678b44da787193844e545643f2c0a43d9e0cb8e9d983d284a95759dfc05e1095aab0dd9aa9911e446264677b0b5834d9ddca1224c66030a8a60255967732488a12266676f30a84299d6cae60d765cb3108429965c78e1e19505913c0ce083523f208923e68652932109292965a5ca0295a1b27ca44d2e3da1a2e366032e1a601686da1a9c462fb32c8a9d686e7661ac9a1a37f83d29d6a73a8be92ba4818a9e327a6d62c08afa5599552553a57720c812695d675b0f4a75a55d62fb1ac87968be675b2e383d255ca75a1cc8dfe1ac83d254b8786562a0ce9ac676b2588b799d6c3d23a78f8e9d667670f683d250664832db8b4e86b88329208c56263639b372a39a26d67632ee8e920c4a47a270c9c22bb5a1b6868b8f0f49521253cb8e3d18b3a2535a1b9c48b8e37f8732686a7620f495759d8e7123a783d29d1952e1e1873237f86b23499da59d1c7d69d147471d18aed3b1cca62c092063b18aa687a4d772808d759d7c3da506675b1f595769d1d02684167130f49571519c69a1ac86ca51960cf1aea73d597ccaa329965d48fe7129d14d772e08822329a0cd348c73247e4d1b3468d2248f8d759d1cafa2e08a4d7e2df8a2de63a39d1a3a25e367573a5a3659d4c6c61a696519d3ce921f1a479833cb02833674b21e8a163ad6747165a3a238198219d0ce4a38a8c1591dcafa91d62c3280a2c1833ca4e47aa08646a927a833673f32a8a9d7e2cf1a7e2871e24dcd0a24d673b1e5a3899cde30a22d67337eb894a708491f329891d54ac81654a57671af86a65d965172e08ca694599ba8218aa649ea1e99c5e3169c5640f41c90593b1d2068c28ec690388b59cbce923ef4ebb39b869a3ae4cc33118cc19cac7961e197bd437c56202c90dd654c722654871d9c9ce8e3f367233918d3e3e16077285a0759c7cca62808dc99c6c9f60789c698f7c9f607883aa8f79c699c5cf823df8e26819671347491e99c3cc12395670b024a331923cbde9235cdb7d285da76b4c0f7369d967ba85b673a4beb2fa8c0e395670711e888632389e994ccbde94c5ba72fe8c0e3a69ba5623cbfa2058c06206988d9c0cbee2ff8cc59bfc6a25da624f2bea24d9bec14e9bc66f75ef879a5d866f302e820d908c0a2908601b329a0199bbdbfe21565fb850a5f99bac44e503489f3598caa22766e78508cc59b4cbe22fc8cc59b2c09a11066c723d8ccd9adc14e08366af3a58e8a81966ab2808b2d9a7cdda3958bde3a6669711a846e035a10d2cadf520e99c81220c882514495f1e987a25c745f3104858617c49572558b2a257667b401a2a1590ccaa5906127236a12598dc2921c666032bea229967c4de969656f3168cf235265332fc8d4994acf3680f65132f88c0239564c302e8129912cc6613b8c21)))) (q (q (q (ReplayFast.packedGroup 6 0xda99a9226cb062264a5b27e8a59925c3169684baf2eba49515dcaf615d64bb3a4a4b985bceb285b66e72c4a6e59c7cde239866e74038e3287666b31c7867a323a109446d11a42e660732e887e23e65073198e61938c02a305646332e8ef517ccf3a1728f45162c58a17c643f2908a3e164641322189dd900c69e48462ab248a2a9599d62a07896658e6d00e8a961b72c4a1b58c8ce821878eea3bb8c522b18b1a87886755d9d76651a868e51d6197285a19588fc7a68e2622b24a8171885ca3a93861e71b1a73d877cc8a361613f161829d806ca126e3c922278597b3518f8549fc9962668a7a90052272eda23d478c84a2a0508b7f38f3680c4f672b880dd346c922283a47115bcc16828a1e50c6ce921ee8fc9054ce9e15b91e29ac815234688960c6908a03893424ce977259a8cb21aea79249f834654f997a2e8922624a8cce7e09c0e0e39f3e3d98272266527f59a86ba32c953e49f997b5f79597381a2968858a9d49fd66a32c933a4d088962e88e9e2c5a1b62a08df23898e46207927e21a886e5f58a128a6a4aa4088cce90f527f2c08a9e56588b9422d1e20c6977249f97de381966a422a0cd49fe6b20d382da47881524ce93426c8a13e65e97d6284892209da57249f597b4788d1a329997942ddb8e777848279a431b0c691e25e6966a3468e6e2c091e29b9431b15ba6b20548a8634688962e891e2806933a0998272046a4462068b7224a90b6884834a0c6601b9ac856e34681524788ca680689ee28497d6346886e4788ca68e6601b0d382d62a188962e8a13e806a44584fc1b2151601b24897d665ec9fa9e7972d422d27a821a29654f4d1b054a762286a6b22c7812634691e22eca46e941979a5f783022e2997a0a8966a2be8a2e39b8caa422597b918a6b1422c6a25c2908a49e886a821a41142de46e84f811a04382ca014892a068a445346e6b20548e9e2c5a7620498a1a86b88328c8415347881525f34b3791ba13e03882a267441530548b364788d1a5dc97de35dce0635d4ec72b4830e8774b3747897ce0548b3615b91e29ac997a2c58b9e54f979a0d98a021a38ec642d924e5cb8e6e2c08ca63b0927644d83021e683aa193852a9c74b3747897ce15ba6b205491e280688963a78cce0c48b162e78a364d0933a59a97ee4088cb22808b366a997d688a8f0e3df8f825b58e269aba066947c8862bb622b1da96d5806c56e2e7a6b20c48b16054889698e91e265e8a362ee8e9259a8aee1ae8a023b191ce9ec97d6224c88a224597b2a19771054d1e205497ee34697723a783a265e979a1a387a288a597b9ac91e29ef488302788fd054cd1a47897ce5f1977254fa01a5e68e6e1a381525f78afa0ada51d054d1e215ba6b25f3953e806979a0d981262e79b2265e967a05483022ee972e1e6a3de5f581fe683830e220892e98141532e78a360c0933a4d08f022ee8152285a7a58e6e39a5cb645b2368275806e7ba9ac4d1b9e591e25f3a6b215b8a865f7953e3468ca63a790222258cce806885a91682d690fdc4a0e19d29346d1e29ac856e2a197de9e597ce9ed966a3298e6e0c08a2e4cf93363e38b022eca43e1a892764a1908a44d925221ca26a34667b784a97999e5d1e29d8a79659a67a75f5972e1e6a3dd9e5d1e29ac81262c7a46e5e68e6e15b8a865f78afa9b9c6a29b997099e3e3de5cb67870c182ca0d4676347897c59c4c2aa295670f009804a0b966b310ca50595dc92295c65173169151941d1e254f563f58f94361ae946958fc6be1b3963d920c292907c09a0bc636b8508cc281b8f758bee14281b55af02795ad7bcc2927bc5a6b2af89dd68bcac2907542b2908b794a7ca828dea1b1478e6b20f491e24a78cb22c086c655d8e6a1e58ec249da17e3e792a73599515478c3d2478856e1b1929e32c8b028da92a61b1952268b88963a78cce3c08cb21f18e923f38d5e920942a55485461da81b23518f8637ca2fa4a192523cf89ee27e899a248955d50ac7c6225893a2809a6a7fd942a55964831e395158dad1e24a786c684aa59615b8cb28da52a754b8e6e4a9636b2a195662258e9e3339f527e08fb215195167de8d6a557a36a554a4772e881b2351a7718dacb02280a5167da82a209c834d68bcb9e2e895665548e0668b631f1ac86c61b2942d88ac7d24089f61054c05249b81522de816609d5aab0b29aa94a7c3d2478929e15ba22a548a7ba54b869a1e18e6e53a9516113a26a44f913643d917249d87f68338caa17784a588ae7ba54b8a865598afa9ac869a39b951689a913649d970b32aa2e559ecb1e0b69291224c3123a487c650ea47a2ee8f0e28d8b9e2c5970a2bb926e32288922738b7950ec412102867d50acb1628d87c69d88a1d4a9e2e649d913689a95154a7c3d255351e30f691e14a2ce2690a51e310c941940dd42a07894393cfccaa3724eb3104840e1c44a93393a24115be5065faa5062ec8a924a78a2e37e8afa4a9a78615b979a0c08e6e3ac8a1228697d65f1886e3299289) (ReplayFast.packedGroup 6 0x25896da5fcb1604e63ff225897a8ff41bb05381b9a5ecbba4086977022a4a5a5cd6de2a2696f3fe8151a5ac3e251b69676638b768fb69636048aeda22ce9219e51db2cea889448d122476695f44e8aa18d6cdfa39aa35915ecf0615e695b2e88d46a1d69572e78a368728e329928f76027912692969532c6a2c5a53ce7a8f8470f1c2870d9c4cb8a9c4694b39ea3e5a51ce4286d694300b81bda4fcb9e2de67cb819a7c9a4ecb2289b693739f8e7681969331c4871e0dda655a4be536332692b2c6a2d1a49c306864643b2e88d4690e69232c68909a47c9ca1c566cb319a6c9a46caee234835d19ac4121028669a45cfda5a66797309a795a44c3723c687ca1c7400b0028006a43c23e9ae56cb08f96c92f3d03a43e821a2f39185a42cad62af8ae62b2a5362348cc97b5debe793850e7245e6f7b5850e79b5d47a429d4612490b5a42c41612790b59c9c46e441a725a41c7ca8a04d4b3118d49a40dfee7b285127964e07381a24d2e3cf262e34deb90fa05637a8b79a3fcd6a14f42cb0c182ca86468fb288a1ae2895f271679f25a3dc31219e835e0d5a8f3030a519a3bc30a0ed68eb0598211a39c8ae99d56bb2ee96b9a38c30e4a068df050822a12ccc3612c677f30fa77d877caee824a1dd3b1c3063b156033598d6a580617b1f0a179a36cc7a94da0b22188b1233360e33328cc63a0a0e1816e8da8169fbe3659fc1a36dfc67f58db27f868d709483b5a34cb122e7a87da2ec7ae570a8ba5ad68cf7d39dca11f9e598e4c30a0d79906096a391a2ec542a2e68cb0f893d9a2ee8ba4f6652b0db83b5811e52a8114ea7a328eae3a99fd9a32dff23aa9fdda31c4961229d3da30cc7633a932997ede4a11f9db592ccfda5d75cf701ea4b22095cdb3c0a5f9483dcf64839cd9a2fc5de75b45b316c9ef57badeea16985d275c5eeb76585ba7ba68bb0f39515a2dc7aa81541230d3a1866a4a1922aba7de0c18c4a995a7da303411704581228d1c05249ba345a2cc7ba3a4a3e1a2bcbba1ee8e922bb8b663f045772088575a2acc16331a0a23888582917599713a9995a29cc3699868a33a08671a27c756201689b403a2eda25e1868db80820bc68932f78c823988ef189ac68689a64eb21ba4e9a01e8060f063379a5a335200c7fa2009f618f5cefe8f5688f8408b76663688b2a989b99ece3a63056643990a7b185dce8285d68870368471a20c7321a087f5a1fcf7e3ba8eee31ea315a1ec30e045a089a1dcf0e1da8f81a1cce3ea1bcc463ba51ff06981b6014480b20291fd498d262461686b39e8fc9657cfb21c54c3b28e8a3e2d88b66657482b30e8829a19d7ee3f697e9a18cc4e2185a873379a85a17c93e22a8825412c8da2154e1726296b120aca4a20a904a385681b94e8ccd902cc4e90266dfa068ffa3f897ed9b6ccde12f5f0711d847a0358aed771e6de1095ce38e087d12e3cff22e35ab36aca6d654f83ce4fc5ab36aca6da5795ab36ac94b9178c02e007812d16bc5ae7c1a85e17785aa73845afa1885ae77185be75c45af16b85e2763686372e9cc216c9cc9a17df0673785ba7435f0717985da16d9f05a16c02e0078129a15c26601fa0b5a14cc3e1798072109680f018a80e03f684f05284ba07b9086442684b30a8425a11c47e10968432dd83c5a0fc7be97d63af0e387f559ec30e07e83b554ac1262c78b9a20ca112286967a23f82ce54a81a28eb647f0d5a47e0d35a6f27d9a6da0ed37e0fa948da0dd3e60fa9771739dce617385b67be5ce773e859e73942bb09f82b987fe82a87f8a29679d9e652368336df88ae7ee682f181a055a0acb1a28a68273128ece395682324b89e9a07c03200f8211a06d7e63fa982da02c302a02681700680320bc9a1d69cc9f669c681394ca0f126ccd6226c680f61c842147ecfee1ce8dfe47e680b0d9a3dd990e6420ee68072c8a6430d7835602e80829906803021a7ff31484419fec44e59167f72908a360bc5def2c582da77b66cb185a6c99fcc0ae016822603f67ef3098562463c82646390e19fac01e084663f1f283727e2cf1a2ee9f8996fc3723c6a1be563871d895e5be98f831e0f15f4b2c5a2554a4cb0e4a45ef77d29d8e7c185c27bd5f4b9fa9dc61679f499fac59a16a9dad938c406938844126cd1ca85f89b19f9c7b620167e3113853d9f7cb223bb67db02184419f5c0660e681859f4c1420635cbf72f85be76b67cf843a4a1519c7d6519976d9f2c77663b5d3374c9f961739e059f1c28e0b967c328d8a3e39867bf1e4a4fd9edc30a8e063cb39b86a289a49b73a48fcd26cc9b626c8aa68f267b30c283c1798c79e1139e619e9cf1a3ef679f0168c1e252a79722b882573ddcea73d85de72f6793152a21a33267632e78e3284b626f89b836a6414d0b34284cd968c6723a5a56f9a3835d0c9c32619c5a770c48e8269d4e3b32f8cba3c4484738e8b122115c6b27d9c6967ac3e667a52732c6927184fc37684f642b3a2a42925ac96a95b59ff2bd99fd687cb1e68759ab)) (q (ReplayFast.packedGroup 6 0x19085c21729cc92f1cbc612f688b252a32d0b0cce2144a6a20b084c11c0c7061c0685f016a84f09080fda0ed0224078ed63e168270a482e99fbd9ea52393f20f8953d67ad9eaa0e941992fc37292f67bf92aa431433d0ce10a482b053825627280ce084407701d88299d8c51ea1344b301a84b19d7c06aa376713018a7ed296c86e296632f01ea32d596c05a59666fb0c4a889969c7d6a5b652330ca85d488cfea9ef44e31389221940c496a7064c733aa1a592bc24e9be642b2bfa7118f0cfd68f06407376a82563ed00e9d84e8b3c78e89623d88e0d058f713b98f5140c50263e493705b8935342c16e34248472e6884549fcb9e49f410b27d8109296caf629663eb93183198c7cb0a9014f3f3fe8f3d348cfee3485a733f89a71879cb82940528b3fea1e53a2ce8a4a2563f8c7963d8f5ce7e3208aad8d6cf1e90a518b3378146462a34b43e84bd8cbcc4292b8421889e226950a8a5889c06a251822e0635d171bda0916e9dda21249d39635e5225e2583b50083e255c58374f9936ba5a9521478cb9a47853532ef8b7a2b483b94d2c40e0078046058a09d4cccc3699c530b0cd86d110cd30a10ca75e54f530b53398d657950532f9a349364c7ae080a581341cff61e4a3d52fac94a7ee4af32c8a4190d0caf20d0983a4d04af30d083d24bc489b0549ab10d0caf24b892f23418af24b892f24bf8342885935a0aa802a01382ea4d48c062fe87aea0f9376854933274593210d0d2f22bc92e24bf8d924d48baa4da8bea4d682aa37ea22647c90520f993422c28812205a15287393322b182fa39b86a68cb889a0d08c9e8fa93492fad2f22bc92e22fa8d070f993412facd922bc92e24bc92fe3a78bea60d4af334192fe87c830a2ef8d923a793522068a3a4d0937639a8fe6854a27e4cc9ba64c8877e1a68af22c58b1ea788d724d6934a4afa35a474936a6869309341e11e4bf4beb0dca1ce2b187ae2048c06011a2162fa8756a7d8d069698a81341c756181854234169f71d58812301804604ea5a796985421334beb204802a01382e62fa8a89885cb9e88569e335c87923e76167859a1bd971e3e6859caea87b5cbf1cda16558dcd623fa8f9d4d3cb8658d4d934d393423649cbd58dc732a78534f36496354c2d9124d34d934d893523018bfa00ea5c64d083721eba14a86293764cc9322364847a35c9e624c265c74d4a5c63e38c062fe803a85493324c88d9211e8d72a7d9309971d3769719361a7dc6921139e35a7cc1ce9ed608f049a08d659c78a65962db32ba2d95bccb9a5bc65c739ea5c686f69ef3f8969da7ac3ea4fe68432c796b99e2c2fe9e265e31f3a1020c8a84172fd83a4bf5897625a5e216985ba72f68bf7bda9e6a2f9ee9a79def61729ee9a78ce0a85969df1a487f59f3c30a64062173c3a21576bce4276b62172ef83728855daf2c5a7cd625e5e262585a216d9dada76c7ba20169d72d98b5a2bb69d32d08b4694d587f2d4987d5f6cf0ea7457335f68d6a5cc58a3628982d94be52e3e069d388b8f81628d8a25fb69cf2e78139a72ce823a49021268c632869460b026860a26869c3174a77d041c24a22c8105a66c4d262167eb0bc801a9fa62330b7a23196fe5be73a833e6b965bf0cd83326d161d35ad931287c962218b844e1eba99aa709e221eb879e5c0a56a18ba5820808372874a1be3c6a5be56387261d58de616465bf874a5bda70c69e51569bf080a1ba2dc83bd6f6dbda0e39db9a62c2021c568a32e8922597cc7ae97c65b738c8f7d8dacf028da4f9321b89fa358a5b63e4457b38a85799f3c2de2a24587a258586a286793027a125956c2dea515867619a671934cac23ef5147451a7cd92dca4295653cb3a08aed048e98a4f2a4b63f4a9be9348b220488e3663ca65a8bba28ea1c8e7e9e441235b1a9bea6293ca92da4d2a7096ce5c08fd21d788065ad8d66588a9961a18122a7296be441a9ada72e8b6a0b8e769f769c7a6e95a5a70e98a3f4986aa6fe4b65c08fea5b55e1378e9d3a16e9e11a6ec3ce4f369a32e1a9a1a0bcde2a0b69b72d38d0da6ce1f256969af11386869899d3a78487fa16a9e1d183c31295b443b1838439076c44e1e78d72076853da63e46e11b64030bfa4014f2d3caa62d6fe92d8fda5c053cb4f2a98a5b5670f2e78a369928e328728eea8458812313809e9c38ada39f8e769f18c168c5a98d4f2c75e3f4880651587ae4f267e71dba7e5a64c25a4f3698736d9f41974c126886a87a0d3830697467371a196213a8d1ce3a8a7359e5c0629e564b792d96fe5a196d6a619456540a11e8bf698792d96fe5a1a98592dcf26a64a4b5a6ace7a2c68e3a3bd69a32bd8a55a64cf26a64a9a1a69e8c66c569a385296d5a1aca1a26664df39ea86a9378fc1a67c46e4418e8e831699b11b95be11a8bfa006a09d672c0f20aa99c9a65e5de10e8f79429d0a60d053cb4f295a5a64cff65bf64b792d96f9934e4d25be6987a6196d5a63c6323dd698b515a9870f99501a60c97a849496f) (ReplayFast.packedGroup 6 0x2da8b663ca4103040875604182be02384f628d8a420ba854e2b48ab6099835d0afc10600099762da8ad26429a9e0cd994e61184960af83f6a3584310fdc00265d81066a7990a0cd994e61184960af84f615342bf2da8ad21fe83ba9a98b622b2825298498da40d9421041c1020158ad22ad989201a82be61184960fd99c6a1290d6419841e642835a0ce989259698da642838608f81061129379107d9c66118ace2b48ab618499de3bc8eaa10798da0d7823e0cf81064e0844b09899c10fdc2be6118496624806a040805600099766e498da02b81420fd841f0cf96590fdc3f6415905a43284269df8bca677902a17e8612668827e64242bf000997603082be000997604080c21028b6a2d88a3a290841e1848082014844a6e48171112d9de2b38ab66718ef23aa9695107d8926429a9e0e1a68908ec8ae59f4103040990a0cd81026a7800265d823a61180c2015942e0afc49a3cb99c508ec10264280562b48ab603884960ce835a50b410328d82ee2b48ab629082f2020835d015c59617085ce174859e66b990a67799a201599c6126823a6248a42512845a66f8102611423b023a7f5040c102673805667188aea2241033dba8dd015ca3e31282be9f099e21da8121000c00201585c216799ae1b999a1015c47e28d805643590660408c4230d8c3e30a99be67399de67188669919892611806a02c823e03f80f6225833a56b9909040c05643590664349162453800211f841628f8a422b48ab610799be01e844a624845618b8636668841216486e666b823a053984602c835e1f9833e04086e222b8e9e6718a3629087423c9a79a82f423b112989217d826608e860711f93c108ec5f611f805610799be01e98da77199d6000845618d99a228f862e29086e666b859210490d24538b6a2b38ad22ad82220ed87e608e99c218199c618e99e23bd8eae94386e118ec7fe3ec9ce1181ca3a2b38ab631d88f66cda6c63328eee2f8a19917dc05610799be01e98da02d90d6419984608c847e9ae44571129892015841e66f807a4359066000847e11599ae17d984602c87fa13d854e088826e03f88aa67045f71fe84f60998555115c44a6248056434914e11f8a3629087e617d86d2642832e9e6444b000805643190aa10799be01e844a434909a11591621f9873d17dc7e64c2445b28d8a4202086060bc445766b845667786e6668845a64283360e182b9116c082184a7f5115d9ae1b999b2668444b015841e66f807a435906611f85f6611441f4369202435906611f841628d8a42107989201a845a112863a61180b208f988a03d8456642463b28f8a3699199c631b863a67084622258cb636e8db23a78eaa67899ce6778f5a8b544632d88a362d1846118ed9ae2d98a362d188de216a45225d99de67385063e18f365bf444b43590661079892116800228d844a18e984699188de8ea99c621889762f78be26738dae6788d9644a99d518ec06a11f85f702ca90d116c08a027984664280b208f9889112c41e624806a11f99c2112808a027984664280b20909889112d9c262490da48090d64198b6228d8b4611299c631b845a22584639118859116ccb636e8db23698eaa67899ce67599de3d78c5613e930d112ca36991a862611889602ca84d107d0da48090d6419847e28d809611299c210799c6991a862611889601780b20cf8101112c09628da98225e99c6905885a31b99de2258eaa32d441f28d886636c99cd015c47e107847e28d8461000c47e1128a362b38ad219e845a00090e24328056118cc4230d99be67388669a09891015c00243a914e43890ca2b38ad2112867a11699b618e847e28d8a42a11805601c990a1f886d2115c32e0ba40032b38ad2112867a11699b618e847e28d845642a90c6000a37611899c62f0a84601e805e66fa646611400311f8a3600080b2a11a84a6118c42149d9c699199bd116c596167a43e668445798099ae66d8526675863a2b38ad2112867a11f8b6a2d98b622d1845611698b21489846636825a4d4a4ae88887e262499c209193e21d593e9115e60266b8bd2115922a668445731b99c62f099b614999d618e8ace2b4844a19e847e28f8a42104859217d85fa1d587661d8990a677a4c6a1499ce435919a20b845614898da1538222096988a611482f28d80b602c98da611a64605399be624894a20b66032da8b661ca871d053c07e28e8a42053a6012aecab62ae588b120805e173833a622a845a5bcb9a266696b26a991e43b908607b5f271749f25293caf62935a7f2529a7da37cc569f0620f1b09649808cbde2f88d81802c9466a04fd73a78fd5628c03a011820d3f5d8a27118fd65fa5ef719086e66255eeb2bda20d70ecae23ee89d9483d20e70ea00a251a021274cbb62b289d22de5ccb2d889d9711dc466285c4f7dc9fce172a039711cfe63f79829483d20e80c8942713520f24f894a71146434839cca1909cc21749d0d16cc5b27ba9ef5a2fc31219d45b316ca8bd6e5cd828429b95732d20e))) (q (q (ReplayFast.packedGroup 4 0x2b28ad22ad9106a2b8715112ccea361441f04199d60408b6a2d987163ec871d0afc62e0af43373aa99c5041c00265d83360419b9267183f636999c1041c3360418d5e04099ae00099762d88aca63689ea11299c6320a68e6118496107444b2b28b6235789ea6368336041810266b849a107c7e659943370cd81022da8b664e343370418d5e00099762d88aca2b48ab60cd9b9258b98da27a98460d784960cf90350cdc3366784107357800265d8b622b2841e27a9b92671844a00099762b28b62357841e27a9b92671849a27681060988b6a2d98ace56f85521ffa18a3f3959d107c10617d98461258456041854e3578b662b38fce1ff810604099ae1f9841d17dc1061538d5e04099ae00099762d98ace9a39a5a32099c612684563f3a3ee1ff87e6561454f357800265d8b662b38ab66788fbe153a68e32099c63bd849a3ab96a5153cd5e2d98ace3ef984612584575a28d6a58e444b36899e1107d732107a91256e441f35aa91257742bf0cf86d1041c1063578b622b282be27a89da0fdc26215442bf0418d66358810266b87e65ca4107357800265d8b622b2810666d87fe67882be27a9b920cdcda267142bf04199b61eb810666d8f8e580a8b9041c102) (ReplayFast.packedGroup 3 0x2c102000997604199d69a69846017849610599ae015841a435907e419800a434916267387d610799c611599be1539b9a677400b66b989200296c9153ca362ada416025897a858a451115c00265d8106675a69a611805e015849610690d646699ce22ba79e9489892670882a63680ae08ca80d105c10266b87e6000997604199d69a69846323840a28f8a3a2b28ace2ad841633a8c163118c5631699c66778ef266f89063aa88ae5f244172b28b62107841604096d6141a612154441f000997604199d69a698461258c8e04099ae2d98b4610799e21fa844a6738f823cc9672)) (ReplayFast.packedGroup 2 0x573f59c465f9400b22ba711000c05600099761028a3e28e81066758c8e9a69846017849610587d60028cea3058c1a3118c5610999c667790d23aa914e0cf86e1002c4161f5800265d8106675a69a6118496017805610690d2453800a0af98cd))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14522641568805),(2,3699591022661129),(3,14315832778760),(4,31854777994),(5,7154040715702963204),(21,17488635068545),(29,2238015589686994965),(49,14321487254151),(66,4511172749203982),(69,605413898233908824874755209),(72,88193),(77,26883465353),(78,16797136956100),(83,14521590422153),(84,13213634720287),(86,201515),(107,1894291770786889143430),(110,23123008132),(112,27425579149),(114,4620604876304791740),(117,58554549),(118,5444822201351819793),(133,27690344591),(134,10351220562611727),(142,4474615965217476617),(158,20493045880330),(160,750980142718555265453542434),(161,15238272583739411),(167,12252776573075),(174,4973807084423358980),(176,3908425618297865),(177,162603),(178,33467740819),(187,28501422229),(189,26746785910282),(198,17626474054327),(201,16930540708999),(202,6414433838246534),(205,4186776055292654122),(208,105667),(211,40183944),(216,33460399240),(234,10066995192540174),(237,21381065870),(238,25543128214),(239,25543128206),(240,25543126158),(241,13078081645710),(253,54886543),(255,40008963594),(256,30917873289),(262,20073077033476),(264,39209685029),(266,20079522630148),(268,50412696),(269,44912293),(270,32932976805),(271,30646815364),(272,30648912516),(273,32928516757),(274,32140283086),(278,16864638741129),(279,10351220965264902),(280,7438223057164420),(282,47795846),(283,60386471),(284,60378758),(285,52260007),(286,30917873286),(300,1965401571265092106),(301,40024693803),(302,40026002959),(303,40024692234),(304,20492643227146),(307,31452124810),(312,33885083301),(313,2153016184723300751497),(320,62212749),(326,1803271984679755277),(329,3826488087247095850),(331,162573),(344,20217631100425),(345,6767926818665001),(346,8883537139820723),(347,1107159247668909791855770),(349,1071787896534285455880),(350,34020880053),(353,4493057397053534870),(354,2162383178333674083460),(356,16654588274322),(363,8597929985124405),(364,16792832002101),(376,26881365641),(380,3507191623458835427893),(385,9903265303056),(386,25412323989),(387,15834518736537),(396,8354875116201114),(399,10911423485731878),(400,16792828323893),(406,16655796233879),(409,17626477186711),(410,49901219),(411,310076423789508079160162360),(437,28506688165),(448,7826077127376555),(451,7826077127370411),(452,25550742698),(453,66707150),(465,2273262788112289967247),(508,17212950832821),(512,13288259746872),(514,539329297475363698656260),(515,14256965449455114),(521,11406618723912196),(529,33480354509),(533,15696548434117),(534,14595962014340),(535,15695473642116),(536,15696547383940),(544,3898442266671648901),(548,1206540810620901982548612),(550,13215379550751),(551,605636461956026347839017),(576,15970888681608),(579,203559),(583,13238136257932825),(588,14321486209675),(589,27702433451),(595,1797563733255189152696380),(597,11688643994617868),(598,1743736115787415566973964),(599,24460951071),(602,33885099717),(603,2309849960702234670221),(613,16245767637132),(616,2328567378978154305690),(619,11759150178276422),(620,14539958832373262),(621,17557083487415),(622,11759150042745870),(624,2273262788112292355734),(628,8811239142405263),(630,16383207118022),(631,14321487285390),(632,16383207117966),(633,16383207115918),(634,16383071587470),(652,26267918556703),(659,11970670339854916),(660,2310249450929689117),(661,11970670340647444),(662,4544635778404884),(663,11970670339852308),(671,4403868042440053420),(672,15147331848340),(673,34013014681),(674,16796599290004),(675,153357),(676,8918857738975413),(677,15696548432533),(679,13238136269230136),(680,10913279717174822),(683,17625670865049),(684,6038981728046451734),(686,17209454072986),(700,33461973640),(713,17068241531000),(714,8175850111397919),(715,1182775522128650346552),(717,3897559346201270857),(719,7516303143849202714),(739,16808968735),(747,1182883853432964804127),(753,40023381514),(755,26737658318351),(757,34559090367),(758,7173748923172946978),(762,2364720687015376746509),(771,6626916070092853),(776,30646815373),(782,4295746193206367394),(816,17074301029576),(819,65131208),(820,17069315248670),(827,4620675383697983692),(833,26267918565935),(834,53303467),(838,31998188233),(840,13378667588911669),(850,17349179200204),(853,33885100204),(854,34558303977),(861,4511926112784949),(866,17418838718652),(867,34426707134),(868,27833745041),(889,17556135574707),(890,2051558879628159169685),(891,17212950832818),(897,1182775521026580179476),(900,3363148210608413108749),(901,16317169358477),(910,4602520039787431074),(918,17350658468020),(921,11757088458169870),(930,34020895415),(936,1583184770618934664924228),(937,4620286973400348729),(940,49903779),(941,1996074744839839223940),(942,6777925769841639991),(945,1182643179314186465122948),(954,34425137384),(958,32936921749),(964,8989294401258658),(965,4602555018545043646),(971,61165190),(975,12956178770330153),(976,2292234984097075741),(978,4530145099213014178),(985,8701967509033095),(990,17626207213756),(994,8847524773337740),(996,13463399520575049),(997,21244223109),(998,13449243308645438),(999,13449243307596862),(1000,13449173917031486),(1007,17626477227246),(1008,17626477227198),(1009,4620674419198098594),(1010,17626476174526),(1011,17557085609150),(1035,33348244135),(1036,51734693),(1038,199463),(1039,7857613177377294),(1040,276136600307031751799606276),(1041,208749),(1042,8213655246444741),(1043,219983),(1044,65136361),(1047,203529),(1049,207625),(1052,201485),(1055,207629),(1056,199439),(1057,207631),(1058,2365441970768929155664),(1059,33348768484),(1060,27432946341),(1061,203541),(1062,204565),(1063,586164840396017435415556),(1064,17475993411710),(1065,6146009968129091592),(1067,213789),(1069,2143575159334322085929),(1071,219935),(1074,201509),(1075,1145501828419631200260),(1079,969752721797568008708),(1081,32139233480),(1084,215849),(1085,217897),(1086,199467),(1087,8212340430670980),(1089,62745767),(1092,211759),(1094,10105482265775118),(1096,171823),(1097,4511953607518947994),(1099,204595),(1100,213813),(1101,211767),(1102,215863),(1104,196407),(1105,2272956331818542517910),(1106,203577),(1107,204601),(1108,15696548432516),(1109,17414668774036),(1110,6730611074864262),(1112,204605),(1113,16455287546505),(1115,208769),(1120,222017),(1121,20492642438671),(1122,43649357325),(1123,10386271933336068),(1124,203589),(1125,34154075303),(1126,207685),(1127,208709),(1128,170825),(1129,189257),(1130,217929),(1131,219977),(1132,27824827531),(1133,1016519721563463126084),(1134,213837),(1135,22625916604496),(1136,217933),(1137,27019522705),(1138,211791),(1140,217935),(1141,16383070510219),(1142,11760048774094350),(1144,14872049166469),(1145,2273154701721233337481),(1147,21380014731),(1149,4476741068553263),(1150,4406371916468765),(1151,3699789372880132742),(1152,208745),(1153,215929),(1154,13378805574959645),(1155,4620003850234953805),(1156,5588935808879710742),(1157,34156380718),(1158,4476744291613743),(1159,16455824414892),(1160,26267916730927),(1161,8811239547181722),(1163,17693045019327),(1164,17205419926675),(1165,187149),(1166,34155126502),(1167,2183831177381321289),(1168,603204246493442935081223322),(1172,217969),(1173,6838365632402564),(1175,8425176207556279),(1176,3736558609911311),(1177,203637),(1178,193335),(1179,13353362459780),(1180,9024342274187465),(1183,2337772031964966103692),(1184,4439367835568378503),(1186,25854794039849),(1187,8742591614003380),(1188,15146926024837),(1189,17143959761079),(1191,3970782161138690180),(1192,17548747565722),(1193,33349148),(1194,26268053302831),(1195,196417),(1196,14252498297486),(1202,15695473642133),(1226,8530729332982913),(1228,20080727443977),(1234,25546276491),(1235,4477016615448117),(1242,24199063569),(1249,31317905061),(1252,6766276462522896),(1255,17350628015656),(1258,2236333553466789681826),(1263,58514984),(1266,4493411031109430934),(1269,13218600484383),(1271,45169816),(1283,2310107472457124889),(1290,8811378326975635),(1294,16930540701334),(1298,16862759955090),(1299,32944540872),(1300,8670639898856598),(1305,8738255421866553),(1341,7789308166874244),(1342,9434640178747908),(1354,7508385767961233),(1368,8951003663326748),(1374,1921456566119264700936),(1375,8949358678268968),(1376,8949358678269480),(1378,13273313110947896),(1379,32123213455),(1381,2310107476485237277),(1382,58546191),(1384,11841933744778),(1386,26267918565943),(1387,32935873173),(1388,12956661827803665),(1391,47795855),(1405,4511425704485265035),(1417,14037734197265),(1419,61165193),(1421,13449173369913918),(1423,13218338632249),(1424,13768086311476),(1430,9291426235685385),(1431,13769696924224),(1438,10947106513543),(1441,66976449),(1451,22183746186),(1452,31869474987),(1454,8986886527348377),(1455,8386823752571957),(1456,8178677569393288),(1460,203557),(1463,51730597),(1465,60378767),(1467,17140997254809),(1468,17139791923348),(1473,34410428575),(1474,13238136261865001),(1476,34560130752),(1478,17626205108412),(1480,27682201134),(1484,8951012525661760),(1491,10351839440555526),(1493,8951426721570388),(1497,3465180459479367737),(1499,4474338760936452153),(1526,9024617007642802),(1532,27432886863),(1540,6836922120737924),(1549,24199110708),(1550,33860679705),(1551,4185192348241653801),(1552,7857540677521957),(1554,4295601049061874729),(1555,16317580155052),(1560,34410428599),(1561,20285677914633),(1562,34426159799),(1563,15972892217385),(1564,150281),(1565,5280754788997532676),(1567,17626205091995),(1569,30646815369),(1571,66684558),(1573,16791486146613),(1574,2272956331817456446089),(1576,26213949583),(1577,13832683062039556),(1578,17556950844057),(1580,10351222039006729),(1581,31317904009),(1583,34157429313),(1584,1803271984679754250),(1586,6904026972940187708),(1587,61172903),(1588,58550849),(1589,17488080339508),(1591,17475986555421),(1592,65131203),(1594,8601229862164533),(1595,9024618764531893),(1596,17419509793461),(1597,61164173),(1598,34022468289),(1599,4258307123239483448),(1600,17556937978518),(1601,3897947000169374865),(1604,17414267180191),(1607,20218434833935),(1610,34273585814),(1612,2198916836179791387780),(1616,11302996610178110),(1618,31049471626),(1619,22454278793),(1620,2347246865331524287642),(1621,13449243308651070),(1623,34556714175),(1624,33603798682),(1625,1807026913033446615450167),(1630,4566455713055209645),(1632,62215821),(1633,34005150367),(1634,45161097),(1635,34273574554),(1637,25414421129),(1638,12528190827145),(1639,33348770537),(1642,41756302),(1646,1876493624525753364),(1650,960764735757178124825),(1652,3665026206672904),(1654,16661580728487),(1657,13215385853976),(1658,25809723457),(1663,23376050819604),(1665,17556665624210),(1667,14252096430734),(1670,22967089928777),(1671,27017947271),(1675,64828040),(1686,47795849),(1690,14940098106510),(1691,2310319543990647822),(1692,4476740935384078),(1693,33468270233),(1694,6977933679333511),(1695,3808369918563359245),(1697,20493050336783),(1700,64828052),(1703,55390868),(1704,28360124552),(1706,47526547),(1708,50412688),(1716,153381),(1719,40025478669),(1722,14595017222802),(1728,14311925762056),(1729,8174203805159465),(1735,31452124815),(1736,28628559496),(1741,67468944),(1743,25549433510),(1760,34154075369),(1762,8670640303840903),(1763,16383207119502),(1764,61165199),(1765,4584082117095671948),(1767,3500891359399975558),(1769,4185192337487710217),(1777,1144955796130354849916940),(1782,4185966404964468765),(1791,17626203261628),(1806,8989016565060799),(1811,4620285324134752309),(1818,22962928639502),(1839,2292234641039715869),(1841,4185966406041653301),(1842,16383610035910),(1846,9024756743525052),(1848,8950050333469838),(1849,9019451219405349),(1853,3523669570906149),(1861,4313724856513952435),(1868,4620282295109085237),(1873,2143575159334315774473),(1874,8174198012534313),(1885,3429009824099616799),(1897,1182847509348702779448),(1899,17139789556377),(1915,15146913442949),(1924,4401787484004968998),(1944,2198591129836156902953),(1947,2198915532426882080271),(1973,2143215012239865051183),(1978,11970670339856969),(1980,612899089169132370793420949),(1981,16793230977077),(1984,17075375286452),(1985,4439649723683007655),(1993,4403828994703911461),(2002,16797136153241),(2018,2355930439971835050138),(2050,4258835430657787917),(2054,16383072346766),(2056,66707173),(2065,2365587074143080468541),(2068,20079519484420),(2069,16654588274325),(2070,8390129546786876),(2071,13238136269205017),(2072,49888918),(2073,4566173758381447842),(2074,4566173758384342178),(2075,17075374771400),(2076,11759150178277958),(2077,16383071298190),(2078,27836912270),(2079,7614485953326216),(2080,25677294638),(2081,213845),(2082,27017948296),(2083,13833189533841),(2084,8425243860378778),(2085,17694256365759),(2086,17556950864025),(2087,6838846670838916),(2088,17279518606498),(2089,2125489690048142591130),(2090,33214536895),(2091,32138435755),(2092,4439755275991616150),(2093,22989052548),(2094,17209454042763),(2096,4511425704489727115),(2097,17626478013678),(2098,33191962760),(2099,13238136269204009),(2100,12527377613369),(2101,17075369240229),(2102,31320526479),(2103,17131724417160),(2104,2153197033565141429910),(2105,16317984118956),(2106,166669),(2107,33350341350),(2108,33348244198),(2109,586580704477758832776196),(2110,8883537131694229),(2111,157477),(2112,17626477194911),(2113,67239607),(2114,34154073259),(2115,8142874722520726),(2116,28642218644),(2117,17625670871253),(2118,17625670855349),(2119,66928281),(2120,6849983777411741756),(2121,16039743163012),(2122,34273585817),(2123,17626207205569),(2124,4566420599288202402),(2125,586250867773563779649455258),(2126,23932512403),(2127,24602028179),(2128,17626477220583),(2129,33461973652),(2130,66974401),(2131,4602555019621144766),(2132,93855),(2133,8883537140631764),(2134,8388132922269838),(2135,213885),(2137,66968735),(2138,13449243308617247),(2139,8812748686321823),(2140,13766347526788),(2141,17136699140758),(2142,33468279455),(2143,211839),(2144,20080190573060),(2145,33468265108),(2146,25952075418),(2147,13449243308613151),(2148,33460399252),(2149,27835835019),(2150,4494221511301360290),(2151,31870799048),(2152,32140284616),(2153,17349179200172),(2154,7754814357316236),(2155,32805067465),(2156,16797136956052),(2157,17143954774676),(2158,14252096437905),(2159,34290130079),(2160,34289608370),(2161,8777913827689634),(2162,34022468244),(2163,50675350),(2164,13285986214455),(2165,31320004773),(2166,17625670332599),(2167,1163910547654643625309334),(2168,31332602023),(2169,1948551218563944980),(2170,13238136269738552),(2171,66928278),(2172,50675353),(2173,16315023723157),(2174,34291942071),(2175,4493762392988131464),(2176,8989020060222626),(2177,196473),(2178,13449243309403679),(2179,4473912272403851289),(2180,3500503712831706249),(2181,34013021855),(2182,27017948305),(2183,34426711233),(2184,16452047937679),(2185,1966422125421795850),(2186,7224499296082059),(2187,29712021682),(2188,28635902614),(2189,28636426900),(2190,1968078747563299769476),(2191,13449174320438815),(2192,8918858818759356),(2193,48053902),(2194,3843905110712587398),(2195,1182775522676794748948),(2196,34426684092),(2197,4602480794112179866),(2198,17205148857387),(2199,217903),(2200,196399),(2201,13483181986302990),(2202,5588619080542999071),(2203,3897948306243662481),(2204,9024618898758332),(2205,2180108357854895044646),(2206,23125328413),(2207,49888921),(2208,34291970750),(2209,34426707137),(2210,6777925770110070825),(2211,34425137303),(2212,25924451487824),(2213,23380884744733),(2214,16383207119558),(2215,16933634019990),(2216,9024756740372668),(2217,17626208516277),(2218,16383072345223),(2219,6147422235541944380),(2220,26749511816),(2221,10452754779672),(2222,2364142396675182580260),(2223,8811378329098891),(2224,5912387944550011462),(2225,17626476964056),(2226,17557489051864),(2227,2365677497923269665942),(2228,8670227180917398),(2230,5911824444034404872),(2231,11969020535539732),(2232,24199098937),(2233,6777925768231022121),(2234,8670640300698771),(2235,17626208522421),(2236,17625667169945),(2237,9024618767167669),(2238,4620675246529565384),(2239,23126901277),(2240,13833995626641),(2241,620167079206041196209210530),(2242,215881),(2243,17418838702235),(2244,4259152862596663441),(2245,8918925657080994),(2246,13484419343480888),(2247,6777926045398493721),(2248,4620463719910828722),(2249,6838846670840452),(2250,1118157804029904973844),(2251,5232362016805),(2252,32930613892),(2253,317450435092427792590277729833),(2254,14868009003144),(2255,31333126309),(2256,34425072233),(2257,1182384384254850135297156),(2258,52238505482),(2259,17350658478804),(2260,3898336713567707784),(2261,3735817411837107844),(2262,64087735),(2263,8318658069502604),(2264,8177645567419016),(2265,4439684908055106198),(2266,4620675452684843208),(2267,33468265096),(2268,25543128217),(2270,16863704746628),(2271,33886689996),(2272,41757838),(2273,13449243309435966),(2274,26267918594622),(2275,14587878455833),(2276,3897947000169376401),(2277,261619953289292855430646852),(2278,17419505599157),(2279,174925),(2280,17345809543797),(2281,4511883240118262426),(2282,14595962014345),(2283,5769115597763787277),(2284,1211263736361292946569378),(2285,14321487286926),(2286,32123213450),(2287,12389946037892),(2288,26267918594670),(2289,13287468390559),(2290,10915477798539807),(2291,4367592540483716258),(2292,16245767606917),(2293,17625666899609),(2294,612804715951486085588665498),(2295,1425850945823847446),(2296,34426711230),(2297,34426711199),(2298,2365784949342597377698),(2299,17557083483807),(2300,8847524772546700),(2301,605636479971939107771462),(2302,605636479688952568639001),(2303,15696143915593),(2304,10915890115400217),(2305,17350524261044),(2306,16040145816205),(2307,137993),(2308,15902170780814),(2310,29032788616),(2311,14592731589266),(2312,28507736741),(2313,13449243309407287),(2314,23380213643801),(2315,17626477228782),(2316,34291970798),(2317,17418838718645),(2318,4566241923537394316),(2319,28367743155),(2320,32125832847),(2322,64309901),(2323,11497396838026),(2324,16864778488452),(2325,8318658068952716),(2326,4204440468734941320),(2327,17213353486002),(2328,9024343482675401),(2329,7588573702766236228),(2330,3843903804640930961),(2331,29039080072),(2332,16383207118025),(2333,17413864512145),(2334,34290130110),(2335,7613588840718468),(2336,14592735267477),(2337,8318657663932555),(2338,16864779538629),(2339,17350658477748),(2340,8883537141141684),(2341,1922197201079376878724),(2342,2093475991198667276),(2343,2364575164449191651869),(2344,1163827537165161588665478),(2345,16313948932740),(2346,4602202692574348450),(2347,21243959945),(2348,33856749102),(2349,8811378326978195),(2350,2365785021154450566818),(2351,17549017310367),(2352,10464725373572),(2353,17349448422060),(2354,17556950855873),(2355,29175934645),(2356,17626477223129),(2357,2365785584796439774370),(2358,4422058708291650722),(2359,2365785690005681306786),(2360,8530729332992165),(2361,31452124813),(2362,520199608588817691063318),(2363,8777702154529452),(2364,16452058947727),(2365,17626204326588),(2366,12956662094667823),(2367,13449243307572271),(2368,20081805642249),(2369,8883330574543013),(2370,4367592538999445154),(2372,17350658479796),(2373,16315023723140),(2374,13763931607686),(2375,4439684908055109270),(2377,14246312750225),(2378,21380013195),(2379,1211263592351795425933474),(2380,33885114060),(2381,8213862748890262),(2382,4439755275993715350),(2383,28494066265),(2384,150285),(2385,17474108322320),(2386,17475182064152),(2387,12527383637021),(2388,11759150178277902),(2389,16452059996303),(2390,17139791915673),(2391,9024618890623149),(2392,50675347),(2393,1465024077460194977409558),(2394,49888915),(2395,15834514535062),(2396,14321487258247),(2397,14321488044679),(2398,15969947823752),(2399,12386568007220),(2400,49888910),(2401,17205822579871),(2402,8847524773337796),(2403,14175577119366),(2404,1211263592246104870713506),(2405,12515685449244),(2406,13975596903566),(2407,16316228008109),(2408,3897807708343841430),(2409,19493323295),(2410,4403268670215762066),(2411,4403268670215775896),(2412,620167088573457360630143650),(2413,4620604877913041596),(2414,11759150581194310),(2415,12939161532441),(2416,32138447566),(2417,67239583),(2418,20075361880580),(2419,3735817413582200452),(2420,3627838775069319818),(2421,8989020464437413),(2422,14592727393421),(2423,31856875685),(2424,17626459618958),(2425,14592727389828),(2426,12390725859857),(2427,24467546166),(2428,34426159775),(2429,34291942078),(2430,1921853942472090087977),(2431,39919656),(2433,8776811894903492),(2434,28494080647),(2435,28494080651),(2436,14252095644301),(2437,4313690220284972174),(2438,26883205769),(2439,9024618896923324),(2440,17416687291012),(2441,3428585057472503337),(2442,31863166629),(2443,31326309001),(2444,17139786148505),(2445,8809174996167315),(2446,14657823253125),(2447,4601426640569989279),(2448,3897948924718953110),(2449,31328406153),(2450,34022468292),(2451,4294724056216865929),(2452,17349448419532),(2453,16860746704530),(2454,8918790362464949),(2455,14389802781321),(2456,20079519484429),(2457,16455819415183),(2458,62215823),(2459,14321487269511),(2460,20079519484425),(2461,923708835992394799626),(2462,8989432643420860),(2463,29975465615),(2465,62738063),(2467,60378761),(2468,62738054),(2469,15284770008231),(2470,62738057),(2471,4584540758821137588),(2472,10351839440555529),(2474,8954181155388604),(2475,4566349675407170210),(2476,1201791369622283821593750),(2477,10877042236038),(2478,4757809466641222660),(2479,8671254341561479),(2480,122591),(2481,33347183241),(2482,64309909),(2483,10310947318273028),(2484,65132265),(2485,37782047),(2486,40025478666),(2487,34156413057),(2488,28105611337),(2489,17419503764151),(2490,1182775025898050310681),(2491,4620602260527876796),(2492,10877042234505),(2493,17479207779871),(2494,17549015993497),(2495,6415941481293865),(2496,65131171),(2497,7297070828166278),(2498,32930613901),(2499,9024618758498456),(2501,620166903853462719644654242),(2502,22962928639519),(2503,8883328695494835),(2504,4566454682265155757),(2505,17557070900391),(2506,17479191789087),(2507,17626477223095),(2508,1921998830070982023740),(2509,23100419637),(2510,4259152724749273740),(2511,13238136269205545),(2512,4566279105339288226),(2513,17557354540609),(2514,1996074709655453241476),(2515,66968759),(2516,24459379257),(2517,4169151857939541654),(2518,29043274376),(2519,3838674943876621),(2520,3910831196610054),(2521,39879199),(2522,2309849960703853955738),(2523,20080193718788),(2524,8318657934729868),(2525,14252498297483),(2526,24333586565),(2527,10281883818543625),(2528,10066998415078414),(2529,14867740567176),(2530,1182775028582410907161),(2531,1772313282161393021974),(2532,16039743163029),(2533,22279223282185),(2534,14588969297037),(2536,4510757075312159),(2537,34426711278),(2538,16317309628629),(2539,1968078747561822850180),(2540,310071218169265385156247110810),(2541,41759374),(2542,27025814161),(2543,2356526289790286267554),(2544,17350251357876),(2545,12390349482628),(2546,1211263826855631904922274),(2547,17556937981593),(2548,9434636551461380),(2549,9433606430661130),(2550,30648912521),(2551,17625670871193),(2552,5444222898795205134),(2553,9024611234441887),(2554,3826312854203080847),(2555,50409616),(2556,9293627406424585),(2557,28367202948),(2558,12376901443111),(2559,31320001156),(2560,31320001161),(2561,2300121126672312119958),(2562,1425850946901786141),(2564,17350656381644),(2565,14595554095751),(2566,4476242227374957206),(2567,27687461007),(2568,16386830994574),(2569,14592593963652),(2570,17140329846928),(2571,32931145365),(2572,2364720687567690043964),(2573,13218336499741),(2574,2374991083035235025084),(2575,34291942047),(2576,8986473002528409),(2581,44898953),(2582,20438914697),(2583,4758656093816885766),(2585,17488620356160),(2586,4259152724754768524),(2587,17625670343397),(2588,17625668504245),(2589,17626205108397),(2590,52769415),(2591,620167079386043755004524706),(2592,5769119721336630837),(2593,60395175),(2595,34426678943),(2596,1192337413392882056915111),(2597,8775501788295826),(2598,17419508744885),(2599,34410429621),(2600,8918854247750298),(2601,20080727443981),(2602,4223583046047722146),(2604,34426684087),(2605,8527906587371157),(2606,50691630),(2607,16929599868057),(2608,4367909822072439937),(2609,3392558803611570697),(2610,19339426329),(2611,4618312109858519081),(2612,1211263826925865763698850),(2614,2153215047963650632836),(2616,4439367835569164935),(2617,496772189428932916024329),(2618,14183496228486),(2619,21381067406),(2620,13766348841097),(2621,4439155627148522128),(2622,16796195593360),(2623,10631117543328782),(2624,2365477294646656792623),(2625,34291970719),(2626,31332601481),(2628,34274890911),(2629,33856749096),(2630,2273154701721233339030),(2631,34154062479),(2632,8776879538801800),(2633,33460398227),(2634,8777841881485974),(2635,4205392174315573398),(2636,4512232880513575082),(2637,4566420737120361122),(2638,4492423457056567953),(2639,4566454200288515226),(2640,14038137638532),(2641,17139791915668),(2642,34426712735),(2643,34426712766),(2644,17626476964041),(2645,2365749697491745738906),(2646,34426165933),(2647,14818745019035174),(2648,595841864647958121852769412),(2649,34288004767),(2650,524930602805904386298886),(2651,8318177032639628),(2652,8599858830199444),(2653,16313948932745),(2654,34559082176),(2655,16797136160921),(2656,16039741299332),(2657,8316448409942072),(2658,17486866883215),(2659,15834514535048),(2660,23123005968),(2661,9024610562562213),(2662,30646553225),(2663,17626477980839),(2664,11971292036370964),(2665,1736990112672211292710),(2666,4620675315371705506),(2667,913061487585526042353193),(2668,25949188638),(2669,8390129952855210),(2670,23123213853),(2671,14251959336593),(2673,23126941725),(2674,34558804151),(2675,17418833472196),(2676,16042700419222),(2677,17281662946454),(2678,17626462255287),(2679,5769115597764849193),(2680,6886012573481468463),(2681,8597929985077813),(2682,14587878474269),(2683,34125181480),(2684,41759247)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34874,get4 s34874 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34874 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58f947288397753eecb521c84e9b3ee8dda3a654f353c9efa76485d27cb54f353c9db216e9f95071c01a00b81c5677cf0e1c841732d28b5205c59d7205881a2768341673cf2a4f759c754594ce078955d48cc57e48c59c31d7971966fcb827ba59b70f296053c1cb9e3c18e263df59b39bb80a566bca36a4f59a758183ca528404b009804a0bc589b0d2a7f662659a300c801a0bc597b8718eed65dca022088955655ccea6e043370518336a294a8f7398a8e733594f007a5e564dc5a664d592f02082e5179dd3217985d21759ccd179dcfa1799db1642cb2287658db2f7a155632d6aa588589385287b2331908e3a3a479402d00aa5357cb320a68e5f2588b1eea6f9613e4d29a5584793383126cf857296857cb0c4a36e8228ccd5eadb3e9d385723238325084c0ba08582120dba372a1656ab15096aa56051d7a7b9695081c20647556ab1eb96a95dfe6caa008ee948ecbf648e56ab15096aa56056cb3bf98ca65556ab150a27e97f56a73c396a32e899795a4cb722d484ee9ce432711b84723a48325560d582564539f4e796a63fb96a95a2ce7a3f0567f5a5a9ee97d8fee5a6558353a83ce4f0557f560957d59ccb9a2c48139599ca1a3518995595c30aa01a37158ecb1e8d856032858d85567e81e9fa5557248a31154ecf1a1c95147451867553cc59e1699e054e3d9e64e394f20f595e553cd9e60fb938d522c2eea09861d51fc4ce342837a2de543f2ba8ac209c835d50bd4de1b195314fad30e83493e9508d4a60f9956d4fac6c21a4947d4f8c6aa1fd53c72b3a092871539b1eba89d4e4cb228bd538f67993920f693ad4e1c7ca92f5383180a3314decc3201b88254d4c162084530f4c3943683494454c3d30e59386a659b530f1a5a0d2595530b13c96dd4bacc2a127a05149acce214484c1499cbde613522b05184820b04def3868ded457cd46107515b2e88999437c05a437512b094a58d43ad72e3fe975942acb12218509f5cb8ff65d7509b2e6922541ecb122bb504b2e6a35d40dc0ca456502b3148cc53f5cba22644f6f2c688fd3d7cf822e881bd3cccdfe1af85e92f4cbd25094f2b87496cd383c3ca2f4c3ce4df4bcb0f893ad2e3c1b22664a8f76c85a2764454f1539b1528ec31696a48670ad82a6522482f007a3bd20ad26a8f247eb0f593950abc2ae54e473f1cfa1d91f8cc4e31281391d4c3d2572473f3128ef51b8c3d258246d32e394cd153c54e7934673884835118ec7d610c461340c8139182c09a9ff45fb143851e79545f70f4960d153c49e74f45278c6a425115c2ee927427f09f9a7e6a54447313904910ed91a6ab8a4a6a044272d88a362d1a4221b588da266441728f8a3a93643fb1d896d50cddad209e427f250a00908ecc3e10a414f2a3818d005cad22ad835d000c00264b814e13c99ce13a99ae13b989200598462d98b46669823a6778f863cd827e08f93c615087e659c427f000992e05384ea66b84f2673823a6778f3666985ca005984613b989201684062d88ace2b48ab612284a265d99c66e48c8231498da30e8226050a1e23318eee6338472006844209f99b619c87da17f909e0e6990909fdb363ec9a0e1c5423b6698016611800264b814e13b989201684ea66b8ad22ada6ca642835a171839a0ce9412502860212284a2668997667182ba6e4909a636907a0898415053c016611800264b8ad22ad823a111990a10ea44a66b98920e699a60d6833a053940908ec016677827e000992e02699de6118aca2b38ab65b7843e66f99a631499c63bc89063aa84a208e427f66980166428ad22ad835a00598460ce800264b8a365b799be292943e053c48a12899764e199c5005c01602e800264b8086096812a6a7800264b808600580ba096812e101814e62499a62d98b469b299de09f84ea13c99ae3e199ce1728f361f9838e9fd8c2e1d4939a17f915e09199a249999c237588f60cd8e0d09fc00264b80169b299de101814e62499a62d88ace2d18ab662198b65b7860a31799c63bc99be26799ae6738eaa252838e5554017669800264b8b662b38b462ad80169b299de09f988662d860a2f78c5e6718ef266b8f866738eaa3cd96a2123a68e65d427f000992e005a6ca67799a602184062da8b662d88a3a28d8a422d184ee13a84f205c99ae3e199ce01485ca3cd80c210999766739892669800264b8b622b38ad22d199be267894a5df85fe19d99a218d97a9005d8da669800264b80861018b6a2d88a3a28d8a422b38ad2642845613b84ea13c989205c99ae6738142019839a01480aa03099760fe85268cc860219d99a218d827e53792ea005848e41d99c6065a64625299bd149d9ce66b8b6628d8b466778f863cd94f255a848e2928525115d90a669800264b808628d8ace2ad988662d96de31999c666f99de3bc8a4a3aa969212399766a78101109e4221b588de266441f022a515105c1429f542bf2258135041c26293c400300099a5040ca3a290840a03080522da8b62653812a0968171) (ReplayFast.packedGroup 6 0x8abe2ae29563a3311a1e181ac3ea4ff498f2e8a06a213898d8ddc77695748c332b88c14eacd424ea455f157a3761b8638fa679e598dde11e8dd5dc727e9dc589be3e689b8e8e82b637715794218d8c25a9606313133801e10f5cff3a487ce3f259b773fa1bd3f2cfca66d8fcd8ade0c634ca20189bc7ca36361378f99cff1f28aea0f05a231f283721c9543b3d785054e4c3d24be532f51b868251e4d17510869251e480b2fd9cfd18ecf1290b45ef1a48682591455f157863a1f5a11e6ac455f18e85ee202855d2a8de4e36b9e511d4cb520ed455f0f4a11e1578aa22918f1a4be92fe90b8b2239e8eee3bd8e1a38ba1429efa8c27bea0ae0d7834e0c182f2976809a048876a141455f847855e345872e1d44d17a538f1a0f4a1062c895ca4be92fe57486823454f731da8545345e42e39e8bba3bb8ef67d39a223868e2e8508f721bba135202c5ee18e8e7a4e4932e2024aa30f49ce5202ce7a84193922eea2b62c883d28c445ef18e8fd2400943a15744530ad845117ae7fa5da455f8568e7a2e2a11e0f485f657295c24bd82b611495d20c487c69d3a36e9a68679114ce0a1e086821fd9da645c91763498d1e345913644ca08617a85ee295a9a2297855e01e8aa2114880950ed00218e932e8ada36218e534709c89954cbcb221f5a7ce50ea26e4718bee2ff840a4c7932e4c1934633286921138cae78b63630f4a12a8478b222eea3138bf95d25708762564869211399fa9a59e1d8bdc3d257062b71cd85f518ec63a895c7d69fb601b2c68ee573fcc023615cef080a01918ec63a0f9a20e51e94621e087ca3c68372895a90652a873673b82b651ba2b689e5cef0f987ca0dc83be080a0622b1a20e51e94621e0a90652a873673b9cfe89e5cef29182ee51b868273b5cff39ea1be1f287624e1a91273fa0aea0b8c763bc62b71d8a2b679062db08092b18b5ccae372486727e8865883c7ce0c8a061856c72e1cd978d739cff65835a733fd97b9603cd2637051b346c820a014568f60799a6a7a99a63fe9a725ec97520f496061e0869a39b980e19ba7b6847820240898261c5968e48892c609491828eb9c516cfc44e2a8970969cda72854960569cc3d266959b73c09025669c66e5f758f31f2a581608cbaa39b86a632989fa87a886e49da78a472a5b9603c66e5f783e6528466f19b95655bdcb1e049a7495bbcb2240398f299685428bb9266a1c9efa68b466f5bd866d595d6ee595495b25695b15d5c11a9de5747006a9415a3d7563588d665d14c0b2ff8c0a361466f55994a219b8fd25a3a5f266d568f6cf982119bc66e5284d3b8568a2119bc66e66d8d3a5ffa38e5a198261eba5f2403a5828548d925d4981e07397b2603879e69c466f52898225a382ee88399a634e97fe1eb8b925e197b25d482a61ce868a349866e607a2d68529cfe1e798255a3e20e52898225ec9752739a14a609879e39ca3864ae913a900968d739d752528a20e5ec82fe608875666987ae0dc8d3a2e9981e1a983e296083ba4fe8ad2080968e603a63e60992124509ce5883e1526695d0f2db8b721c65b832d2998f2db8f7d34ed98e3f49b3e608a95a048476f1db8ba238d98f234ea87d6cfdb3e607a14a3f698256cfcfee60896863f89825663d56666396f787c96060f393fa15096f5611c7aa611598f5289566663a1521eb97b288382ee5e182a68b59b828529b3e60998221ce9cfe1e797516e0e1527438ba26e062d71d696f519be53e39ba3a219b620f663a1525ec94a2883981e852982639c97521e7a4fe4ae913a90096aa5bd620f663a1ce2b4a1525ec87ae0dc94a23a786a64e6a20e60990122e88f0e489980e35897521c59f5b1e79f59883c75685497b2528938615697525a3a16332aa6e9743d82255997861ce9d0d855ca0a93e5d0f607956652882ee396a3a25e182a674351f728291f5663d4a266d956550ec7ce0c28e9250e998e0f0a103080834182fcbbe69d96eea4e435b2c88ef20d6962e19e598f1f3a326663811a2dda36e409a101802cb4e2db89917bec1263325eeb2e88772351a679781c0e28db5dc70788e6574cc7ba40256a71da96a526ecfa22aa8b3a26e5a976a5876607596ed747c9ea0d045870c4a176161586b4039869739cd728f05c4f3f4a1069b75c4739e8fcd06bc1a206b5b9b2b483c16e0c75e3c387ae0dc871e1c6a5620efa65699a8f856cfc75e1eb8f0e2e8900e84b8e1a85b5ad313f85496abdc4e7f39f7217085c6779a6ca747563b04996396a5ce822c883123c385721d98e3619d86221878ef232082d6314a8aa10f8d321328f862d499512ccc4866c445f33bf8e720c087a285a92b64aea15e44e8f3a3d185f295949d38fd8b328fe48672c180f28b640d30348aca2de89d2a3a45af104840616b42af21982ae5055a836df9dca1279fdd3f7d5763f7957169fe1323de59e71219e59678de9a1439c795ddd77651c54376d8849278e543350d86ae1a0943150dd64e1a294355ddd63e1ab86aa5115473)) (q (ReplayFast.packedGroup 6 0xf4998617b95ca1cb95d2476961256d95c1476c5ee0f495926619636739960e2ee95ca57486821cb8a362c895c29a5878211393e245c913618f855a78887d66a59e3e37c8ed63ec9da678b8d9678d45ef8549372661937666185ee89f92ae9ed89ba07385ea1cb91da5288e7282054a326e92ae3fa91da57553770fa93ee4f9872e56d93d94dcc30a0faa11e4dd937291a94054d6c20281d535784794050dad6064d693564fe836aa4e97b25e1872e847982656d975129fc3e61f58432528a1520f9947a57194ae5eb8a7e51b57af0f9872e56d946129fc3e657194ae3fa87d610c8bbe4b792e2390837229f946252a901e5eb8d063598eea39f8e764af8c9e64192526039499571c3e651e8b1228d87d610c8bbe1a59442518a69611387821f29e21516df5e76685ba7bb4e8b2c48b9e38c8e823bc87e269da64a204a1ca3a2876a5a98d8a4b28cba8194d7335c945a57159872c88e420b7a55a76b834e6a49985345ce4268046971a58d15738cb1228d831239e8bba72fc7c64475a977879e1213a8545680e28e6805a6f21e8f6d684cb9672f5a0339082de76ba55a837a62e3ba598798b8ef1641ca362118b9a828a7b1634ce7e871a0a28e958173228aed601d2263c8a0a2871a51d2a2c8422a257af407a11929fe2161d98e420dc8a362ef8f0e6018b9e9929126362436b4d693560da94a118cce322e78a362ef83723c397ae3df8f761da863229f58073c383721d999622ef8b9e0dc8a36872a64a0278e322c48dee90da4a618ca7aa8718c16600ccba3bc57a73fd98055a0d73a5e9844e5a0565327783411a5c6961b0965120fc83e2a257af2ef83723c3a9555e3cff65e356372c48e328b251833a0a119451ca1a981455f18c8d4d114c4521b8845215787d69b78452451978a157982e58d87921cb83ea508a1524ff97b64ab8e721a0918260556371149759451c45281a845245186e14f5c4ca1318c160148e969af51474f584525d68792451873660a8f0e5be855e1f599865ed8e720f994a69ed92ae0739816408a6de8dd9a6e600514711486e2854914615784521f5a6dd451c4520fa93fe1b894224f597b61e28e724ab96365d691466055637a7796954f5c452157982d447d20a19e504f1e487965704d731e493d517bc5ee59486aa5da49bb1e4878a5c745eb5da97825c3963639c8d7217a911e445a25e413913a4af89ba19356375e0970e35c85ea14f532f7ef9db61219e494abc2029ed51831fd91474aba9e1114c55e460932e11491466378b2229187d60f49ab2572872e56d95d23a08312a25a1868868a420a4959257c86761aa8cae5f29a1248255b71e48fea58d5147114a2f50dac30a2ef8b2264191460daa525114d32e46095b6114a1521e48fea1f591da0faa8364fb872e58dd2aa1a0a319476cd661e48fea9ed81ce08098d21cb9a0259497ae4f89172472a17e58d91da3e65a031e48fea4aa85ee8c658d3359976a17aa2664aa445356d91824cb84521579792854872e0c287d65ef83ea8e094060808716606969e56f8d6a1138f7279555b7460932e15797623fa830a5c3872e56d8e721e286820faa3824f68202575d74a8c6963556de08289f545b1e3878257553d71f5878a4f595b54cbd1822c8845215783ea0f482ca738945a6348b221f5932e1f495d257087925648692680a696989545b0fa82ca2c883d2738830a3fa8f0e1d999860dca27e8e099621df81ce5168d666a593ee4aa92be897853e11393c16a5e102a4e545b4c8a93a4f6435b3a083120d6532f69d9a95460c7d646084314b1d20a19d5183460855e0f9a15252b946251b947a516932e3fa92aa1cba319460c45215783e652b83e65188d661e48fea661947a4aa92ba4af913a89791821f99442113921214f82fa073a381460cfea0f9946251e92aa4b191821e4a3bd82ac1b290e5ce350193724dd990658447770b5877567ac30e043835d37bcf0e39d858237b47771dd842e18a59432e8a1a94d3d3aa265899a20da3cd4b6e87a014520b2bba10ea214453114855e65092da4d387d6407990a37c99ea482929a85f8d060fa93d967ac3ea50152db650855e11492da4d3c3ea50052db2c898be1f5901e2e287360fa9ab289f94064fb92da4b4934e0c29ce24f69cbe6aaa1920d78df20b580ba9f78eea46c935282aa0da4f38762a40534f4f9934e4fb59431f5845267a55ab65087f5451c30a2c88e8282fa186a2591c62908292451544f3138cc94dbceee5138ef5114c55e0f4a3f6114a1520c4a18688682a22e287d640798be583961257c990a1cd8af637ca2ad114e3f60f487d640798be11485f660c97ba9ed975e08095be5a68d661c5844e7a244532c884524dba7b6096a4194dbc73657495aa1e292c6460a9de56444531cd8b8a5ef936e58493724dda93a5d884525e463f71f5a3f68548431516c7921e294598fdc3e662f947a52b94aa56a878a1cd92c6460a3bfa7794418ebd26e0c485726aa8676014a68e1318c96a758721) (ReplayFast.packedGroup 6 0x403877263e84551cdc4aa1cd876687c95a657296125828e6a273960638186ba56449cf58489ce5728b160c4877258292fe3c387aa1b8835e04596aa3348a3b33386ba7cf49cf57495c2582879e4aa92ba481913a56489bb1a89b3d1d9c73612a82825b58766579489f28387151d9c2825f997ee39a97721d997de0f9884785497991d9e1520dc8bbe3c399ae2e78b1628d82825cb876a0c297ee5e6879e4088d663df9faa7fb87163a689ce2bb473712a942651594ae5298e6a0a0948e51b873619ba2e238147371eb8f0e1dc83721c68b9e873a18a9588ac6995a5ad12ac28212a96d6a6c94551cbc6ba38145f72e5a12112ac5f612a466b1ed866a2ef965517dc5f61cb87aa87c95ca583961257087365828d6616187aa1d683123a0867a2c88a3691ba56e9a69a5284347372e5a1f25708dfe848929a85f8d668f0472f0a0a15257945f7854942517ac5424f944ab12a875a17aa1f2572960e58495c25748b963bf879e90992b64afa15e494a1223d18df2382866e34995fa17d867f15093ad17de1ae57c8d662828dca32b959117ad2e252b947a52a946e4b794265188e722e58efe2ef87ae0dc879e8e19a2a4ada15e8488f4637c8dfe38294a619b8b123598d267e9949a1c5a0222e68a3a60144ab0a097ea5cb97724ce95e6523979a4d097ee2e58efe1e78bbe90992b60dca15e8488f4637c8dfe38297e65f78b2228d901e34997ce2e688466348eed114cdfe1144457115866d114cb965b243e71a38e050a0c3e60a043d339b82fe0f443eb495a29d0f4c782191439739b869a3b042830f483960a0904e57095920fa960e11486c65108e6a3f984aa5728a865818afa22744ab0e5828257084521b18e6a3f9872e65943eb1148fe61cd95890dace6a93fa2065c242830f4836a1cb87360e59442584960e5728a8684a960656484522be872e3fe95d25c2928643d927a821927644d8caa1a68e6e2e292f65708782113838a18f84aa1298a568b78dd60188c3e10aa0fe0a0436b0f4876617a83ea0e596124eb94420c4992a0e595c256484521b194420da95ca3fe8caa56596060c48b163a48bba28d920a5ae8b9e32a87c69d3867e32287e298e85f6361a0ae7459ebe7e7850a79347670f484523fe839657495c25648782114869a1fd917245e91364819b3d17ac76617a89ba84a944126ec3d20e5845258395c25748ff21e0869a1fd917245e91364819b3e56447670fa85ea1d9836a9d147670e594421149a220f495ca4eb960e57095d23fc8e6e38196061e08dfe3fc92fa1fd8eba45d8b0285795f254a8d2257e45eb637839748f944285485ea0fa84523f9830a0dc9aaa0e593224c793da47b92ae59e974a01482d68c08f925cd4397114a7521f585460e5a7b656f92ae0d0837259e830a47b85ea6aa8f8e0da87d61d897be26e8a863c39962408805288482d68c0876526ec7364ab83420dc967a1148fe63e3836a1f5901a5ee93665a69b9e113838e6fc439711483ea4fb869a17a92d64b389ba1658e6a3f9830a4f0a38207395aa1cd83960e294022a193fa2bea24e37d8e02488844e39a92ba4af920644ea25e8b9828214f8ca244b8d6e2f655ab1a695a917ae15217a57bf11495ab39a8fe665945eb0fa830a1f585468e081ce56a876a1149a2226e836a5ef872e4f992ae17a57bf1f59a223f98f8e4089f4d56ac45256a971e5c3975e37f9a1156ae15a114836a3e387d64069a2226e8e6a3f9830a7d89f4e1ba9eb28e095be78f851256a523f510923e114836a1f5a11e4aba1525d8981a5ef869a3fe90221c58d6a7e4535798ea7ad48fc3ea4d547671d9a95a6e7842e66c47e31f88cc53a8d23e3a89a19688c6b21a69769510e27a114a256510a5a650954438549a22114a0d251e878a39a8fe651892224ae920644e9b3e5105a2311487d652b9a221da8432854a16687ba0d251e87ca4e1a91235782fa39b9462960855a12b8782073864614e913f897913d688d4ae0da87d64099a0397184313e4c9fa3298f91562c6c68c6a3893aec69a5628eb9381cb8a0ad8e05659d2221e4a3193e4cd623729246472a17e3e45933942871d62fd9d664c4e9b3218e995ddc7d65dd566706c96654fac7d64fa473f3a0873d609c142889581f098a5555ecd8bea1953934e492ed5ebcf1a68852eb01792e94dec94a4de47f33c787f15e1c096a60436b3a783695d4c26288841173ac8115575cfea65955c72c7a919528cbf6a2454232f7a8d94f8ce32a345377204a5d13b1cade3b153730389d454d7dd060e19c25478c37a24a856d22ecca62c088b9476c30a88c42e30b891e11b8c2ce84f44530fa836a4ff836a1b8935e114836a476981d4d8cbb63a5a51d271c9c62bb46730c291ee19c535f0da9421476d3624d78a7f0c2a469224c8162069d1d17dca362c596ba3a483128b4889117bdf467a6851e71e436b11483d20fa83e629f836a17b83d2476959266195ca1cb9ce25848fea570904e4f8917285f8d0617d8e8a8bf51db))) (q (q (ReplayFast.packedGroup 6 0x7f7542723690914fec4a27d34fe77278fe641d96d23d1a8a54b7d8f64b7538b3679fed4c8cd967f7531f41780f943fc8f63ae426b01f826a43f52f736c9fcd4b8ddca3d19b7d4b7cdb27f752d731784f262152cf134958d4b1c2467f3529b08f8199488c25e04b512f31da33d35bc8a635b4ebb09c8a2935bc942309a675307cc1e252a8e52fac48a7d3496f05181423ae9ec916fc5be2fa826e7f3826609495526979a6228089f6553955e6838b4a2db8b7224b8d6e13fa0e625b890135bdfea3e08a3916fc5be70c95522fa82727f389427eea62e7f792c644b9fea316929a53a81263698caa7fb956e994863263e843116fd2c62fa85be2858262727955e5458d6e078a5c653345bf5549c327f389467fa89427ee8c5a4b189f6557922248785bd488db7e13c922253a52c770c95522fa92c64b389462509feaa5d9fb94b3c2727f352c75459b7e5539a5e69894ea32b80f27f7941a333a36e2c8a33654b529b44b89427fa841e7ee512f251894a7f388de7ee4beb55493965408a067f38a2a53a8bea23788f67ee9fde44b84f2772923f1269f4d44bd4ea32a956e5549fea28e894a3658f7a38d9c327fba70a9a699e67724beb53a95522819fce6df8bea13f84f270c9dca6a082261209c9e6e49e592fadb7e53a95527fa8a3aa1d8b9e2fa912e70c84ee488cf46772512f7fa817625285069089fb92fac4d21369a8270c88da2fa50f748a9e59413db7e7729a821208c468789e5903ad38a50280ea5394ff3a3396a93e4d1025b48f913f9c14208981853e4d3323d1c4967d34f435e6972e11396693aee66a7274e9b272a0ad381d7ce5f788225f14df79ca97ee1e89799375c4825884cb332c8d623599511364d7f25fd8a025fe4d6f1c59fee348cd223599721348d81a35a976132cd5625464bdb9a69e592f4c89a5fa4bcb7d39dcaa3384969a69b7d1d9c7665bf4a3b55c8d2655448cf3499809226cd265f3476734996e117dc5f62f446470b9a7c698d45f70f28bc917ad40287c83ce58345d73c387ae958a1ce85b8ac6389a5a916fcd5233ca471115c292976445311583ca11585be11485d65c0945617a83123a087aa19e8b225ad858663e96fe19185f637c97ca3bc46474a6a17e28c45eb11485be17596c65c084565b386465bf85ea5ad46471d7900e9cd9f4d17ace7288292ba44ea26a58845d711485be11585ea19185d61ea85421d68e820c4867a0f3a36e4f6a69a1e98d667e945eb16f845617a85be115864615083ce23393ed114c5be115889a5c094565be96c6114a9ba9ee96da2c096223d08cb25bf875e28e9621114d6fa5b196ce1e8868e11496fe1d78765274c3ce4ff495f0f393ed17ac3ce17a489b16f84561d6864622687aa15083ce4ff93e64f696aa1e986ba7cc489b19183ce17a889a5ed975a17c9695233c3a24f685f2560489b22685424fb489b257875a1a387677cc87fe7d347370f39405191c3ce23345d716f84561508e0d16fc4560a096d652385d61cd8b2216f82820e8876a1918e820c49ab2a25a1868868a420a4966a5f186764b18cae5f29a41191c2825dc97ee5e6966a0a086451cdc5be0a097ee5dc8e8a5e6966a191d72e17cce724aa914289a45d70a084561a297e516fc2825fa901e0a097ee5dc868a5f985be5e6990a37c85f64a6a17e3bfa18e5cb45bf2e582824d0933a0d983a20c087a239ca20a17c9ab24ad92ba4b08d1242ba15e44e90be17d83aa37c8e0a07397de16f839e05d8d265f3952a2e6a1b65f182ce17589ee28497d6358a4ea5cb45d7266827624aa21116fc5be17586451a2c3a2226467f4dd88fd115c4561cd8bda19f95ca5b1979285487725da868a1d9832e7d3a70e1a997891a2d76a403978a1a987721eba57e7cc467f1158bda19fa15211587362f689d25c096ce1a2875e1eb96ce7cc879e5ad47670cb87652f6c2825dc82825b5873611595e60a08d222f6832e0bb82a61da9ce92f6c2822f68d231ad96692f6cb9e0cb8f0e0dc876a7d390222c48e3296b96a6362872298a85b1273cd6635897291cdc4561cd89ce2f64ca382899312f6d6c6150832e60d49cf1158736273867f19f95a52bcd2ba44e921119fc3e219f49cf27389d20f893ce85496ce1a287ae36496b61c58d667d649d327383e285487ae1d685424fb868a7cc879e4f649cf5c083e2233c542501476719b82ee0aa9d111cdc4560a095e60a097ea5fb88460a0972e1e7a4264ae913a900966912ac9fa2c18e72358886e274445712a87361158766a6c900e2c887726979a6227392fa57292fe2bc83123a0a6e68bc990a1cf8aee8b39606386a3160ada0669579d127fa95fa3be9fba208893e57c88ce7f34af3572900e1dc9f4e574868656449cf6989a5e2c8a14619a8af25aaa6965dfa8cd1d9c73612a84562c882825b595e60c287665e68e822ef82825fb8f0e0dc876a1f0972e19ea6b23599a4e48247670c282825fb972e1e78d664aa92be897a382073a7e259a44570a0948e51b9456) (ReplayFast.packedGroup 6 0x2802a16f893a03a9b7e0929fce0049eca0eb9c3201a8f9241d96d2814842230a9fba7f788ea86843af13f9989004c00a00a85be6979a62137a66a66080120569c9e70c813e2e8898608ba4c67ee8d6e7f7424b002802a16f893a6979a6225d898225f9fba70c815a7b28f929508421056ccea137947e3c38f1a8088d4d03addca00285be24e80e201780ea796815a7f383ae7b2824a70c8f9241d905e1309f4d092c0b2017893a2629fba31088aa209919e41a824a03f43af002802a16f9a5e698840e137a66a66080123429c9e70c804605a904e3118c768f6a4c5056c0e2772800a16f893a25d89827ee9c32310815a7b28f92950a671056c00a16f898270c897e00a8cea6979a62137a66a004947e727816a3c389a241340eb038802a0028cea16f8c8e1128d8224880ea99ba10611e40eb002802a323844a16f89829998a0e70c9c9e8e8904d002c02a03a9fde002815a00280ea510400b2f6802a7fa80ea7f7800a6dfa69a7968c6e4bda69a79682720869c9e0eb9eca307ccde49843af1348549086c2722729752a4785521ef8211002dfea03a9fde4bd80ea7f78ce27968c6e16f802a7fa800a70c805a24e9a5e69883ae72781420898c1e0629fba41d896225c890e158821a1488fe67b243af00a85be7fa80ea7f7800a70c805a2f6893a6979a625d4a91e4b39eca53e90762439192158a7961429fba7ea896225c83ae3ed8b79338c5be00a9fea03a9fde0029c322f6893a9a1910610d9c9e7b2814a0898c1e5589fba22590321b5918232996952f6c0ea7f7802a7728ce26a084862f64ce316f802a7fa80ea7f7800a70c806a24ea8a6435907e3e481960669eca0509c9e4b197523a6a91e321a3e5002c00a4fe815b6dfa69a565400b3389dca13b800a6629b7d002cce277284ee024893a0189e5a4bd83427b2893a25e9fba002850e06e9c9d018c0e232384725b780aa7eea8329e58062467906a05680fd338cce26dfa69a79684869a69e5a31b83427b28cde4989c9e02e912a27292f5338c93a4ba90d6466a7967ee8db225e9fcd03ac02a16f8c7603a9e5a3388d1a438a33e2fa923d438cd1a2f28029346c5be00a80ea7968ce270c8c767fa8d1a7728c528cf918e7b290e248fdb7e56291e323a8995438c5be24e80b201690e241d94f9463c4d2340a311438c896464905e4dea85e7ee88da7f34d1b16f802a03a9e5a3389c3231d9fea24e806aa2990d641f8f9206681967b2814282b9c9e272904a7f38996090a6466df4ce37fa98f62f298f677283427b28c763389c9e2f390c64cc84226df9fba23a944d338c252138d8ca15444c302c845f092a6b90d0cd0231c40eb00a8c7616f9a5e698a69a6e49b7e441847203680d68388be2314a0223618e92248a66e81e920aa068a122c88bca03a402b00a9fde11783424b584f216f893a14096de70c9fbaa0c896e309a676056c222152402b11783424b59b7e7fb98f670c896e00a9eca33884e2796a90205690e22faa6a1056c15a13044e30d0845e13c8c5e10f809a74492d66df98f670c805a25b85be24e9b928789c9e22580ae08a9f4e062833a4c7907500ac34211784f2317843e00a98f670ca1d64b59b7e16f893a99a8d1a1389c9e7968ba28a9822a33388967d3848a558504f7f785be24e9b7e6a0822655888b2a0c89767f3502f310807a12080b222a918e5d34d1b40b8c821028c4633da1a667698ce84ca3590d0ddca0d09fde54a923e5884343772952a0d09eca588a8ce1178c467fb85be24e9b928789c9e22584ba440910a464907e3e49c322629fba01e8c422094343772952a0d0962ea3396210d0c5be1179dca54a8cf68698ba21038c466989b7e58884824139e5a3468c820d091e2004552b1179fee16f893a13f84de70c9eca25b8ce23e4907641b96d243e84c212ea9027279b9254a55974a69e594d4c262152445f7fb9fea11793214a6c48e7d34fe71c09fa93e4c06a53e4c73136a4e5117dfea7fb85be24e845e63d8c5270c8c726dfa802a669eca051962e796926a442907e0658192019806e0889d127eea6ca99188ea2e69f4a04d4c7363d9c327fb85be24e805a3f984361349e5a2fa9621117dfea7fb85be24e9dca1179b7e31c9c3201a8f923f9deca051819641b90fa12e827a7279b92a404f9377285be7fb9fea1179b7e31c9c3201a893a58b8cda727814206590765b4a8cea294cdb09680ba058a6f24d48d1a946812e04da3d2851a6c531cccdaa159eca3e49e5a31c8fe6727a8ce4984fe702e826a3d14f935608f473679fcd117ddca30d845e70c8f923d19e593e4c05e16f893a120a672435907e4a64f47772805e6e48fe5117cc367fb8f467b28f92796a90202c848231c98661174f936e49c9e3e484b93d1c4da3d19621488c0ba488558b23d912d560c0c209a556301681429fca40e062552b7f78c2a48fa66101dcf268cfa1d640a843e5b788961658e9e38d809a7ee9ff201d9d11544c05e9b392e9539c26e13f81c1510d3fa)) (q (ReplayFast.packedGroup 6 0x58c8c6a10188120288e7a5688ef693784262ee8dd63e297fa85090e682c88ea5fc82760ec84315fcc40682993829f75633286826244b85f9568cb122c686d53e2cb4e3e2549715491820ab8fb65ec8f4600d899651a8a1a098a42e15184d244b9a12427546b2d3a3f1460c2ae5ec8fb639e969a3d18036460855209c826251a8ff244a82823f9812231484d242785fa4398b1a8b1820e9b2834e63f84c212294963499e5151ad42690890922c38ef5460c2ae3ed969a3d1803644a893e40ca422460909e69c844e89d9e490abcf4600d8f7a319a6ca5688e3638c8bda40c8442021834e5fc828258c83ae13082ae51a57f355484c2506563396f9481568cf467229806154826215190ea1349a114b7c34e10c516731da0ad3fcd53e3fd95713d1c552726983609c99b1375cb5291544170969835055c30a0f140eb3198ee901fd35e1249ace0e19ae500dc0360d0807e7fa9fee03a826e3d140eb136854901fc0360d0807e09b97f901fc03613680ea68881c201f969e2e899c101fc03682d807e05584da568983503ac036136854500dc03609b826603a9fea7969fce6df84161508dd64b79dc9105de5a7b28252727850e00282820999b7e1059dca13b96d5105c48258a40eb00d80ea09ac54204840eb00d826609b854613b97f2726403700d80ea15284ee3fc40eb002855613ba8ce6fc40371549cc200d970692b4037730854a15491662ee807e13b99325aa9b3e66c8e7a23d826a04d80ea28980366da98aa35e8415459c4ee737965645992c658c516745997fa23d9b6a09a5cdf64c916617ea8b9459e0224599981730c54a13b992a1545c9b6fc94e9722e6de7368fb571be8ba2015c1f5cb82825455bf30a096696f5c0d68385bbf6da88da94e8b462d8899e34e5b6b289a2aa28a45e323d85e15a7e9165a75a7369c97995a6d66a3fd96996cfd9b29b198356cce1064415b173bd8b1a04d5afb9a6831a6965adb9328eea2c6912d478d2c660d813623d91e16a5e5be60b5a136848aa1688c3428a1582f52a8fda52b582b688982e3f69829688cfe23fb9831368cda26885a536928d9a6945a432b88c7e4db5a237f48d9a7f55a137b58dae7b0850e72558d71229b71613df4236b9f3d368cda236b9fe14e7c31a61348ef4e795aa198cc823cb98ce23ba0ee035920a19885b218798d5679d982678cc8e9a1910611c87ba3a480da3f08b6e33ea615676d5aa5aa59b36068db676f9e52662c47e7d0581b97e9f395fcd7f236d9819660cc761c58d828088cfe8ed90e5659ca2a32ea1fd5fcd7f26db575f4ff8fee500575b5d68fee5d7594b32289dd64cd2c65aa592b60d96a93edcfb65f98ff660a4fb73fe8fb5643de4a7ae85127f153674ce8ff64d958df1439ec1619c5d27f2583760da9a6787583760d8482a319d9560ddafa11f9b45606ddbe79484826dd580b7959dc21209b79601d8067f08dae7ef580736d8dba7f457fb5fe9fc63669fc15fecdaa36d9fe1558c92299b531f6cc931e6de52c74b195627cf847e76e57f7765848278757f376d848279257bf2f784715e9db6e6b3822e6b657235e99fb222c9b69595d72259557bb7ec9e461239f355e9c8a622a9b715dfd9e2787574f724848671757376f58486709572b7ef9db61279b6d5c8d722719850a71b5723148851678256cb59e9d721689cc159ec59e1739cdd595dc8a790850e7ad556355892c556ad5aa76e9afa1289d9556ad5aa125849a6dc560758f97761ad949156adf3e1279b45565dfd67af851e7245563123848676552cf08a823e6b6526311b846a2f7801a10f4fe74b395623f99e5124fc93e7f0926270a55634b3820e12492f77f4894a709454f4bd854d54ac46a11b802e65252f74bd84861249af953ee1c63bd544f6cc9b7a1479ad94c7c5126c552f776e9b721209e4d41eca3641e52cf7ec9b6a1249e454b1de4e74f849a78752632509fb548fc506048493f9cc894624f9c1d467db92320a68e7259b7602b89aa08da76117ec5fa7959e0a1479c6517ed19e17e8512726519f7b1852a71b512b5e997cd438ce368cc506b31da109413d09241286d53f9c94a6fa4fdf31d8c863bd4fb73fb97e93a6cc5242344c313098fd35bcbbea584d1b60483c5338c02e1334c2749586752f6d0322e88f7a3e0a70a8fc419b2e8a591064c092028899d001c1920018199268e86a56b498b2b38b663ef497f01680fd209cabe2b08c9a93545bf3f7953d130c3ae0ce820d0ebdd0a6ef894a740424b736a6dd083dace6dd894a6da40eb04b81362c8a8e101dda5668c8a4a643406322ba32d00ac8962174013088820d002c02a0028cea00492d613c8c5e6df8d4e01d9fde018849210f9e5a006a691018c02a002801213c8c5e33a8d4e01d9fde4b59b7e16f893a1409c3225b805a0189e5a02c80ea25d9fce09088b2062a40e03f40eb16f893a00a800a00484f24b59b7e3178cea35380767f7850270c896e7eea832309823e99d407731d8075004c02a2f29dca) (ReplayFast.packedGroup 6 0x89975e3a0a2f241e82ea4df9f3e0ce9d05109c00e018923e2338c8e9a1910611c80da03584e29b080369a68f7a9b2807e4e58dae4d740378cf8c062258426639989e68c937a0508226016894a00d44e3003806248f88ce323847203580da441a69a617985a1388c07314a0e1283c00e018923e2338c8e11c801a441843e151a9da80848cf2338da124fc0e201f48cf018923e00381c71028c823148c3a3cb98ce00680da035a7fe075a0e1018c06209b97fa003826e09981c615088ce60141c76018a0e1514063071812213b9dbe003893e323a69a11c9b761549746283893a3089fd225e849e0189fb524fc93e3684bdb1269f4124fc1c67f89ec204884ee6919a4a003840a3209b922249c961478f2e46798ce006802e03680d65d1a2aa7f0893e8388a2632f97592a8ce92a67489f2e8a52d071c00e2f68aa2323889e09b854211c8c22071489f0038c062a8889e2f68122003a69a6764c23323847267895621c54c0713b96ae308802e5ef4bdb227855209b98052a8c89e368497f8bca3d611e489f003889e25f8a0f6e491063cb99e609b9746a2ca0221c5a07a439497f22798f60039b92320840a22481221508f2e633801a00b80d60c6893e60a8d9a69497fa3a09a4e94e9b6924fe4f68c59439227c00e320a68e0039b92722889e5fe826e15448cf0039b92722889f441855209b99828db86db978843118de8a6435906641f805e60986367f3465b2ba8f6518dc142089a7f2063889624e8a29168cf0295744e336b9b71116c89628a42430909c220899c8d090c24208d9bb50abdc8e1439eb902fc0be4a0421b021a33100de0ea063400f00380360ab82190ecd8a641642af0028282588854259a423302c897d086c4e200dc0360039c327969fea002821a2fa9b7e08c82ae09c9fce0e18d9e7449fee9b282720968eea44ba95266042af2fa9b7e7d3848e7f783b270c9fcea00800a0e18246744a6ca17f9f0a8c886364fb421b0039e5a7fa8bea6df8232086a6c63a6938a7f34233003a8cd086d29a7f7420f0e19d1101fd2ce6ed82326b3400f01f82ae852800e01f820e0ab400f003821a09c82ae15099b262d98050ecc93e43f427b4388f79086c07e086a14a0ab421b003807e0ab827a021854a13483b25d6845a6018da20869a11116e6c63a697f90ecc4063de9cda7ba8c668cc98063688a2238a8d7e35e932909edb3e4b1400f01f82ae003a14a083c7b259f400f083807e0ab803611683b21688db636688ce3a69ada9b28122150a94e1ef834e96f937e08f92ce5d4800d083c2ae09a98360ab815f5aa854903ad92a152407f083807e60a8e9e5a7815e0ab87d61968272227808603a84d224f8eea368984e2a8a6ca8cc9382390821a1239d061659efe19b9ed67249fd27af8636545814a09e82aa440914a1b6493f021958a23d8a2604b92228aa40eb62198b603a489f057803601f969e083865a09c982a48f92c647888f61788b222898922690889e525892233689e9227e3ba4d489e9196d8360ec8d9a23385a2227912d168c3b236b984e6358aa1083c07e60a969e057803608385a299790fe3ae88f25ee8ef63a0984e2a8848e4bd9681168c15e01f969e08382ae0ec81221508a2a1688659233de567d1848a6de465b60a84c260ea6ca60ba28e82245a33f688cd130c34e6a543b37949b760ebc48a7d0420f60d90fe4b1407f05780363de83b224f807e9578bda51a8e4e1b58a0e2368716368407f0ec893e13482ae1508f7a319815e00d807e9f690fe38d8da26138aa25aa981e1239a123019c2501fc2ae24f96aa05782ae24f85422888bb628a887a0ec8f7a3d184d29b28c6600d845a01f8e1a38d8e32a0aa1fe659866e3b3a4e23c2892e3e08d0e2d1981e2bb820e59595165ce817e0eb82b64f4420f116865a0d390a20d3a8ba5df955208384c20eb848a50485a27854c074f6951605f973e3f8974101fc45a301981e3a69a122a88fe601f950d301c34e30190a396f83860eb9499301d396545823e4c7493f0ec8f7aa65860238d8c6661f99de463a31224f8da1116dbea702848a6b343b3048a95a0ab8122057854228a992a23d99310b4c9ea289415f00d83b25a791825fe980644b845a057899623a82d2122a9867ce42d30038db66dd415f04882ae0ec854246097fa6018c763608c066608716101982a057903290880a298b8d16390982e8a382d1116de5236d9e490b4e5be60e82d23f691b2428415f04882ae0ec854246084d25fe980631d8d821c5912e21e99829b0a022101982a3db80869f6a4c23458ba602e8c060b2805205793c6824a7de6a7845a829549731d9b95460d9b25a74f4740c8e4e9084d0b5cd9be924fcbf240a43b33de82ae00d83b25aa99b2319a6ca5fe8d0a38d90329f6893e0d3a5be2f69499342d08e60143b33de80360ec96de319a6ca265893e621834e96f94990ecc03648f97fa3428716842958e65242af00d8f460ab97b23ed8e7a460855252596de13495a23bd909e)))) (q (q (q (ReplayFast.packedGroup 6 0x25982ae3a6cd524cb49672c6896623e8e32457424300d81360038cea308854634f8d3a35f8d4613c84de15382420abd4ea36482820ab962934ec5fa361a30684c8d39198ce8e17e800e308854634f803633a8c768688d866838b4a198881b20692ed3a3c00e308854613c827200d8daa38ac54e7264dab33a8c76580a1a1368c2823fc4d5336e9ed67074d3b6e09a69342c7ca10c4ce34fc8ffa4ff4cdb52386a65e64c735f98c3b0a0956d308e25204d42af0ab9e49275ccea31da1a236189d63db496739ea019178e13265e42d37ef9b6e22b9fad090ccea2c69272a488c8a2598ee6386932904dc00e336824204d825a09a9c9a15184f2153413700d800e33a82423608c861c58886a478cda31c855215282d22ab813615396a904dc1369308b1a02288f9090c00e00d8cea09085e2150871636088864ac9265178c00e00d8cea31c8cda09082d264c85490b4cc5e13c8c3a35342433368c7200397b23088242726854e09c932e15184de36e9ed60b44243726855617884fe13c8241336c00e655803531cc00e00d91d660aa6de6678cea31c85421c58d8222192662848922277a61209699425b7854d31ce6de667854a13c9931090c24208a8d09206c2824ce48170ed938d17ec816206965102eccf602e403700380361378121178d3f23fa9405130c2825f5446323a808a3328462986942102ecf0e51f403700d800e4b580ba003803617e85e2003803631784f210f809a13045e302e803600385e2308e2ee13ca5dd259ce764ca45e300380361408c2202e84f25b789661528262178496713ca1d638d8966499a33e2c68f6e2b8a65930ee2ee9774c230038036301c4f21514bcb0a08fea55d49672e8998e3f545fb13c8c5e2ee898a90ca42e2d38b7615740bb0038036317840613c92d625980ba09899d617e843e977801a007809a5d58c063f187be0878bca33c89223544c0796f882795294a517ec96602e826200da6de3eda0c63a3857a40a84e664340bb003803625992d613c8c5e101889217e85025b7975a02e921683188262b8a5d6241827634ba8222874bcb2769c3a221a4d5259c00e00d84f2152463792c9761178c5fa71b44e736e8daa7f541cb34e84e62d28b6e07244e73548cf234e415f315a86d00dc63609a8636057803609a863502ecc4683c92162fc9cda35340374b1896660d84e618d800e201803636a981900dc03623d85e202e8136946903686449677959dc211f9f45139d2c625986360038cce83c8bf22f2982a869a812850992a2d38b6e9b184e52f2c96673698369b19216643889e36a824670b4a0f52b83e255d49835018fda50049676b4800d23bc982539489f95193fd18dc636154857a098825a643889e72648cf34fa2b5227cdaa602466384ca3b118dc5fa15ed0ea427a4320b4d72e3fa9761090d74e7194037311a90a43f88f625982d1003c00e15e8436003857a07180367729fea7fb86620909322003857a00d9fea6989a5e6e4962e6339c9e6df84e22f8806231c854218d9c31198c0367fb800e00282827fa824258a8d963599fde59da10663341e70f281e515ec57a00d9fea6989a5e00386627fba69a6df84267f786da63280364fe46db6979a621099fde9a69b7e002828215184ee70c8386744a6ca7d38eea1288ea659b46636989a5e36584267f7457b15e98ca090c0367728242003457b00d800a0a0966a00d800a0a096d6141857a2f29fed15ec0367fa800e3658d9e7f79fce56092e1109cc520cec4e263342437d384961269b7e58b9fdd066c2425e940370038036071800e00d819a6919a4a0ce8426150952a0188da2138cc823cb80da6f544270669a46692800e3688c823cb98ce03680d6841a0e293d97b10cec19a6919a4a003803610d854a15484da3688c826e4962e3cb98ce03680d60c6a0e25fea4f63129bbe6da88ee2b0a1d909ee1526ac419b003803606681c73239b32842419b368819a003840a3209b9258b8f2e633889200680da035a106071854272297b23a08f7a93da52e2278e323b7a1e22d08b4694e8eb5071c00e00d98ce3cba1060359b9206684da10d8d9a69497fa6939bbe6da8e82198419b003803654a986215140632f78be2338847100dc00e018923e00d81c628388ce9a6a6864419b76109854215e800e3238472035803a00691067f49a46692840a3de827a9b28c668cca7429b79d0a0669f4235e8e923ab84a20ce920a60194462c78a1d109c00e233855200da69a6dd8a0e0719fd261384a25aa41c700d9a46692800e018923e320902a8cf8b1a07191063cb8e8203592090bac4a27d04037003806248f88ce323a686441847203680d628384e29b080360ba8542109857b3ed97b28bc86d9109ca0e0ba8542018923e00388ce323a686441847203680d6138a6c200d803a006840a3de827a319a3329b7a316066857a92aa5e23e098062d18a1ea1084310bac06248f800e2338c8e9a1910611c80da03584e29b0803600c801a1098dae7099c92) (ReplayFast.packedGroup 6 0x79d7665db41cb0cb85661a7979d071d66e054958506eccae46f8865066db567de9c0e7a89da248a9e2d059cd6a6084137273973103de1960fa40eb46ea15e25340bb4938dcd01fc5664c340631e594b1003c8b261d92e9002c0360029fee0039fde018803a36983f67f3400b00d800e7f7806200e9b7e00282829a19e5a1249669003c0360189b92796803a6df800a0a0800e15184f2772848259a406300e854600d9b7e0189fce02e9fde22c9c9e03a80ae00384f27729a824ba987201f40bb00d80ba7fb9b7e00e854600d800e13f816670c40bb00d80626df9c9e03a803a002828215193f231d800e868999e33a8c4617e8036727800a0a09a6269784de7b299820ce8d8639e9e5a683a07a33b850e4c68415018c0366df9c9e6989a5e00381367f780ba7fb80f679680627b2851e00d800a00e82825b5803a00d800a0a0800e13c9a8258a40bb00d81367f7803a002828202e9e5a1b69a8259a413700d9b7e72780ea04d9fee00388ee70c803a15181670038c4600d9a6269784de13c9eca0ce90f6772413700e803600282820038daa15593ba13c92e103ac036066800d02ec036727803a002828200388ee70c896e059850e7b284de5b5403b03a8036003803a6e4826a6a098c900ec0366df800e727819a00d800e6979a6203a80627b2803a00d9b7e51080ea00d9a62697800e3118339018ccf613780625ac8d4e2e880b900ec036727803a7fb851e58885424ed403b03a840a00d800e33a8c8e07181ca090813636184724419eca1529faa00e84f2145a3ea4ed8c466a0419b08d82267f388ee70c40eb00d9e5a03a819a7f740f712480b200d991e03d90ee7f3906608d88b201f419b00d9b7e12498c9059c0366df822612480b2003856243790ee225a832421897607b89a628740eb00d9b7e796800a0038c4603aa66a7b281667fba9020799fce0668036003825214084fe06e81c2772809624e902e7ee41e700d800e99a9eca311800a23b819b70c922a77284f210f809a08341670038c46624995503ac00e31180367969b7e72780ea7fb81667f38bea26a823614a80b200d800e9a890ee419908601f81ee22a814a25b9fba7b28e1670c416700d8bea03dc036003800a23b9c32016822625b852a02ca6a243b906642181e603d40eb0038c46868812a81e921e15084f203a412b31d844901fc036003a85e03f9c320178502772403701f82ae096855200d807e0ab825a9a38c96696a69a04a81661ed82122768b728624167085a44e05989d904ac03601f82ae096819a6be982a003854a35191d60339a5a04aa68e4b59b922888a2a23c82d24d8412b0c883123e581290b4da3e651849a67e42af0ab82d200d807e6e4a68615482621399c990abc2ae0b4803601f9b929a195be0c685790abc2d201f80366e4a6860ab855e00d807e5b98c92325a68656f82d20039b92033a2f23bd8eea56a8f563daa0ba97f82628548542087a29a49942d300d807e0038c0609ad6e62fc8c5e13c8d4e13ca5de49896e6317843e00785025b780ce1529266650a7e6087424b5c882d1072ccea465407f092855201f80366189a59066e68e32480c23cb897e6c5407f092800e066807e0728892066824a00d800e154854a13f84de13c84e290b826a67644e318d898224f944d072c19a092800e072807f01f975d072c036323847200e91060038cea092840a1128552360815e8fa419b066824a00d800e072807f6b4807d072cce2227a1faa67419b066824a154419b092800e6b4800e092803607284e215284f206695aa4f044e3003803609281ca102854a3518d3e34ca1fea0a881253e41cb1028c823118f2e6338cca006803a036a4ba9b98b1a138995634b8d320728eb515ed5aa5a7455f56a91d5139c4e65ca441784c9b8109ac40a3208c4638e8cc9092c24a00d800e09a855e151857a0ab84de13c84163ed969a90b889210285eea6a815e126a1e2565455f2628bba150831a4e782ae11b8b4e2dd8bde157426b092889200d800e09aa6de5ec9c9a057854615e84de13c8d3217b84e2565849a105c41677044e31028c823328b1a1784417717851e75842af2a8a0c5092c036323800e1128472090824a2849561092c00e00d854613ca69a33a824a5a68d4a56a424b003803615184f2323847200e91069b0a69a1028d3e8198a3e13895aa72642433238cea3609106112854287e99e22848d5504dcc8e497910500dc036308855100dc03630881365a6800e15184de13c854e09c825a3a6403730881365a6800e00d8cea31d8d4a868a4c613c844a105a07904dcc22154800e3088c0604d824a726854e09682724cb85461378d5104dcc22003854613c82420968e2a09682620038c2204d854634f8d463c0803633a8c7686889d63618b1a0ab80269d2a62296d42af2048036003a1a22c68c7604d8cea84ca2c5090c00e308854613c84de3a386620908e9a4c142431988e8e0038c2204d854634f8d4613c84de00d8cea34e8c8a35f8242)) (q (ReplayFast.packedGroup 6 0x76a5fe076a5ee08581da1d684e20be453714d879e1e895c114de6f658444e317d855e1eba58220181ce3f4876212fc79e35987b50bed14a3fc421708581da4519009085c75a08584be1eba6a9085c2161d681da1ec8f1a2018fd212fa912960a1ce961a16612b81ce0be855a357a54e138855e1138536445913a4508e6e1a88f69138d3fe4f6a1624df44bf07685f5085c75a076821640488061eb8e0d085cf1a17da586156951654b8eb655b844e3d941db07696a9077dc6a448a8fd076c75a08581da74c866a3a887aa2018ea616141db07685ea3f541db1d682163f581da85289820f3a1f23f69611076c2163f58f96661866e852a1f217b81de58495c24eb92aa359879e07641df2e58bb20d983021cd8efe39ca20a1e892b64ae92be4b083ce85784e244ea25e49490be4f683aa359844e07881de14c865212b8ce615684be1c4910a1ff880e349980e8d08f39076c44e4afa25e49481da14f95b257f81ce57ea07a57c8cae8554f978528fe63fe8fea1cea5ea3e54fd73f59571467cb220868eea3bba80268b4cdb336a92d3f5c21687ca14a55d93965338fd654581d23598a324afa25e9f8895d438d5c63334a231ca8a211d5c6ba9bf42171d690e228d8b1608587aa38ea6a90fadc821489e2d085d6aa87c8756582a1f20fa87564388b1628d8215184c21a1844217085901257486a2689a69678f844e57047575aa89d20fa875660a83ce47947570faa1f238343eb438a1f21d687b23c6919e9c98eb25aa83ea1d5a1f246f95d275295c146fc7b247591bd0fac3ea6388cce0b382da4b651bf1ec91bd438c75a43887aa2019012611a74e62291e39a6a692668834d438e1f2478960a478a1f25aa9216085866e2be90e2584521719b87b23c6a7265838dfa57495c232a86a21139e2e8d39e39478c9d287c91e1479d4064fb93da50086a22bc51e31d696aa478982a19b8e0e2be9012201a8ba0f394060da93ed478c7b23c6a72646f91d70f393ee46c93d946fc95e54591b31a8844e1e69e21467c75a1ec8f1a0115197a1ea6b681e51832afa759274c9d255b4ff33fc94e9457cb0a55b514b55c8fda55d51471ef85f53fcd57655c952e5458ff250651430f894a543fd4a60f8956d43dd4b611394b143ac9de278888684250e3574836a57050df54b95161e78a0d428e15217d509b1d6a12e9678f7940dd3da4eb93ee17c93e540bd9a20d4502b880a3e13fae1f23fa873a591970e5da8fda3fc4fe73f98ffb00d84513fce4021e791429094e0f38394e92bcc3022bca2093fad4aa1ce946d3f9d8321ce97913f5c7a61e89505383ce0e55b4fc71ce84511d5c75655b4f974f9873a5004e0f533951655c8e0e55d913a4aea23d011c04600b801e00f8e993dac44e1924f6754b941a32a940d383d52e533a3ca54545f717d87eb38387ea506495f257952d20ac82a5c245f717d94cd3b9d56e3f895753add56e3fb95713abd60a3f89611085c2163fb8fe25874ea728d8b1638e85421b883121d6901291b8bea3a08b5a045a8f53a8d8a26234e8f590964a32b97792face822fa46230b78b16390862a3a386210faccce6248bde0fa4e9b3aca3450fad89283b83e93a3c5fea5c4e3b2ee83126228e9248249d720ca1ae2758a1a387934d38ac6a2113a99e78f4e179f7a9363de473f2c8900e1ea8e820c4a2f21cf867a3208f2ea058cc9354c2d6354834d36ac3fa48c4d53021808218a4cd33348cce7e087fe7d44d4f81e96f5159c7aa159476f2c8876d086e6ca086834d309ccaa1a89f811dbc76e5bb467f21ea19619f404f00f802201382923098d3b2248471230c0ee23047b71ed92a934bc2de3909dae956909218a4cef0c299022c887ce69d86d9338c412101861d336ced24794c970f0a98a7ff4c930e39c51308ce7e8d94c0728d90992fac4e619e4b832859a6d27cc38e6fb45772e085750b4c9f20b44b878348cd92cfcaf68b045fb17ea4952a8c28296541cb1b081c9079d4660794a93088a7ed2a2c5c259e4a230fe8451275cb1a451421319b8211263c3fa2a4498b0fe92a1189c3fa18946230fe862118ac3fa18a461f0fe861d186c3fa186477b0fe877925fc3fa66541d70fe81d525bc40e4f549672b398d124fcbde263476f403876d23cc3fa65448ef020989922ad7ca633489339f94a1034cad6034483f13c96910abc2820ab436b1e78369208c54287447b7898a7e100dcfd200d47972488a129dca57206b476328394051d5c9d258246db0c2a6411b4d2f20a09341198d79a18dc28254b45ef25795d115ed4d60a095ed159c31285d45635798282533455fa329461155c6ce8a2454b104840e5eb45031f197a9139ca362c492090fec3fa0a0876254043fb1d583f9138ca2e2e18b3d10fc6d254f44172c38a890facb0e20f43e739b83e50c6cbde4a342d32088af621b8ea10abd42e1a4869a53b426b1219b29090ce82a2f423757a828253442175858fda58642135788282532420f576828252f41ef06b8995) (ReplayFast.packedGroup 6 0x85496cd175d6fa17596fe54086a222796c639b95a60a096d61ef873a048a1f2960a166515958e0a9a31e5eb927a15691323cc489f5bf888f048882b3f196c5175c6a254082825b581225be96c656983e6a0f866e2888b9e87c85d51a8d6fa1e996ce1a8945654082825b5882a208c3e220893cd20ad3de1a8c7a65b395020a096d61a896fe5a197025888122209c55e5ad46a3209866e07595020a096d687c8b1628d87a658886a2569882a1ec96225ada69646c482b0a096d687c95a604897022bc96b5209d5020a096d6048a1f25698afa588882a5ad47a754082825b5a3c656983ca61194551dacd2628a8d56710466f19b828253f466f19b96d51d2c6e227d84c255746e35f3828255446772849ab1195d7721ae9669184ce920c48bba2c58a3672f45472e7a721119d3020a092e50b3c40e94241d318485461d282ce28d8b160c4a7562d686e218484661e98b5e2fe8bf62f78a862e786761959c4ea5e9a269b09ac2074855265c812661093bd119ce962fe831219e8466151876a3a6461328d8b160c482ce9d58b5e2d68e962f7874a2a1804a11087aa1d7871e19ea67e18447a70b38e962c58e3260045eb6eb84827a042cf17a82ce15447733698d9e77a9e761209ba119dc76a25b99dd17ac2ce3a58bf61d283122c58a861dc867691b85ea91f47730b38b163a5a8f519de8b691f42cf0c48b1628d8e962fd8a862e781d20b3804a91ba236096877219da8b619e47738438613588959a40f42cf88d880e2e78b1628d82ce1dc86125c647733a596ba322a0c5184c6123518545184c2ce184a6de333880e2c58a360c493622a18a1e364a02e6ab8e8d0b3c2ce2038b9e3a58bde1d283122c58a3615188261e981b249f82728dba97a2bb8c8a1dc47a71d28bde209880e2a18b9e0748e962ff8bfa0c48b1628d885ea5fa64a3d3a97a1e98aee141888e6e748272e78f5a351885ea5f480f1d78f71201c1a224a91591ffd9726a9849e61e47eb19e86e619d47af58a828253647a72c58a360c4936224d8e962ff8bfa9d58aee2de929e223816a88e4773a1da74e40847634dc90b655e9b011d2cb9e0c49ded1cfc6aa1ac94ed1c4d50a55187a652e461338c990917ae8f219d45c706c8b9a27545432e6a97d012c54201245af03c88bd155ca0232b99c9138ce4259c41db0d9a781045cefe9098f9a359971d012c1da01281163f487725c1421b3038a8a171859a72e404b076855601287720458fd238d8ce21ff8ea238585f5012c5f615587fe3a881163f481da1dc98fa1cf84e216b804a17aa8ba04581da1dc80360f3838a1c495ca08695d117ac66e50193e64f693ee0ad821b15581da38681163f496aa086844e1a183d6a6ba05673445af07685561ff8ea263e873e13881161dc80363c987d61d2916a45b811653393961df85563a781da3c987d65aa95222578ffe4a9951639c876116adb3a16a9af5155c11615587fe22785ae87c83e220945af045889e0f38ead155c11607696863b9453b2e7a71514dcb662d6a5368c5404b385932601285ad138cb223c3900e1dc8eb2426a93238b84ca137a1c617899c25f68ef6a74830699543eb8c5a5b1074cb16184411704581da07487724039705074c5f60768772045900e20196aa074986aa2e83d687c92fe4be95d2385844e38d821a7969e3e75585c257243d78f5846d0dacb0a1554117045836a0f590fd045c11685481da1dc836a04583d60fa96aa39a8caa17a8b0a1b38ec249d9112a0f8f0e1eba5820dc81ce1c783e212b95164a990de14e43eb0f581da045a83e28383690f5e1f2045c1d258285f607481da1dc83d657094ce1388f8e3a88e6a3c398461ea804657296aa1cb86ba32a866e88d8b160b382da91b811685ca6f233383ea33443d713881d25748e6a3e395c214da4fe4ae920644e83d5138c1d2076960a1dc961287e90065aa9cda30995d1045c11691b43d726e96a90dac1d20da93ae854a1f24fb937e5aa93fe13893d90dad40607481daa0fa1fa40193b25aa93a638a93a1074c3d607687fe0da87ea1dc900e201a8ba5aa986a07484be0f3952d1fac3ce55d43d7076836a4b487fe0e8900e5018ea25aa986a1fa903638da39a37ba89a8a3a9d29f2436b27481da5aa836a1ff83ce32a83a254595761e9921a0f591f627b89fe281941a553955e55491963518922456436b0da81da1dc87fe3c396aa4e593da5018d661e98e6a32a8f9e0f292b64ae92be4dfa08648192526118dc24f98d128a5a0ce19b8df2890436b1ff836a0f3895e545957607484be5aa436b1ff96aa4f689d225786a20da94051ffd68607647eb2c887e91edcd26281879e3598e722564763074a26a44fa7e11d6de3e6ca8496755475750d9f7d1cdc7565e286865ed471b828926e014871a1638ca11c4c736584466b5fd9b45194cb1a30845ef39f8b1a91845eb518855e51e458711f9b0d085ddf67e084966eb41db08581da428455f1a8836b11392aa1e7836aa5792b9138cb0a0da4217))) (q (q (ReplayFast.packedGroup 5 0x2bd8df207396da9168ef1081d5020f985664c481221a88a22045845207095a6204a64602283ca5158b2208199ea04982ca58896de5b6a452218a3aa06b8cae4a58bde7cf9bda100847e793420754081c2a71403b403a89a1dba64600e41c304886a254081161ec8451045d5020f982825b585f25b18116390a4ee5b387a687483e654082825b587a62ef85664c481221a88a22045876e5bf83725c085f25b18e4293b96ce2c488124f381c23bc8e7639f99065b8817e1ed96b5070c3e654082825b585664c481221a88a22045876e08181c23558769081c3e617c96c60458e4254082825b585664c481221a88a221db96fe1ea8ed21fc87a62ef837293b96ce5c08efe18894562c48a3620482e220c99065b68c7631f84aa35b82065ba476b4f383e654082825b585664c481221a88a22045876e5bf96e21d9817e2819c4223687691ead5020a096d61e985f24e696c51e9c5f25b183e61cb81151dbc8124039bfe4f841171a8970217c96c61e996ce54082825b587aa87c95a61e8866e2e29312159881e20483e604883ce0e293ce1db97565bf96b604592b64b0a08642fa2de0768af607381e25b68d4e5ba47ab1e996ce54082825b5945620893dd17cc6a25c095020f982825b5859617c45670f995020a096d685285651a8d5020a096d685283e5159c3e654082825b5970215985f31a8986a0f995020a096d640396c65b3a5f204895a658885f25ad45670f995020a096d64c493161ee95a64f783ce0b28b224f399ea5d580521ea85665b347ab54082825b587aa5c093120f993160f393ce1db96fe3bf975619b8a2e04887a288292c242f81da07396b607896ea35396da2bd8a522eb96e221aa7751eed5021ecc2825b5a1f254082825b5a3c654082825b594560f88f2a4f347ab0f995020a096d62c4a64a1a88622390945604e8b524f783e286299ce4f3472f18893dd1a8d6fe2239501175ccae9e843e754081221a8872e5bf882a1a88f1a54085d60a096d604896fa5b183ca51587aa19b83e65b387ba62291e226d47ab175872e54086a20f294560a096d628d8b161ea8e3a5b347ab5bf96c61ce82825b596c65be87b21a396b61e69f325ad879a5b196fa1a38122200472f54082825b596865be81225c0872e5b38826588472f5be970239a86a25b1812254087aa19b872e58847ab54082825b586a25b187aa5be85d62e787be51583122c581d20d796221ae8caa1f88b2a0f3a9911efd5020f285d717595a6) (ReplayFast.packedGroup 1 0x1a88a22045845200e96fe07095a60d997023bf8b96207a9c61e8a16a4f792b64b08b220d39a2e42ba08685790be0a8839e8b7a1220768176)) (ReplayFast.packedGroup 0 0xec20619b95020a096d60f985664c48122))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(1,18427027660813),(2,34409091132),(3,969914640068673539076),(4,10876906703889),(5,55390856),(10,15695472822345),(13,49349180),(14,55662647),(17,17205419924107),(18,98989),(19,312564098656312564112327779974),(24,5567866904271900),(29,4402950633113561660),(31,8738942885098041),(46,28879388463184),(47,8670640303837831),(52,8811238056861839),(58,3848456387856627435580),(61,1163670469095689225314948),(64,7435607276065412),(65,32132927631),(69,88125),(74,32140284622),(77,17482446331456),(83,10525352085689348),(85,13078081647246),(86,8425381299332267),(87,34425133797),(89,2310105756887440921),(92,15209858668683),(100,8318657665518213),(102,1126066113535167067902008),(107,3699788614818142854),(110,2309718798323962393),(112,88223),(113,4474337106965069864),(114,8738942860153369),(116,17417087839897),(117,114357),(118,10066998415079950),(119,2784865128565774),(121,8738942892453945),(123,1116400651202086797124230),(129,55662729),(131,13769706606622),(132,28495620126),(133,4619860081033400361),(134,6626916070095413),(140,4758337235311401481),(141,17343119423518),(142,20081804331524),(144,17135758298265),(146,4186672297880359484),(154,2364178425472197347848),(158,50425488),(159,8318039591262733),(160,33309),(171,33333740089),(175,20438913609),(179,8530454177733291),(180,2328122287317621321),(186,4258020146002547209),(190,17488617746460),(198,17075374237876),(201,17554386543783),(205,3838263435479565),(206,16042298025127),(208,62740109),(214,8777701751861908),(218,13238136269722137),(229,6777925768231027255),(235,4258020139957767689),(236,9329083434669060),(244,2861427364484499398169),(245,17625654054553),(249,127148),(250,620167014570237914933975714),(254,96949),(261,16796193466501),(263,16315023723145),(265,16041489551013),(270,4403831274281687125),(271,13215378764316),(273,16040147130565),(276,17478939867165),(277,14592735259277),(278,28105056329),(279,4758655063023684612),(280,2153160792698059561097),(281,50415144),(303,4512334395232782),(304,27699223581),(312,17139791923381),(313,8777843493654166),(320,66940597),(329,1182883851849729863735),(333,2338042953005917619350),(334,1211263484088310786251426),(336,16796194539673),(337,8918856799451309),(338,66930335),(339,4185966545633048617),(341,2995972835916313),(343,4512343255703081),(344,50412574),(349,2093335253710311944),(350,17480558378014),(353,2364142396668735933960),(360,9024756732229805),(362,3212342525761186312),(363,3027142627265470812697),(367,17488620356124),(369,2300463930694335546513),(373,4509038276268575),(376,1211263826574161500800162),(377,9023988857634869),(378,2365368431857845162533),(379,34425130697),(381,41496720),(382,3754289208930147460),(386,31320001173),(388,34281451161),(390,24340154516),(391,32796664996),(393,16791892478100),(394,32796657812),(396,17626208512671),(397,47743542),(398,2365785690349556040866),(401,4510297601528113796),(404,8776812700734102),(405,13218330476601),(406,16996028190855),(408,50424886),(410,3392558813812912169),(412,1995748864086720455825),(413,14390207545502),(415,1996002651850024493704),(418,25803420191),(421,24467505721),(424,130732),(436,100032),(438,7613181493591705),(440,53575756),(452,8950045873307164),(454,557184369344361138303339652),(459,17139785619614),(461,17066905072169),(463,17051169352220),(466,27702427729),(468,29703875726),(469,4403687436355399721),(470,4617537912475505190),(472,4186670233074835497),(473,33876433005),(476,2180900993045970592297),(477,8918438029636229),(478,33873296044),(485,2180686265648409027729),(491,50355240),(506,16930406485142),(508,33081648821),(511,4619864139242733609),(513,8917891906085515),(514,63823566),(515,129725),(517,6766002680963214),(518,98467),(523,24199113355),(527,14111697357467),(529,25811517494),(537,22550610727449),(548,4548405236285401255),(550,14044575881792),(554,61165209),(558,11548798918101000),(560,5911824443227787793),(563,2365785831087974996642),(571,4439366594592057993),(572,4584466532908219546),(591,1196994908828661816312965),(601,1178151542236581403903130),(607,49629833),(610,34273585818),(611,17419644021429),(616,1159160474498136983020172),(622,3473576861318355115561),(625,2272956331818946997391),(627,14182015360576),(636,3428585951632575517),(648,34140913693),(654,33876400668),(671,7507624618439313),(675,9019453372170293),(676,50409489),(680,24444698143),(716,2995182450250107400),(719,11547632299446854),(736,8775160611021448),(737,13218607067705),(739,4259152931316128401),(754,66650689),(756,17344738941504),(758,4258020146002547237),(762,8776193012231830),(769,17208511928986),(770,62758051),(775,3842111726177807),(777,9023159384960553),(782,65073217),(796,65110136),(804,4620069536920009245),(805,1211271984452349668154430),(808,1144938178544641066222746),(812,34145361436),(822,1215949011126849974643849),(827,17556934835865),(834,34275950232),(837,17625662188185),(838,1792762621682010100868),(840,66690159),(843,17139790604953),(846,4548404204947984006),(852,32796652165),(860,8949358678801950),(872,33873265217),(874,33604332179),(885,16245767616140),(893,17480564637215),(897,7473132549999168),(901,1211263826923525940528281),(930,8918785924618905),(934,2309344500497749970052),(942,28105085065),(945,2309813013807095421572),(961,17626206939836),(976,25817546791),(977,17418964535973),(983,1211263844656031242458244),(986,2861373004560230797846),(987,8775229331048584),(988,66420925),(994,17280318675596),(996,9434640181114893),(1005,33887977601),(1006,17209580676266),(1010,8989090392932542),(1015,17625669029592),(1034,4620674144320191650),(1035,3898581555011457159),(1042,8318177033165452),(1043,4258730649459182220),(1050,34154074795),(1054,8777843493670038),(1063,33873265198),(1066,8776605868591748),(1080,4476242227374928534),(1082,8951151997834894),(1085,6414418910657564),(1095,4439367835578887830),(1098,17344738951756),(1099,32139219109),(1110,8917891906114700),(1111,33309341721),(1113,32139222187),(1120,52245128),(1123,32137893541),(1127,17625653529241),(1142,28635905689),(1154,8670640303853206),(1166,66709231),(1178,20493313527306),(1195,27824829073),(1201,8175715909400617),(1205,62212745),(1207,25811298440),(1210,39219120649),(1218,62229157),(1219,8738942885065256),(1233,8317625650452617),(1237,1007656318752479142023302),(1238,16383071305361),(1241,33873282689),(1243,9024343482413256),(1245,7085618310226570),(1246,22279759104525),(1249,34274895007),(1252,42810433),(1258,4367838968524921506),(1272,2365749660863051692194),(1274,17066897736249),(1289,16039743163045),(1292,6767926801885736),(1295,33206645393),(1302,4402210521105330229),(1306,17280317884556),(1308,8738942616629812),(1314,4402985264509692548),(1340,9023990740877365),(1348,1892815591559140361),(1358,17549014684826),(1365,8318657934755985),(1375,17479216168488),(1383,7473267293364367),(1384,33477200549),(1386,8175715633625129),(1389,4472890088778287),(1397,3529349401104126345783),(1409,4474338619714464297),(1421,34291970773),(1422,15970754441873),(1433,8915760660437649),(1436,17143954774724),(1442,17626477228734),(1443,33341614109),(1446,33873265192),(1448,8918858810620077),(1449,34021153453),(1458,3392981027888591413),(1469,3826349694823768708),(1501,17066629300793),(1505,31327619725),(1507,17341501178420),(1515,34272269471),(1516,34157461633),(1539,12956661827817549),(1541,4439967002313991318),(1543,32132929679),(1544,2310107888001248793),(1545,3840668213714445),(1546,34157490305),(1549,6626091433228329),(1561,2254256392050116422181),(1583,4294759441364491396),(1590,17350658477780),(1591,2180108496390533697039),(1596,66928270),(1602,17625670315673),(1603,2198916166027973785647),(1611,12389946041481),(1613,3807312189445138980),(1616,8915898636247692),(1619,28501420683),(1629,11688644665709068),(1632,17486886314126),(1633,33476143769),(1634,4258020139957767717),(1640,28501420679),(1641,55617600),(1643,8918855859934362),(1645,34287992462),(1647,23380213668425),(1649,27690285071),(1655,17411307295898),(1658,29031211655),(1664,34426683544),(1692,17343125717558),(1695,1211263826644805385549986),(1760,17626207196860),(1766,28369829518),(1799,98350),(1809,17557086395582),(1830,98344),(1848,17556942712473),(1851,16383072353937),(1855,8989089307127455),(1859,27296102578),(1905,22962927590943),(1921,33468264969),(1982,8213794818171529),(2050,17276559788172),(2090,4566241923537394321),(2125,34426666638),(2179,66940575),(2197,39919681),(2203,17626465654431),(2229,12956659806671401),(2230,14252498304657),(2264,25543123593),(2275,2365785827644601825318),(2283,156188888829271911566009929370756)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8a3151fbc2e286647570b8a1311cdc2e289246ff0b8924119dc2e2880466b0b88f11199c2e282844cf0b8a0650cfc2e230540530b880510cac33e7d0423716188aa085c21608d849a1279b6508de2ba76c420f2c89a2e0d3835e9f7830651241ef0999345071c2e207b413b3eca021045c13a203811504ec77a045c59616c8642815819a027804a045830a0bb8ac6a73813a2e6a37d045c11600e41372b98ac68d4411706686420819ab204d804a027808216585b28158bf62f98aea2b98ac604590268df8ef23328a1a3db4117066864200682066ac8ac616585b28158bf611e813602780822f98aea2b9a0aa08390023bc87d248e8cca3db8a16098875604581c655f83a615e8d72273866279895b9083c19a190801a0ca82066ac859616ca0562fd847a0b681363f4804a027808283c8735071dc5a72185de71e413704d8aea2b18eee08186420668082006859608381c622381e60c284cd071c20e04d8aea2b18eee0818642066808216585b28158f1e8f986661619ab20029696071868a1cc8235083c1362ba8ac63bb82060128642066809e020801a16585b28158f1e2fd8f063df82ee2e8830a6ac84ce1998586083a0f295e44cf165864216ca0562fd87d211e893504dcaea2b18eee081804a190819a020859616ca0563c78bf600da6de19987ee83c9c9a1bf808f1a186ba5e7404b16585b2190819a02381221c28ade2568dea1be801a8158c0219d81360ca84ce012866a227488f2ba8ac63bb80562239f4d227c64206680822ba8ac6165901e5ec8eee00281e6223ddb21779f9519acb9e0bb44cf0489b1e0ef413716585b2190819a0238122815801e300830a04d84ce6ac4137190819a0238122007859616ca0563008136133c04a13341370c28676165864216ca0562fd819a006808e11e81221be80822ba8136223901e2274137190830a066867616585b2023a0562fd801a11e809e0208aea2b98ac63de90223bc85b216581221be86428158bf62f9923a3328f6e2858756045957e19a81361f7871104dc2820e3813670441170459f311d5c8220a086621a1966919dc2e216585b2190819a02381221c28ade2568dea8158bf6006847a1be809e020801e3c78c022f98aea1a8902a3f38fd21d5804a19d8b9e2e890020bb830a6ac8cc61cde57a08387361bf420f5a581c60a0820d19dc2e21658642066808e048801e16ca0563c78aea1be8fce1d58de601286a23008be640a870a2b7895a37a809e409895e0b6830a2e98676265495f2b18aea3bc8596190819a023812200785b28158f1e1be8fce1d58de6012895a0068bf62f9832a154a1ba332495b190819a0278ac62d2813a16582ee0c2808e048803a0128d8a16ca0562fd801a11e86fa0208f1e2f98aea2b9888e24d901e4098fce3798ef226f872e43949370b8864216585b28158c022f986a240a889f002858655f8115066c59619085b20a4819a0b947578ee81211bfc75660f45c3170986676d45c317085ca77846b75e88d265e5454350c86861aa86b651d419b190859616ca0560a4819a1bf8ac60bca9ce150a37d1bfc30e0c286fd223cfd29f78fb688798291d9c76628e804a0a08bd11bfc2e21a8864216c82921bf82066ac9b9e00e46ff0b8864216c86a20a4805204884c71318039191c896332419b0b885961a8864216c82920c380528158f1e191819a53d82e22b78ad22de8ec605b8121066c2e219085961a885b20a4830e014a0563c786462b78ad2449a1f629c8b7a3b1816e1c7a37e19083460c3830a16585b28158f1e2fd8f063f486fe22390023ec847a83c889e0a082ae06694ea1d5c66a1d585de74e84926bd489f6ac81c65f986ba32a81991bfc04a7bc46470b886a21bf926e0c38645223c5961a8864216c82928158f1e2e78ac6a73809e032888e4088f05032c2e22b78ad2032926e57d8051223c2e2190859616ca0562b18aea3bc999aa73809e2e78d8a3c78ade2b486a296b8ec60c3926e4499ab28498275045c11617285c277448835f189fa5f5482b5ec901e2a3477b0818779209d63e5dd966d1efc7be689482320894e21a19525208c6aa1a094dd204cd8e39e9025200c80264d9969200c59e17499ed1f8da2665c859e67d47bf65c85d26b147bb2c88ef11ede56a85485925eb47b31ec9c1616e9bf91ecc59e1749c011eac7aa7ab859e7a547ab17485ba7a4477b13e87791e9d7c60a0954d1e8c4ee5b7475b95a86e684e45871d687a212285851e8db661209db11dbca762e9476b75f9de21699d9d194c2e2194a1311cbc08222046d31e4a31a34146a30818819086c21a5b2466f5a98039188c2e233a8c868c58c163768f7d084cbde970420f054820e0848d7653045f32d3a589159c88a07f9a79141db2678d849675344ab0f9840308197710f9c282548439f15699dd0b8c6d2081c04a00e41c31fb8035048c50600e411776685de7d7403b04895020f986a20458452070872e54083e607095a6081803a5b383ca8db9455) (ReplayFast.packedGroup 6 0x431a661204cbbe334480716785d27c7478753c83b91d4c2066ac474f9b3a0511d0ca025f1473f2ed89c10b6c2da02946d328193f119fd5920fc966919cc8820a0880518dd5fa0fc97cd188c3f205497e5129c2821cf43f30a0862255b83f21f584a68418fd21a246239d983f216f84a70fc828255d86221f59c1e0ee828253a86aa1ca86d212946233f4a1062f245bf3a08b220c483fa2ee87c69d3867a3238bea9a3902e9a4435b0c48e8219e8b224a58bea0d699a23cb43f30fc8635129c80e55c43f30fc83ba1a087860a087d61ca957620385be55ca31a88243f30a086a29d9a6d60fc956e129862216d955d188c2821e1880e18894ea35795721f5872a3fda9de45c911270781e29f8462312982829d9a6d60fc956e20395721f58f1a1e183ba1a8a42e3f49c1ea20917244485b655781e253a85bb113a8fd16dc1262c8853f285867d129c2829d9a6d60fc956e20395721f58f1a0ee86821e1872a553853e3f486220f186ee707a88245c917645e9136472a08643c9dc655794ea32b844e129863e16d85baa689da65598c0628e46233f4828235794ea0a0954e1f583ba1caa9de32b917645fa086494980e3728dc21b889ee2018d1224881b22e3904a2658b7e559881e3828a4d14fce7a2ab8f1a90b8e7a31d8b224db43f3969a6d50f1c81291e43bb0fe84a90c7c2061eb431701784190bec74e0a08741071d23634a41a313a8092068880a07182fa3ec80923c08ce60249386180a16d0bec0920718f022e884063e0a61e188a3e5071c4f202482fa1f281c50bec0920bea135071c1fa101893695a80a209881c50bec0923ec81a220284060be809a028842e0218faa40996f294183162b1813644b8ef10c5c83e0ee42fb3ec8935068c0922848202248a2da95c8ae60be8fa63ec83c62d481a10bec20284d41a30db8dd9024c0920688a1208089228b6a5722b9888643a8d8237b8cfa1d48dd9068c716024c20602482fa0a097ee0c581a25ec8a227fb81b232443173578d6273b97d50bec2fa3579cee32c42fb55d820654f89b2024820606897b2088840624e83720be8ae60c783168b681ae1c5867271442fb5ec951634187924afa25e0be951608883a20cb83b6073820214f871655783f2094825a09890c27149bb280d905e01680b227e80f90bed53e54587925ec8c961f082f926cc2060688dea55c467313c84d2001a04a7b981bb41b8cde051a349068c09206884ea06e41a30fe81a106ecce206c81ba35d4257677871e1f0a65506ed03251a41a333881b235d8f7a2db8ba23d58e4e267a86a1b5409308184060688022026902219c825640780a202499423f489b20a0888252397ee5f197d635881ba59a46732c8867126cc9b2095954e32b94e926ccfd240781a20288092650825626c880640799423f48cb237249b32019246472a17e54f9576557954e21b89b257581ce8918661201d55e27e954d095d01e06880a235b41a340781a24088a1a2e884062ef8ce206c8b8e2018f8a2d88926275865213a8ce5068ce0e1018ba24088ce206c81a251a84ea8cc8f85068cba20fe8e363e1a30e17c946a09581a2385c9d60ed4e0f1b5901e3838ce206c8f8a2639031383ca36258991137bc1a20dba22937ac2825fa4ddb2efa4b6101805206b80a22644d9337987b50face7639f888e1338f8500ec3ea00e454715180392e3cb8e00e453b14e80390b3c2ce00e45c717180391c6c71a00e4bb32ec8039011c04600e4b5f2d780392d6cb5a00e45a316880392c2cb0a00e4d8f3a280392bccaf200e4adf2b780391ddc77600e48cf233803935de55e00e483f20f803935ce47600e4d6f5998039355db9600e4d4f90e8039351e95a00e4d43a1d803926dc9b600e49832608039133c4ce00e4d3734d803934ccd3200e44f313c803910bc42e00e44fb13e803913ac4ea00e44ef13b803913dc4f600e44ff13f803906dc1b600e44d31348039137c4de00e44db1368039132c4ca00e44d71358039069c1a600e4d3f3508039346cd3e00e419f067803906ac1aa00e4ce75a88039338cd4600e43eb8bc990a17b8c4a38683e9334c3229d54ca30fa803906cc1b200e4c8700d9f4d308cfd25eca94a3ed4c1794a8051300ca863bc4bff7d08eaa7f447ab1ea9d5a75985a67574bfb122a6a12f4c0367fa4537340833d0b8c2e214d453b0b885390fac2e20fa42cf0b882cd171c2e2171471b0b887192ecc2e247f4baf0b8a5cd2e5c2e240a4b5f0b88e992d6c2e238546db0b886d91e5c2e21e540f70b880f5178c2e21784b2b0b88d1918ec2e218e4b0b0b88ca12bec2e24d546730b8867129fc2e229f493f0b8893d2bcc2e28eb4adf0b893a9259c2e225948cf0b888cd06bc2e206b4a8b0b89a7d2a1c2e28714a530b8a4dd28bc2e28d54a0f0b8a741275c2e260449d30b893e1273c2e28e4456f0b8856d162c2e216249b70b8a6ad260c2e26e7496f0b89255257c2e23d2495b0b8926d24dc2e28c948ab0b8a09d227c2e292a488f)) (q (ReplayFast.packedGroup 6 0xa08fd29b797b2005856218c97de20697b29b78fd21558b1a17b8d323468a863bb45ef2038f79155c2825238bb21b897c61559c99178cfd23bb45772d28b6e6e084fa3dd401700597b20a0a6de3f497de38c8b9e3c3803b2038f7d005d7b20a0a6de2918b8a0f28bb21b897ee5238c0e37c8e365dc82b600e97d600597c63818a0267f91de47aa17e470857637d866239c880e00d838e25589523668b3915dc2825f18df23f4a2f23279e0615d40172ed82825dc82b621e85e20c48e82861a92a23b8015178c2822e28a4637d866233e83ce42c93f28218126297881e2e0403b0a097b29b78c0e38d97720ad83ca5238bb21b883662698a5a5f1803a37d86620c0a78d00ee6de5ec8e2e3f4881a2c885ee1788e1a16f803a13382ce1c5881533ec3a20769ab2073812628596f62e0809609d4c0f0a083ca523a6de5ec8fd22d6c81a2038b592ecd7b23f48d452cecb3a3e84b6735d8ce251a4a4b65d91a22cf42d30b48d9a8e540db03680d64f2a695200c8022924af352189f652049a32db8b4e268946920ac82a0ee48032009e5e1209b85200c49e2004a4b2929dcd0f7c3de5644a4b75084926bf48172d2a9b51e8c5fe0d3408f1ac808e59b868e59346af77d9d561249b0d128c48e1289aed10ec80a398421b0868c0d030cb223a083128379a7615c86ae09080860308af109fc27e0b1c2824e5427f08193f101dc2c60be4003000820628da4222d88b464c287a2a1a8551000c81600085fe0fe8b6a2d984d21c84003000881601d86022d98b6a0fea25901dc4ee33e92d620583fa2ec8b6628d8b463e1820610e828234a8d8201d97e25f48a4a2d98b460fe8f860a0817e09f82724fd407728d8d6e3cd80765ff4d8362e9a460e6991910ec8162ec83fa0818b662d18f8628d843a5ff956a35b8d8262e4d6f35b894a6a28f3668c4d6f6278f36631443b225843a35b8a4a2d98b4620583fa3e18bb201d843a2258d6e3cd955a0818d8309f82721544d6f6a298c64de918a000c4d20004a4b6208a4a62b4d63081a7ed34ad926631839a695481728d8a42907881633ecb6a0818ab62b288fe2b49aa210c83f60ed48172da8aca2b48ab6021a80223e820609c9a9e93088152eccb622d18bb213c899d2ecc4062908bb2a1e82062da8b662d88ad22d1a7ee10c8a1a47b83b607e8dd9336dd6e64e81b9334c6fa1874cb32fc8bde32c488727789e22218d8132ccb122304c97818934a2754ac77d0848e79447d72b48aca29087d5037cabe2b180dd324d42a0144c130f9951d300ca422eb4bfb25ba2ea0144b8f67fa39e65d4b0b40085a12b6d00290ca2ca3f78d7a1d547933048791259c2825cb48c31a88c011edc7ca1ed471301887111daca0a23046b31ac8769157cfe2157493f27e8e65009cbe6009490f01ea5c914dc40e14d45670438565104c412378833d209ceb22c248072b68965009c02624f41cb2d38fb901fc07e4fa81ca4c348031219b19072c1ca52447d703780511e4c7ee1fc457b1b186c250740630a0857a018951915ec7d61e3879215e422b08a94711eecce226547b325687211dac2821a0953114dcc7614d46af15c8619181c3123a08b2244745173a087b90dbc6b21a39799091c2821ac86ae507422b165960620941bba7981ba13d87b106ec36ea7984fa76181ba760822a3659d8908ac36e06e9d8218187aa051a9e613e9d866258db236b876a764822a24e894a6079d7a715a6da440910a41790860918a2a3ae8a1e4b282226bc89a604e80ae75d81e9091c8962379af2128a7f108ae9e60db84fa18187aa06e9d827618db21da824605198961658a2208a4247761805a01b9af275e82729a688de74d8a261238c6e2728c1e715422b051822906ee9e613e86061ea836e7619d8e62588021658516091880676281ba2e348070518cde30b820636688067649102443890e464904634a8e123c99d7a4098c4e2368ee28789d361448bfa6bca61a3364b8f0518b8e75e806e08ac18e0888c9208a9c55324c9caa3e959d2e3cc4e23690e5091c36ea7984fa761851618187aa0518176625876a09181ba063805a01b9af275e8463313846106ec36ea7984fa761860606e87a9288cc9241b4517625893a2528515201c4ba49a9c566e49d35181c4d6a7945172519d7a9e487690dbe9e6174859e2e383361359e950cdc7b2a7984fa7c9820616785d262586a20cd9b42145836e09685510dbdc760db82727c69826367847e7caa69a786436f08180826ac99aa9fb83460ed836e01480c21819e19145c222154433708f814613e9f261259332435907e0cd806a16785d2061818e24e894a2519f167c6809e849880636b8d967cb9f2a6079c761459f0e3ec8a21324d0fa9b64b8f13da9e5270c9c2174859e67c49c365b85a664e47b31ec89c116fcb220c48e82081880e16f87ea91ba68e407a3d52dfe656a0ba9251c9c6660b38725293c8ee0d8475b1d6a65528ec5e60ee41332258131270dbd21699bdd26cc6769e94883) (ReplayFast.packedGroup 6 0x29486ee9e98bba1af83fa1a880ce822834e083828a04d876e1bf82f116fc4f620380ce16f83d61c986be2c883fa46784fa08186a2033817e20a89ce19f8586049827256b89961d1472708185511afc2061c984ea1af80ce1e146bf1af80ce2c8a2c65ec472703383fa6428b221c9a05639d8eed1d1d20e1b847271af80ce1b986b613a8a391bacc226ac414f01b81466b7894a05346bf0338b22642a7de3ba8e766a483fa815860a0ee94f28b1875e05f46b75ec8fd2a5346b35e397711a3c57e01446833898e460cf463f17fa481033c20603346232ed89c506ec48279f40cf06e80ce10c44a36c1849a12841bb20380ce40790261f2a58239ea1be9fb820220283fa13587b5033c3fa1ca8fd203381ba163c30a87b8451149cfaa1d141bb203901e20380ce3f49ab2158862216f828206e97d61498d5e0fcc2825e685622598f42078879a0fc45270a0979a15883c61df89663d081e235a83f344681d906ec0ce06e8fd26ac8562188880e19f82820fe85be5e68b225fa8bba13e963a5f189663d08cae1e683f2149a69611a9a5a28d99a26a8452779d9e7a2268d9e2849e690fccfb24419e5d033c0ce54f83f253340cf203830a1639c1e203957254f83ba1ca8fd203386621a0878289f87ca1499575033cb220c2880e0fe8e8289187ea0338d3a1f0830a2ef8be9163e1ee406456f0ad968d155c3ba1ca953e707866256d9575129c3fa1a884329f1882e385441725994b10e7dab289fa7ed0d6cb2632a839d0b3c3ba129966909ec80e015c2ce08181ba0ee83fa0d6805610594f20a486e609e99a20bb82f2020a27e15a8f2e161427b06e82060d680560ee841653c82ce0fe827a414a05509ec2060d6805610585562ba827a85484328868ccd15ac20619f427b0818279155ca3606e83ba1ef820685484320c490e1105c3fa923a0ed0d6c2ce08181ba0fe86a20ee8bba3c6a106850835a3ed94f2312a0fa396a512901a4923958a7629a8b9626ca3e620286ee8a7887a15b999a26f88fd0d6c3fa0a486e66818fc10b3c20606e83ba0b385e60cdc80e3ed42cf312820606e83ba0fe880e15a8fb62a3428f1209b5d06fc28e97641bb203820606e9025034c0d20ed41bb08186ea3b48ed613a82060ee8bba0cd81be86fa74e633863e78482ce06e859e75443370818fb20cd83fa13597ae154a5820808d910cdcfb215590e631d82063b88ed613a835a40084d613d8fb21de83fa3c686a2154a7260cda1c2163880a86582e610c9a1e04980522e0841620e85620fc868e1d98f42735468f0ee953e0ad97dd0b9e19621e8a161a8872e0b9856601443373c68fb29c990021de86a20ee833e1a38cfe1c987aa2d4867ea1a83365169e121429c1d0d6c3fa2ee835a10c468f0fe859281582968238431091c24655086be505467b90f8bba1a8889e16480320a5a4a106fc80e06f465395a843118cc6b2550868e54945a701b8c32252a0f5155c206155880e40945573148c463128c4e15585a61948206203901e20383c60fe8f1a13584f62f983ba9c98552084a27e19e8306164863119ec55289f83fa3c6a72620384d613d83ba864a05618cc67e54e87aa2d495560cd9e12516850a18c972d0cdc2ce0cd86aa1a186b677e465315583fa1698206312880e5c48359169c20616987c61ba45a716982061f286e9169c67a19483fa3148c4a16999a21b982062f783ba11e863e784467b19483fa3148c4a16999a20ee86e608182ce19e46eb203901d19ec3ba31486e631289c206e859e2f7847a18f9d51194c5560818c4e3128c522f783ba28d8b16a5fa9ce2d0901e4098e7a1f286ea1f186e613d87aa7c1863e78482ce0cd9d5118fc67e3d086330a083f243d45a77bd83b9155c3fa14c82062f984d620387b6407453308184310e7cb2605495910b8c01611442cf17485a633641bf1b983c505ac16a830417f2f2953e005c2825eca6de1558e365dc8e325f782b62e28e2e3868016158881a5fb8fd205f84fa3388d321338a860dc972e35981be0c29c9a0b387c28f586790b3d72e38b881a2a18e365dc8e325f78df2198879e3d086860b391de2978e0632e8aad0b3d11244d853218f84ae0e741bf0a097ee15597b200585629b7972e38c97de37c948e90a91de44d81bd05fc2825eca6de1558e325f78df25fb8016158817e523a42a47791365cb81bf85486629009c9905fd7b29b7855638b8e1a00585622068fd22c8830a05fa2f20b8880e61f8f821f0a9d2209417f00585620c2a6de2c882825ec855638d977238c97de0ad8e2e3868bbe20697ee3f4880e61f8f0e3518d425cb86e22d18d6618c87164ab827e1b4817e0b399dea0ba65606f803e0088dae3d79bc90b3cd020b38a8660541bf156a82e995803e00881be6f19bc23b3873d18ccfd23508b4a3518f0e61f863236b86526778d0ea0b8a8aa749d21194cb4638b8e3238684ca0b38652a74a48a381a01118ccb4638c9d2ea0b8efa072a01e132865238145575eca6de3f48b5a))) (q (q (ReplayFast.packedGroup 6 0x6281c108dc0b614aa969062c05609c818a09e42330158232062823609c827b9a6a05908dc05e0159b760a8800e70a83860cc834e502423301581c379480670158206017808e72587ae13498dd017c0560239c960039c2a05082220179b761349ec208181c274280660e1818641b90fa12e9fe29a69e521439c1d070c05608184d27b0805e6dd82727f0800e70a808e7259a4a070a802062846217f9e527ed81ee7d0850e25097261b086921b1945e5c582425cf41c3015805e6dd82727f09fd23699fe29a68ac5017c0560179fd206283ae794418b0158c526919a4a0ce405f01582e9003c4ee0159dbe0999b767d0805e09b9fc20239c9602b8496117905a432a5027f9820608881c2119819e00384220c59fd27ed85960628ed64dd8229068c3a60249fa102ccc4a10440933ec8bd1023c0562f480560249dbe0989fc20969b76088808e7f4849e00380b2794a686816408f015809276f825a6dd825270a805a0989fc20889b9279480b21208206062889608c9056416903a432841a8148bc230f98b27f9862e3b5808e7d0418b0158cce3b59f427f9845e61ca50103ec056816409313480560949c2a7b0814604882627f0825a6dd9a46692809222588b27f4842644b9e527f883ae0b04093015825270a9ec205181220969b7601682627f082226919a4a08d80927ed89022508426794818a02c83b203e4093015825a6dd8252048818a02882621019fc2081809290881a214c9b2228b8749068c1fa08081f22758afa50682822bc418b0158329024c056098825208d9c2a7b08146048825a6dd805a088893a068818a41d905e09e809214c427b0159b760cba87a2c780fa02c9e5291b8469068c05620c82520988f8a375812270a8386742863e1c840930158bd208180a210182626919a4a02481a207c89d624da05a3eba0b108dc0560489fc208d9fb6413823f081867108dc05670a9fc22078942265954a0a082065f0420f015889622b885e7ed41c30158bd106ec05607041776ea81ba77c40aba418431015c20601580aa0cd41371289b0604d8b326bd41371279ba5034db5a6d3894a6b240cf6f99e262529e3102ac136081860e34282e1015c17608180ce08382060ee805602a8279015c05605d820603486a20ee82820a9856e29f948d02ac0560a880a9015c17608180ce015820fa5282e1015c20e0ac823e081805603384ea08d82cd0acc20e08183ba09ec24608fc0d2088805613580ce6d99eb213d84ea706827a76c81465449f81083c17608184d603383ba0fe872a0a084523c6a88e08397e60db9cfa08f877e3f08e8681597ad08fc3ba081817603383fa1ca8452a23828208397e60db87ca7d8420f05d80ce0fe872aa52845105dc2060b984ea09e820601580ce085867d053c9d68e040d309f82066aca7ee04d84f603383ba163a15218c9c1a01580ce08f9b6502ac34e015c4f625f80aa0339c1a08183ba0fe9be2173859e6f39c060a486f61b9880e183992e015a372712849a15a40ab02a875225f83ba033817608180aa2a387e205383fa1a8a7ee04d834a0d186da203a5c60dca1521bc8e5a9a78a7603488ed05dc0aa1d4814e0fea152083414f08180aa25f80ce0ee85e653c8d620d286a26ac86e61b640ab033822205382b20b684fa09c825a80c9cb205da04a26aa76202a80b63cb9e8505dc4fa033814e25f81766ad9aba08182da0ee8c760d6a0ee3b781363b3936e7e38556150435b0339dfe0eea04e1749f8d0b6c2b2053897e03384fa09c9dfe80f825a80c8c2a72c8da6812a69a7a184862f388810acc4d6033814e13e9ee1053c97e13580ce09682720539d6a71c9eda6098d9e7b9a69a783847e7ac414f053808a25f80ce09c825a08182b224e894698b9de680b9a9a72a82da79c9a5a9a38bde3a5885e4548b0e04988123bd83590b6c4860b642b30518a22053808a25f81760338272096820608883ba001818e0a0806a0ac997273384621299df604d812659797e5053c4d605d8d1209c825a033822248386be01b814e9f4818e0519c71053c4d6033822241d91924de88960539eda2298d9e7b79ee633390e66608c4a39e83d68f846bf033897e1359ece7769ca6337806a9f4906e43e84ba461a0269a69e65163c3fa1ca8a921639ab11adc6b63ed463701a874d183c0cea5382e1155c4fa08180ce23a88f623489964838aee0c886350b8c2e685482e20a085550b8c72a0fe82e254f400f017800d16fe54210a442f16484c610b805110ec7f20cf43d710e84ea04d87fa0f5880e30884310f5c0ce0f583b910ec7fa03383ba13a86e60cd94f10f5c6e653c42f3a4a8b6268342e704d84310b6cc6e30741370338b2204d8e828bc83121fa8c8218341371af83fa2df8135083e82e1d641370818f7203383fa46780ce16f8e7a2ab86be31287263c6a1427be8cca0fe86a229487c60f5a7a62c884f604d8022083843a0b9834d083c8420b6413703385be39e8aae1af8c4a1c98f1a8509efa33286a2) (ReplayFast.packedGroup 6 0xa1c2065f997c62c0a2de47c8ca64cf93364ce80363f48d7a35f828637ca06e283a32a80397721668d1a1049f110a1c5ee33084ce8058dd28708e02410855a0a1457708197c65f3838a2e3438f08181ba5f78fd21ac81ca54f97ce1d097c61ca8f023578d9a3ef8ae20e3a49a2e38df20a882aa15d948e993a0c90e3c20606e953e0e380350b4d9ba0e68a49072c20606e97ce02a953e2e497e65f18ca62c087425f5891621b81ca5f78e060b441cb08181ba5f197d621b8baa28780aa5f98ca62c097ce1d0933a1ac872a3f48a362e7867e8da9a8e233a1061288d5e5e695e66868e6e0c08ab102ac6b21ca8fd202a86c238d8f023ba815e8508cc902ac2061ac872a02a86b21caa4323f48b221c88fde90c880a084a10639e844a82b867a072867d1cac20605f403b22380391c8c6a22b686b11c7c38e6ee45e308197b23ed8e7a17846b308197b21ad871a1ac8d091c6c20636846f71fba7dd1acc20644a82065ec8fd28419a723ed8e7a9e9909e1ad87ca2c8877e4d986ee1bd86b28b18e3e388889e579a80a5f546ff08197e91bdc2061bb80361bcc73a5fa46ef081953d1b9e0ae04846df0818fd268046db08186b1092ceea3bd8e7e1fb405701582491b3c05632146c301598ed153c05615346bf0158b65030c056030467f015a2a119cc0562c241cb01581c9190c0561ec4633015a2710fac0560fa462f0158d4d183c05633945d301595a9066c056066404b0158049170c0561704547015854514ec05614e45cf0158ca116cc05660d45a30158719167c05664340470158045163c0562d7400b015800915ec056168456f0159f8915ac0568c345570159d0d154c0568e3454301599dd14ac0563c145230158a89143c05652244fb0158d5513dc05616c44ef015938513ac056a0e44d70159ed5129c05627444a3015a63d125c0563624487015927d119c056422445f0158eb110dc056658421b0158219109c0569bb44230159cd9106c0565af43fb015a4f50f5c05688b43bb0159cc50ecc05668f43af0159e4d0e7c05679043930158f850dbc0563e0435b0159a4d0d2c0567f143470159fed048c05604843370159a390ccc05668d432b0159f990c9c05668a431f015871d0c5c0567ef42eb0159fd90b9c0567cf42e30159e490b6c05670842cf0159db50b0c05678742b30159f390a9c0561c8427b0159eb9095c0566d142370159fcd08cc0567f7420f2c68cba5b041ef248a41107ac056a4441c30158641068c1a255086ce50541a30a08579063df6e7de8db27e1418b61287721d8413b0158ce204881b2081839e0158ce2351812206c9b3503fc0563c3837209540b73679b5902bc8ea991a62ea518ccd024c0564b1408f1f28b29019c05613280b24e1405f0819015016c06a86040332258a25003c2060038551005c89656b400f01580166dd808e72580ae017805a7f4800e70a803276f806a050822209d89ee08192ea54490c64358392420907e419818e03f965a1eb88a222b83ca07a8d6a46d40370158035005c05609c9fc2017800e00c81220239c9670a8142088806679482367f8801684280922f44017015800e00c8122088808e7259c2a050805e09c9fc20199e5208d9fe20169fd231b80b676f80161c5809236e9fe9024c056017808e7258fb27e885220c740173228bf62f78c2a103806a0508222269889e2778922081a18218d90c643682820059082480966207a8a020548cb5019c05609c805a09e405f015805a7f480322f69dbd016c05600c9dbe0199b7601684967d0405b015805a2f7805e794846e023800e00ca2460199b763139fb63069c2a76f9c9605082221088636435906656483ca596405f01580666dd805a3129fe600c9dbe01790ca9409f41017c0560239c960039c2a00c9dbe0199b76120905a0174067015803276f808e725800e70a8142088827258b9fc279480920199fe1024c0560239c9658b9e5209c9fc20168c4e07b9fb60039c2a02485227e8813a2f440932509739019d98a08d405b0159a4a691833a794803276f998a015805a6dd82727f09a4a691833a794800e00c81220239c9670a814208882367f8906a423a14a726405b015808e7259a4a691833a794803276f800e70a84820169fe264790ee419805f0ca9659016c05600c9dbe6929a460ce9e52120800e70a808e72590e62258bd29fc8d5a4169fe663a90ca9df40330159a46692803210981c100cc0560a980920ac800e70a818a6dd805a0239c9602b8232742809a01784060889fd20688066794a692441a6ca110803218b9fe61659f422ff82ce7ed82c203f8896083904e25c87950b0c1420b042cf01680ae05088ae9fc82c3415905a418908241c914e07a81860f286dd068c0560a982b20239c960629b7602b805e0039c2a050822231aa0227ed88ae9fc905642081a207a42b326980920a9c05607080567f8805e0239c9610d9ec2147831d024c05608c9d0a02682121c580667948c8e11085fe0248325062c056)) (q (ReplayFast.packedGroup 6 0x1ef80f61c982222e781e698b825a12582e70768efa38c81ca08a8caa73c9f760b99c0e7209da230d83870e185da146441f217a3aa3c38545079c7be02281e64548e4a187a82618a41e703d8f0e26340f7107a97603d81d623288de98b86a207989b6514832214c41e72c38d1a34c87c207286a24558d6204481da01f873632aa1961c79f6903de976237808a346a6221078d321ef86a21f48f5a3be8e321a0803603d81e61b39db273e85da12a40f700d86a22c38a3626d881217d80f608a86ce7dc9db273e85da1f147d32c3a5ae13d84a91f1d78227d817d1f0ce3223047bf13c90929088b0e0228c6a988a62e3d185ee0e48f0a3c088c215e47b73d48f891ecc4ea15e8cba22347afa3b8325099c69a35a82651eac40610381391e9c27e281817d1e7c37e280817d196d18214c40df037865a3bc479715c85491e1c03605e477b0e885311bfd5720a086fd1dccafe429a2dd179c036179476f0ed85311d8c3a21d7c2221d445a32c7837d14fc33e199853d10ec7ee2a18439117c45e168475b31f8c76279456352d8282158474f0b28b2267a80511d2c9821d1d9aa14c456b15a8e1614c47430dc85311cfc582002472b16c81d91c8c9060df471f05f89f61c6c39a0a0955d1c4cf020e446f771185811bcc30a1ba43df0f78611015c902015837d1bad9aa305423b17782391b8c4f226546df21e837d0f9c7320f946c327b8a0205545bb1b0842d162c4ca1318589099c5ba0a094c5081c26604841a308181a11b6c2065ec46530818651105c206105424708182451b5c206304407f081807d08ac20608a46d308189650f1c2060f146c308186d11adc20620846b308187111a6c206707443f081843d079c206079468b0818f4119fc206381467b0818fc90fdc2060fd44eb08184e9198c206a724657081a979054c206054463b08188f1188c2065c44617081a095184c20659a45e3081933916ec206577459b0819025164c2065494583081901d15ec206408457708195e5158c206573454b08187d114fc5821904467119a03914eca7a398452b2c690a9149c40a9a5896e48244cf28d80021b544c3081856110cc2065fb442f08197cd0fcc2062598d6a0fc4427049837d0f4c9020df41d30818612074902214e434b0d287e67db42c71cb9291072c20631c4167248815791c837d041c20619840271f2a27e081803600981060a0a15254b869a0df8e6e87a927644d84ee156941a70786ca0f44027081815615282c64fc86fe081a9065f9a11e523837e00d8ca60598d5e0728202009a24605f979a1d0a29224741cb081837e0598d5e00d97e6847948e0e69822211416708180365f9a11e5239cfe66d979a08081ca05983990b1c7ca89f82c50e6c20613095350b1c2c60c9c20652342c70f886ed055c1560c981063a782c50c9c206847837e52381ca63c81ce08097d624f91ce8c2886659a42c73c9820607a902684d820289b423f04d81d9055c3721f2a37235841071f2a582081a1521f28c3a39ea47a11784ee07a8f1a041839a0a0820207ea442379a0ae08f8c7605587323048daa076842e0fda3621d841571f28e7a91e81ea080a0ae31d84ee379a44207e845e95a842e076825a153410730e810633ba255041e25630e81560b1830a2c88e7a2ee837e1f2a94a63ca47a1498a0a0c987da0419a090c9c10669941570a0939630e82820df952e1f28a0a54587820fb941a0c28b2239e83260ca8a261cf86227118b76055439b0a0956e0a0a90655c402708187ca0dc8f1aa28892263c8ace2908a3e3f28bae22789ca009438f19a863a0a196890e0cd12048437f08187a50b4c20640980090a1ce7a3ec8d7a35f86f5076c20672641cb081972d06ec2062a441830c48306164417f08186e105ec2061a240ab08192dd00dc2063f480363ed80aa15ea6dd00dc20600d817e5ec85e22c886dd00dc0aa0608d3e0818fd205f97b239e817a9e9909e3089a721c686ee1ad877e4d9803615897ea1ce86da388889e5f581e207690ba89785ba5a6417b081817e05e97b1060c182081817e1ba418302a81b2060820605f969a1c686ee5ec8e7a00d8fd2427a1069e99a72441844e0e2871d060c20605f871a1bb803606086f21b64183081817e5ec8fd202a81b22688c2290b8e7a3888e3e185812214d8aae10c417f08180aa19c817d02ac1ba02a417b3f4a10502ac20605f8fd2971820600d953e0df97ce4ce80aa57984326ac8b1e049a46e5e683025cb879a8f7853e5f540ab08181ba1ac872a3f4933a07280aa14a8b9e19f88ce35f84cd02ac20607281ba02a97e65f18ca62c097ce1d086b21ca8f023f484265f78e060e3817a34485ee37c99be47aa08646a927a22d8aa63af818228aa2fa8004183081933a5f98f020608d7a35f8a0e19541830818fbe9cba00650f8b8505ec2060e381ba38197de3f486b210981ca5f380aa54f8b925f997c632987424ce872a00d82d22aa8aa621d887215d839a0e0818205ea1e62468286233a01d) (ReplayFast.packedGroup 6 0x47837d0b1c8ca0df42b7231837d0aac8360df428f32e837d0a1ccbe0df428323a837d09ac8d60df420f239837d044c1120df41d32c3837d05ec87e0df41532c6837d030c6a20cf40835b4890d013c6ae17a849e09a40273c3854636381d1000c28e0a085760aa804e0a0800210c82f200d80260549ce2072404f0a387520a099a6009800210c8e9217882f20c4820e00d81520728b222b6a1868db99ea88682a20388082076837e32b99d210b8a1201382ca1d38a2e62f89322b280c1013e1862c8804ea2540c32ed828618140030a080260bc83120a3812600080c298c99a62bd837e8868751030c00200982f20498e823e383120838bb600d828210084521ce86fe36399a62bd837e21e8a4e861400300982f20498e823e3831208380360a382820308402114873a1bf8d8e359800247a92521d48d7205e40030a0840266982b62e28036114873a1bf8a568b78df20c085de19b867ea4a800264f40c30a082f2049802698c99a62e28f8e0b186fe1608a3264292b637ca08629582a203042c70a3875204980260bc8e361458c9e1dd828298c99a62c8820e35c96f60b1842d0c0c0360a0840217284510bcc28e14c420f08387190b1cb360df42c3166a88d083c20e0aac7520a3e152009420f009a152083424f00d87161608345083c28215d803600985320c4a21a07685d60df41e33ec858106bc50606b9b0a1229da906bc47e0a340db0368471049c7860724027041812606b81ca078802608387260aa91c609342ab0a08df20faa1ae669424f0a08326072802600da05e49ea08690a99a6844a1aea0b84ed083c1260788282083824e8478325083c20e4939206491913604981e200981ae072803604182c20aaa9be1df89ba07642ab357924e4819246472817e07280361c6871e0aa42c3083924e4819246472812605f81e200981ae0728036041935a1c6871e35a82ab81c8a9a5c281d9083c12607880260a0820e3578d6a0e6935a1c9420f0a0803608385ba0aa8dc9083c20e49d91ca0a0812605f81e200981ae2ef82c61c6871e954a072073886a0bc83020c982c20c28b1e2da8aee18583c10c0c71e0839276472812605f871a81c8aaa95481ce44d81e204181ae0728e6e1a98302193864a1df855a6e683d60dc856d0c0c2821a242f307381e284d81250b1c026080a076a6f8bd684d420f04981e2009810606b81ca39b803608387a61c782026838b720b0836a07642c30a087ad083c20e0aac1ae0728caa076420f00d8dc9078c1060a0843206b81ca15781d906bc12600d81060a081ae10c92aa4ae913a184a40212fa9f20c941af1c98126847810604981ae00982821a883260bf81e258d86121a785c61c68d6a00d817e1c78766371924613b9136472855a81c8aa63da41e3049810606b80260788a1a04982820c999a60aa871a35a80262c68bbe083910611aa6969829921083c1260a0868a39ea90686f87662e98212994999212841e304982820c999a60aa8b8a04182fe06b871a35a802607886121a2869e0b082c6633820d0b1cb1aa4888fa038881e1dc42c30a0868a0c999a60aa8476083dcd2a0984ed078c1ae009811e0068026083847a00882820c999a60aa86121a2869e734a79a026850611286e506bc0262c68e7a0a086a20808a1621ea1ba81d82f22d286121a291060c285fa0b183261cb99a61a782aa734412706b8106130879a0c0836607880360a085e210ba3de1c6868a1e181ca049900290ca99e1548d7a35f85221d58d1a13c9e8e755843a17784a9049c10613083660a0878607283021e681ae10ba3de1c683ce09f81e20b0838a100828217885322c6a196285812658e820e6338cbe9e185660e380523b58d510e2c10613083020d9879a06b828210ba3de1c682c20f3827e1bf861217883ca47e832616d81c90b0c1ae1d986fe0a0868a18484c20788bba00d81060df879e32b8dce491924a44d91ba821a15e8f285320728b220b08a3634ba696100873a00383ae94ca19d0b0c37e0a0842e00d99a619f99fe0e2894d06bc106130879a0788786072875214c8282184868a0fc871a284a57611a828217886721bf81ae100873a1a182c106bca1295d82ca06b839e0a1a29a6e3825a460439f27c839d0facdf237e86fe0f8cba233887110eacb222b641e3130854a00d81060a083660c0879a0f883ea4aa92c242f87520ea81ce078871a248a07a284a572278837e07ba7068088cca184868a32b9e5d0fac28210c43e30a0843200d92aa35992be474925205f85321d4a71a1c6817b00d817a072828217885b60df879e8b581d9093c3e209f420790890922c380a231aa62210184f208184a638c96360fa87b23bc420713c80a231aa6223d185ee0e48f0215e41e719599ad03dc0f607981261c941e7022841d03dc08a1ef80f6079824e454885a31882ee15a820609f81c24da4207131820515acd621a88112014825a1d1424f1a880f6022872617d819e093856a8de81121d2456b1a8808a15a45f7)))) (q (q (q (ReplayFast.packedGroup 6 0x6158256614815a6cb84fe13c9aca6bd814601a8c3e177823a10090d6281907e089441b00d9b65104dad66cb84ba6d7440310098c10fdc40214643b31008635068c402068435710085a50c6c402671431310086b50c1c4021ac42bb100915d0a6c4024a94293100843d089c4023e4421f10090cd079c40212c41bf100a75d069c4020ae41871008185065c40206540071008005066c4025594193100941904ec4021644133100957500fc6f6166402710081a626590321b5803e070803e009819239f81da03f81a626590322fd8bde1a8a7c23988a622e6884a0d9899a2d5892a149813602f8132a49805100fc1a62658bf62f780fe14e81a6265809e0648bde14a80262fc88c1009c40206486d6069899640c8bde1a8828e009803e027801614a83ce9fd8b9a2668b5694d896e06640271008c7e0648e7e1b581a626590322fd8bde03f813a2668b5624a81c2398884a41e8026086413b2fd8bde03f8b9a04e419303f859a06441a709f81b1064c40207686fe1b5a48e0728fee37f86ba7e5413b39881c100fc99600f892aa5b9ae903fc27e008c02215680fe15e8402008850633883f21628c6237c855a3f4881e2498ba206ca35e03f81ca1b581a603881da40c86ba9cf813a06492860c691aa0d988ba06dc86e1c640a72d58b626e2821e13b89d602941a71a880221418ce20fc858a318892619d855a24a8b562d88ba206ca35e03f81da40c813a064831a0d98a6221283ae1498135064c41282b8355063db520899c7d03fc4021b5802219c8ba233886a206380fe10787ba8d7994e668903202780520a4829903fcba23388496100818e06da7f603f86d619c8ba238c8f4e9c2845606f92260a640ff0088ce21a883ea17b8f0a3e285f238c8e2e1d581b697680160bb852a2a1830603f418f10086d6008803633886a2872818e0fa85ee3c28f8a17c8e2e9c2875606981b614a8a862a380260f380fd063c40207686d600886722e88ce206487b68d784ea1c586ee1aa8d2206341930088ce210ea70a40c85f2183402306484d209f84020c486d607980222e88ce20c981b211d801626786be155995e0d5867234884190d5c4021b581ca15e84ee1068786099431310086d600882190a6cd221c584190a2c28a01442471688b160f341e710086d600884f6134819304e802220f8541060c3e215e85ed03fc17aa754023008827e0c940a72dc8b562d886fa877a479009c6a20a5896e995402319b8ba233880222dc870a04e81928cc40233c3866e0fa802625880a619b80162588c6237883ce3978022028808a995813a12985321be99120fd9b99029ce3207940270fa829a19b89ee2e886a20298e322a08c06195a82e66b802609140a70fa829a19b8de22e88ce202982ee0a4a82e115863e0608662267813a2d88b5624886fa8778fcea258579029c66e2e88ce20c48e2e0298b6290f899e06d84529c28139029c66e38ba8a200c80a600c84d209c834e110802203f8531029cce22e881b292186a209c8262029834e05385310c4c4021b583ea0a6866e15e81ca7c0831a8358ca602c813a0c485c62ba86166818356194431364583b217699590a6c66e37889ee2e88ab60c48d463d385ca3978b16175829a2aea8a2091c91210086d609181ca37c80363298a9e49d91ca1c6886e26b8d6a1a645d7100866e0c48de21728e5e1b58b1609181ca3518df200d89ee995857a329a74e2a78d5e8a445cb19b8d463d383122b08ab62f78be2319813a1c285c7a28857a36186fa19e443b13681390c4ceda35142eb0ee82ea74985da77c404b0c4804910dc43610e45bb27789e221a8d5e22f91a636f45b7320864516ac30e04383610b5c2ca01482d6046834d162cb4a2db839115bc9fe1c6456b05e837d159c97600a455f31d8645000c69a00086ed113c69a1138105156c3f22db83e9118c64631f8c768a640af11880ad04cc0be04c447f1b783020e6439f0a3847d03dc39e03d837d154c33e01445473a48bba2fe45232488221141c1b21ee44bf1b7830227944a72c8a3390fcc1b20fc41f307c8051127cc620f3448b10985a290644871b7839d11fc17a0e7447b05486de0df42231b789dd04bc22204b445b088845900cc22200c42bf08882bd09fc2221c9427709d827d0c9c32609f43030c0827d047c11e09f4113044827d109c42609f41b306c827d11dca1209f4263098827d09bc26e09f4253094827d097c25e09f427309c827d07ec1fa09f41ff07f827d080c20209f41f307c827d067c19e09f41ab06a827d043c10e09f411b046827d07dc1f609f425b096827d114c6fa162411716a8255023c372023406701981e9012c11601244331038c9510bce761e4441f3388485100c0021b443f333891590facce218c412f225812d0f5c89621543cf22588610f2c89621643af2258ccd0dfc90a0df439f23e837d0e6c8fe0df438f210837d0e2c8da0df436b237837d0d9c8320df433f20e837d0c9ca1a0df4303285837d0bcc8e20df411f) (ReplayFast.packedGroup 6 0x7802e03781b902dc59a15e80b60f84017017809e02e80c600580d625e80c9037c6f21d740d7031801602780ba017845a034c19e032c4c604840c7027897229c83c9005c0c6116809e031802a2fb8bde0f28a66849801602e84960178a369b88bb6098814e01fc6fe09c81da01f8cae03681761538f3614c9e768db844d031c01602780ba12586fe017897a258812210384ca031827209880ca188859a1608f1a034895a32440d3125858239e8f1a103809e03487d603787021c38c4e0f1a45e14d40d30358362139850d032c1da32b80160278036002a04631383ae0f38a8684540c7048840e00c8bb61d784320538c021c040bf18887fd02ecc5a15940b7318849e00a8e4e03f40b3329a46602e40a31cc8001023ceea8268581017d032017a422081808e1bf80b234580a207240b3017a42202380b266181c902cc2063a78599028d1da0a4408f14c805e081808e31a80a2908802a13386fe05f8d26076803607481d613c84d285e81ea9a585821139e85023c05e9088c6a028802a08184ce07681a207481d6166803614ca1529a5844e78f407f00d859a01f82d101dcef20ad8aed017c27e017407325ca769017c08e01781d60288c6a133840601c832625c896201d83ce2de837225685320288c6a091830e81f407306c807209d408f01c805e02380b206c84f21348dd61e882a502cdaaa31a80a209184060c989720f380ca81f408f01781d6133808e25c89621d08b79023c1b202c805e028840602380b6134831e190857e07c879502dc1fa1348639023c07201780b607e84d202382a502dc05e01c80a210184d219081ea023c5fe02a4073096805e075807602d807206c805e07580a231a84ce10184266aa810e0f3858e01480be2e6816e1c04073075805e01c81b201d80b60288c6a101808ea6680bf190a22a1a3408f028840600b808e14c407702884ce1018972258825e8af80bd01cc05e07580a2133840601d8b9a8af8072258825e02fcb7a053895a043853101cc0b6028805e01c40b706c80b313c8dd501ec4764898922031895901dc05e0288c6a10183ce044895a01cc1b2101825a134863a88a814d017c05e01d832601c407701783663c78f0e3c68c6a00d858201e807608395a21cf8e5202d407b3c38f1a16080b231a8406199805e05e83663c78b6e257828e276a34e00d86fe13c856e11940773c38f1a160803610186663c8807601e81da0728caa08c80b713c807d02cc05e0d98c6a10186663c38f1a3c8897609a838a0da80361cf858201d807a01fc1da1bf81ca32aa04501ecb762d384062018ef501dc40609298d9017c05e31a80a20f384061998f0e3c6807631e83ae390858284540773c38f1a1b681da32b8076101866616081da24e85966eb9f2203b80e603c81b2712800641d90960699d2a9b282de7e08cb206840773c38f1a2d3860217f85727d2a1b601f85820eb9f81017cc6a02883ce07684061998f0e3c681d613386da32b80760af812e9568b160eb81ca01780be3099f823a582ae04e407709c807306c84f23e2406f0d381b9019d07641b96d243e8bc610a401309f806e6b280666cb825613484de6bd9b5a01a8c3601c90765b4842a045870a1be9b4a0049b5209883be6b583a61f78575004c0666cb84de6d684d23678db26d780126d5407301b9aca0199b2e1349af601a84de6d6818600181426b589460989b5101bc0661369b2d019c06601d9b5601b80766d5807a6d6806612b82566d88c2e3cd80b26bd81220718072177825208786fe66087de17b8fb26d240b30959b623cd8c7633798f63149aca19181460d59b4e028838a056a6221bf407701e9b5a33784ae0958db26d4826209b9ad66b2812205280b29b29b623cd83566d3903216580769b640b301e9b5a36c9b520989ad6052826e6b28dae6d980660959ae2076a7d632b906e0c090fa6579a866d2407b019825633a84fe13c9aca6bd814601a818641d96d208e9b62315806e6d5a1829db8136323841d01bcd5a10640676d7806e6d48d9e3699b5a6d584f2019406f6d784ae098826e6b584126b2814a442907e061800601a806e24e9af66d384f25099b5a3659b55019c07212b985661480666b281220518c46061833a41b82f66c440736bd807a01c806a6d39ae26b2978606c9b529028efa29c815a6d7806713f80b5004daf60959b5a30d8c7661598520d0a10a340a0ae6b2806a02c842a43490d6458907e46680d26b589ca0589b5236d89460be9b660018f363ea8a0a6d8937a0199b4e00482f26e240d30d09aca01a9b5a30d842a435907e0738142079822e063819624e80d2116838902cdaf609585de04580b26d841c731d83920718122311827e1918301107daf609585de04580c23789b610e4cc761128122071c27e09b415b09f9b626d4815a6d68c2e0958f360e49af631498f64639aca6cb894633781c600143936d49b620569b5a36d9b660958f360e49aca251806a001a54208e439309499823e983921bf415b)) (q (ReplayFast.packedGroup 6 0x29c05e028c92201080a206c8276080865a8a640a3076a69204d409327e871901bc69a1c6a7a2130400b002825a109852201b8716024a13614c4093302811e109825a65788aa14c406f0028036047842604481b200c81da02980921ee8996802806e1bf8d1234d8d3e13780a20009c461df80b21a8853e12a86aa7698df259c80ad02cc73212a86a214f40a306c80921ee86fe0028036096852200c893a348807278083468098c420289cf5024c0a6054800a00d825a148811e109811206c80320a082aa0d982c60248d2201c9e02714834672d855a8108c2a00083f61cc86fd024c032000867202c8d36137809239e8bba1029a5a9a3810222485462bba60e1978619024c6721bf8e7a0768c9a1a880ae02487ee0f940b319c86fe39e8f8a375812203e80b632680261409a59029c00a0968522047842606c803207681ca32a80a60a082aa0b1820e02c8bba02e859a0fc80221ea8ce21628b6224a892619d8a0e1498c9902ec1da06880367e040b300d8d2215ea041029c03606c87ba1bf859a14c99b63489e02714824e72da0260008c421cc83f500cc05e1b8400b076803600c83d2017821600c83d201781da01c8bba0028ce2166815239e837e2b98aca4828135002c07200080320f482aa017800a07681b23e28dd6062812203e80a61bf859a054856a02d40a706c802226295be09d4073160857a0fc80223388e361624033002816606c80b201782aa0cf80323e281220138072160a62213a4073002816606c80b201782aa076833e00c81220138dd63e282f22ee800201c86fe16680ba0a381ae02d835a0ce407306c805e048840e0fca62224a892601c80a609d40bb07686fe166828e02d800e16c8d9e0cc833902dc73212a84ca10d404f00d81da0138d2213280b500cc03605981da34d803202d8d22013dac26af833a01340b79e9867639ea70100ccce21bf8d36076862216680320ce828e02e40b300d816607687ba265a00a02c84f202f8c7a320828e16680b502fc4f234d86fe076a0f2054839a2b98ae22b5920a02ec0021a885b21cc8ade10b84a902dcfbe348804f7809e8a1209bb1002c00207681b200d800a02583d201782769a1804e15387de6578801025c2122028c7614d844a0258995002c00214889221b781fe08081f60fc86fe002859a1608fb2054847a0a3847e313833e117400b002873214c939212a80b66aa855102dc5a2109839902ccb462d8899102bc50e00a4097017812101cca8631e8cc501bc1520e7404322281fe277403328f828e030402f31380ae0a0a62e0098645006caa21588782105401700b8016006836a09aa41a06e402f1d7801b00680160da838a017823d006c1da00580360e2836a09a805e006802e28d821661ba6964a5a46e15ea20e14c402f00680160c9836a09a805e00a809e2a5850e2f7a98d006c0160c9836a3188efa00b9152006834e11aa15214c402f00583263be81da00d838a0da826a0178a360e38a6e00b803294c821661b80da166403328d81da00d821661b826e16685820488eca3c6816a149402f076a1ca393834e072822a12a8caa1749cf21769da100ac1c201b401700c81ca005805e329802e010802a8498c62025404300b80ba00c81ca3298b0200589ee017881e25e897202d804201c876a076407300081ca00da30a46a924e4a18d4237283961bf81060a482c20a68131010c1ca329803609c826200283ae010402f00c81ca005805e207802e25d807237c81da0008ca62c089ee4a2928646a876a22d847606d4073060859a179806d00bc0320728ca600589ee017845a00b82620eb8072025c2ea01b40730eb81ca00d881e37c8c6202c83d61d9808a0258e4e0d382e500bc4de00c81ca00b801600d89ee017881e01c80960488d1202c8ca637c83ae0ee806f18a84a900cc02e017803201b807302e812209b897a589406f005803201b805e025808a0488c5a25d845a9b883d60988b12872a1b2994896a2d489ea2b9a2b21db406f0178c628ff812225d80ba0f5801a022a1ca076a532032403300b80160178032006808a01b807225c8962213884a076827e11d80c612a81c203f80360348dde9f0807e9c7880a02f8a8e1c0803d031c40e0b5853101fcf2e3b5858501cc032022801a01781da01c84460f58bde0314073116805e00580320258262137a6e201b808a103803687288521bf807201f8306160873e7fe9d1a7759c367288d1e0e1407f2c48a362ed83c62278d7e387864601f40731be80d501bc03201b826285483722ef808a0068016017a3820ef8ad21be8706076846a03580721118135035c21a12a8e42189406f00c808a005806d00cc40e00b80160358052037814e07e820a00c40df103802e00580d601485320c38b220d4875e04340d70dd80d603782968648531037c29e14c40d710c86fa84e40d303f8e61032c646031c47204d402f017801e02e802e03440437129cae74aa03e77d85da06f402f00780ba017845a25e81220588042) (ReplayFast.packedGroup 6 0x7f96e6094847e026802200385863b58ed21a8802a01d809e0a2402300286fe02684fa1a88ad9007c00a1bf86de05480a212f82226608b4a40086a200e401b1d68645003caca732400b00080423fd8d263c9807a002800e006801e3278c46022804e3358cf633c80220118236373827a0ac8ed613c84b649285c20b3910202080ad011c04227d86c25d240230108d26002800e3c9801e0228cf233d8c46013801a00883320cd833a167401f00080420068f26349800a003806e3fd80460078236137804a015a68e09e859e0b881e21428329012c042000800a006801e0c58d2600384f20b38c2a137827a13f82da0518f263fd8236160807a017881e31680ae03191761df87f612683de0ec401f01080020068d26002800e3fd807a0178f262818a0227d815201280aa57f83da007949d012c0420008ff601e8a0205489f6281801a002805e01584861098091011c002010801a349800a0038ff601e8f260118a0227d81520329749011c0420068d26002800e0ac831613784fe13c827a0b682ce051849a01690c643e83fd008c6c2025401b09f80423c98d26002800e006804e01b84f209c873e9d3846e1ca401f109918202f401b0008042349800a0038ff601e805e3c98c56311808e14c400b01080023c9801a01b806a160873212a850209f8f1a1888ff601e805e13f84de13c846e00285324e4869a0099986007813e011837a0128072078806602c9e9e75780226fd40b3147851265f95f6718401b000806a1cc84aa09f87e601080020178f26160850200686223fd807a3499a167d585324e4869a0788b220099f869a584c678c85127a9409352783da57f406b01a80420008ff601e8e7a030a7a501ac0420008ff601e827e01a805e14c406b01080023c987320178ff634987e61f784aa02c9f6216a806e1e5854a11c8241017c0420008ff63c9827e01e806a0308582078805e024820263c40c301080023fd8d263c980b2057804d01ac0023c98ff601aa16604c85820a69f9101ac0021f9806aa5981061a481d901ac0023c98ff604c85820a68345019c00209f87e61cc84de13f84f27aa9c1276a806a0518066061409301080023fd8d2600380b21f987de7d587ca6578d227e1405f01080023c98ff601e8e7a03180920178c460238ef200a81920548b120a8819a03081d9032c0aa12140c301080f2030405f317805d031ce7a8a0805d030ccae67440bf0df80161c840bb32b85ad02dc32e14c403f27b803e0258202966822101ec0023c9859a34981ca02c81da01e8caa1b19f8102cdf8e1f9800d02bcd2603a407f14c807e227a1bd00fca02010403b00f82860a3803902acc5a25a804e05540a71aa84a9001c0069b840a300180f5026c0060814097001871d024c006853408b0018d4901fc006128407b001a81101cc006945406f001a531017c0063c5404f001a651012c0062e94043001817d00fc3fa386828e173402f17e802e0ed80332dc804100bc5fa1ba40233108401001c27e001400b1f98001001c00611d89ee00280223388ba206c801651a836e18b8df238d81ca15e826207680024a292864948f3e1e198f2099400b002800600d84760c9802e1c58d22160a04232b81d900bc00609898f2001832611d81da32b803601b402716a82d5002c00611d8326002812a311827213c81da16d869a1c68d6a06b400b001801606c8c9e11d832627b946a0eb800a0fa86fe0098212157402700da42e3488dca491a17e000869a3418131002c0060c983ae09c800a00581b251a8ed6183802a16084d207a80a9002c00600581b251a800a026840600180160c984d20eb860a13885fe0098641002c00600d832609c83ae076800a00b8c4a3b58646320858500bc4aa00183260eb827200596720bb8b22012835d002c1b207680060c983ae11d81224598272002801651a803613880263cb807e00d858618786fa00f402716aa609002c00600581b20c9862e0088e360eb4007002805e024800633886fe0008ff60098c463278d12017800a06c8dce49191ca02584de1918c821a6871a35a9e6e24f4027000805e0028092001800a06c8ce21bf893a07680321378cae7779ed270f831601a822605187320194007017800a06c893a00981da32b802e3c98022165809270f8316001852e0be402f002805e00981b200081da32b803224e86fe024a02a70f83167778d1e001873201a85bd009c1b22658c4e3e2800a19180320098122075802e00281b200c855e0eb805e01380723b58cd2711405f017800a06c807a2658c4e118407b017800a3118461017c1b20178032028405f06c892201789922d4825a2778ae60ed853206c892201789922d4825a2778ae60ed9b8e9a689960fc86fe010800a04681da00084de32b81721a8869a0a4805213581ca0b283e5017c9220fc86fe00281b2029825a02289de2af8ae62b8805e375904a0ed849e0a48ef2072405f029892202281b2017825a07b9b8e13e89de2b28c5a26186a219a8079))) (q (q (ReplayFast.packedGroup 4 0x648012130827e0c2a382847820200c80961c58d22001800100cc27e122401b0c0800d004c69a00e8192076801a0e8827e00d831a1c6804635a8032123849232b8426004403b002827e003830227b80161de80521e181ca992869a006803604c819a0a681da32ba2d6491925a85f91ae3e78aa600e4053002878607286a20ea404f39b8b2d000c34a00040430338041002c00a1bf404b1a58001011c1de010403b2cf804100cc10a010402f81c804100ac94a01040271b28001008c78a000401f0fb8001006c78e000400f09f800e0068202130401b010801e006827603881da003803606484c21a8802e021811e2808cae2c180222b9832227989de696844e2dc892e79a9e7248b83bd008c0422808bb60f083b62d48b6a2dc85ba1c08381007c01a09d800e046810e13086a21bc401b00384c206a819e66a86a20148032385400f01081da0038a0232b801a07683a2049800a00086fe00da02e40085320189ff615285167da8e36029401b002800e1bf83ae007801a2f88c4631283fa1629002221401f010800200387620eb8a0207683a209681f66e4939214c80268db84aa0c4844e78a400f002876207686fe2ed86de049803605480a20a3801e09681f6) (ReplayFast.packedGroup 3 0xd8132041804a0a682fe39c80221a68f9e4ae913a48481d9003e15200c400b000801e000800a00680b5002c0020028006004802a414a6d29c081da003803a0728026633844e65f9e2a005826e0108f62346867601f402b000800e00482ba07280320068029003c9ee003809500ac0020768caa00980367da801609b9f66703810600a804d006c00a000801207281da32a80260ae8f0200d87ce0c8a3ee00f8d5e3729246496924e47291ae4818ec22a980ba00b801a1c6403b000800a00481ca0098036076842232a9f8100cc00614c401300280068a087ca14c40070cb8003)) (ReplayFast.packedGroup 0 0x18002003800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z686:=zu 13 0 [15,5,45] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  intro h16 h22 h48 h56 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34874 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 1 [62,61,59] (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u88 Z1666 88),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.2.1.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z165,(zb 20 2 (by decide)),Z165,Z165⟩,⟨Z1140,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u48 48) u78 78) u112 112),Z1140,Z1140⟩,⟨Z1886,(zp false [6,57] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 42 3 (by decide)),Z335,Z335⟩,⟨Z1342,(zp true [14,38,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u56 Z2061 56),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2960,(zp false [17,54,63] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1506 93),(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [24,29,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 4 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z933 u84 84),(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1772,(zp false [3,18] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 26 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u88 Z1241 88),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1956,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2779,(zp false [17,18,30] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z366,(m.conC 3 (by decide)),Z366,Z366⟩,⟨Z1382,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2988,(zp false [18,29,30] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z589,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z589,Z589⟩,⟨(R (R Z1541 u22 22) u29 29),(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3181,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 6 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z992,(zp true [11,31,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,9] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z265,(zb 31 5 (by decide)),Z265,Z265⟩,⟨(R u93 Z1287 93),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1985,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1985,Z1985⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [17,24,51] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(m.conC 8 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1414,(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1414,Z1414⟩,⟨Z2203,(zp false [33,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z679,(zp true [7,11,59] [] 0 0 (by decide)),Z679,Z679⟩,⟨Z1577,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1577,Z1577⟩,⟨bk45.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3208,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 15 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1068 u29 29),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1863,(zp false [5,54] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨(R Z2675 u120 120),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),(zb 37 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1318,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1318,Z1318⟩,⟨Z2028,(zp false [20,39] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 (R Z2862 u24 24) 56),(zp false [17,29,54] [] 0 0 (by decide)),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z484,(zb 62 4 (by decide)),Z484,Z484⟩,⟨Z1430,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),Z1430,Z1430⟩,⟨bk107.2.1.1.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3077,(zp false [20,29,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1610 93),(zp true [31,35,37] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,9,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3260,(zp false [29,39,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120),(zp false [33,51,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [38,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z174,(zb 22 0 (by decide)),Z174,Z174⟩,⟨Z1161,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1161,Z1161⟩,⟨Z1890,(zp false [9,30] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2734,(zp false [9,29,63] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),(m.conC 10 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1352,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1352,Z1352⟩,⟨Z2079,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2079,Z2079⟩,⟨Z2970,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u48 48) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1513 93),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [24,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 11 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Z954,Z954⟩,⟨Z1777,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1777,Z1777⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,54,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 27 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u120 120),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u120 120)⟩,⟨Z1965,(zp false [17,33] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨(R Z2783 u120 120),(zp false [17,18,57] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 Z382 88),(zb 55 3 (by decide)),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1386,(R (R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1386,Z1386⟩,⟨Z2177,(zp false [29,54] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2993,(zp false [18,29,53] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1545 u22 22),(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3186,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 9 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z999,(zp true [11,31,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1833,(zp false [5,20] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z271 u22 22),(zb 33 2 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1304,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1304,Z1304⟩,⟨Z1991,(zp false [18,53] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R Z2839 u87 87),(zp false [17,24,63] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1418,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk43.1.2.2.2.2.1,(zp false [39,51] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z686 16),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1581,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1581,Z1581⟩,⟨bk45.2.1.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3232,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u88 Z1122 88),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1873,(zp false [6,17] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨(R (R Z2680 u84 84) u120 120),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z308,(zb 38 3 (by decide)),Z308,Z308⟩,⟨Z1322,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1322,Z1322⟩,⟨Z2035,(zp false [20,53] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨Z2893,(zp false [17,30,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z495,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),Z495,Z495⟩,⟨Z1434,(R (zp true [21,31,37] [] 0 0 (by decide)) u22 22),Z1434,Z1434⟩,⟨bk107.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3083,(zp false [20,39,51] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1623 u87 87),(zp true [31,37,61] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3264,(zp false [29,51,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u120 120),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z906 u22 22),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1742,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1742,Z1742⟩,⟨bk49.1.2.2.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z182,(zb 22 5 (by decide)),Z182,Z182⟩,⟨Z1165,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨bk109.1.1.2.1.1,(zp false [9,54] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2746 56),(zp false [9,51,54] [] 0 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z353,(zb 51 1 (by decide)),Z353,Z353⟩,⟨(R Z1356 u92 92),(R (R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u48 48) u84 84) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2976,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1517 93),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk107.2.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [24,51,63] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z960,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z960,Z960⟩,⟨Z1781,(zp false [3,30] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 29 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1275 u29 29),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z1970,(zp false [17,53] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨(R u56 Z2795 56),(zp false [17,20,29] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u88 Z389 88),(zb 57 1 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1401,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1401,Z1401⟩,⟨Z2195,(zp false [29,63] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2997,(zp false [18,30,54] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1550 93),(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3198,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3198,Z3198⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 11 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1009,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1009,Z1009⟩,⟨Z1847,(zp false [5,29] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨Z2637,(zp false [6,30,63] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨Z277,(zb 35 1 (by decide)),Z277,Z277⟩,⟨Z1310,(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),Z1310,Z1310⟩,⟨Z1995,(zp false [20,24] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 Z2845 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z459,(m.conC 7 (by decide)),Z459,Z459⟩,⟨Z1422,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨bk43.1.2.2.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3063,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨Z724,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z724,Z724⟩,⟨Z1591,(zp true [26,31,61] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.2.1.2.1.2,(zp false [3,51,53] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3237,(zp false [29,30,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,(zb 18 1 (by decide)),Z141,Z141⟩,⟨Z1128,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),Z1128,Z1128⟩,⟨Z1877,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1877,Z1877⟩,⟨bk49.2.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 41 1 (by decide)),Z320,Z320⟩,⟨Z1326,(zp true [14,31,41] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2046,(zp false [20,63] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z505,Z505⟩,⟨Z1439,(R (R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1439,Z1439⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3095,(zp false [20,53,63] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,25,26] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u16 Z1631 16),(zp true [31,41,61] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u56 Z3269 56),(zp false [29,53,54] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z927,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z927,Z927⟩,⟨Z1768,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,29,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 25 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1170 u24 24),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2769,(zp false [9,57,63] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z358 16),(zb 53 3 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1361,(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u87 87) u112 112),Z1361,Z1361⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [29,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2984,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1532,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1532,Z1532⟩,⟨bk45.1.2.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3173,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 5 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R (R Z985 u84 84) u87 87),(zp true [11,25,59] [] 0 0 (by decide)),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨bk43.1.1.2.2.1.2,(zp false [3,53] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,20,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z244,(zb 31 0 (by decide)),Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1980,(zp false [17,63] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2807,(zp false [17,24,29] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u88 Z398 88),(m.conC 2 (by decide)),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1409 u92 92),(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2199,(zp false [30,54] [46] 0 1 (by decide)),Z2199,Z2199⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,39,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1560,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1560,Z1560⟩,⟨bk109.1.2.1.1.2,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3203,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 14 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1856,(zp false [5,33] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2648,(zp false [6,53,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z289,(zb 36 4 (by decide)),Z289,Z289⟩,⟨Z1314,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1314,Z1314⟩,⟨Z2020,(zp false [20,29] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2852 56),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z476,(m.conC 6 (by decide)),Z476,Z476⟩,⟨Z1426,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u22 22) u87 87),Z1426,Z1426⟩,⟨(R u43 Z2225 43),(zp false [53,57] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3073,Z3073⟩⟩,⟨⟨Z767,(zp true [7,14,59] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R u93 Z1602 93),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,54,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3246,(zp false [29,33,51] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,(zb 19 2 (by decide)),Z161,Z161⟩,⟨(R u88 Z1134 88),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1881,(zp false [6,39] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z328,(zb 41 5 (by decide)),Z328,Z328⟩,⟨Z1338,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1338,Z1338⟩,⟨Z2050,(zp false [24,57] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2946,(zp false [17,51,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2242,(zp false [3,17,24] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3102 u92 92),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R u16 Z799 16) u48 48),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u16 Z799 16) u48 48),(R (R u16 Z799 16) u48 48)⟩,⟨(R u16 Z1644 16),(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,18,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3277,(zp false [29,57,63] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 1 [62,61,31] (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,24,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z166,(zb 20 3 (by decide)),Z166,Z166⟩,⟨Z1146,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1146,Z1146⟩,⟨Z1887,(zp false [6,63] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(zb 42 4 (by decide)),Z341,Z341⟩,⟨Z1343,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1343,Z1343⟩,⟨(R u56 Z2065 56),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2962,(zp false [17,57,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u84 84) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1507 93),(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 4 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z934,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z934,Z934⟩,⟨Z1774,(zp false [3,20] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.1.1,(zp false [5,39,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 27 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u120 120),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u120 120)⟩,⟨Z1959,(zp false [17,29] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2780,(zp false [17,18,39] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z368 16),(zb 55 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1383,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1383,Z1383⟩,⟨Z2155,(zp false [29,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2989,(zp false [18,29,33] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z593,(R (R (zp true [35,47] [16] 1 0 (by decide)) u48 48) u112 112),Z593,Z593⟩,⟨(R Z1542 u29 29),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3182,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z993,(zp true [11,31,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,9] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z268 u22 22),(m.conC 11 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u93 Z1292 93),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1986,(zp false [18,29] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z429,(zb 59 3 (by decide)),Z429,Z429⟩,⟨Z1415,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1415,Z1415⟩,⟨Z2204,(zp false [33,53] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.1.1,(zp false [18,53,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1578,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1578,Z1578⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3209,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u93 Z1076 93),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1866,(zp false [5,57] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R (R Z2676 u84 84) u120 120),(zp false [9,17,51] [] 0 0 (by decide)),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(zb 37 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1319,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1319,Z1319⟩,⟨Z2029,(zp false [20,51] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 (R Z2864 u24 24) 56),(zp false [17,29,57] [] 0 0 (by decide)),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z485,(zb 62 5 (by decide)),Z485,Z485⟩,⟨Z1431,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1431,Z1431⟩,⟨bk107.1.2.2.2.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3078,(zp false [20,29,54] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z776,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),Z776,Z776⟩,⟨(R u93 Z1611 93),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.1.1.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3261,(zp false [29,39,54] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120),(zp false [33,51,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z883,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u113 Z2521 113),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,(zb 22 2 (by decide)),Z176,Z176⟩,⟨Z1162,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87) u112 112),Z1162,Z1162⟩,⟨bk45.1.1.2.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2736 56),(zp false [9,30,54] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z350 u87 87),(zb 48 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1353,(zp true [14,59,61] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2082,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2082,Z2082⟩,⟨Z2972,(zp false [18,24,29] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1514 93),(R (zp true [22,26,37] [] 0 0 (by decide)) u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk107.2.1.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [24,33,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 3 0 (by decide)),Z35,Z35⟩,⟨Z957,(R (R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z957,Z957⟩,⟨Z1778,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 29 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z1966,(zp false [17,39] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨(R Z2784 u120 120),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z383,(m.conC 9 (by decide)),Z383,Z383⟩,⟨Z1397,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨Z2178,(zp false [29,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2994,(zp false [18,29,54] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1546 93),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3189,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 9 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1003,(zp true [11,31,61] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1837,(zp false [5,20] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z272 u22 22),(zb 33 3 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1307,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1307,Z1307⟩,⟨Z1992,(zp false [18,53] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2841 56),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1419,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1419,Z1419⟩,⟨bk43.1.2.2.2.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z687 16),(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1582,(zp true [26,31,37] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3234,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 17 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u88 Z1123 88),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1874,(zp false [6,18] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨Z2681,(zp false [9,18,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z309,(zb 38 4 (by decide)),Z309,Z309⟩,⟨Z1323,(zp true [14,26,62] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2041,(zp false [20,54] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨bk49.2.2.2.1.1,(zp false [17,30,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z499,(R (R (zp true [7,47] [32] 0 0 (by decide)) u48 48) u112 112),Z499,Z499⟩,⟨Z1435,(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1435,Z1435⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3089,(zp false [20,39,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1625,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1625,Z1625⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3265,(zp false [29,51,54] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120),(zp false [33,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z907,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z907,Z907⟩,⟨Z1754,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 24 0 (by decide)),Z185,Z185⟩,⟨Z1166,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨bk109.1.1.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2748 56),(zp false [9,51,57] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z354,(zb 51 5 (by decide)),Z354,Z354⟩,⟨Z1358,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1358,Z1358⟩,⟨(R (R Z2100 u112 112) u120 120),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2978,(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),Z2978,Z2978⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1518 93),(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3158,(zp false [24,53,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z982,(zp true [11,25,26] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1782,(zp false [3,39] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 29 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1276 u29 29),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z1972,(zp false [17,54] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨(R u56 Z2796 56),(zp false [17,20,57] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u88 Z391 88),(zb 57 2 (by decide)),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1403,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨Z2196,(zp false [30,39] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨Z2998,(zp false [18,33,63] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1552 93),(zp true [25,26,31] [] 0 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3199,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z87,(zb 11 1 (by decide)),Z87,Z87⟩,⟨(R Z1011 u24 24),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1849,(zp false [5,30] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2645 56),(zp false [6,33,63] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z283,(zb 35 2 (by decide)),Z283,Z283⟩,⟨Z1311,(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1311,Z1311⟩,⟨Z1996,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1996,Z1996⟩,⟨(R u56 Z2846 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z471,(zb 61 2 (by decide)),Z471,Z471⟩,⟨Z1423,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.2,(zp false [51,63] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3065,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,14,26] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1592,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1592,Z1592⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [3,51,54] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3239,(zp false [29,30,54] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z157,(zb 18 2 (by decide)),Z157,Z157⟩,⟨Z1131,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1131,Z1131⟩,⟨Z1878,(zp false [6,29] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨bk49.2.1.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z321,(zb 41 2 (by decide)),Z321,Z321⟩,⟨Z1327,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1327,Z1327⟩,⟨Z2047,(zp false [20,63] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1493 93),(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3099,(zp false [20,54,63] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1637 16),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3271,(zp false [29,53,57] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 2 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z930 u84 84),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1769,(zp false [3,5] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,30,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 26 0 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1171 u24 24),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1939,(zp false [17,24] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2770,(zp false [17,18,24] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z360,(zb 53 4 (by decide)),Z360,Z360⟩,⟨Z1362,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2985,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1535,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1535,Z1535⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3176,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z986 u84 84),(zp true [11,26,31] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,54] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z247,(zb 31 1 (by decide)),Z247,Z247⟩,⟨Z1283,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1283,Z1283⟩,⟨Z1981,(zp false [18,20] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2813,(zp false [17,24,30] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R Z401 u80 80),(zb 59 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1410 u92 92),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,(zp false [30,57] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1563,(zp true [25,31,59] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨bk109.2.1.2.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3205,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 14 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1064 u22 22) u29 29),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1858,(zp false [5,51] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2652,(zp false [6,54,63] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z292,(zb 37 0 (by decide)),Z292,Z292⟩,⟨Z1315,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1315,Z1315⟩,⟨Z2021,(zp false [20,30] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2854 56),(zp false [17,29,39] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z478,(zb 62 1 (by decide)),Z478,Z478⟩,⟨Z1427,(R (R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u48 48) u87 87) u112 112),Z1427,Z1427⟩,⟨bk107.1.2.2.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3074,(zp false [20,29,30] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,6,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3252,(zp false [29,33,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z162,(zb 19 3 (by decide)),Z162,Z162⟩,⟨(R u88 Z1135 88),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78) u87 87),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1882,(zp false [6,51] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z330,(zb 42 0 (by decide)),Z330,Z330⟩,⟨Z1339,(zp true [14,35,59] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨(R u56 Z2052 56),(zp false [24,63] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2949,(zp false [17,51,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [14,47] [16] 0 0 (by decide)) u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1498 93),(R (R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3103 u92 92),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,31,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1647 u24 24),(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u56 Z3279 56),(zp false [30,39,51] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 1 [62,59,31] (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z167,(zb 20 4 (by decide)),Z167,Z167⟩,⟨Z1159,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1159,Z1159⟩,⟨Z1888,(zp false [9,20] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z344,(zb 44 1 (by decide)),Z344,Z344⟩,⟨Z1350,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1350,Z1350⟩,⟨(R u56 Z2068 56),(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2965,(zp false [18,20,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1509 93),(R (zp true [21,61,62] [] 0 0 (by decide)) u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk43.2.2.1.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [24,29,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 5 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z936,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),Z936,Z936⟩,⟨Z1775,(zp false [3,20] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 27 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120)⟩,⟨Z1962,(zp false [17,29] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R Z2781 u120 120),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),(zb 55 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1384,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z1384,Z1384⟩,⟨Z2175,(zp false [29,53] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2990,(zp false [18,29,39] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨Z606,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z606,Z606⟩,⟨(R (R Z1543 u22 22) u29 29),(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R Z1543 u22 22) u29 29),(R (R Z1543 u22 22) u29 29)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3184,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 8 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z997,(zp true [11,31,41] [] 0 0 (by decide)),Z997,Z997⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z269,(zb 33 0 (by decide)),Z269,Z269⟩,⟨(R u93 Z1293 93),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1988,(zp false [18,30] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [17,24,54] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 59 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1416,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1416,Z1416⟩,⟨Z2205,(zp false [33,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,54,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1579,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1579,Z1579⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3210,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 17 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u93 Z1077 93),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(zp false [5,57] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z299 u78 78),(zb 38 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1320,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1320,Z1320⟩,⟨Z2032,(zp false [20,51] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u56 (R Z2865 u24 24) 56),(zp false [17,29,63] [] 0 0 (by decide)),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z488,(zb 63 5 (by decide)),Z488,Z488⟩,⟨Z1432,(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),Z1432,Z1432⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3079,(zp false [20,29,63] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1614 93),(zp true [31,35,59] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3262,(zp false [29,39,57] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),(zp false [33,51,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z904 u22 22),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2522,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z178,(zb 22 3 (by decide)),Z178,Z178⟩,⟨Z1163,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1163,Z1163⟩,⟨bk45.1.1.2.2.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u56 Z2737 56),(zp false [9,30,63] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z351 u87 87),(zb 48 3 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1354 u92 92),(zp true [14,59,62] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2088,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2088,Z2088⟩,⟨Z2973,(zp false [18,24,57] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1515 93),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [24,39,57] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 3 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z958,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z958,Z958⟩,⟨Z1779,(zp false [3,29] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 29 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1254,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z1967,(zp false [17,51] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2786 u120 120),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),(zb 55 4 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1398,Z1398⟩,⟨Z2179,(zp false [29,57] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨Z2995,(zp false [18,29,63] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1547 93),(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3195,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 9 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1004,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1004,Z1004⟩,⟨Z1840,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1840,Z1840⟩,⟨Z2626,(zp false [6,29,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z273 u22 22),(zb 33 4 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1308,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1308,Z1308⟩,⟨Z1993,(zp false [18,54] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨(R u56 Z2842 56),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 61 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1420,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1420,Z1420⟩,⟨bk43.1.2.2.2.1.2,(zp false [39,63] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3047,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z688,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1589,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1589,Z1589⟩,⟨bk109.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3235,(zp false [29,30,39] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 17 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 Z1124 88),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1875,(zp false [6,20] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z310,(zb 38 5 (by decide)),Z310,Z310⟩,⟨Z1324,(zp true [14,31,35] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2043,(zp false [20,54] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,33,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z500,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨Z1436,(R (R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1436,Z1436⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3090,(zp false [20,39,63] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1626,(zp true [31,38,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(zp false [5,17,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u56 Z3266 56),(zp false [29,51,57] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 0 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z908 u22 22),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1755,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1755,Z1755⟩,⟨bk49.1.2.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 24 2 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1167,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨bk109.1.1.2.1.2,(zp false [17,18] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2759 u22 22),(zp false [9,51,63] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u16 Z355 16),(zb 53 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1359 u92 92),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [29,30] [40] 1 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2979,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z559,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z559,Z559⟩,⟨Z1519,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1519,Z1519⟩,⟨bk45.1.2.2.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3169,(zp false [24,54,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R Z983 u84 84) u87 87),(zp true [11,25,31] [] 0 0 (by decide)),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1784,(zp false [3,39] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 29 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1278,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1975,(zp false [17,57] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R u56 Z2797 56),(zp false [17,20,63] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z392,(zb 57 3 (by decide)),Z392,Z392⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,(zp false [30,51] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1554 93),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3201,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,(zb 11 5 (by decide)),Z88,Z88⟩,⟨(R Z1014 u24 24),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1850,(zp false [5,30] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2646 56),(zp false [6,39,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z285,(zb 35 3 (by decide)),Z285,Z285⟩,⟨Z1312,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1312,Z1312⟩,⟨Z2006,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2006,Z2006⟩,⟨(R u56 Z2848 56),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z472,(zb 61 4 (by decide)),Z472,Z472⟩,⟨Z1424,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1424,Z1424⟩,⟨bk43.1.2.1.2.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3067,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z750,(zp true [7,14,31] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u93 Z1599 93),(zp true [26,37,61] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,51,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3242,(zp false [29,30,63] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z159,(zb 18 3 (by decide)),Z159,Z159⟩,⟨(R u88 Z1132 88),(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u84 84) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1879,(zp false [6,29] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z322,(zb 41 3 (by decide)),Z322,Z322⟩,⟨Z1330,(zp true [14,31,61] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2048,(zp false [24,51] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1494 93),(R (R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3100 u92 92),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z791 16),(zp true [7,26,31] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1638,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1638,Z1638⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R u56 Z3273 56),(zp false [29,53,63] [] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 2 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z931 u84 84),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1770,(zp false [3,6] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,33,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 26 2 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1172 u24 24),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(zp false [17,24] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2777,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z362 16),(zb 53 5 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1365,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2986,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z579,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z579,Z579⟩,⟨Z1538,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1538,Z1538⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3179,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z988 u87 87),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,63] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z256,(zb 31 2 (by decide)),Z256,Z256⟩,⟨Z1284,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z1982,(zp false [18,20] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨Z2827,(zp false [17,24,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z406,(zb 59 1 (by decide)),Z406,Z406⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,(zp false [30,63] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1571 u78 78),(zp true [25,35,59] [] 0 0 (by decide)),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2328 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1065 u22 22),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1861,(zp false [5,53] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨Z2662,(zp false [9,17,24] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z294 u78 78),(zb 37 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1316,Z1316⟩,⟨Z2022,(zp false [20,30] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u56 Z2857 56),(zp false [17,29,51] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z480,(zb 62 2 (by decide)),Z480,Z480⟩,⟨Z1428,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u87 87),Z1428,Z1428⟩,⟨bk107.1.2.2.2.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3075,(zp false [20,29,39] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1605,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1605,Z1605⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,9,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3255,(zp false [29,33,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z163,(zb 20 0 (by decide)),Z163,Z163⟩,⟨(R u88 Z1136 88),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1884,(zp false [6,53] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z331,(zb 42 1 (by decide)),Z331,Z331⟩,⟨Z1340,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1340,Z1340⟩,⟨(R u56 Z2055 56),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2958,(zp false [17,53,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z512,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z512,Z512⟩,⟨(R u93 Z1503 93),(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3104 u92 92),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u88 Z1653 88),(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u56 Z3282 56),(zp false [30,53,63] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 63 1 [61,59,31] (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z172,(zb 20 5 (by decide)),Z172,Z172⟩,⟨Z1160,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1160,Z1160⟩,⟨Z1889,(zp false [9,29] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨Z2731,(zp false [9,29,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),(m.conC 4 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1351,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1351,Z1351⟩,⟨Z2076,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2076,Z2076⟩,⟨Z2968,(zp false [18,20,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1510 93),(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [24,30,57] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 10 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z941,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z941,Z941⟩,⟨Z1776,(zp false [3,24] [46] 0 1 (by decide)),Z1776,Z1776⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,53,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 27 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R u88 (R Z1251 u87 87) 88) u120 120)⟩,⟨Z1964,(zp false [17,30] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2782 u120 120),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z380,(zb 55 2 (by decide)),Z380,Z380⟩,⟨Z1385,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨Z2176,(zp false [29,54] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2991,(zp false [18,29,51] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1544 u22 22) u29 29),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3185,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 9 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z998,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z998,Z998⟩,⟨bk107.1.2.1.1.1,(zp false [5,18] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z270 u22 22),(zb 33 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1299 93),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,(zp false [18,51] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 59 5 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1417,(R (R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1417,Z1417⟩,⟨Z2206,(zp false [39,51] [40] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,57,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1580,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1580,Z1580⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3211,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1091 u87 87),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,(zp false [5,63] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2679 u84 84) u120 120),(zp false [9,17,63] [] 0 0 (by decide)),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z300,(zb 38 2 (by decide)),Z300,Z300⟩,⟨Z1321,(zp true [14,26,31] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2034,(zp false [20,53] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨(R u56 (R Z2866 u24 24) 56),(zp false [17,30,51] [] 0 0 (by decide)),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z489,(R (R (zp true [7,47] [16] 0 0 (by decide)) u48 48) u112 112),Z489,Z489⟩,⟨Z1433,(R (R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1433,Z1433⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3080,(zp false [20,33,63] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1617,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1617,Z1617⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3263,(zp false [29,39,63] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u120 120),(zp false [33,53,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z905 u22 22),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1731,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z180,(zb 22 4 (by decide)),Z180,Z180⟩,⟨Z1164,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z1913,(zp false [9,53] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨(R u56 Z2745 56),(zp false [9,39,63] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z352 u87 87),(zb 48 4 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1355 u92 92),(zp true [14,61,62] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2975,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1516 93),(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [24,51,57] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z959,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨Z1780,(zp false [3,29] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 29 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1258,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1258,Z1258⟩,⟨Z1969,(zp false [17,51] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨Z2787,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z386,(zb 57 0 (by decide)),Z386,Z386⟩,⟨Z1400,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1400,Z1400⟩,⟨Z2180,(zp false [29,63] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z2996,(zp false [18,30,51] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1549 93),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3197,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 9 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1005,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1005,Z1005⟩,⟨Z1841,(zp false [5,29] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨Z2628,(zp false [6,29,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z276,(zb 33 5 (by decide)),Z276,Z276⟩,⟨Z1309,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1309,Z1309⟩,⟨Z1994,(zp false [18,63] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R u56 Z2843 56),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z455,(zb 61 1 (by decide)),Z455,Z455⟩,⟨Z1421,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1421,Z1421⟩,⟨bk43.2.1.1.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3052,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z696,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z696,Z696⟩,⟨Z1590,(zp true [26,31,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3236,(zp false [29,30,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z139,(zb 18 0 (by decide)),Z139,Z139⟩,⟨(R u88 Z1125 88),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1876,(zp false [6,20] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z314,(zb 41 0 (by decide)),Z314,Z314⟩,⟨Z1325,(zp true [14,31,38] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2044,(zp false [20,57] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z501,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),Z501,Z501⟩,⟨Z1437,(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),Z1437,Z1437⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3092,(zp false [20,51,63] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1628 16),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3268,(zp false [29,51,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z926,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z926,Z926⟩,⟨Z1756,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1756,Z1756⟩,⟨bk49.1.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 24 3 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1168,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1168,Z1168⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2768,(zp false [9,53,54] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z357,(zb 53 1 (by decide)),Z357,Z357⟩,⟨Z1360,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,30] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2983,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z565,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z565,Z565⟩,⟨Z1531,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1531,Z1531⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3171,(zp false [24,57,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 5 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1279 u29 29),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z1976,(zp false [17,57] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨Z2802,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u88 Z395 88),(zb 57 4 (by decide)),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1408 u92 92),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2198,(zp false [30,53] [46] 0 1 (by decide)),Z2198,Z2198⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,39,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [47,62] [16] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1558,(zp true [25,26,59] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk109.1.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3202,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 13 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1042,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨Z1853,(zp false [5,33] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2647 56),(zp false [6,51,63] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z286,(zb 35 4 (by decide)),Z286,Z286⟩,⟨Z1313,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1313,Z1313⟩,⟨Z2017,(zp false [20,29] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2851 56),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z475,(zb 62 0 (by decide)),Z475,Z475⟩,⟨Z1425,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u22 22) u87 87),Z1425,Z1425⟩,⟨bk43.2.1.1.2.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3070,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩,⟨⟨Z764,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z764,Z764⟩,⟨(R u93 Z1601 93),(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,51,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3244,(zp false [29,33,39] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z160,(zb 18 4 (by decide)),Z160,Z160⟩,⟨(R u88 Z1133 88),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1880,(zp false [6,30] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z323,(zb 41 4 (by decide)),Z323,Z323⟩,⟨Z1333,(zp true [14,31,62] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2049,(zp false [24,57] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2942,(zp false [17,51,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1495 93),(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2241 107),(zp false [3,17,18] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3101 u92 92),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1641 16),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,18,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u56 Z3275 56),(zp false [29,54,63] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 3 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z932 u84 84),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1771,(zp false [3,17] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z194,(zb 26 3 (by decide)),Z194,Z194⟩,⟨(R Z1173 u24 24),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1955,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2778,(zp false [17,18,29] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z364 16),(zb 54 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1381,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2987,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1540 u22 22) u29 29),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,⟨(R u45 Z2312 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3180,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 5 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z991,(zp true [11,26,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,6] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z262,(zb 31 3 (by decide)),Z262,Z262⟩,⟨(R u93 Z1286 93),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1983,Z1983⟩,⟨Z2830,(zp false [17,24,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1412,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨Z2202,(zp false [33,39] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,51,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z674 16),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1572,(zp true [25,37,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨Z2329,(zp false [3,29,63] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3207,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 14 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1067 u22 22) u29 29),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1862,(zp false [5,53] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2668,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2668,Z2668⟩⟩,⟨⟨(R Z295 u78 78),(zb 37 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1317,Z1317⟩,⟨Z2025,(zp false [20,33] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2861 56),(zp false [17,29,53] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z483,(zb 62 3 (by decide)),Z483,Z483⟩,⟨Z1429,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u87 87),Z1429,Z1429⟩,⟨bk107.1.2.2.2.1.2,(zp false [54,63] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3076,(zp false [20,29,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,9,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3258,(zp false [29,39,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z164,(zb 20 1 (by decide)),Z164,Z164⟩,⟨(R u88 Z1137 88),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1885,(zp false [6,54] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,29,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z333,(zb 42 2 (by decide)),Z333,Z333⟩,⟨Z1341,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1341,Z1341⟩,⟨(R u56 Z2059 56),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2959,(zp false [17,53,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1504 93),(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [24,29,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u88 Z1660 88),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.1.1.2.1.1,(zp false [5,24,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R Z3287 u48 48),(zp false [30,54,63] [] 0 0 (by decide)),(R Z3287 u48 48),(R Z3287 u48 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
