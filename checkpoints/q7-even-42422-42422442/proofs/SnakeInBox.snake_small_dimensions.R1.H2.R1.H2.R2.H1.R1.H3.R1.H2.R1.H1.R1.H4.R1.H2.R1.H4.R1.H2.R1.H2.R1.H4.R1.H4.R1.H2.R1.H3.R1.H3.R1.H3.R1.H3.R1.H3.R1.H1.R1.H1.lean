import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 4362330141) (lf 810731499300388888) (lf 4362330141) (lf 4362330141)) (node (lf 69823216672799) (lf 139649654702126) (lf 69823216672799) (lf 69823216672799)) (node (lf 876611) (lf 8560054953404329705510) (lf 876611) (lf 876611))) (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 1134993975837704220) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 1044939574134423612) (lf 7181262891) (lf 7181262891))) (node (node (lf 113810124955783) (lf 1597480) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477585) (lf 810742501530304542) (lf 4362477585) (lf 4362477585)) (node (lf 44535523139599) (lf 936823494652952584) (lf 44535523139599) (lf 44535523139599)) (lf 16443662515)) (node (node (lf 117110136316053) (lf 1134986279256391696) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 837768498280611892) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 738671706776043540) (lf 974871) (lf 974871)) (lf 141304358985919))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6862999526919656341528) (lf 1466531) (lf 1466531)) (node (lf 140200551866543) (lf 9371873829932193398836) (lf 140200551866543) (lf 140200551866543)) (node (lf 8929278100447367282850) (lf 8781695105466144456742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 138550008840220) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 97862105399346) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 1062977062656868412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288473615) (lf 13423370312) (lf 3288473615) (lf 3288473615)) (node (lf 133603213615283) (lf 98966650126366) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071971074416623758) (lf 639588116927201292) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1135041811574325428)) (node (node (lf 10268893319) (lf 9297942718657935556624) (lf 10268893319) (lf 10268893319)) (node (lf 34638576115755) (lf 13423181896) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 1044916484390223892) (lf 1777877) (lf 1777877)) (lf 17249067261))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 7527109335172172431384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575601) (lf 138550679928886) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 9445795908718429044778) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 12080021532) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 1153055653616320595) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 9445831948510564352062) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559503) (lf 6641512492847125954576) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325524299813) (lf 109961766567966) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858284177) (lf 801717703512834060) (lf 114912858284177) (lf 114912858284177)) (lf 16980599027)) (node (node (lf 972861642219094152) (lf 9371810759746200797200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 7822230230848925761582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 9445804903823055896596) (lf 1810587) (lf 1810587)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3293515) (lf 11208417415) (lf 11208417415)) (node (lf 10994520702000933650442) (lf 113259898847256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125908377215173) (lf 7600959383852160712768) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 9445615768031868780592) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 10939924496) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458745999) (lf 1144024264971190300) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323595) (lf 738665109706276872) (lf 130306155323595) (lf 130306155323595)) (node (lf 8657952817) (lf 9445831974898843418734) (lf 8657952817) (lf 8657952817))) (node (node (lf 7748434236364146507923) (lf 1134986279256293392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 12214255656) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 765690006005432334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 114852675792886373586534460)) (node (node (lf 4093878293) (lf 819738698689249304) (lf 4093878293) (lf 4093878293)) (node (lf 35738356244511) (lf 105564793733166) (lf 35738356244511) (lf 35738356244511)) (node (lf 2072797) (lf 9445534696641506197540) (lf 2072797) (lf 2072797)) (lf 3375389)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 1946361873) (lf 783720903363379224) (lf 1946361873) (lf 1946361873)) (node (lf 106115691405471) (lf 9297978767246163886132) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 8560081975002093977638) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 105557411561500) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 138552156323916) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1153025966801928252) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 864786790463569966) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106114751783057) (lf 1135001674701570078) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644900102929465358) (lf 1152996279987961864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157)) (node (node (lf 954862087250813074) (lf 837764098355052560) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953510041) (lf 1144013272942362676) (lf 12953510041) (lf 12953510041)) (node (lf 2023641) (lf 747678906030800916) (lf 2023641) (lf 2023641)) (lf 140204578824383))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 7822230218754297856024) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 9372080995515052818484) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 792726996932493354) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 837765192095219740) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 127550328823868) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 1071986461069115452) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361882121) (lf 14228676692) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273753084066) (lf 100066161770526) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465229) (lf 6493920523659648335884) (lf 5436465229) (lf 5436465229)) (lf 16577880247)) (node (node (lf 10671546503) (lf 98965710602256) (lf 10671546503) (lf 10671546503)) (node (lf 94905178115550791936065562) (lf 1144026467081896012) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777817) (lf 1153002877057728532) (lf 1777817) (lf 1777817)) (lf 141304291885248))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 9371783742546483036184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922736) (lf 9371810782835944980538) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 936845484885508144) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015240155279) (lf 1135007169977434140) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197963) (lf 6493884492663606050824) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712696983758) (lf 9445795923012080205892) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114910844559497) (lf 83572547584016) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363716799950764670996) (lf 113260301500446) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14027432081) (lf 1098955282677465100) (lf 14027432081) (lf 14027432081)) (lf 17114816699)) (node (node (lf 3959676955) (lf 7600977371862391160848) (lf 3959676955) (lf 3959676955)) (node (lf 33539064504349) (lf 7084369475098456277038) (lf 33539064504349) (lf 33539064504349)) (node (lf 1663131) (lf 7010510435711887654948) (lf 1663131) (lf 1663131)) (lf 3293453))) (node (node (node (lf 22541129293831) (lf 3457357) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816082665643) (lf 9371900836136794882072) (lf 102816082665643) (lf 102816082665643)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 9445669811227397324848) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 13825064988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 9445471630853560107016) (lf 114912724033677) (lf 114912724033677)) (lf 8657936433)) (node (node (lf 29139004497941) (lf 6420178585559972954128) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503480342) (lf 900825483422728232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406084) (lf 801718803024461838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153060609606975708)) (node (node (lf 85837127663780156267462668) (lf 954846689523630104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823350956087) (lf 7600977388355065577518) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 1071946878650122276) (lf 778319) (lf 778319)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 1597573) (lf 1597573)) (node (lf 1297071879068286992) (lf 1135001674298916888) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 140200686117047) (lf 105565196386356) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 855775192826740774) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3391835) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062946280693907596) (lf 327708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99135754527527676485877828) (lf 138552290541646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 1071964470836232252) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 6862972508620426952734) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 8781587002582412951560) (lf 114912858267791) (lf 114912858267791)) (lf 139104664461493)) (node (node (lf 1237015) (lf 1135001673762045968) (lf 1237015) (lf 1237015)) (node (lf 12215287960) (lf 1135007173199233078) (lf 12215287960) (lf 12215287960)) (node (lf 2023623) (lf 8781442893991406600212) (lf 2023623) (lf 2023623)) (lf 1153061708850118846))) (node (node (node (lf 2483200005) (lf 3506491) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 6863008534118911098904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9371810785588751483038) (lf 9371783759039157452854) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778560549) (lf 8707664936990316838954) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810447) (lf 927837185984806940) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 130856044576828) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413527748780) (lf 1153055653616320572) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3288473609) (lf 16913031292) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 738667308729532428) (lf 5436448841) (lf 5436448841)) (lf 1144050111280365750)) (node (node (lf 1677893641) (lf 9297978747454954586128) (lf 1677893641) (lf 1677893641)) (node (lf 138001528610987) (lf 14228488276) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 8560172037099036901396) (lf 680011) (lf 680011)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 9298023787849274884120) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 7822347331036307374138) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1098975073886765104) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1135009369000722460) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 6493893499862860808200) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712428351662) (lf 9445804936808404729936) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 936845489248256136) (lf 79167521783824) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 942163) (lf 8707908114877520871436) (lf 942163) (lf 942163)) (lf 70926889558125)) (node (node (lf 12550660251) (lf 116557896908816) (lf 12550660251) (lf 12550660251)) (node (lf 68723839311925) (lf 7379535394676855488558) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820749) (lf 9445498667844487168036) (lf 6241820749) (lf 6241820749)) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 86864103194652) (lf 129205167055019) (lf 129205167055019)) (node (lf 1630279) (lf 9298077857433082495048) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 855781789896507442) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387271) (lf 95662008287260) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622121) (lf 16912449564) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886822541) (lf 8560036922513145774088) (lf 130305886822541) (lf 130305886822541)) (lf 8657707057)) (node (node (lf 46732801187861) (lf 7084261372214724771856) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388723) (lf 13422362664) (lf 16577388723) (lf 16577388723)) (node (lf 9003002017000365523092) (lf 1098956382189092878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 105014032031887) (lf 711652306692849688) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148527) (lf 7822347324439237607470) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248755921) (lf 9445588739837034741796) (lf 17248755921) (lf 17248755921)) (lf 3293473)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 7822203197156533583896) (lf 417827) (lf 417827)) (node (lf 105015911309487) (lf 9298077846437966217268) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925315) (lf 8781505954281794551846) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 112161729380380) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595147973) (lf 139652204838996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693645) (lf 1062963868517138492) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898509) (lf 12885450816) (lf 44531361898509) (lf 44531361898509)) (node (lf 63225878470707) (lf 6862999530218191224862) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532684431) (lf 9003074032256896827400) (lf 131405532684431) (lf 131405532684431)) (lf 1135041812513980596)) (node (node (lf 3691241495) (lf 6862972500923845558288) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 12483657786) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 9002812830075578630164) (lf 1777753) (lf 1777753)) (lf 70927023841345))) (node (node (node (lf 10000343173) (lf 3326269) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9297978751853001097240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8657575999) (lf 112162400469046) (lf 8657575999) (lf 8657575999)) (node (lf 15638241445) (lf 1153014971685634090) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 1144009971319816220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 140746078969916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8523735119) (lf 9445777905315035807806) (lf 8523735119) (lf 8523735119))) (node (node (lf 97316511015053) (lf 5829855753602429288464) (lf 97316511015053) (lf 97316511015053)) (node (lf 29140480991253) (lf 9371783745845017919518) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 792710504258076684) (lf 114912858317001) (lf 114912858317001)) (lf 8523833459)) (node (node (lf 10268893321) (lf 9297996761853464100880) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078634) (lf 1144052855360962684) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 9003056024455457079316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 9298059816646293913624) (lf 57727649128485) (lf 57727649128485)) (node (lf 55530505183301) (lf 9371900854828492554298) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 8560145030894435418160) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 3342721) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384971407) (lf 1144019866924613660) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 8559955857719852957704) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8657952873) (lf 9445831971600308535400) (lf 8657952873) (lf 8657952873))) (node (node (lf 10134659219) (lf 864770297587531792) (lf 10134659219) (lf 10134659219)) (node (lf 16443154581) (lf 11677319208) (lf 16443154581) (lf 16443154581)) (node (lf 1990867) (lf 9002677718788222386190) (lf 1990867) (lf 1990867)) (lf 114852675792889672658419804)) (node (node (lf 1946378253) (lf 711652306021744664) (lf 1946378253) (lf 1946378253)) (node (lf 11658900736126696767540) (lf 102266258800686) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6241755165) (lf 8560081973902582349860) (lf 6241755165) (lf 6241755165)) (lf 3375385))) (node (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695749628042) (lf 864777994168942620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503794375) (lf 116561655005256) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 1153019369732145202) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198713999) (lf 1597468) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362477615) (lf 819741997224230942) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 792708305234821128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577380158383141290032)) (node (node (lf 99516071190675) (lf 810727101253877776) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577388711) (lf 14227767336) (lf 16577388711) (lf 16577388711)) (node (lf 680007) (lf 9445777878926756741134) (lf 680007) (lf 680007)) (lf 115457138711701987074490430)) (node (node (lf 104464276177038) (lf 7822131139562495524888) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216705583) (lf 116559910174766) (lf 69823216705583) (lf 69823216705583)) (node (lf 17181671632) (lf 8781695104366632828964) (lf 17181671632) (lf 17181671632)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 2080579601) (lf 864774695634141208) (lf 2080579601) (lf 2080579601)) (node (lf 69823216607263) (lf 9372080992216517935150) (lf 69823216607263) (lf 69823216607263)) (node (lf 106994141370981130044981282) (lf 792724797909237798) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3539285) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 1144001175226662940) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 113263388508236) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1062953972912341052) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198828687) (lf 1409059) (lf 113811198828687) (lf 113811198828687)) (node (lf 11215908654132681310224) (lf 918828892587393054) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 61028331806735) (lf 1044909887320457224) (lf 61028331806735) (lf 61028331806735)) (lf 16577880243)) (node (node (lf 117110136283269) (lf 1143993478645350416) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 918833291573428276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 8560027921910960783380) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358953199))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 10773132748219717271556) (lf 7084360455804573614104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140200551866527) (lf 116560312827956) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 9445777892120896274470) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 139649520484380) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 97862910705714) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 1071984262045827132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957263) (lf 13691805772) (lf 5435957263) (lf 5435957263)) (node (lf 102816619585683) (lf 9297969747952281223198) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071970524325265550) (lf 9445372553860781031436) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023543)) (node (node (lf 12282175639) (lf 9371729694952907980816) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 927853684967718988) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368585) (lf 1062930883168141332) (lf 14564368585) (lf 14564368585)) (lf 141304359002305))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 7822257240352062128152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17248559295) (lf 139650191573046) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 9445804915917683802154) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221931) (lf 837769590141796380) (lf 131403519221931) (lf 131403519221931)) (node (lf 99740291179273090748661770) (lf 5239505895649074839560) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485231) (lf 8560226106682844512324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316510998665) (lf 6715299469142098378768) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325524299797) (lf 9298059819944828796958) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448465) (lf 936825693676208140) (lf 14027448465) (lf 14027448465)) (lf 16980598971)) (node (node (lf 1269787) (lf 7527172381168909221904) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 98967723868206) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056403) (lf 9445831925420820168724) (lf 2056403) (lf 2056403)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 9298086838244058185752) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274569) (lf 8560226095687728234544) (lf 7047274569) (lf 7047274569))) (node (node (lf 81604190059559036492267526) (lf 9664225296) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 927853678659469340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 7010501413119470108680) (lf 114912724082829) (lf 114912724082829)) (lf 7449747505)) (node (node (lf 1220629) (lf 1143993478645252112) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 1144014369366392872) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762089264516544363790356) (lf 792711603769704462) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304224768245)) (node (node (lf 4093878285) (lf 864774695634042904) (lf 4093878285) (lf 4093878285)) (node (lf 69823350956091) (lf 109962840309806) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 855774093315112996) (lf 14832804045) (lf 14832804045)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 4362313753) (lf 810742501127651352) (lf 4362313753) (lf 4362313753)) (node (lf 140200686117051) (lf 102266661453876) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876163) (lf 8781442903887011250214) (lf 1876163) (lf 1876163))) (node (node (lf 684626317392527492) (lf 3473751) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792728653582860428) (lf 109955994943516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535120437257) (lf 139651667968076) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 936856480001851452) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574581174410) (lf 13087703092) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 106114751766673) (lf 1144008873956327454) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929432590) (lf 7674701293364533772296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329300565)) (node (node (lf 7822230218758660702340) (lf 918828891647868944) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953493657) (lf 837769597792239670) (lf 12953493657) (lf 12953493657)) (node (lf 1777815) (lf 9445480644649884631060) (lf 1777815) (lf 1777815)) (lf 1153061709118619886))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551768223) (lf 7084387493895012302902) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693605) (lf 7010555475006696325162) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 864786790262095900) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 127550328922172) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598572) (lf 1099008059235991612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288473613) (lf 1144030862041055267) (lf 3288473613) (lf 3288473613)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 8559955859918876213260) (lf 5436465225) (lf 5436465225)) (lf 17114783975)) (node (node (lf 12282224791) (lf 9297969740255699828752) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124557991190806554) (lf 13825835086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 8781505944386189901844) (lf 14564270233) (lf 14564270233)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 7379562404179991855128) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 7822320309438543102010) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1044931877553012784) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 1144014369366392860) (lf 131404458762415) (lf 131404458762415)) (node (lf 8634004080183119200394) (lf 630578718649188360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983726) (lf 9445804930211334963268) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 792713258540826760) (lf 9297843639466133225488) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170917) (lf 116558836432926) (lf 12148170917) (lf 12148170917)) (node (lf 14027399313) (lf 9445615748240659480588) (lf 14027399313) (lf 14027399313)) (lf 16846250171)) (node (node (lf 3959644179) (lf 112159850332176) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 100067235512366) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056347) (lf 7674593222366639472676) (lf 2056347) (lf 2056347)) (lf 3162383))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204361732267) (lf 138548666662936) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412634141899923931268) (lf 138551351017536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 9445777897618454413360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 954852741401444376) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 1144027563506122780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 6494001586253917896712) (lf 121510062301325) (lf 121510062301325)) (lf 8657903697)) (node (node (lf 46731190542357) (lf 6641539514444890226704) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292339) (lf 918839882200645672) (lf 12819292339) (lf 12819292339)) (node (lf 8117540287063797563540) (lf 936826793187835918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153060609606910172)) (node (node (lf 1302559) (lf 10200776728) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 112161863598126) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 1098968476816998436) (lf 1040479) (lf 1040479)) (lf 3408159)))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 106115691307167) (lf 109963242962996) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892547) (lf 1062940778772791334) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609030) (lf 3473755) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062944631225090188) (lf 138546786926620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99135164195684672269221896) (lf 139651802185806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 1098986069003108412) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 927847087293972544) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 7084333437505344225310) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 9002947931467330224136) (lf 131405666967695) (lf 131405666967695)) (lf 139104664330421)) (node (node (lf 2080579607) (lf 1144008873016803344) (lf 2080579607) (lf 2080579607)) (node (lf 12886392984) (lf 1144014372453990454) (lf 12886392984) (lf 12886392984)) (node (lf 1630359) (lf 9002803822876323872788) (lf 1630359) (lf 1630359)) (lf 1148555360443678910))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 7084369463003828371480) (lf 30239724216359) (lf 30239724216359)) (node (lf 9371806279240076607646) (lf 105565330604086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15906709733) (lf 1062942977796046890) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932933) (lf 3506545) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637770711055) (lf 954858784151683100) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 134148203896892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 7674728344649111994430) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 17046986878) (lf 5435957257) (lf 5435957257)) (node (lf 33538661834789) (lf 7822257243650597011486) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535388905489) (lf 6494001588452941152268) (lf 44535388905489) (lf 44535388905489)) (lf 2056315)) (node (node (lf 10330573011789929414664) (lf 9371765723749927010320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 1135023665873649748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 9445615752638705991700) (lf 1007691) (lf 1007691)) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128487) (lf 9371810764144247308312) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 113262180548666) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1153018270220517424) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384971431) (lf 1144016568389681180) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 639585917903945736) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 9003074085033454960744) (lf 7449976937) (lf 7449976937))) (node (node (lf 936845489248239752) (lf 94567663894544) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573461) (lf 1409064) (lf 134702322573461) (lf 134702322573461)) (node (lf 679955) (lf 9445795892225754628108) (lf 679955) (lf 679955)) (lf 70926889558077)) (node (node (lf 12550627475) (lf 138548129792016) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 7527109347266800336942) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 792723698397610020) (lf 8389369941) (lf 8389369941)) (lf 3424531))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 94568603435036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302198343) (lf 7822347338732888768584) (lf 5302198343) (lf 5302198343)) (node (lf 15638249672) (lf 1062947375842558002) (lf 15638249672) (lf 15638249672))) (node (node (lf 113809185431687) (lf 286748) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941189333009) (lf 17046683676) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132676) (lf 8781397851398063046664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577380159482921549904)) (node (node (lf 83417800140907063963435012) (lf 86871082516496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819292327) (lf 13690830888) (lf 12819292327) (lf 12819292327)) (node (lf 729159) (lf 1152999578522845198) (lf 729159) (lf 729159)) (lf 115457138711704186634747998)) (node (node (lf 87421510402190) (lf 774706007527112728) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638576148511) (lf 113261375242286) (lf 34638576148511) (lf 34638576148511)) (node (lf 140752254075088) (lf 9445615761434799013924) (lf 140752254075088) (lf 140752254075088)) (lf 3178789)))) (node (node (node (node (lf 1597579) (lf 3506485) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 9371864822732938641460) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 9002866883166711824422) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 113261241024540) (lf 26941189349391) (lf 26941189349391)) (node (lf 110514274869385) (lf 9372081013107238862932) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501005) (lf 1071971067906097212) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973577) (lf 13087801408) (lf 1140973577) (lf 1140973577)) (node (lf 102816619602099) (lf 7084360459103108497438) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071971074416656582) (lf 9445795890026731372552) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1135041812513849524)) (node (node (lf 3691175943) (lf 7084333429808762830864) (lf 3691175943) (lf 3691175943)) (node (lf 34638710399019) (lf 1135009372222488634) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 9445534687845413175316) (lf 5973385289) (lf 5973385289)) (lf 8658083905))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 9371765728147973521432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575997) (lf 7822347328837284118582) (lf 8657575997) (lf 8657575997)) (node (lf 16443613413) (lf 8707718980185845383210) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474236461066) (lf 3219847) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 91277957943850287122137102) (lf 837768490630152220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769480) (lf 1099005866588143720) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523735087) (lf 8781713133058793504830) (lf 8523735087) (lf 8523735087))) (node (node (lf 114908697059469) (lf 684626310882066448) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412517) (lf 105563719991326) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 7674638245168773726220) (lf 14027448525) (lf 14027448525)) (lf 8523833451)) (node (node (lf 10268876937) (lf 9371783738148436525072) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 6715425586424339398702) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 9445777882225291624468) (lf 1810643) (lf 1810643)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 138550948364346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 8781505959779352690736) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863553039) (lf 878285499884830736) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 918844280247222300) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 9445399573259522048008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 9003083094431732973676) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403094675) (lf 900799095143366672) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 1144009971319816232) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 738668408241160206) (lf 1728659) (lf 1728659)) (lf 114852675792889672658419772)) (node (node (lf 15944730714125) (lf 83565568294936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 9445525689442251440164) (lf 8389369885) (lf 8389369885)) (lf 3408153))) (node (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 918821190502694940) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 9371900862525073948744) (lf 13490512007) (lf 13490512007)) (node (lf 7315742795) (lf 8707718984583891894322) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719377) (lf 864777994169024542) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 7010555456314998652936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679219)) (node (node (lf 117108257235091) (lf 864770297587630096) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 16912449576) (lf 105015642841255) (lf 105015642841255)) (node (lf 974931) (lf 9445795893325266255886) (lf 974931) (lf 974931)) (lf 115457101795695841518534718)) (node (node (lf 855771350710796430) (lf 86871619387416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705567) (lf 9298113871936450363438) (lf 69823216705567) (lf 69823216705567)) (node (lf 17181638864) (lf 9003074047650059616292) (lf 17181638864) (lf 17181638864)) (lf 3326245))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 90119) (lf 90119)) (node (lf 4362330137) (lf 954846689523728408) (lf 4362330137) (lf 4362330137)) (node (lf 106115691405495) (lf 6863008549512073887796) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892581) (lf 7010555472807673069606) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3359063) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 95660598951964) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 9298086866831360507980) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 1071961172301299772) (lf 16846266603) (lf 16846266603))) (node (node (lf 6420178585566483398790) (lf 1409187) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783085) (lf 927836091842150430) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465414) (lf 1062924286098374664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846315699)) (node (node (lf 810731505810817156) (lf 810742500590780432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953510069) (lf 927840490828185652) (lf 12953510069) (lf 12953510069)) (node (lf 1777875) (lf 9002749779680795328532) (lf 1777875) (lf 1777875)) (lf 141304358953151))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 7527082313574408159256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015642808479) (lf 138550545711156) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258181) (lf 9445804913718660546598) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 810743593928343580) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 104459175182396) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307497500845) (lf 1099005860212703292) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398543) (lf 13825761358) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213631667) (lf 6863008537417445982238) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 6051198665889813790732) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 10671546515) (lf 6715425569931664982032) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 13691617356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1071938082557100052) (lf 14564368537) (lf 14564368537)) (lf 17249067201))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 102264782405656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744817) (lf 105565599039546) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 855780690384879664) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524477583) (lf 864791188308672540) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214411) (lf 5460866824533992112136) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452463) (lf 8707908145663846449220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114908697043081) (lf 7084234350616960499728) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 1044912086343712780) (lf 14027432137) (lf 14027432137)) (lf 17114816755)) (node (node (lf 2080612379) (lf 7822320286348798918672) (lf 2080612379) (lf 2080612379)) (node (lf 35738222026781) (lf 9371756733043346669614) (lf 35738222026781) (lf 35738222026781)) (node (lf 1728667) (lf 6494001601647080685604) (lf 1728667) (lf 1728667)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 116558433779736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 8707800048277673082928) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370651179753903570950) (lf 13087408144) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 13690830876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 8560027915313891016712) (lf 112713566560397) (lf 112713566560397)) (lf 8657936489)) (node (node (lf 29139004465171) (lf 711647908646338576) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 12482723880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 7010555459613533536270) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304224719085)) (node (node (lf 6241361933) (lf 900803493189877784) (lf 6241361933) (lf 6241361933)) (node (lf 35738356211759) (lf 9298059828740921819182) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353237) (lf 1044925280483246116) (lf 16980353237) (lf 16980353237)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 4362313745) (lf 837764098891923480) (lf 4362313745) (lf 4362313745)) (node (lf 106115691372719) (lf 9371783757939645825076) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876131) (lf 9002803832771928522790) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907620) (lf 112155286634524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259970569) (lf 116562057658446) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1044942872669356092) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574581174406) (lf 954863187500105782) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105564995961004) (lf 6641611579735509680158) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858300559) (lf 8560145008904202862600) (lf 114912858300559) (lf 114912858300559)) (lf 68727329169461)) (node (node (lf 954862087049461892) (lf 927836090902626320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12886393012) (lf 918834391085056054) (lf 12886393012) (lf 12886393012)) (node (lf 1728711) (lf 9445498659048394145812) (lf 1728711) (lf 1728711)) (lf 1153061709118619838))) (node (node (node (lf 2483134469) (lf 3440955) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 9297969744653746339864) (lf 125905692565637) (lf 125905692565637)) (node (lf 9371810785588751548590) (lf 7822257256844736544822) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7852564549) (lf 9445525692740786323498) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 900815587817930780) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013001) (lf 129756532932668) (lf 119311039013001) (lf 119311039013001)) (node (lf 1067481769849749676) (lf 1153051255569743932) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957261) (lf 1144030862041055299) (lf 5435957261) (lf 5435957261)) (node (lf 8929061900174174208146) (lf 7084387480700872769566) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 9002677717688710758412) (lf 44535523123217) (lf 44535523123217)) (lf 17114783927)) (node (node (lf 6715326495144419672198) (lf 7084369458605781860368) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 1135020367338766414) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 9002866873271107174420) (lf 761931) (lf 761931)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 7822284261949826400280) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 109963645616186) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1062946276330930224) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 864793387331960860) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 8559919828922833928200) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 8707908152260916215888) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 936828446616682632) (lf 9371630615761105649680) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170901) (lf 9371900839435329765406) (lf 12148170901) (lf 12148170901)) (node (lf 941365585509941392) (lf 8707800028486463782924) (lf 941365585509941392) (lf 941365585509941392)) (lf 9372081034555501134010)) (node (node (lf 10671579283) (lf 113259361976336) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860061) (lf 9297978763947629002798) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126020867216195738) (lf 8560036937906308562980) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3211535))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 139648178307096) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 139650862661696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638249700) (lf 9445795912016963928112) (lf 15638249700) (lf 15638249700))) (node (node (lf 113809185431691) (lf 13087473688) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959233624260750) (lf 14227767324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 747672308961034248) (lf 130306155323533) (lf 130306155323533)) (lf 8657903665)) (node (node (lf 46732801155093) (lf 6715326490739862650896) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388647) (lf 12885426216) (lf 12282388647) (lf 12282388647)) (node (lf 9003002018649834406036) (lf 1062927584633257998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1139548161054703836)) (node (node (lf 4228112399) (lf 1134990677302804504) (lf 4228112399) (lf 4228112399)) (node (lf 69823350956079) (lf 9298077843139431333934) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 1153011673150750756) (lf 778271) (lf 778271)) (lf 3473695)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 6715398552731947221016) (lf 319523) (lf 319523)) (node (lf 140200686117039) (lf 9298059832039456702516) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892515) (lf 1098969576328626214) (lf 1892515) (lf 1892515))) (node (node (lf 900803498022609028) (lf 3490139) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062946280693858444) (lf 100067101294620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99135754527527676485877768) (lf 9372081009808703979598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 1153029265336860732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973581) (lf 12885426211) (lf 1140973581) (lf 1140973581)) (node (lf 32439150206995) (lf 95668115193886) (lf 32439150206995) (lf 32439150206995)) (node (lf 113813078204559) (lf 8781695088973470040072) (lf 113813078204559) (lf 113813078204559)) (lf 134705544077493)) (node (node (lf 3691192343) (lf 6641611572038928285712) (lf 3691192343) (lf 3691192343)) (node (lf 12886376600) (lf 918836590108311610) (lf 12886376600) (lf 12886376600)) (node (lf 2023575) (lf 9445525680646158417940) (lf 2023575) (lf 2023575)) (lf 2105473))) (node (node (node (lf 4630814725) (lf 3178813) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546759) (lf 7822239225953552613400) (lf 30239321546759) (lf 30239321546759)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1071950177185005610) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049777679) (lf 11677319196) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 134154579509308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960527) (lf 8707800055974254477374) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 17047249022) (lf 5436219409) (lf 5436219409)) (node (lf 33538661834773) (lf 102265185058846) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448785) (lf 747674507984289804) (lf 5436448785) (lf 5436448785)) (lf 8523849851)) (node (node (lf 84122774184073) (lf 7084387473004291375120) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 16912842876) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 8781587009179482718228) (lf 614427) (lf 614427)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 116560715481146) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 7231979457584931782704) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 927847081589604380) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 6124985639985762959368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8657952877) (lf 9445795942803289505896) (lf 8657952877) (lf 8657952877))) (node (node (lf 3422724115) (lf 783705503086903312) (lf 3422724115) (lf 3422724115)) (node (lf 12148056213) (lf 819750793317302312) (lf 12148056213) (lf 12148056213)) (node (lf 1745107) (lf 9445831921022773657612) (lf 1745107) (lf 1745107)) (lf 70926889492541)) (node (node (lf 12550627467) (lf 139647641436176) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 7600896323561772761134) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820701) (lf 7010555471708161441828) (lf 6241820701) (lf 6241820701)) (lf 3178773))) (node (node (node (lf 79791760533807327459983364) (lf 3490127) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 783713199668314140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6912811079) (lf 113263120072776) (lf 6912811079) (lf 6912811079)) (node (lf 15638233288) (lf 1071954575231516722) (lf 15638233288) (lf 15638233288))) (node (node (lf 96217938927759) (lf 1335324) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719401) (lf 783713199668396062) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 9002758780282980319240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13577380159482921353264)) (node (node (lf 83418980732527781374738436) (lf 9297870661063897497616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577454263) (lf 954876376337989672) (lf 16577454263) (lf 16577454263)) (node (lf 974937) (lf 7674701296663068655630) (lf 974937) (lf 974937)) (lf 115457138711704186634616894)) (node (node (lf 104464276209814) (lf 6641539518842936737816) (lf 104464276209814) (lf 104464276209814)) (node (lf 69823216705591) (lf 9298086850338686091310) (lf 69823216705591) (lf 69823216705591)) (node (lf 14765719760) (lf 8560226089090658467876) (lf 14765719760) (lf 14765719760)) (lf 3195173)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 9297942723055982067736) (lf 1368227) (lf 1368227)) (node (lf 140200551866551) (lf 113261777895476) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990851) (lf 9445588740936546369574) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3228003) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060971) (lf 116559775957020) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 139654889193596) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590604) (lf 1098992666072973372) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175854089) (lf 1144019869408149568) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617462112403) (lf 7527082316872943042590) (lf 100617462112403) (lf 100617462112403)) (node (lf 936862535504150670) (lf 9445831918823750402056) (lf 936862535504150670) (lf 936862535504150670)) (lf 1103514964915290292)) (node (node (lf 10268893331) (lf 7600842263873569800208) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 1144016571477246010) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 855765297222090772) (lf 5973385241) (lf 5973385241)) (lf 8658067521))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7084387477402337886232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575985) (lf 113261912113206) (lf 8657575985) (lf 8657575985)) (node (lf 15906676933) (lf 9445588743135569625130) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474236461060) (lf 3375485) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318524510375) (lf 918833285130780700) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 1153051255569743955) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449731119) (lf 9445795919713545322558) (lf 7449731119) (lf 7449731119))) (node (node (lf 97316511015049) (lf 774702708455309328) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412501) (lf 9298023791147809767454) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 8560081960708442816524) (lf 114912858316945) (lf 114912858316945)) (lf 8523833403)) (node (node (lf 14563877013) (lf 7379562399781945344016) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998013082) (lf 6862999539014284247086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 9003074038853966594068) (lf 1810635) (lf 1810635)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 9298077831044803428376) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 9445588746434104508464) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794827) (lf 107212047613968) (lf 43432789794827) (lf 43432789794827)) (node (lf 131404458746023) (lf 13422362652) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 6125057697579801018376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944113) (lf 9445804952201567518828) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013707411) (lf 918813493921284112) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 837768490630152232) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 9445471634152094990350) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 33537051025421) (lf 94568200765464) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356244535) (lf 9371783754641110941742) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 801730897652367396) (lf 1810645) (lf 1810645)) (lf 3473689))) (node (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390292621) (lf 954849988058529820) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503843527) (lf 138551887888456) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 882809985133166652) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 13087522846) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477609) (lf 10603528222) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 8560081958509419560968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691)) (node (node (lf 99516071190661) (lf 954842291477217296) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 17046683688) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 9445831922122285285390) (lf 974919) (lf 974919)) (lf 141304358985975)) (node (node (lf 2080612377) (lf 9297870665461944008728) (lf 2080612377) (lf 2080612377)) (node (lf 34638307647519) (lf 9371900848231422787630) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 9445795905419894161444) (lf 843877) (lf 843877)) (lf 3162407))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362330129) (lf 10200875032) (lf 4362330129) (lf 4362330129)) (node (lf 106115691405487) (lf 100067638165556) (lf 106115691405487) (lf 106115691405487)) (node (lf 1925349) (lf 7674638259462424887334) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3408215) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 98959536488476) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 116561923440716) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1098982770468175932) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600770206283894702214) (lf 837765192699297838) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526737) (lf 11544018974) (lf 97318524526737) (lf 97318524526737)) (node (lf 100948774286038799349235726) (lf 1098953083654209544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9224480056519836713138)) (node (node (lf 954846693886673028) (lf 819749699845537808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282405017) (lf 12081004596) (lf 12282405017) (lf 12282405017)) (node (lf 1777863) (lf 9445471637450629873684) (lf 1777863) (lf 1777863)) (lf 141304358887615))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 7600869289869380583448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140200551833775) (lf 139650057355316) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258149) (lf 9445831935316424818726) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 819750793317302300) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 114354779979836) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127393965) (lf 1153049056546455612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957193) (lf 13826023502) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 7084369466302363254814) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 6124985642184786214924) (lf 44535523156041) (lf 44535523156041)) (lf 17114783987)) (node (node (lf 12282159251) (lf 6862999522521609830416) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1135019267827138636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777865) (lf 1098959680723976212) (lf 1777865) (lf 1777865)) (lf 17249050817))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 9297996766251510611992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17248559281) (lf 9298023806540972556346) (lf 17248559281) (lf 17248559281)) (node (lf 9003074085041038983332) (lf 882802288551755824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 12214255644) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 6124949611188743929864) (lf 15772262603) (lf 15772262603)) (node (lf 140203773255855) (lf 8781713136357328388164) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114910844559501) (lf 7822104113566684741648) (lf 114910844559501) (lf 114910844559501)) (node (lf 11363716799950764785684) (lf 9298077834343338311710) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912724066449) (lf 1062926485121630220) (lf 114912724066449) (lf 114912724066449)) (lf 17114816747)) (node (node (lf 3959660571) (lf 109960827043856) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 6863008546213539004462) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 747687702123823140) (lf 2056395) (lf 2056395)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 9298113859841822457880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172896167502018) (lf 113262583201856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047028777) (lf 8781587024572645507120) (lf 7047028777) (lf 7047028777))) (node (node (lf 81605370723237347941498886) (lf 107212584484888) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 1144026463994478620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 8781388844198808289288) (lf 130306155323589) (lf 130306155323589)) (lf 7315726417)) (node (node (lf 46731190509587) (lf 774706006990241808) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 1144016568389681192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 9445525677347623534606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153060609606975724)) (node (node (lf 33537050976269) (lf 918817891967795224) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356211743) (lf 9371846805035894243374) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 1062939679261163556) (lf 16980353229) (lf 16980353229)) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 4362280977) (lf 11543969816) (lf 4362280977) (lf 4362280977)) (node (lf 106115691372703) (lf 7527136372163099492404) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 9445525690541763067942) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 113254932480028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 9371900865823608832078) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1062957271447273532) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574514024582) (lf 12483584058) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105564995960976) (lf 6715398556030482104350) (lf 105564995960976) (lf 105564995960976)) (node (lf 131405666967751) (lf 9445588724443871952904) (lf 131405666967751) (lf 131405666967751)) (lf 139104664576181)) (node (node (lf 954862087250813060) (lf 11543904272) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565331554456) (lf 12215222326) (lf 105565331554456) (lf 105565331554456)) (node (lf 1728663) (lf 792714902304587796) (lf 1728663) (lf 1728663)) (lf 1153061709118554302))) (node (node (node (lf 4630618117) (lf 3473723) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 9371756720948718764056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9371810785588751548574) (lf 102266795671606) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852564517) (lf 801734196187250730) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 61027123585067) (lf 918829986595848220) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035209) (lf 130849266360380) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930401964) (lf 1153052355081388092) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44533509398541) (lf 16912769148) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 7379535385880762466334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465169) (lf 9445399575458545303564) (lf 5436465169) (lf 5436465169)) (lf 16577781943)) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1144027566593523790) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 9445588731040941719572) (lf 1007709) (lf 1007709)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 105563317338136) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 112162668904506) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1071953475719888944) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015105904807) (lf 12482723868) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 9445363544462503018504) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696787118) (lf 8781713142954398154832) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 936845489248256140) (lf 711647907975233552) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16443154611) (lf 138549069316126) (lf 16443154611) (lf 16443154611)) (node (lf 696403) (lf 8781587004781436207116) (lf 696403) (lf 696403)) (lf 2072701)) (node (node (lf 10671579275) (lf 9298086833846011674640) (lf 10671579275) (lf 10671579275)) (node (lf 35738221977629) (lf 7084387489496965791790) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 8781397866791225835556) (lf 1810525) (lf 1810525)) (lf 3244303))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 9372080980121890029592) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 9445804919216218685488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365063) (lf 13086556188) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 1135023662652096540) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 7010510420318724866056) (lf 121509793800333) (lf 121509793800333)) (lf 7047094321)) (node (node (lf 46731190509573) (lf 6862900443329807499280) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388631) (lf 954873077803057192) (lf 12282388631) (lf 12282388631)) (node (lf 9002984002601856041108) (lf 1071934784022216718) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153060609204256988)) (node (node (lf 86441664369572064459407374) (lf 1143997876691763224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 9371864819434403758126) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248788689) (lf 8560145024297365651492) (lf 17248788689) (lf 17248788689)) (lf 3490079)))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 6862972505321892069400) (lf 352291) (lf 352291)) (node (lf 140200686117023) (lf 112162266251316) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990891) (lf 8560145025396877279270) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 102266124582940) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485861384) (lf 138552693194836) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 1044949469739221052) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284424723) (lf 6715425577628246376478) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 9445777875628221857800) (lf 131405532717199) (lf 131405532717199)) (lf 1135041812513980628)) (node (node (lf 3691175955) (lf 6715398548333900709904) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 927843789363068986) (lf 1531963) (lf 1531963)) (node (lf 1108004269683425430) (lf 801722101559345172) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8658083965))) (node (node (node (lf 9463472261) (lf 3309885) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 100065759117336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592305) (lf 109963377180726) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 1098971775351881770) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 1135002771930857500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 134148203995196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927759) (lf 8781587032269226901566) (lf 7449927759) (lf 7449927759))) (node (node (lf 79724190736521) (lf 684626310076760080) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299827) (lf 9297996769550045495326) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 8560036924712169029644) (lf 5436416017) (lf 5436416017)) (lf 8389615675)) (node (node (lf 10268893333) (lf 102264245534736) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 17047060606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 8707908119275567382548) (lf 1007643) (lf 1007643)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 109961363914776) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 9298113878533520130106) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 7674701315354766327856) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746027) (lf 12885426204) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344237589254090412032012) (lf 666607515668217864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976913) (lf 9003083092232709718120) (lf 7449976913) (lf 7449976913))) (node (node (lf 82814444134824463330082835) (lf 819734300642738192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443154597) (lf 864786790262095912) (lf 16443154597) (lf 16443154597)) (node (lf 1728707) (lf 666610814203101198) (lf 1728707) (lf 1728707)) (lf 68727329366077)) (node (node (lf 837756402512576650) (lf 9372080975723843518480) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11658630518499585720348) (lf 7822257252446690033710) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8389369933) (lf 7674638258362913259556) (lf 8389369933) (lf 8389369933)) (lf 3227925))) (node (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 819741997224149020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 9298086864632337252424) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 1098976173398392882) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 548892) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622097) (lf 810734797835272222) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 9445498652451324379144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577380159482652917808)) (node (node (lf 83418980840616371454885892) (lf 9371657637358869921808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282290327) (lf 13825065000) (lf 12282290327) (lf 12282290327)) (node (lf 729111) (lf 8781587005880947834894) (lf 729111) (lf 729111)) (lf 115457138711704186097745982)) (node (node (lf 104464276209806) (lf 7084261376612771282968) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576082975) (lf 9371873826633658515502) (lf 34638576082975) (lf 34638576082975)) (node (lf 17181671640) (lf 8707908128071660404772) (lf 17181671640) (lf 17181671640)) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 9371729699350954491928) (lf 1400995) (lf 1400995)) (node (lf 105015911243935) (lf 9298086853637220974644) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990819) (lf 8560226090190170095654) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1409052) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614601) (lf 96762593771568) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 1153035862406725692) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 13423108168) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816485367955) (lf 7600869293167915466782) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071971074416656526) (lf 6493893502061884063756) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9298262528114529304756)) (node (node (lf 10671562903) (lf 95667175669776) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487963) (lf 12886310976) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 936830091722719252) (lf 5973286937) (lf 5973286937)) (lf 1729453183866994752))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 7379535382582227583000) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601584) (lf 116560447045686) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676901) (lf 9445615764733333897258) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155307) (lf 954862082686615580) (lf 105015240155307) (lf 105015240155307)) (node (lf 1663051) (lf 1153052355081388115) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 9445804926912800079934) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697059465) (lf 6420151563962208682000) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661720085) (lf 9371810767442782191646) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 8781442889593360089100) (lf 14027448521) (lf 14027448521)) (lf 17114833147)) (node (node (lf 14563877001) (lf 105562780467216) (lf 14563877001) (lf 14563877001)) (node (lf 1126002723126591642) (lf 7084360467899201519662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 9445795896623801139220) (lf 2056413) (lf 2056413)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3244363) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 7822347312344609701912) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 7527172407557188288576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 8560172052492199690288) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 107212047712272) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384938639) (lf 1135017065582231580) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 6493992579054663139336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8657952849) (lf 9445831973799331790956) (lf 8657952849) (lf 8657952849))) (node (node (lf 12013723795) (lf 9663905808) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 12080021544) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9445480641351349747726) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672121417788)) (node (node (lf 1946329101) (lf 783709901133414424) (lf 1946329101) (lf 1946329101)) (node (lf 35738356244527) (lf 7600923345159537033262) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 9002812838871671652388) (lf 1810637) (lf 1810637)) (lf 3490073))) (node (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577771) (lf 10603446300) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893165191) (lf 139651399532616) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 936853181466918972) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911367) (lf 1335336) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288670225) (lf 1144001175226744862) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 855758700152324104) (lf 1695823) (lf 1695823)) (lf 16846332147)) (node (node (lf 117108257235077) (lf 9664004112) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 11678351406) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 6567779561946705330196) (lf 581655) (lf 581655)) (lf 141304358985967)) (node (node (lf 2080612369) (lf 783709901133512728) (lf 2080612369) (lf 2080612369)) (node (lf 69823216672815) (lf 138550143057966) (lf 69823216672815) (lf 69823216672815)) (node (lf 876647) (lf 9445804912619148918820) (lf 876647) (lf 876647)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p27397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c3b65033916e21623f4c8490fd140c60cf808903813e1639e85eb07ea1c943ba482b9f0a20aa817c73d07ea0ee2816c7a1204915b62d2856ca05710a47b1502990da2152813c54f0ac540962f090149f373e6c1008b9ea04722a437b502188e61252456c8b71159407e22b84908f67001c44b87b28adb1c4c2b6501d8382068c1c640d18b5602240a98151013e0344021803f096a406e2c981c08fbb216c3ee501981f23bca7cdcf9b160d405e44c8880a02b16a42fb4cf380be0422673cd1519ce093c679486d919a21b27cdcb9f1f364042809c03901153e963a18fa4a023082c5074f9b973e07442f085a9033e3dec2fa81f3083e3e6c807c20d131d3e6e7c4838d033e07443a1813f01d207041ac834d0eda0efc10f8f9aa01b0ffc801500b9f3222a2804c5770aea0da2457c8b1115d401e2118f7aa00b33ec702824d1ba915b62aa85e50ad920464248810a00708cc1b4500191a6203e458880e9fff15542b64ffd9f2220fa7fdc1d103f53dce20287a51ee53fe63f38899118d3fde1e5875c9feb1cb47f9c7a31fa93fc62df85c107753fbe289810a9fdb17047d0407f810601fc0104feb8bf205042244fe983920d9c7f3c3a51fcb20847f1c8c110553f8639a8f94903f233440f4fdf8d863f6a7eec473110b233444285829fb71c9c39586209fb3169c2f948479092211a7ebc8d310e722c44394fd58e7e1e327e9c78d1fa316540fa4fcf8f4e3f121dcc31307713f3674c8fcb8dc639327e4c4231dd13f1e3d08fc58bc217da2b6c1810ad919be32b866e9f87103c7e1805303f13f0e2078fa31ef207340104fc188123ba27b2c5551ec93efe2ef85490be93ef61b38823916e208a45fc8c1117e1d7a7ddc5e11f731d0c3b44f819f02232a7dbc4171f6b1e342e581f49f6715643a287069f6318cc3374faf8562393a7d6c5550ad915a62aa8568812b057419340938126002404a4fab8d861b143104fa986be0fcc198832907963e9e1898e709f4b0c6c1dd4fa3881e3e860d581f49f3f073c07481f2904f21244134f9d833a06840104f9b8d1209d27ccc8cd11953e5e2f5872507d21dd27cac5eb0e4a10043ba4f9388ee12ea7c8c8c1117d3e2e4618f8b0ac93e3e43e875d116e230a7c6c49710f721ec42bc8c110ad3e2e45b887c9f13106c0d58ee89eff17ac39a87991efe1dd47c3c8bf1f0b23044674f8390f623043ed47ef91321fba3f1c8c10fc53e06466883c9eff1e647bec7350eb93dee0cf8ee89ef3073c0fa4225806a08927bbc0770ffb1ff445c87b88cbf197c32e85969eeb1a3c3654f738e923d8e396878c9e6b087432f8f349e8308741c683790b2e197c7b147df91321f7a054c0a90b99034e1108f40819f033c00580d29ee3190438c4f6f8d060a4a7b6c67f0562026c1324f6b858a195c78e49e383fe278a7b4ca91041225fa7b3c09b055209927b2c5dd0ad93d8e03182449ec300240c24f59814a3d627afc43507193d7640287f29eb708841a787010655214644b88509eb30b0413a4f57900e1fca7aac1af07213d4e01f81849ea306bc1c7467d8cfa1a727a7c4411e9b0b241874f4b88820c3a7a4c47b00413d1e30886090cd93d16225855f08b90cbe110860f0c2e092400a832e9e870f841ee8b169e83004c00c82490c220cba79fc15d03193cf604b811701693cee2d185969e7318cc3364f378c6a19b279ac063048d3cce0ea81d300411f1645d87c49e6320243438f109e5f185c36547ab8f56001a796c1d307753c7e3288f1e9e571ff445c881306051eb63d680069e5310d41c74f278d22173244dc44b0c5a157c22f476f8c06228c45c889a8ecf1d9c2df876e9e4b195c3364f2380be165a237c44f08dd3c8603185969e3f1e1c3654f1d80ba0912453c2410486004c30782788f6b1ed4453480791721ff2400c21b0092191411847b18ca219b2343c7b110011466228805f0a32196424046858d521a1434385cc89fb22ec403422f84360af478e822f0c0a181c27e4f1d8012002c122860f04e93c6e22780490c8a11aa78cc44f0092191423648059172201227ec245002609d227bc4fd0b7a13da3e4c8970f913c5e3e3884f916a213a78ac7010659032e02080ca914b22943fbc8b50fed3c4e3158031044d22763d8889d0c051ac62ee85a10be91abe35786070d613c4610b8051055208e276dc6510cd504362e484f48217042c009810c9daf3b6c76b4f0d9352274438689d29db73b6c76986d51db13b5e76d8ed69b073c346c183431bc93c3e1a0834519ad3c361a083451b413b7e5a9866717413b6e76d86e50da63b8276dcedb0db23b7a785c0a50d1209e233ac6751681216e458885a9e13169c2a585f48ceb199c57e46738cea18143394f078aaa16842cb4ce584a6092c6724f058a76131428e44a785a63c0a24cc4a70932165a781c68f0d993c0634686c8897b073c01044b7897a161c25b468d8d1a1a2c2e64eff918221ea43ac4c109ad1ede3db88749dfb169c29f8ef31dee16f43c385f28a7311dc26285390a393bee3a18ef984d20ef277bc53f1deb11dc2904ef388ee14fc28e4ef18e921e3a368c5450bbe17ca367c6d10c1e1b3a1dcc1c707920e921dbc3b90b960eda777c1a5039a07ea776c6350cd53bae34f86a30c413ba60e881f48daf1b6c36b8ea09dcf05741954ee584260892771c03f0199) (q (ReplayFast.packedGroup 6 0x43ee2e88564893b12ac24e85968cab19543298596a1f314c47c650eb8c6a43aa87aca2b21ea2c8287bc457204d41168228f7ca1eb080c4d450f383262ca246bc4071df1209e41388d69037405c40d50f19f0a0fd40ca83131f7b1c947de88d09fcb0c4c1fa8725205e3f941b350ef841226a2871d0e30965063e3f388308313063c00681889aa7354c58150ed814a00823d7c89d0f5d43ae3198766a1d31cd444050e7a10e142a872c0a304e9438e01e846ea1c3114c2e650df8e1a3fda86ec3f921093e960e88fa49fef1cdc7fb427184e20ef286dc6570012091a86cc22721af214c3fd40fd839e03f40f950d58d721cd47cc909b0eee03541ed81f8a1a712042cb50d182e236a2867c6bd0de9433606c9074a19721ac46a50c98e6e2222863c71b218b1c340b883d51b4d430e0cc8fe121831c9443088d09ddb18d477690bf8c221c626a9c0b10d36354a419c3a51066232285ec6ff0e3142ee3a48792a17311dc28d50b78b66136a85ac2d91e0542ce2608888a16316242ca81c0a15f010c23450ad8b9213e2855c0432153190423650a788e6278a852c0f3004103ee07d80ff00411dbe3b7869ca147142c08e86f6a1431c94834509f8c8a11ba84ec6610df1426e7cc886d0e6a1ae43b9857d0a1541263d09048a13310a40fa509790e6234c3bc4f8d88ae17447c69026a12b1c1477350938bd60654392885f11aa1dca848c5051fae1dca24ad0330929423e2e9816d0e1a1592846c72d08521e4a046c0530119422e00a8184a1131d243c6508790e61fb2842c6bb0eed420e39a8772a10300f401b84f6a0ff13cc021846ca0fb3e6442a507b8b661dca42dc58310b61252458c5a1116141e600c8184863b184438b41a7834e0c72346c7b7118d145e3468517099541de23b851ca0eb11cc2835073807a11a2838cfd70a0941be22b902709aa21a443f506d8a163f5c3bb487b8ba2115c43d90269167141437988578f6e22ca248c49110ae1352835c1a5004141a639a8774a0cf1724291506583e6074421650638d361bd218ec31d02c14186320846aa0bf131428d47218d7a142a38dc7210c121c6a82ec6271dc940360d281608c071ecc3014ce58f4233927e1c63708d53ea636985049ecf176c39b83cd0eb91f563d587d49e271a3c13b4ce58e5a3f523c5c73f0f15278e260850491b316cc3af48cd808e11aa460c6bb07fe1de245dc6b90a0922e600387c6916f00e401e856a916b01642cb48b18bba17ca453c5290d36228626a850510da218a44fc3971f5122660d58fc2912f1c9480648958406278a112c6310449224e10f88a6912308547b3488f84a23392424c2131e2508e610a8238847b085411e4237842a08da132c21704c9098610b826084c7085c1314267842e099a22dc44b08b51176225845c88bf112c22f42278426089a283c5e90a0d15962a785648ac3153c2b045678a9e159a3bac5eb0ee907be2f681ee8eef17ac3bb47738bd61dca3bdc5eb0ef5142e2f4850a8a0b17a428245098bd21422111c213044520ce4248832903b212440e488b9132222a42fc89910bd1f9e44c87e690bb226442e4007916a001a3ebc8b50fad1ef645a87bc8f5b22ec3d6484d917621323fac8bb0fe921a6458886890c322dc4304157916e055a40cc8b71031221e460888690cb23044324889919a2222414c8cd10512036466880c907720ec46c488d90762282429c83b10a5130e44b84c28fe3225c3f847d1912e1f423dfc8970f7d1eae45c87aa8f9722e43e54603913e180a2dcc8930b71222e44a85b89113223c2dc4887912216e22c1c88b0b052186444858290bf22342c147d3910e160a261c86109851ebe42f84c282af1f4c0ab40078f5e001a11dc21504750dbe1a7870102be0dbc195505b833e07d23bcc5eb0ef140c62d59030812b088404a489b8066226a7b6c2171ed93d6610f8f589e3b087478e4f0b843e3c2a78ac2211e29129e32d84a68463086c1184467889e119a236c44f08d91c1e2ac870682c3156c0b04247843a091a124c21d049109ce10f8272848b08741224243843a090a120c21d048115c62aa85708ad715542b5456f8aaa15ba265c453099511a6227846888d7113c235448188a2120213cc21f04f109de10f827684eb087c13a432d84420cb2195c22106550c9e1108326865308841944ee784423b9a821c5a720853fd62088ff49f671c9c7d94f6b843a3daa117c27b045d1b462d386d0a0b306740e050578b4e17da782c0f91e0911e623c8596a0ab11dc2a084baa0a7130426a418b802a062a828c4c509f1413e07a81d1083e07da826c4291fd9412e31a87170c2219b2824c73f20553e2e23b8596915b12842cb48818e1a3e2a43ec5bd0be9219e37b8859915a21622b1c59b0a9e176c34d84572092158c440887d113222dc46388670ebe078c26f50498bb607840ef875f09be411e463886b913221aa7c5c54f0bb60f547c55045a02e231a42bc85710c93e2e3ae81711f1521ee43d849081d303a40778020a087177c2a285f4a08313142ef853b09e53e6e5cf90110b523e6a81fc2331c053e6e7e38b9f202216a47cd50399f0210fa7cdcb9f041a3e6c1e28b530bc23f142fa879520722eda81ec42503f140e639e83e32072232e46588cd107a40ee17e843ea07317ac3bb898f0d7240de2a18baa9f373e6c5cc50358b82) (ReplayFast.packedGroup 6 0x1c9446041a5834a07ca0abc55302ad130e22684c2912b081c44a51f78e6a47da84cc1ab21313e9620d8fa4a11f1674847422584260892907c19f1f8147ee2d091faa41b16a47e7520b86423eca8bec6b922fa1dda264c5210a3e11fc2645209915e1be279dc5551e75145e2e680a70a2d126e02c849b0901228626088a0914f13042eb88a6a40f07443a185e70b9948160e881f2a1970f1c8894f8f8f4e4642763c6130c1619b26fcc70d1f1e1592673c5292195239e7c88f7c91b737e446d8cdd19ce1e9468a8dcf096624c4491844f1d8e239c49492038b4217742b448e78c16113c30e87170e3216842ee856b0302239a68ac4530c32114430985431a2a1472763c69b0c26113c30c86c91242115c76389350d72249a6e7c44f08a6177c2a484f28967113c22886130c16169c2a5866d0965339e309860b2322445488c866b1262248c34d8ce71242115c4944ce7889e3b1449086671201237646e8ce704aa096c6e74e218bbe17da477c6b90802439a46fc44f0c3a182c2d2856b0ad2060438c48db8c16186466e86ab0d52113c22985df11be236c063854909e9237e305861319ba186435490430cd6177c0088017202a46c41c58e21088e0e241188247111e237c0ff88ee9c43004400b808e9bf323946ecc1ff11f137362cd89289a2b03e4365851a99e31b2c2914cdd8bc21e9c80a88e791da07f447c48dd9a2a38841268df891b7236c473820311b9236e0fe81ff11b5223e66e8dd9111e373412b8cf0a403113c22885ab09710ebe1d785cca3ff1d0c3b551fd8e5a47f26ecccdd19fa37641268e08a3fb068c2cb46ad84fe1ab242cc52b2042216437c4fa988e617642cf845702d6409c43d887910da3ea2831c53520c547ee2ee856aa3f309a4115828aa3ef1e647cb476188424222345c6510d1618823adc75b0b5e1d8213ac0a50d1e09d28facc6d0d82319a8f9c221043e0efa8f8c057011547be1b991ed8cae090a8f5c07723d31efc3fc51e78cb6091a8f2c4af011d478e32b8246a3c3015c02982e6937725dc1f089baa393472459f4c2b87f630aa8efc65700ae091a8eec6b917e9476e32d8242a3b3017412051d780ae09128eac05704812d8e32b824495ff044c026807295f32be457f83fd16c52be620183ff15f1474e1f783e907c62c92883d1070169474620083f51659473e0ef80b4a39b07b407151cb809e470a8e4c3f31891471e32d82448477013c11d51c580a20ad48e1c64f0471470659f81ff15b11a863508620a37f25fc0ff8a90a37b027c08351bb928a25c40fe8958a373014c083510b8cb63c721b2c17122150d8e1b2858106c53c5e017845b1e2e02da8dbc06300ba14727acc68904fe3d628dac02d1dc9214e2528f1a84eb0b6413a47c190a61f028d9c413225946c62d48fbea35f1b043bb51ad8e020caa8c6c037026e46321bec15f06fa0caa8d5c6830d5106d602a81b52349437639e90dca35306ac20781f89b8b1ae445d8725212d020e2d2808302fe0702675c03d0c6e12a42354cdf8c7a19043b34cdd99be0964129825d19b9337e66f825b049e33aa66fcdc519bd469e34790e4a34b00e404851a383fa29128d0c009002a061a8cfc989152e02c45ca4dd5849e094c6ea519d970e0c4c5cc519b98160fcc590519987e60fc45864ff39fe616247e7481d910620741a44dc584aa37128a8cb2122a22ca28cbc019031946562b4818ca32700fc0c651918bba16842fb518f8086463604f80cca317028c066518987e20f347445187808a01242b551858c1a003c30f81850e323eb28c1c6510cd6460630386cca2ff22bc37a517d8b6614128bdc8d310e622ea865c4c10d72136c8658772a2f31c048bbc63b0e3145ce2b491731f5945d619487050e061e328b9c047030945c62df85c1077945be134828ca2db002406644c9899200828b5c03f008615aa838c6c108e61304838877a81d3455c074516990e6160a84ac3bd212a0eda074c0e9097b455c0fc81f7035212f28b3cfdb0f2103ae07580f10041459639b875ca2c7027c0844fdf8f1a3f7c3c751618c120ca28afc5c709e545760e881f6a2b7162c2c984b881e711fc079851ca2b300341955157839a06940fa51558f2a11221b3c72506cd454e19b8366a2a30c4c59a514fa1ae116a806c1cd2019453620481f6a29706947e051498bce451e353876aa28b40bc4158f84a28700dc06651418982142289fc1711b4d44f613483b6a1e70654879513b82da27aa89cc705065544de0fe8b20a0d706a4835506f841226ba45dc531098211cc45d4fa98a6213047d4906ea26b4454899c20913a144c62048448a25f07f45a5512d81ea07da88ac5df2229158e2988562a25707f45a7512984123c32893c70d180d445e88b8dbaa24b150c2fc512382e235640f68dac9fa31e947e85121991e1af45fe511f882603d40fc511d8d761ae45f84fd19fa217dc7dbc5890b163eda7e8c5c10b7e105c7e884170f19446e20981f89fbb17a47ee51198b4e152c2fd485b8bd211cc42d511783c23a9a88ac5490bf1444e39b869b0ebd444608181f6a21f132c2e6510d86260fcc1e58e70a1cf439c0f7510b8e1a36b2884c88b118d043e08785430209206e2b2881b068d441e3fb87c6a20b162c2fb418b8012062a881c6bb1d7d440607c8150a1ff1c9451b50fd8ba2130443d86e520dd))) (q (q (ReplayFast.packedGroup 6 0x22027bfc5751efd39ee3d09226967314a473d4b2b96722caa349c79d21950eb62cd90f686f704dc91640818b5602020d2c1cd03490cbe349925e81a70dec16783ad01a60cbc13c50a38a5e428a477c19911dd461600e9184a1fb14ac87e50d58f2e4352838c52720e1430e2f590c29f5314a47d450cb8bae432a263c4c70d294c163868c54a4ab108485d4b6f85224954145497d92fa01b45b7530384d20c1c14850e78e6a1d7a2acc55b0ab20caa2c0c7770ef216dc2c0857d21cd45f63bc857d22f94c0635c8bf2a56f150495b50e18aae438297fc6a70ed91196232856aa5fb024c339888ea5f71cb42088790a5bb0bd496e516f860e45ba84bc6b9212e278a97cc307173d4bde438903309254bd60ce817903814bce35c8ad4a5d702bc97545a3801e00740c245719f5a15c42d18f1aa5e318f423752c987ce4b22938c5870a3929069388a40a40305e490052ef860e09a417152d1860e4b42976c221043a0e0a975c14b02a60354292850696730fbc59c52e98e263d92961c31b25854b9e210839b9f8e16241cd52e584520a2a971c25123954ade23b92169b6f088410f83b68a8f151c95b449388e6149c2494d519b6e077c6a852e185d20174123500383320ff480152df8c7a18ec2b452dd81c24ab635e92ac8fbb06cc3ee9020a5b700fc0c352d9833207ba6fcc5d31bf14b5e40084fa85731af415c52d588e61c82947c5d3251d4b4e3d49118a5a309a4145520183a64802967c5490d614b362de8ef2a553108495452cb8c160082964c3eb178d4b1e210913ca58b18c411352c3883244f2960d16b01991f9626a92930eb116be3f287e910d223242d750a78a4e429a213cfab084d4afe2ef92bd8f52405295dc0c709ed4ae638d8eb0a56f031c0a952198bbe14ec90c905ea56b14ec2fa52b38a961ac2958c5a90be94abe25f850495a30f3c56852ad8dee215c28552ab8d8e109a1a3c819068d3dc62b58f711f59211628c85968f6f1edc42252a984d245c2615c3e107ce3012397c401185511e63978478a54f1cb420e90ba9d873b0c952c63d08cd3ff67fe843ea54711dc2a084ba8e1f1c443878620a543223c5a9501f8a62407a94fc5a70a7e17ca871cf1b21c611aa94ec6930995433645586f88a6714cc26090cca5371a6c4c84f658b423d9294cc5a708ee14fc25a422b84560a3294bc10705c53d262288f48a1c718f41464e318a7e11dc2d390e31c61109e39684270f254a5644387ea81e7150c079529388aa1c2490152918a861ac2947c16d1bf14a360a3813b05d14a2e3d4919098931cd439b8c48a513130434c52878e561e4a942c7110e1e3eaa941c5411de9421e29480e103de421c73d45b990e616e2940c4c110da22242bcc57913c5187e306861f0e3149fe0a98513029549f60209240a17f181485f4ff790663fda30ec60b0c3a1c6293dc65f048d49e62cb90c90e62493e302924ea45f184c30e8731245d49de32a866a99e3184c228861908a633c293ac53108ae3b0a939c09f1409427e13f86ae940b014c0824947940a01bc4a340498092427a938c4571485337e66f8466a4df0d54936c045046149ae25786728757085c10c83aaa4d3027c082526782ba0cb2932cf1b2405498e120824300c2197a830c5a11eca41848fd5261894a22dc235525f815609e279dc47b1e75137e10d821f0515136626c85ad09bd49763d1923ea4731e9420592390bed482690488c49f87128c7e1525b82ba0d34195525984fe45c279cc633249e3ce292bc50d0b99495631f8230a4a71a2435452518c6619ac927c60f0d51493630386170e3145de8649176a497014c04552498f4a3d8e2088f6296cf1cdc39a8b668e2f432438b52478e0248d2864c6090c2e1aa2852c5ed219103b607690a4a48b03e40a7524384da0ef2920c64304611c5e31d8716a47f1cfc3b5523d81f2147a172c26905c948ee2058ef0a4731624844523780ae023a91ac6430e3148ce1db836d05c948c620a8ff2a3a722dc0e04c3185f20f7c35e843f0dee22bc4214b3987ce0f846184b2ba3a62cac59c50b7887e3ff43ad4fd58d7a39ec42b86f49f2714d435e8e7b10ae418a73dc6bd228138ee004800b020938c62d3853f1f2516be2d7875e99cb22a44558f9910ca1dd42d7c5af216d0e762138ce487371e847ea4399873238ec73d839d1d050e661cd8e33073238c21cdc3a1073639ca917c4510aae165a05fc0bf0186008282cc5a502f64162900c31f02c143ee2c2858f0381207640e90fa82c306740b04eb99a1e3ae412d8df09cfb367473e855f1d0d406e2c3901a9d8f0224763920096570f8459544bb897612d431b846ea45b014c01b808ea457233c7f183a48d33153c2e8888680fb215c37b407b80f6000403e44598a621a6422c84d4a4531ae43bc8fd7228143260e490c88103068404081c0a44f3f142c49226a20b07dc0fc85c12209489e39f842b0f1941de2a09076a44b1cb4393832aa44711cc45952218b4e14fc2fa521f83f207dc2c585c10be948761f183dd159540f60d5903ca437150c90b92198b0e17d290bc0f90d8e148290ac5290de9484e2a185f50b0e162c28e85c903e543de2e890f6a423185410e821f0c361b241724b2b87ba0f8c59551138bae444a87cc59b21f1426e3cb909a9f1b166c7c6487b8b3621ea356c6890d5947461f491d09183) (ReplayFast.packedGroup 6 0xcd469281e31b010cd619a81e31b1e092c6c443359a52092c6934333866a0ce419d83410666366219bc1df03c234c219ac337066a37ac19e8ddc866b0cd41a18dde866f35fc6c083371b090cee19c8d970676369a19cc345067e0ce473b47858026002c045465386ea194c2c48673095e3f6430487310f0a17ea7ecc6530cd93da60df84b1012512ae25586729e7f00a48f480769d8f039c3e8880a800b08e400282649cf3463c8c684b496f31e648734a078c6e19c22dcc54b1fb107662dc8a0703b23da25b8c79720c52d9e209911083b316e450381d916da082c5484b619fae46ba0ecc5b9140e2a440fe8afd11de2ddc0ec85b9140e2a440fe8afd11de2ddc8c8911522322de45b98fa916e123fe2008dc4913f105c7f947079f3221b435c907b03da45f22dcc5b9241a2db43838afd04022a422dcc5b9113e2bf48df85b9113e2bf42d485f50a4a40545bd91b11e12150c5b98b7116ee2a443ca820103ba2db43d28b7c8b732dec5b388ff0bba2de42a785df16e62a442e785c10b7e16a42dc8afd04022db45b087a50f1e44642fd86b316e2150c22b8b7708e6229a2dcc19f03e623bc07a900701aa2ddc5ac8b650bd2130459c81c70e6e16e25b3cb7b11fe2df43cb87350bba2de42ef8b731522158c5b891190f52003c5a94b61952217042e785df16e617745bc854f11fe2d9c57e81c50bda16f41ed8e7916ca10142058b6116fa066439a87250f2e1dd446788d50d321fbc26081ef16ee0354779856316e139e654885c10b9e177c5b985dd16f2153c47f8b6715fa07142d483cd1cf20e245b04e7987b62bf40cc8e790f4a10542fd8b590a86421c5bb4e7995fa2df43cb8fe11b37233c7c8911296cf23bc9078fd11f46416c8d98b7716ca2df45b38b6107b62d642f484c10d82071c3928887119e1dea47fc5dd16f2177c5b98a910b9e17044bf820d016207fc5b68afd241e3f447d1905b16ca2d9c5b083db038e0f341c58b5f02e20ee40c7c18f03d1227e5bd88ff0b5217d429290150f2a2dec0cf81f303ea03542218b6d1b362ddc44f91b101ea2dcc5ac8d3f8d360be47ea489f833e07d480a8443113e2db2480c05322c523fe0e88b6515220f340e6901511fe25fc1068b6d1fa2110c1c5838916fa2d7c5b0832707ea3e9a47fc1d116ca1cdc54881cf039a16a42fa8525202a1e540cf890111fe23bc8d88f0900fe2ddc5b98b71038207742b18b7d16f23f448e9818101d210a41c647079b362ddc0cf85a90e0e40b481285e123623c245be87950bea2dcc5b886b911762a4443b8873108e234c69f81d116ca1cf41f187769a7f366c5bb8b7d0d7207cc0fa80f5028204ec1ed8b590d9e0be469f81e3087d378609f81cd03e51c1e4bf920d0e0e2db20ecc1d90a5614a45b8904316e507663d38b7b0f4a2df43ca8de116e607745b892b316f207640fe8afc83bb1a6c26085db0d721cd42f5847311764244437857b10ca3e4444384db03ba1d7a0ecc7a716f637845b9869b0982176c3d28b7d0e6a17ac3ca854f1f522dc478485c11f4646cc5b08b590e4a230467388cf03b2221a6f0c7a516fa1ae43d38b7b0e6a1e548218fbf259e2dc42cc8b7908e6153c440909316be0e145b04d9b8e0e25fc477c543260d227e4bf8707841a2a422a3c1a101de07ca25dc529245105ce0aa817288f711ec25d8d87066a378225dc33f0666366a23dcded1b520ce473c435386a63b9a0ebc0150032042200ec00b22b5003e88c801d1d8e0e2c00792b30616110c0eb4081801200540c6808083af02242a58f0902a63fc40618f3f03ad007600792b301120c2c2a393230186007488c8ec707120e2c22180e9182e1e5404485ab2546152c3d284bb08e2301c6138c1d23361c940afc529212d00760078ec726460c2c04485472566030c99385ab07160e240af911908860074074920d0a963c2438d84bb0b7e16443838c39189e322444f8b4483af02242d580810382067405f401d87160e24763844301d202242d592a302be48342a587a50e36054425d80d50b2611c423d801d03ae2bc462d8c4119222d3c64e81c70a5223ba0ebc70d03ae0f541e58acea64f16ac044838b0712057c906854b1e1217ec38d84bb0b7e1704221859120b61c1c5af8b6515fa2d8444f8b7a82bf0c9c04a815f03814c9679c829483af32d46838e5104ba09447528e150caa091a0adc15b03ad4c5e35c907aa27f1c3489f5295a62e130494a515b814a2dba00ecc3f192e308c5a5910d18a9003e95980890616151c2d5860d0c2a003c00e846f0716456c0c681c0a2b70224336915aa3d347a4112532381120c2c2a5815289732004118863909711f0605282788493015c124445b8f82116a990c2f51c094c7e1198e1ca597086c9658230a63b00ec98dc6390461474e2d2817f23a54c660628152a62f07240cc83f303dd49b61ad926ca62b0134011811300ed3ffe2d28ffe8d231a4413b507b90da3e6483d53138f4a4642988c23305754c3e1ab9240a61b01441508238a617197c86947698e7e17843d087688fab1c941b441758faa05d2984c15b030941960cf906524bd41ee28585090afa41ea983c0f7242616f42e0851d0b2607ca92fc19f03f138661ff82331c31098e33f82af04c548b600680090656184412342db86e60b6a913c48d08b543de04d826085b70b6c12050cb8b36)) (q (ReplayFast.packedGroup 6 0x2ed254bc1c703fe410c90686af0fb62a5c65e85d91a762ee45d68bb30bd61cf4260854f0712222c5c888d51f0934ee058869b079a351a65ed04317522e8c1c486b9171a0fd43bd838b17052a5e821920d0d5e14fc9108d250b822a5c581844320b52a5e05885351a9a1a6c5848b6720b62dfc22282fb1a752646068898e9313442488940d1a086152c88c844701a1254e821920d0d5e1f6c3d28fd12626415c88c8d250b7e173c067853f24922a5c4c5898912a626344c8929b12ce13041e68cbd214a22f48894a979aa63b3c54b4d538d5e1f6c0ff8d5316113b3e54c8aa114e62a7454d8a950e6e17b406c81c90a9e4a52186cba10fba2a7c1868eb7a01e2e7a186cf090bc217042a5904301a244645cf8a9f04021ea4583819f03ea10ac1864a11a1aa22f23eeca0f26ee2e8454f87dd1fa2169c7e7938b1d9e2ee45088f5922323c242a588ef0b822eb47d191b30a521ae45c88b7f0d9e0ffc2218eb69eb3169c7e78f589d9f4e2c54f87dd1fa2283c5db8ecf205e4e364778baa9d9f1a6c2d38fcf20861abc7e884ff0a521ae48178f090a96170476791b30d9d4e2e8218ba48fbb1f7454f49dd8406277243ac49300ce21d2838c72507fe41c2415c82b12a54e263ca85faa70f177c80a530b8a8634923eec7dd141d40be104898e927b254c0fe893c9e433c84985482b8402259a3bdc7250e7a40bc415877aa703174c9c043538e020d4a9c2c195112d4e0e04f8ee2a44f00a491353818b3615929bfc37323b54df602384689eb308244c8436f8e8610240e883bd07763f048ae844906de3d628cecb990e6e2e1c8ce83cb1fcf3f9c1b14feb8486476c395878a9f37090c8ec82410c26002425e4d518b4a067c88d91d3245e03ea3eec1fd160d1f6e7f58b530f2a464454f8f9b1aa217847e2920d20ae17e42cc8525171e2ec45078ba1032a05ac03881b30fb63bfc1d68ba50a763b7c3ee8baa9f1b01c40b58f8ca6eb07fc4e84d51953e1e546a885df222a40549b9c98f0412283a6a8ca9f176a3e6c3ca9191174a1abc3cb869b176e3f445838d5122323b160ff898e9aa32e945d88ba10ce63b7c22b8ec5215e11a40238d509f372a7c5cf8f9b26e9216e038885a9fd73fac9b9937b9f362a7a9b9cfeb0f2a0e241c285e126e62eac892937aa6e717845078b871fea2edc9bd86b926e54dee9bd8a0ea6e716e48c8911517422ec49b98ba49fd74dd45cf83891fd6283a847d379160d3fae9ba8b9f070a2d4c3ca937b232244647f58b87176a2ec45d08b0702da423c2ce807103263e0e7c181b29fd7103c8d48fed1fd54dee4c78209153d4de60fe8a9e9f4f0f747d34fe986263fa29bbcb9f04162a7a9bac79d17694dce0b69352a6e317849b7c79520294db6583936b84022a7a788c2a900a23c4407187d110053f0e2748fc29d8f026c15885031d8e099a8e3c2c7238d4da62cb837924f54d9e10b809b009a1eaa9b2c5a50ad13d160198f44a6c701540dc808aa6c306ec1ca535f8046134c91349c389a604a44e150d78c62117486b8224a6bb14ac9adc47320d94d4e9a983aca11b42642e5908ca5d703d481e487588e6130497588748a1711cc296850aa0db1b048365359883e3dea9abc5e70d4e47fa9aac16b204d4d4e43c886d214d145e07a80e922d622dc0a541f79f92108c3a485950a2e07da9a8d0470ebd4d3e0e885cca69b435c22f534b802603329a4c7a70bf14d1e2f285cca68b17843d44ff99ff207a288dc19f223537860cf8f9f1bc201fa387c6c70f1d1a5634a870ea6870fe4360873d0ef5463e274918ea683144c367526d8c8649b2913c625244d0016327867f055600122ffc807100a3c442ff8890a50f090c8ed9286a67f10ac08187930b8e172c291859303f54cf62ac85cca6770bd435e82baa6730a2c5cf533780ba0b44120533584162e7a050c0a101994cce1f383e1185d4c169828c5a8783088410f83c0a663067c0f952ad81b64ab2997c9bf05f62f82996cc1d0d7a2f0a995c7b7087d4ca65928b20a56b029c0844b25969e1c345a54b11a56a2c4459283df161d2c461ee83e516214c9e08d811519914c8e33389c6a60f068445a52c983b2199c63752b587c24b2268fcc6b18d21c346084481893e01642404cd199a2049c68f4bcf979e2c4c1f98bc8a4af127c0474ea383e2495a373c6e70daf1b5c74b86d31d311b9e74d8ea30dce3aa2921c07121f13d667ac84470ecd48ae2058ff2a45300847999242a3d306ec01c813d24953d0693183771e8146fe0cf9204a3371ae4297873520c622a48adc86d1f3244464f1857d8afa1dca84bc5df256942162c485f69fef16fc80a4fd98126336a798c31324563e126f5c737079a071c1d24ddf8e6a42126ccc1d11b31377681585cb2131366620f8efa8a2f145c3c945118b5206ac39684292132413492f8f790b8a17d42cb851119e5363e12f828e90671cdc419875c9b0b1cdc18983cb1fed36067c08f849aff1ecc4054d358bba34c645b90609a4f1cd43cb877294ab03040648020938b3cc4448497d85a2195c78e4947928e25f4038806b1389251e4a38a548947128c2334d258b5217ea503c49d0ce526762c58377048d11e60d185ab08f1091e79a824700c2165a19ec40722790cee2548a0686730494281899c866f004c005808e866b0cd419b81df03c234d41258d38866b) (ReplayFast.packedGroup 6 0x11cc23a87ae85d70bac20984c320862f8a261c41305d6130c5f18bff0b4e3f3a261c417082630045f584d9081e104c55a8797079a444c45e8f991f0a2f2a1d5c5e9098222244c842eb8826105c60083ab05d6104c3cb84c313422adc10486be8987483420982eb133e259c50d43ab881e104c5e584d91f0a130c37d841309b21dec17583db133e0eac55a46fb919e3bfc26c873d0ef6166c17584130df61e9c2f0882b0bf214ec5f584570ba24d5455a46fb835e1f4c4d044c38826130c35fca1b241a2ffa261c4d91f0a0bac209899f0ef6136420983db0756277c26c877b0ba6233c7c890df08260e2c5e143ab8a6e233c7c885d311a622bc43988d120663f8c39e85eb0b36153c0e383cd1bd63d9c1d5888722261d7c1d386fb0e16113433d809d04ca2024405889d098611d435f8663214640824c5c99f12cf082455a44d9888610242078413178e105c5ee872505d626641ed919117ae259c7e785fb0bee2f6c55485250b9e177c39a879720d22f4c467869b0162219467384d917aa115c29f8bd092cf16a450b82091551254e2cd8f830759241667c88b98242334a43ac09f22da458a430c4571565124e23984570982124c81485068fa72adc1048a1c8b0717a42c142eb881e104c5e588ef0fa60bac2048413082e0f6c55a88610f2e3002430c861180242844678f9117b22f8c1e6904322262faa430c1950b3e21d4600854f0bd61c9485088d110c211cc5f9487598022fe435892cf0a4a2fcc0ee8bea8fa70bac20984171172300c4778fcf0f4e2fdc2d385a1222a2f9c5fe8bef1f522ae22c1c52708e6153c2e884570fa622142c1886510aa21cc43a48b991721e542f582eb081e104c4779191223244544828bcd17ea2fec5f28bed032a1c942a7859d0ba211cc22b87d31dfe4d5455b49058f2a445488c919111de0bac20784131f9e16642f58bcb17c62fac5f98bf9032a1c9423988bb0a9e45a245cc40908262f64477873d05d620ae20b84130d9e103c5e58bff17e64c047e787a7197e16642d3909308e62f8a175c41314360e2c204841317b2103c2098bcb08262f0c20b841307b623bc5f982eb15691dee209844323222fe2175cc010d721dea13bd161046109ce139827708262dfa13bc27306be2dfc07a904f2366447c18482eb0b8a073c2c58595048e183c32d827705d10bae07a904f23660c2417182eb039e3c4a139c90516a60d7c14b82731f3620ac45c8233088e4c8245ccfd11056111c1ff83f116a609cc1af8905052e3e6c1198b9d22ba03dc5d782970d7a1b3c17a8e0a90572d4c139835f120a0a5c7cd82330fb638741f883ff1fa22e748ae80f7175e1af43678e2484e72d4c13983db082e102441587db141a2e740ca889710462344850839a9057105c5db83db16a608cc13987db0e4a3e14468882306d206545074273871609ca14cc2f51c1109ce5a9920f033e447c5bf82331f3e09cc41588b90fb619cc76f8e011c46110c2238e1705323822415cb53241e067c88f839b16fe08cc1af821d1f3647641ed81f3038646723eec1e303c234aa3b7d03921b90e6e5da87dd0ede20ac54f88ef0736254c2d485a1019e2eac5d88a0f1f522e9488a87a72669254e0678fc71f9e3efc5cf8b9907ba259a1cdc0cf11de413c1cd8b7f127a2e7c1f289531f7e259a4c3c8d310e6429a4b3c7db176e2eac6e28ba492a724f45cf85a9202120ae5da882b153d24f67e7858b1f810e6e211839a90573adc90693728edf1dbc5c747dd8ede2e3c5da882b019e1dbc2f087db160e4de4507920d205a16a48d88b9f176e17d45d287dd0a8637145d5482b976a24f49068b9f1056081c1068a72927b24f453989f30412259a49ec93d03fe27723eec3e707de2e4a3b7cbb50ede1f745db8ff526da2e7a3eed049176d1dbe5da876f0fba2a7c0fe8209160e4bac4c748b98906033a3b7cbb50ede1f76507920d26f51dbe5da908f0ede4ddc3d3840f2209143e28786ce8edf1dbc06785370a564e344c7476f81aa2dfc35d87710bc21f6c7c4876f173e1e9c20785f926823afc1fc8b988edf033c3ed820f07da2e644c7873d11de4d6c5d544f38b9213ca39dc42b0e7303d492f46af8e721cec3b744459f3221b435c852f22f90c3645c80b485ef3c242f092d2819f2e843ee830d019e2e7c222820d040e29cc8038f7b237e3e249ac8aa307b6035454a8b7f05ee1c948218a990fb6230435d84bb11a62a6c457922120c617845504445819e2e7c9b580cf160e401c7bd91bf1f120f6c06a86af1e12178422246afa0861f6c4c58993130e1c9425d898d0a7e48849a28d24888b401c96942758a521a6c39a8b790d72456c45e40cfa41e111406780d112cd033e821920f088a2c0c9068b090d361f6c088853514e6033c6a982750f4a2c1454b8b0a888b03444c781ff153d09d6821920d0d5e14fc23b92211a4a35342de812b0a3a42e47328275088a45c2186cba10fba254c1864b8b816207a254bc735152d254e4a98a9e952f175c34d853509821ae48cd915b0256264643184da92a7254c4c8904301a2033c90686af0fb62a5c5ce8b9b172a467c2ed869b0e6a14d41c48d4d171614fc3928ce7172d2a5e0ff920d20861f6c54b85dd0d6248842928b91174e2ea45818ba3033e0e2435c90d5171a22f41fa877b1ece2e0c3848ffe9723410c90686af1a76)))) (q (q (ReplayFast.packedGroup 6 0x426467f40ad8b9607d484c87c107a21cfc3a484350e8a16fc1f080ad24ce0ca438d8b251b4e10dc7288a7f087216a480e4439841a05c40ef89d102863522194c5a51ee102b61ef83e10b9607d484c81a30e5a0f6c3e083d10e7e10d42e185bf070610dc21c80ad164a29fc58a85a5041a2b444b940ad87b6068c39683830b8602b473b8e51074238dc15e822f1e8206f419940ad87b6068c39683830b964264976873f0e8a171c2e185bf0e36187485f8719246a190431a855d0b4a3dc48e9817b23fa3d040b181bb00c6008419482bd0df602b40578a7f173b176c0e38ff91ecd0ca67258cf91ba6391c246825b173907d61ed87c107a21d243a285cb065233c40fa8fa71e52416c5944d158e1a30fa0faccf103ea33fe3a48b3483eb0f6c21a85cb03ea067c1c74cf18e924cca66ec201169d2b46784921b1e411f0665787c104021cfc5a747898f121dfc74447c1995e1d2439f85cb0f822b440fa819f0416291a568c73f0e9216fc3c0820b202a291a3e0ccaf0e921d142e5909906521cfc56885bf0f820c4c678878103ea067c66e4cf1a02a33761058a388f83172c84c873f0b7e082c3e08a39197b067c80a878103e91f063a3873f0e921ccc2df83dd077239c441687810f1210ac4118e7506c61f0480a8a1c8f830ad41558d690f8238ba657c73f15e1303e7088e450496094c1288de31d024c7467f4ad187862b4255dc3d3078e2aea5fec53b098a41fc828449188ae12425fdc69b24121a4a5fbc1c713112d6e0c490d08ef300ac0f681df0ef12bd65ad840115e908de1518236894718dc2514bf5894a41ca5f7c35f07252fb6241867297bb094c5ee42378c9e08da5f3c60104c92f965ea82a304a23caa5eec64d26192f6e01e92f097ab0a8c9714bd38e1a2ec25e8c74f07352f3e026811d00ed2276150889c979b16142e64bc78a0647145dcc8030fa2039a5d9cf1b24da15a2365c6050c0e1b2a5d7ce271db2095468e4017802e006c0824bad82c60eb25d4c79b0f3a32725d3c63b0525270e24589c28a2b163428a85cc963b2bc43868aec957b2af4607820116392e8e56089a903fe2c823dac6cb1eea3dba34ec6350e390ec63da869c875f0ec41d74ba1891a11724cec59513392c465888bce86730a9c19c401d813e007254dc2fb15352a562398a94932700d44c94aff80462bfa491c2e112452e7601a90d6973716749aa4b978b4234d2315c62b0cf9117e318845e972b0b749bf4b938276463a5c8c13724e5212619f8848971b18b47a24b7f99e20042585cd1500212c2607b9212960b00ec98740ab81564a72581c5e925012ace20c9232954314a47ea4a9b81b63e4a54ac59b21f929ce2e990de8e5f0fbc397445f806a117a3b9c7731fae142a041c19f010603a24c9c631229e0892498c057238d24a676a8dfd04b6346a219c42d05d610ca493c2df2215248e3c39340924329ac1048af088cb178c232490b9c421532476c8ed1216375c1298df49217093c1258e6291db387c70382591b95236e2d580870381227612581210606205c3fb86871dca17f49864779822a025c02880b501c61f2c3e146ab8f3a0fb46ef46998d8e4cfa30cc6c7033e10ac081933f03f616448334309880e0c24224460b8b121e2a26bcee109ae3b2a1adc56906b615aa26bc55f1b81076e853886f10ca176426085e908ae4d4c34c81db09ad155e35c879b0ef112ce2229022889f1ae43928772803f199c81040118966007c00880c7089e114c2a488da80230044488889d11fa007c22985570966481c30c860b0d56373a46dc5df09e9227647c889d03fa23b244fc0c70d4e4c0a259c4b3113b004448885a9113a23f40cf8f89200e48ba44ec8f90402236c48d44b3924e12cc00f46138abe368a259c8f911da248c54a891b096614a44908fa912522acc8c8931312621e540ee8934803f239400f861311d922060e8914c803f239400f8dd911f9007e00889110036005c8df9359021100464938a730022007c47e889f126a1ae490687a71f9e464447685a7125224844c98923222a2394309c20911f1007e54d8011926229cc0088797126a3f4446d88fc8023220444e888111f224c42278011003e47ec0c283310aba0f342ed81c714e6249c22786190c2647ec901931306b624d436486b9195e3a446f48989006a18c49a68226910324c447c83cd0022007c494888111da061c0b58a73124e18643098da90f4a24d436486b91b492206493893111f20f340e385db1252153c4c4892314e61cdc82189211b9a22041c5890a953733745394a99841a2742539c91b153223e42598a7293bb1e6c4ee4a999236249c5508a9915352ace2278011003e47ec9018aa38e26061254dca9511f12a668168a99113a23e44988929078a071c2ea854f13122a6c49149898e6e17a426089889543246c493892111f224d43cd89dd11a621cc45d8923152a2a6e8d88a7295331e744984a9781ea4cc254ac20b11d929ce10688e4941b0f34889456190c621e426a87510ac1277e17e8ffc93bb0f8c4c6499388ae16749a990a703624bda4c8c19521823e124c6c73d0d721dda46fc74311bd259e2ce83d1251d237e0e890e0913b177446f482ba3f60d6490147d387f236aa3d7c5c30b2d1dee3a18ff10ed51bee1628f1c8d7f11cc22b88a689b33a546d981e71a95130e27480cc88eb) (q (ReplayFast.packedGroup 6 0x48f2056c0ad068e1c640ac80ad1fa21dfc1a381f508c229743a2873f0b7e187416f932906cb07f453242df8b7e187438d83cd14ca05a46d34159815a1dfc0ac834703ea118452e83cd0aba062416f872d07210b7e39f855d0e3605c43868fd10f4a10542ed85bf0f2217dc82b858b0b320e4440d8b1f06221a4416f838286531d143a38fab22cd05661a380ad03ea1d1439f85cb0b7e0ca4110821b0b460564396841125da42642c58f710e361df20acc347065202b40fa815911d23f4438f4159868e0ca42d1860d015a07d42308a5d079a1d1439f83650aba1c340b8815886cb0f341b2879508724c4c4754439844205a421c9191121910e61898d9686cb086c11087a508f50ca61a3882d03121dfc0568a5d03ea118421c836503fa299451b81710e1a1ccc194436583fa104439f871b14ca0d941fb8a1a88730d1c05684391fa227ea21cc0ad11f60d1c41681890efe10e40fa87450e7e05a43d28fd125f62c9438d8dc31b261ba437688fd1b7a36e4319868a8eff26b41a381f5226e28aa3a8d1990efe2c5a21cc0ad088226b4056843906161d4414389f3068e43d41a380ad03ea118452e83cd0b7e415c9898a4d0126062489f89471a0e3c3c67049f38f4a02b23a8c0ad08720c2c4d68751068e43d23a8c0ad08720c2c2238a59015a0d1c0fa846114ba0f342df90572626024c0c4913f128e341c68487511a0910e64d68347015a07d42308a5d14b20f343ed89f303fa2c043d29191087127ce3ed8a0913e60fdc3d28e8894b302b4526c73f14b127de2d09172935b3f4405648fb868e0e42416d31301591e060578d8e87430c4c1d0477f87e60fdc5dd477d866623a438fc1fd11f51c6698981888d231c3489143a5841225ca1d0c3f104663f9a1c7c0c709f10d1e2df87c101590ca61e681c706260fcc1d28347105905660c4871f1b4d02b60fa80ad0b960ca40ac8a2303fa2c6c84c839082b30ca439f81f508c229741e680ad0e8a172c2df8719071e0e843bf87091a3e3c24348920323221ac42d092cf008e11ac3be854302b11c6619481f508c229741e680ad0e8a1cfc3a485bf24ce1a421d0c3290e7e07d42308a5d079a02b43a285bf071e0e843488781232206221c7c35f071d0e8619481f508c229741e680ad0e8a1cfc2e585bf0efe1a440c483a123211a4630e8abd02e205a452643a18652222c0c481630e7e1d240fa846114ba0f3405687450e8e16fc3ca8b9d015e0e842d08fbf1e122c7438c82790d220c1c14a92df0d51222e00590788eff134484c8a33041226b2268d1bb041207fc4fb43298e7e1d240fa846114ba02b43a285cb0e66170c2df8abb23221dfc3be878120b60ca426847199c6e222c38c43a184be2c441d08a671d0d2c4673b8a678e3248d4445cba7173d134659d83a983fe26fa194d1910f2a16942fa832924ce058c1e681c723623c242a18b19163a299c6518e71194239d426883a904be0abc588888b251a3502445c25f015e4be499c44d18bb620c441487e7111622f40f4875f09a2319258ed23524c92c660d18f2107052aee55d873f03ea118452e83cd015a347c38d8cb719660f340e385db0b961ccc2df90150f2a1e048b2905b117a231c444901718d22cec0b8856703fe2e7426789bf2362319255dc0ad1821299e60883131865298e06d8d6e94bb02b43a48c4503ea16fc3e08749148a29467e881fd166907d652881f50b7e1e9480a89ea94b34c4c38d41f595821d24567846107961cfc52c871b035e2bb458e81f494b34c4c528c0ad15ad118665784610e7e02b455d8c6a8f831e9480a46358c6e18d42b444618f8211843d292fb07211f0652887c1015a1cfc0fe8b3c94a33f442e59099071d1f0639f8a6a88c311843bf80ad0e7e16fc3e0901514a11f062df87330e7e1acc3bf8461202a3f444fe81ff0bf2464482b894b0a4a15242a18a6714b229740ed8a6288c302b439f874908c2311c7e881fd166d11863bf91910f81056630285c30b7e45cc2b4801502b2118486947c18efe16fc58c85b9035e06243e083c902d202b439f85f70e362af47db81fd163f19cc59286751b712c660d781890f820f240b4877f015a1cfc2df85f7157a3edc586c20915a307f44ba4abd8e36347c6d34abb8f4a3fda3c4c00d011d02b605687890f831cfc61247898b9632f43c48abb0f02416a3c4ccf10e921f040568ad10f121e0455dcff719791e263a48435015a2aec6528789197a16fc61585db0402083458c8b0d12d6071c90d91b1163e262455e478999e232f43e08749015a2aec3c48c2b815a2b023c4c5a90e9230ac3c485cb0b7e080410690150bea1e04742905b12d61af42a18b1e99e332f42df936e997b1f047944c2b87be0f946024ad19e8630ac58c47c18b9642640568ac1015a19061008b2083eb15740c48da702e244ea056c0ad0b9642642df8cbd1e5102b63a487c1015a07d410083d10bb616fc59a81c7041608344fd8973202a16a48d887950f0217d45a28ca50a8626245a441f58e922b3c0fa87810b7e405453f83e1840a27aa0fac0ad0f820f442df8ca514fe0724102820713d6257c80a85a923621e542fa8ae50a86175c4c48ae8815b172c0fa90990e9202b453f83e1159d02b610085cb03ea4264056820b13f518762d08f7088732f4c75840ad8e9202b421c8201159d10e60fa80ad0b96) (ReplayFast.packedGroup 6 0x1e5498992cf1f1e16842aa81b50702002400688b722d6052c30f86070ad21f9437483850cbe498c07a81ac8ad30a542b4828a8c3f17742d08381116e45ac9598673259e3e3c447860799422d4c14a8569a5be494a1c0c1b525664b3c7c7906107020d6430f438187024acc9679061036a18341ac8390893702ac1d74381a5664b3c83081b50c1a17749898b0b0d62150c7c7855509360e042b4924d0df915a695992cf20c20d640da4381a5664b3c83081b50c1a1c541c0908b01210e063588543262618140da8715256619cc30685ad0b42155437488e8836b0e041c281b48937103c07441b58b4206d498992cf256619b430286090ce615543988247111e07621c0c60d072206d42d085dd259e4acc33692df0c12181c30285691eca011c339860d0b5a1ac42a1852523221e549898f8f0aaa06149848abb002a3e8c3a687e522de091444788e8836b1ac42a193130bba4b3c959866d0c0a168430485691eca011c30681b50122126c78380150e620e148b9437f86fe0e04790435b9e360d6a3f2cb8317122ed43f28b848eb33c8432f87308dfb42f455d460da3221ac49898b0b25663e3c967838b0c1a32cc2d685430712309c358852523221e543ac86fd182d1d665918c19182a307c47f8c088dfb1f9460e46e9911e267479083790df916b62d692b30b4217748c892cf26261ac42928f8f06621c7c5bd86e90a861d64649489996a207f457947599916130434d8c7f08e60cc43ca8b7d0ae2199c45986bd18022edc8b78ea10796317237fc8b711311ba62ee85a11dda18d433645ad96f64acc7c792cf066218349898b0b0d62150c8c887950dd232cc2d68c831692175c34d85b5071230f22dac7350e4a06642008f95119e23447c888230eb2454c3af45ada3221ac49898b0b25663e3c96783310c1a1ba46598b7b0e6a14943ca86b90fca31bc5a2847316ee2fac37f8c390e4a113c84888cf0b6a16b47c88ba516e60f545724b73a59e16848c885dd26262c2c9598f8f066218346598b4508022dec39a871f0f2a3cc47be8c4f0e123d945d9916e8dff0e24374cb7b0e6a1ac429291910f2a4b3c95986e90dfe1f946378a5b08e632546278b73168a4bac8d48beb01aa0fe48364b73998e23448198cbd16e5325637f92cf23221e54358852516f61f943748f89168a296c0fe8ae496ef100c070906c8dff1ba45bd92cf0bba4acc7c783310e3e1ac42a191910f2a4c4c641869b16ee325462984051f121bfc5a486cf17e6100c75d4c958e6a0f2c88988bd1f321ddc86e83fb17e64bac5a44b778d62150c53086e90d762fcc9758b768dff4b3c2ee92b31f1e0cc438f86ff22de40dc35846e996f64b3c95986b10a8614948c88795192a298461e90f118a61ba435d8bf3209e2dde5a481fd15d11ba6358854325664b3c8c887950a4a2dec64a8c3d19061a6c3928c750dd2199c5bb4c958e6a1ae43f28c3918de296c39284730b3e16c684885b121251f9635c87350bae1a6c260915b10c622f43f24b7b992a3e3c3588525256631f42a18c91262632749678c89117621c48198a6b197a2dea663c3fb131932f62cf8071003d32567c79313193a4b3c64486b10a8632449598c7d0662183458591910f2a32cc5a788ff07123102601ccbd192a1af46014cbd8d76477258ec0ab0b991bfe35885430bba168495985551e36461c58e91fb2406185c37f8aba8ae3461c5d992410ae11836306861f0cd932ce22180828e3f16848bb92df0cd903167d185c9081e3fb40d588ef00223efc88a85490b124bb407480c509ea00f42c6c44702a514562d4871e80bf017c2c685cd0a2a4ad2110c21f0442101c1db4cafa3f613a4458470586560c9c2ac8705269d32966ad83451aad328e195833299430a2c5a94c4780824c6a5e9cbd3170d30ae6848ded04b63a9a5e0c5c1077d2eee2d281bb1a611bf637e87308a3738d41538d6088a71d0c1df445188a2114c28d801094830c7c7964a3f948228fa5d3c67f1d8d2d562f49288967b2cf4129825119992cf6663825d1a6d2cde6648d3304aa34f2592c555268d2c7e00a800903192c660b8816914852c5e07d84bc892311cc2484b11a1de28aa580cbc1154a05ac5094af98f4e445257bcaf7177a0fd45dd4af787f20ffc6024af582d6288255ec00b232d0c76302831c9577222c984910e8d8b1b1439592548c17182c7e2479380a6042c08481cf20b61e123a2c7450dfa1e4a543c65f23ad299e36587b114bb1b3c3658e3094b31e5c3ad4a4d8332421a504c5cb0b82451a500c6111e5d27ce45486f493e30edc89c83bc935b1d0c4b2c5e725fd24ee2e485c1050a4b5a486c609046123ee3cb8b7a91d725e454381ff15ed23a657b8a0103fa2a1a466c0ad24911ff682d85c120291e463c887fd13e11e463c887fd12751e461018790905b2be457a8b548ffb1ff410181fd12a11ff64b2820914e11e460ff89da8eff0e2c049477d81b641b23adcf85079a366a3a3cfe31bd507d629a869b03e91c7e0cf81c08e330bac82d46e99a4e402c37943c38dd20f3c1e18ace8dd32b041e28c0a8d234ccc59483dd16691a2e93192a08cdb480c4668f648c671a6c3ce875a8b470b640298513027e11ee052810888c301cc3fe91ca8873189c12d8ee4882319fc1558264868f178491042df8c7219b20fac5b50b6e4d4426d41598a86))) (q (q (ReplayFast.packedGroup 6 0x27e62e281f293d317040f9492d829213da495c9fd03fe252a435c6670ded1dce2958cbc820303f408080208b8f16a42148fed2132423492f8f090b8a14648fe45b58b6a02cc634877317f221ac2e38c990f360fb454c91b111de321c646857918aa3e248df8c3f11af035439284ba8af3130429485d90d7617ac0e390dd0e7a15e22e3c19f0b5231a47e48fc718aa171c64b88d7153123a635e88d981b6142a46bc7370bb6071c8d888ef190e172c646486b98d208045a547738b6a02cc634877316964d6462a886b19321e6c1f18a99033e46c497588ef01ea321c61f8c8d03e637142e08f0918f121ae0598c690b6a1dcc5a5873b15311dce1008c688e8f27449758b4a8e1f177c1b285f480cb03bc03246f58a2633ca2e5c529141a1af42e546078bc21e842fc4539820614e22dac5b50c0d1ade7e4858b1f7d1ad629491408b2310842a186c7242e164485d4607816631a2301c6f5115222ac4368f9111b214222e5cb031179171e634879d192d16d61058a648aa711cc45b4365885206ac3968545213242340fc85c50b96146481585f10b2d02ce0598aec861316ac0eec089254503161198e1a8167077490681dd0aa60c241c581dd0166031464b8365241e321c2ec869b19322d2c61f85b5184516be8c5828c86131e9405992390e92102c3c6923b0e560c244e881dd0166483c4f4430983ba3494059854306123c0c8b84553871207722a8c747119d037e0b18b8a8167077490680df0166315c2a887971fa231622a8c0c5190e037c62b869b016617640ee8fd10712316461687350e4a15444e880b10a6a339c62885530d760bec1ff8ce520c5154e5eb8103128d15467e88c5903ba0e240cf80c5190e447c06888ef16ee2f6206fc1dd241a02cc06f8b5288b316bc0f440b383ba48340598c5487ef3e1c86e40b38166037e0ee80c5190e1dc41b2838916e6325a059c0df18aa02cc64c81dd15de031464387a51a4a0e242a18b4b17f2323461f83f7149902ce0ee920d192e2bbc62a80b301bf27a44e840dd882a1c3a059c1dd018a0344059854311d23492059cc870e6e0f34059879506ca16a42fb85bf082a49243c68b4b187e1c8c1c5819907e63fa461140d1801e0342059c3cd2226231445788c710d622f4436869b0e6e17642e38b4d125624b46478c7b0982262429490a720ea136c22c85510aa61ad435b80dd01be02cc30145c78f821e9420a85bf1a4a1e3c29286b316061bcc639866716e9164e2e385c911ad07760ee8aec8b1b00249a541dd83ba29921e0c2fb0d760ffc67286f483bb44cc06286070ee628643ca8fd103a223bc58584091dd2164c2c5893d190e27e42df85ef078203a464c81dd010a12d4021858c83bb077464649f9818a181c3b98a190f2a07448d98fd111de1b3c4fc840911023e2449e8c871e1232648ec81dd17e22dd470c8c3a83bb077463c4a1988123ba42c588810bf6050489849f9a23a4482374c53f0bf5077664b852903b9181e62a86070ee628a43d385e120ae31e45329133018a321c7e888ef191a1e9c3ed830b08920bac2078c990e7a41c461f46079452181c62a8a65038e031464385d922663f3c2c58fd111de447c3678c8d070214943d385e90982326439e86b9197e221c43788cf2221181e5148aef0c0e17843d380c5190e176489789f91432297c89286e8943317b42608529143229a439e86b9198e15e646788d3110e21cc2bc4a199fea3fcc9188a3507b6293450c4a298ee628a45914b7b80760a2a5bbcc2d189641c46284b2394ca1dcc5918c9716a631540628c8716e71d6c61f4b539fa23262591c7731fa20314643820913a24bac64b8c9918aa0f3488988bd1f3243745fc4aef838a071c5994abf870a29f255dc5c70b920eea53ec0ad1ec503160628795270e299457680c50f2a44d2514cfd106cb325c3cb8c98818b03141b28a7d241a28a253ec365018a2aec49e8af914fa44cc4fc4abb86ca0314514d0430bbe48e464b8c99169631e439a8f891f82220461f858b01aa1c947df85f513a214ec3218c8c86cb0d948d8937515d903160628c5493d307fc5a5494785d6497a474c7a5193103160628bb08ee744bc53246e993d22742321c6b90ee5031606285df236216a490687c10bea274437490430a760e2432148b785f64ab2321cc3f193231e464686430e4a1ae43b980d501b2446c5a54643993232345fc80db07f222da062c0c50c863f443d286d1072219cc88a89d10efe251c68b89e90ce923361c288cc818b03141cb8a6515da08244e8830b0a922c2c88a844311d2031c0a7815309be03d4074860d1e164202474d12f15d922de63c935d1919190e1c280c58722190c0628b4b06cb0d9457646438312274445b85df208623a435387a70ece1dac3a08093128e1c7466d8d090c860cfc67448e9a08628a44749043157527a610181ff13d12aee4e884470126251c67c8a4385fe0762514c8e90126251c68448e987920f2c57748b7957e082451447818d2e1e0201ec03d09f51f968ab80fb03f11d3630d80208dfb104c22446e98e7a1cdc64d465f81c24b5230fcf81118108ae31086a50455183606492e48c0f2ccc0fe8a428b5b0fec0e4873d07963cc22b8c5c125790e062f09348835b4acc2d085dd259e06b40dac35b0ae106b68c8844725661774339860d0b5a1ac42a185252322) (ReplayFast.packedGroup 6 0x17844a489fb184623bc7c48f0903a2286c5308a3706c6295c35d8dc5118214ac2398a5b11a63efc43992af17991a2e100820d18761a2c49789d28d170f4c6168201041a0bc415b85d5086a1ea434582f712e51a2e6928525202a177c2df83d3041a0bc42ea8f89237e035434588bd16f21a6c5d589ca8d171cd47cc909b0d163e5c9858c3c965f0f6c7bd8b2e98770804106820b05e20adc2ea894913f629ac47783d318632984535843504ea1ea488a8a5a985b0804106820b05e20adc2ea8c2326b225cc5a783d316ed308e4a4904f13f5259e178873512ce12441f68a1a983f0fa41f18c2e98332d3c7c48c40982b3e648344c0987da0f8c5ec4bfd9816305c5e1857918392fe65908b4516822d245fbc17117e31ae49a94bd796422d3c597849096e705c45b94bad870e10b25d5d201237e074407791f316a524be9008b4f125e46fc0778b52971700440754b53833e3e7c477801116a52e266e28c4c96ef1d3c21a87a905ee405407a819f13d12d666e28b4885ef1d3c8d88b45086a1ea413a930b16910bc615b8435041608341008a6d13aa2d445ac82f1078a078462e935905ed2d666138171101a0bde60088ef192646c464586bd26a60bdc63f480da5d60e32178c8ef192610d41c38c4316fa2d64600906505e20f9411980d5087e20f4406933a96b324cc49a8b7d2362322c0cf8f9f0e7203d41ed81f3207617040e6883f1e1201fc77f8c7f175a14522f4c5e921652d4e03f802102fa1452598c3e907de2ca2597c3ed07de2c5257ec1c5038e2cd24efc45718fd23f607880eb017e08a496848c584d208a414648c381ee46fa30fc3ed0f360be430f4843878a1dba420c73d0d72076a40ccb2f08ae2cc23b6c5df17f9111629786b9088a27ca390d2cd253d187e30f843e88fb14ec26291b7048a11f432d905e8d1747dc35589968cc31af428544f98bbe0a4c27d84f90a8a3c62320c1d1083e3be22dbcd81207515ce83e90208a0f46bc280cb55119d137e2a492ba89bb10947d044918f320f4c2ea870d1efe43a21b1c3ed07d228521a4d0450ac90ade1a482b716ee40b42ae871b041a0f0c2ea854f06c626a44e989b71e1a05c439b81c7196e1e745398df9173a22f4463859b1112405c4e385672086133c4e5436396ee40b410082b706920f0c2ea855d0a9e46c424885c715fa2cd45a29329169e0d8c17e81c70e6e1a6c4c48563216e2d245a092b71711124615b8f5e86932ddc80383a316ee401c15b85d50aba04448d8902d0e3612440b883cf04020d8c9948b4f168a18cc34d88bd118e230c462886d202e206445785652702159c2b98b4108aa02242a584b7253219845a4852909821be4689850706920bf40268f3e89232ddc80382b70c810d8e3ce8b4e8643199c87c42b7856e0e1c5bb42b796ee40b415b832106c50e8e106849086c71e7410689d286430adc3ca8b77261640546929119002216ec2e083210b52067c39d854703e63e7c09d8141027e145497a817d06aa008433984df0d150c863ce8cdc856f2ddc10082b707a61a948038b4e856f08041068b770baa153c15b8c41135e2ca48d8900711de30e46178bf718790ade100820d06422ddc2d482b713a6267c4b983e5200e26dc0ec903b107e3e4450689cb0bbe410c84b85f5138e2734292866718610ade19081d916ee46c424a84dd033e401c4778b53207620f441f8843101a207c7c888af0b6e08cc1b1850118b6322464881c70d7a2d541d182b68a0323bc280869b0d26314c35e92148a03203447781d90baa153c6278c83038e1cdc2f4933b1112035428081f31862170478492c88b6f2f645ff8a0d17d513765bb91b1040217545a78b15168a0f94119869b207642dc41e883f1086207c3f188651dfe3e4445790090ebe16dc2d9872103be1372390d1b1168a17540f483ad204e2d0422a84d30112152c84e84b68c332f6462785df2086425c2fa8c4d18a6149423980db0e41125617c82fd16b10c8619086a5040208345bb84950d222cd44b98b4f23622d140ec89df141912562d4819f0e7618642158b8b11c223944e6905b0fca17040be88db0bea076428a89c70a4a40ec033859b08e6199c24a88408d4b0f141e98c5a892308044b943218eda4aa45bb93590b52175410682010bea0c844b985250a8615242a58b49168a2d0433a84c10d36166c24846a18d4a1a823b6c8fd041a0804583898f16ee1db48d888ef0baa153c1cd8b9917562fdc5d248fd96ee401c47e44dd8abe137247ec201160d1db61e9839a8d2b115c5a0432188421d2413483bd0b924b1c1908db725521b1447e8b4f1dd61db4942869497634b84172487b88e6149c43d4b5396a630bc1f28bd8971726bc1ee89b697070be4180899e96ef082c5bb820b171629145c18bb114360f7c1e2872d085206ac1069099209a42346ee81f91292171407b8f0914c2295c28c852b0b2e17c473f4bb196ee4bac5ba4b8b84162ddc7c48b8297132c541ef8b34970b26dc1ef899e970710d41c94b77840227ea32fc52b0cbd2dd6106894896e705ac5154b5387be0f745e54b4d88561a648ab8011162d1a662158699020616540fc4b238b12162c7da478b8f161a7c7ed4aef9ac63ebc7144a99806e0cdc0664a69851a311c1484a5f802a06748694a35851a49f41484a298d8e00447d548a5914a18aa50cc42b0fc9)) (q (ReplayFast.packedGroup 6 0xd8c5364101a3221e54100820d02022d121d8c43501060e321d1c3b10ff50e765308dc514ad0dfe1ee8c1f18b907de0e881f682f703d425d8516820317742d0808312e62ca49488f0916923f1c5a0861f107d020e07780830202083410087468203020c080820d041608048c892cf129225cc3ca817a839f18d43354183830611920bdd2eb084a06ac2d093590e72497c821909722ae1c3c06a801101f6243c470893325da249448f873d0e46190a080c5dd010604040d5842525d6083415d903d22ae474c47088e501f504061d1808304160804358919125662d144fd8b410a4a150c3ca85d9070e2d2442081d90cea2c8417e83cf02022cd403e8b51073a4a9c5a786b30d3616ca03ec6b900fa22ea080cbfb169e0e745a8917b13b9020e07785b5020217742d08083086a05ec2fb870f0f5105ee080820d04024b3c4b941018bba16840418435041a082c10085f70202267c50d8b150b8e1ea2080c5dd0b4217dc3ca85f504020834041843502f606ac3d4872d213242342148f07039e07e408086f482f714945a78973168a176c1e98f090a8621045a486750d361af42d94101885206ac784908d0a3207e2041c0ef0b6a17842d080830416080415d85f71f8e286c4fd8fbf16123e243ca8a6d14b629842bc8a44810716842aa85e1086a068c2b6808323f63d942fa81c123a612947a0930f177607648d884e9061e0cd2041c56d0b42178424a8083041a08042fa85f7205a25cc58a8b210a4a1e545a88fbf25223c241f686bb079e2d145a48841087e1edc4f14083892a15b42d085e1204a41247c487950bea0f0c10680830a9227544cf89b7170a1dba041c20d0b4217d42aa810113aa24cc600893516124acc0418de10d9e324c1bf8b7d176619cc35e88dc820308342d085f51f1205ec0bf8555020224444db890f17b22c2495980831bc21aec367837f16ca2ecc33988dc82033e24604820d078612540e3873d020210fc41e8f990eea15ec23f868b0bb217a223fd0dd17e504060d1854301fa23944708021020211fc92f83751e0d210e0d184250fc91b0636088d88e9b13043a64841969211cc5a04781874e1e043af483f84022d42194c3291fbd1a16342903c8c671a6c4328f9109aa4a4c319480f908e40ea3adc26917611d3629390748e7305fc23245b38de622cc45585b3117d075e0eb8eee8d0b05ec0bf80fa8c3f0fa46e245478d82261c8d744e78aaa4b7c34244dd833e3e7c0e887431186151c2e6874d099512ee10e821f05c512466028bbd04662d7215bc4e7052903be07782b704160bc63cd879514da40945d442bb84162dd2077c2f10576137460480ef079e0834248899f136e2e0c3b7449189ba12ec2d482bb01de0cc410082f12362124458a8b3517ae2d142bc85e11692150c2fa4491897603bc17882bb09ba302424883cf02e20adc21a88ef0c3e178478491b11812125421f883d107e3e6477f868b075a313486e8be28d17313c86e8bea8c3f1b3c3d48c031d5d137625d82bb01de0f3c198820d05e210d426e880d136e0f8c8a289af207a040c4e681d91196263225dc2bb01de05c41988201041a082c17882b70aba25240c489fb148a23bc0e3873d07c645145308491146e29ac97585e114363c2436785070d82295c52d82f78a5615246da42bb81de0f3c100820d05e21a2c15d8973133e3e2430f89ae857703bc17882bb0d162cbc24885a9079e05c41988201236212ec17b8bd6897746fc06a8f8911de46c459787390bc23c243ad84bb187a187c5f944bb8d724d4c25d8725186d1d6e5f5861f18711ce65ff861f18311a2e15d935909bb08041068973236216a407783cf06620bc415b85d516ee2d3c17bc5e11e1217d42a18bf8857703bc100820d04160bc4611836312ce29aa077c201041a082c178843501de26a45908a2b236220344778c17178630741f682bb1816071c39e85068577305c7c491bf11ae301a077c20d05e20aec26e8c0901de267c5c18843136d03be17884dd18120bdc2f0868b0b5217d410082b72362150c0778b15166a2d142bc8b4881df10d40ec8495070e10b4832915701de04fc0a091d916a6086c80244dd8d1608341788739136e0e1c1e283e309ba26ba39cc2f70bc21a2c2d485f50a4a080417891b10a863c2439c8b35168a2d244208b408e730bdc2f08f090d1616a42fa854323621494178873925d607641ed875b101e0f140f08c5317e23132407c2f1101e314c2db8c3c901f0bc435c880f185e30dc39e81da901f16dc5c4475b989e30e41e285b68d170bdc2f08201041a082c17882b7129227ec52288ef1e120f1439e8a6114ae1ae429581db14b6152434586cf1d351a2e1f192eb146e13762db81d885ef080410682f1056e1754352868b05ee137434582b70eb5124e2cd852709251d6e21a87a9202a17045d6905a89bb1a2c3528201041a0bc415b85d509ba0bde4b982f7169d1376345820d05e20adc21a87a9202a17042ef8a9709ba272c4e989af0eb626da345c6a50402083410582f1056e17544a489fb11de30c215dc201041a082c178868b0bc20d8c2d485f5125e2cbc15d897323623c242a18b4516822d246e2838716510aee59787431f4a46fc5d580d5133e2e0c4d786bb1182234c40782bb04660762497c5e126b225cc8d883871e12150c5a28b2916622d645a043638e86) (ReplayFast.packedGroup 6 0x142635c84730b61132e053805f035e4a2c2da81891a3e1c6c0b58da6878308244df40df85ea4c42053c0df014d09d61d6827481bf017c1e0920d01be2cec90685a90bc21d3c1cd805f1b3217d429284cb0b6a20342ea8c4518da30444df81c7228a05c4619903d01aa040c6338b6d0d720bfc83d87e1115207a437b80b10cce31942a28c628997483402f891b188a245c6368c110a2e185a06fd20d00be2cec90685a90bc2017c2fa85090996037c2da85d517c2311460881c721ba15c40b888cf18ce1f8c477909703d226fc0588c6481bf142426585a90bc217d40cf920d00be474c5f08c45038e437446787e30ae2319c4778347212e26fc63290610bb2037a2b8d0dd11a621cc02f857918ca46c42a289bf0d82318a284c5a90bc217d42929025241a017c3a18f7b03a246fc7c480d51246132c5f08c330d76230465888d30b9a3a8c43984bf0a12319a265d20d0a210f0626e87a71f9e1684059818916e636a207fc0db0995029e05383c1141e2c1c02f8b9f26b20e2420980ff088e1ff2053c0a70781145e212819f1fda474c42144599e6627c2053c0a70a2e11642b8830525d60e241c180b303121c6c5358a2b0e1a05c46c98a45129204ac5ce4383a07a040c008840d22ae3fb41c481ab060a16848c289f70fca42fc78a916b230e0a2c2b4829505a21a84394838288b3017c59d84250af613720fac53503ea116228bc517014d15c61c489fa814f15c430c8305014e03fe32180ff1642163c59440ff8b520a5c0cf8719128e104c2e085c5039a040c07f85f5064e48442928d510e3649ec3198c0718162d7c1fa8c0e8c6702cc2ea863318821cd4386875d142230f2319d145260a18ca321cb510b520a5c0cf8719128e104c2e085c5039a040c07f832724223544059871b24f6309c31a8633188518d63868c9c8c673a1c73b83611c2914062808f848c33017c9458d1f0f524ae230bd145186515d62ed8f7c8ae309a42b885a90aea0c142039171076e17d42ac860f1dce0cac00a8019001a06745b781c1028a0334821808e8c1f09a430886170e061d6c12386c90a260b8a305cee70c3915d602f9359167515c613484dd0b26101c8b883b713f6452c382444f9f0e113a1e0c3c10a2e15c42ba83890b67017c60845758712017c635851100be2f8462283f90aea4a2c6344575a1d229cc2ba8c15117915ee7f692bc8ae328ac28b84dd13f63e8c2e081cd14da29ac2ed8a45143643744678f911efa29cc38489f70165145e28b83891f12017c59d45179f1227ea1e0c3c10a2e15ec2b8458fa28a2cd22bdc57b0b1e310460385a90bb630bc5e590dd119e234c7c888731efa283468a8c39035a410c84b89af186e1b0461e458f8af6163c6128af70bb61cd485088cf11a63e44439875f0b522f0c34d8c172362410c84b89a918261b0460e458f8b5245142d98c5b228a176c2c790a10166233c38688e68b670ffc5ec458f835a26dc5ec82fb0d7623044698873115e2dc430c457b9886309c64e85a90bb615ec059870d18ba071c189883307e230022bdc5db035a275462e8c01038e1cdc1f883b91b0a20bc41888290e1221cc3f388bd1eca28340b18c8b03d2410c84b811518fe198464945718782029e0538a368a2f017c28b8571164e2cb459f9145163515c6216857120b5145e02f8a3d144628cc8a28a528783145c1c8920f16a22d3c5948b150bb61cd439283ff0eea233c7c88f7d265206b42bd8b4f16522c544b98b450e4a0f022bdc5a9212e2c544b9810b16921b3c35d8a628aaf2d6c05943c18d3614d405883c08a2f017c59d84dd00be144495f8c6b1ef60f6c02f85db0e6a145c4678f910ebe146634d8c648a2f1cd485087770d762f22288c05f18d9137602f8a4e89972d8459c44c981622daa261c41904d244f477d83251dd628d481a40f7802203dc5bf44bb8baa176464344958d961db2240c3e90aad11fe839937d0a2903be18380ee88eb27a480a420d8a520832232c0430985082e2eb820a88a32e0c997444d8a5e22da21fc451099110e62e3851087a718945d043cf8b1e26721e2c7a10c150ec60138438873b0d44923437f8baa2e6a16dc05d05b50d8e0218fc285770b340a08fee84eb113423a420d8f3a34fa105c79904e9076e29381da840308747cd41f781363c420ebc59d251d04066d081df1a8903be89e8269063e23f417440839116075c7b0810880bf03bc2da83b123221e54358820b0b42020c02f810103ee3f1c2b682bb146e296c53692b30a860dfc1ce41f78202017c1d891910f2a1ac410085dd0b42020c352820d03ee067c7ff818103821c5493091fa83ef020c10591910f2a017c08086a514d628dc5228a5b0d260f740fb420d8d222d3c59a8b450d2607de464880f03b1040602f83b12322080410685a10aaa020c21a92cf03060aec47289af11c225cc4db856d033e0f143d48a191706267c1879263207e076202fc201041608340418363259e07dc02f810083ef1ac41b1854325664b3c8c887950a4a08042ee8555086a1ea40fb8b4f168a2d242ed83d30d3613040ec86750c660bf4866436387624644100820d086a0aec4b9856d200e1ea2053ca4514564514536405f8b423f1c8c887950d6217742aa874311be07442e683631ef64d640cf91bf23a6029c75184cb0c1e185c398859700be120482c84dc86c7))))) (q (q (q (ReplayFast.packedGroup 6 0x219608a812719a5124e6448c7d192e124c648484795262adc1198ac88937055400340ab8ca23dd2054c0ab093602a2421c6390f61210614091a68317062c122483f909e2e3225cc4b90b560e4205ec48d179d02ee01d91f0800702ec00180bc907b041c02d8f229067008c03b48318c723c9202dc05b020d001640280048a3704c445c429d8a360a7414d8d6e8f33015c01b81450f3120be4178ce104ba3792417c25904ae340a09ac1351d3120a615191c290330b3c8f74793806e050c9b1441782920b3428982bb26820c3c20b8792901b0b0c347880c901f013408f80e6901b09f487247ef8cae0af48eb476d80a61db23f2c1bb23491f8602b87808fa7009c88383b08f6f0de42cb4799a6c6023c24f84ad26d11e0601b814523c91dde12785ff8bfe1fcc11247758252134c78b476f812e2f740288bb88edb04fc047475d955e2b8c0708a7a8e8f25444ed806d15151ce604b811301691cb62af8da88b07166c2c147298a2642d238cc23105191c565578ab10a4e2ab2387c0f508564412382d2f315b11bd637a921d15a60fa456146f5959a2b641fa8ac48dd317042df842b1fa50f9637483e515520f7455346e9959a2aac1f88ac487cb0f7c1f28ac28d6b14d4298895a8d4b169c37446618cc21ae435d8ab088eb067c23a4695928a292c0378a0281b32b9c570852715d5035e06b80d915611a4620a84488d172d1434a8b4a8d132064599466b8d722ba2330cab90d7a2baa197c689065e02a605482788c871c347584635840627aa319c3e312dd18762eb90e68c33186453c894f041e276230cc89512b2081449b46178c161a6c307c9611502080c4f6460b93ce29ec101895c8b670cbc79345ad9292167e0ff89fa8afb07fc4fe457b80be31946318fa918cd15d66e28c668acf3e246194551838e176c7c283f5119e1f8c7f18f910f0207a22a3c5631749132e26086b90a52132a288c73d16aa233c66341f58bb61a6c05881f4899f05ac2a781c70bb6444c45e88c711121f9c80b81e9099e0dfa26ecf8507ea1542265c5eb110e21bc467857d0a09103e2078448898707f41d2415d83fa2cea068c15d2325020e04181fd01a1113e183841925de08fc26141ef8cce39aa0b4c7251182209c80140d1810603443a7839b02d21e9c90685e1036a07bc2278f8f0312155c6d48a2107f63a242068b0103fe250457c9125144a15e4513444f8f4e4834517844f0aad07be0da87a7241a178420291ff1f723a243518f8f0aae1c745178701080644f450941b5a41a0e420b4c5110bc2017c26e85a9036a07fc60881ef0bc2017c0b489bf188a3194784929118c6319c45d8fd7198d06d602f8c110e9e0e6c2d485e100be07fc0da81ef8b6a05c40b485f5137e3194784854318c62fc463341b580be16a42f081690bea14944df8c651e124a440da8b6d18c6319c33384730d72130445992dd0d2e45bc5f0416980be46c44df40d1810605a42a38567010607bc1c481ff09963094059817113a631048d880d1191231f447f84570a6232442a18d9f26fa3a2a265c0b303fe132c39a89a92362034460b85631825132e874870d0b3615d445e8f991fc226bc0688c3683df020c0f781ad03fe274a0f7c1ad01063b141c486b1035a07fc0f784cb135226bc2d689b683df1cd42ed81c5135e06642008fe1119e23547c887ef0ebe07bc4cf869b01c2272c29d89cc8acf28ac0b481ff0ace02cc38d8189227e29aa2b3c1ad1291151e613808302d229b42b385470e3602cc31a8c9d13aa46c406880b3227e4df474989df1915159e0ff80828997177435885550b52101c1828269076e183c305444f835a07fc4a641698b66017c28887a918d61cd42ed81c50bda017c8c88d1f0e3616d42ba8cc102e243a445e88c71112166c3f3901718c607a42b386d102d10bde8c885b482d3133c63240a78d721ad2041c0a7010605a43d38f8f035e0bda0b4c05f1822020c053805f16763d440b4805f1ea23e242bd8c6d099631121fbc3f712f601c44de43f780da01ac5b44169835e06242f0816900be16d42bd88ef1e124bac3678511089e319c1fb8c628af7017c1e044cb80be23bc97592cf18ce2f842bc8c64889f1aec35c8bde87ef4d4c2958db50a923192041c0a70106132a1c1c3db05d64284413938486932344411889685ef02cc0c4816b1b51020e0418b2101062d3c0d7857b010606b41d24083870630941c181af0bb60bdc24180cf07ee103c0418fed01663c242ce816b184e44a41a443f7a086176c1048c27180e305c4d487350d3623bc3af844f18390bde2ed8383035e167c7c4820907ee02cc0c4859d02d6309c1a48f0d182623bc9758c1d0d9e2ff499682f68b3f0e0c613873504120fdc059854f0b3a304c60389a911de307423986b921250fde0d689a887070fdc2cf41098412274a041c40f1fda488478481ab1ef207e47c483830212020c79d87290c3916c6134847a8b3f05a40d782091eaa103c7c48c9d0b3e06244e98c5b11de4bac64886cf17fe1ae43e9459f835a274a2c7c9b1228a26e22b8c7350ae10fde10483f7019e167c5db90e9131e06b405943f78bb606bc7aa840f1f123fb48ab858f0e6a075c05981ad070627dc4db899f0e120fdc8b2458f835e151c2bdc0b303121c6c89f45718e6e31722a3c1ad13a91426295859f0e4a142228bc3f90a8d) (q (ReplayFast.packedGroup 6 0x19747838b1e856f0e44519926f0c0a18243988a1885070e442d485df0bea165414180a1056e47ea141c595072216a484b810b0892410c339879505760a0c87d895924c61de44ea83b309c328d44ab43b383c6020a141c71b072216a42ef85f5208611243ca91d50ad60a0c5bd8b6e85070ecc55d833310020a0c27d43b3876a0ecc2ac85cd09c20a5401d808f04620054304832a8b2b0e442d482bb002e36dc06480c10b2a3e740e04595872216a42ef85f52086030423291fb0e3613b427180c908921e548ea808f002a15ac2ca83b7051a2434195459585020ccc1da83b3267915ae2ca8bc30ad6301a2cac67300350aee2d487490f4a48e484484490f1e34942de8ff122e216543959225127e0aec0e08015001a3c0c779808e927f1c0c92d4897848609043088015065516964a1894d127e0ffc2d28896818b0ff40624a3592aa0bd44ff4963833210047de8fe0904f4e141ff85a5904e42821a4c19906923f821a9c3d50105065e53f8ac70ad62ad200dcb29162a19d44b1400b8036002a050c5a506a60282005c013001600640cb49ef8b1a479c94b422d81e203ac05f822d25a1258e11982f51c46111c704470185ea0bfc4cb456b87fa08cc99044f192c627ba273d2c10ad10d4e400926d248215ac00691ad1fe102862d2880126ca15bc7f8817f121a3b9a023c5a504d245c41db804706a61c048d69235146a15ac0e9828b09e2139a023d1710b4a4d947d68801008e425414580a10519005e00b8b7e93f32d7c3338c12814313c405041979b6e48a20abc19702ad1e2600a8788803f01bc00f40df81be23020bec3c91821019604490310b56067c7cf817d02f20e1c4fc80648b5f16bc14a406580423d24032441388261532525c2331c29269e01d92ca82031f74080458f8b1e26ac1e689a68b1f0f542c74a3d9e1a1c6c5d749f9a3b227e49314a33a4da2004022919493af07840f18d2e8b1f163c4eb49f184da27c2517c3ff220528b651083cd1459289e1ff83f11491289602f8c45079a276a0abc16702ad288e0f083ac93ff08cc1ff8e04911322244ea491194da0fd451b429d91260a7246bc2fb13fd22264db8f85135d0ae617d82b88eeb176c44446338c6624423b7c48b0ee9194608b876e8b6f166c80f41cb8f3616da0abc1cb02ad174629385d0823f047c46b42d985b2194239cc0230e7111a616884688e3f177438f407d8a5201f22dbc3e30b6d28662ad8a5e92771e745fd45538a6e154a3bccb3d166d0a1e143893a8e970acc3bc40fb8206004407d42718e9609c24ffc2ff13fd037e80080de942b476412081a91ff50ae606d82b89427233c9a1431787ea0fe450a4157862e055a508cacf1f1229fa501c3f31599172e0e387370bb6172a0bbc7d702ed27de2a785d3110d26262eb898893db3f441d2c9ed074a27ea4f6c1ff13c707f44a44885937a2cea2f6ca7f12be081c56b45d188ae17444f141938bda2bb44f58ae915ba153c2e8859d0326115c44246e988561ba459185f691131cdc0e3888893cb27b43a3806f13c918763cb861c89a3017c2684885898211cc293888510c6135230fc79b0c3d27b60d7806b0e8d27a63cb8c7e93cf327463e8c2517ee3242178c2f1149d278e23988a093971c344e549df83d6183a4eecc6d0f2e31aa4edcaf100be31aa4ecca6b0f2e29b24e6c9cd169d1cbe595872e939b1e5c5a849cb8f2e309a4e3c66719b10e9e39e83a69383081453f43c18782293a4dec1fd149d256e4de805f12b526760fe8b508d171a2c5a246ff8b42177437f496392c6080c541492b961a24aa288c1c90a2126462f5899093374a6463348678cce219c3b949219242274a31ac95f0c6a29fa4c3c98712bd24ae49589ec8b5b16b44b38209130f080c53f496792be25860fe897287f72bcc56783fb14fd16b62d689ea92bb07fc5a745178e7a145a4acc959264e33424acc131024204ac661495380e2254a397c72f239230d24a2c9c1122324444b8472f8e5e25124a7caf315ca2b74574866b26a515368ab8b168307060c2a649478a924c624a2d1d1164d25060b181f4899f17ac2674937a3620f82480c05f1202257a49aca5714ca298450d89338d7a1afa345cb490d16414a319c3ef0c6524be82384d48c3b1a6c30e492581f2150c28f491f80be10d4784861892230fec4da490f967607f456b490583fe2cea480c20714fd148602f895f041e27aa28fc51f0a4121f61048a4e8a3f147c2c3887c91cf47d45f048df91be01ac0378a5691bf271c038894891b32b7403889ea91af01345d348d5891e47ac1d842399e5608e2465c00d007e328a3dbc3770f6d0f4e01483d29187017c4bd412f826e2402092c125025e230a464c03b046104960928d209187358c08c8e48824b34e40928d42864f0034193412f825e045c6b5478b8d461e2a45fc05703720e240df927a853b47648ed829c9177196c1698f74853b0a74577482f905e374c67c825b1c9522e6257803b246d11e601d8057017611e404740cb81460a04065451b920a146c08d8d62916f1cfc8a446518ca2144c78148b59336017c4aa405580aa22d2459cf6926c61952279c5c109e520ce0278832912b0d549b0486590ca348408d8cca91171704856486f8c723b6a372c6d90dca3aa223dc2a91c65062e302818a88d3017423d446788d2119c00486050489) (ReplayFast.packedGroup 6 0x13ec4ac86050c1218fc31c8f0d0e62165c2878ed680b3002420583910b52110c69290150b76004c00b85bd232202cc22081c1034213ec1c8901b1a4a16a48c8871b00b2018448585230d9608c40208959135243144e940618722406c8c8871b0d4a12e402089591e1a26a48628171139e26844ba80e11ab101661c88d250b520164485895f0a46256436580410461016625c804112b2257a00bc391037200ec11886050c121cc498392570b2d004e1c88009088640542dd93870882102c1c885a924c6464400981bb157a2c7c771819709f62564447897e80270e442d492631a4a464438d80130382005c02c8061139a23ec0ff898280c32d7c04185cd056d01668c8871b111e3d1c1be83331745005e548871b111e3d1c1be83331581004e1c881b900262a643c4812515820cd44754013810e127c93c85ae8013005c1c58081088e07648c8801300120d3403091a11fe20edc82b92390bf209b413e827f012619cc0878059051230ac0f18ccf1a46046c08240598ce6024c13782bb0c2e24a2009c34b04f60eda004c0d70102111c8c880b303b2005c1c5805923b647b4120923b0012004c08082891856275c06686d105050406137919104860c748f691db1856040492789290c1e1d5c76b4101848200248c88243063a18148ed86d108fa11b433084d680b3035c0408447232202cc0ec8017071610d4080826300b20a264e681fd13b1016614186d120ae01648b88c2b04fa275a141c673222e19d40ff810484c7098c137c9cd05062762131d19106620e5c30782bb0c16016475c8c2b07ae20d4402826f0d3624a413f8289249e1c5c95287b509ae098c46c8cf684df46443528a5d04dd01668c8904b0ce61a9482b85a7021645c42fd827d0946016215dc6d10bbe19cc2fc853b0d9e09be33088dc8203035c040844703b2005c1c58331072e10d43b88749247242243c78a410bbe3fc48b885890e563d6c13e909f0bf61ca478187210ce609bc195810110ca0aec1ec883910761e7a080c67326460402195c67312be219430782bb8ea61d546fd8ed304b63462137c92918562ebc3ab89d70c1d035e0408447232202cc00b838b1b6e1dfc3c291d5140a1b4435290570b4e450c00885bf1fe245c42fd8a411eb60d2c137909f24d62fd432380d700b227344ec81fd0507080c4af40598d9e135c02c866109b2275c39640d79fb64222040c017071602041a683551fe20edc13680d7032e0184447879080c3090c1208f350cba46840308f06832f19cc8218ee32649035e1aa838b0efe00e482185a70116139c8d04081802e0e2c3c880d708921e943ca8017071602048ec819706960edc140895912ce25220cbc2430482018479a865d1e0e0c741ae8311074a13c44af8a7f13be258c10189e08103005c22487a50f2a0e2c040410592c2252206bc017071611243d2879123aa1e54040c081032e0286104859e810302044f1897712d225b44ba88271271020627084f0802f0e442d482bb0032005c22381d923224054692938701661c6c2dd85bd1fe245c4931827d213e09ec04081b703762c7c92d893f140e041450088dd01422734062886503fe2b0476b86d50db20d046fb40a18e3628f461589291d722ebc3ab932903fe07b44238d5e81031c6c69285a90102406c0e081a1033a04141958f471402237429180a1139a031406b932c814330ac4948baf0eae300a040c71b140a49ac5fa8081139a03141d987890656280414181ff01423b5a1d9c9cd0e361a9452e80d7050707fc56040d783fe035c76b8ca50ea62bc2062c71b1e1a26bc062899e81031c6c02c8f0d265207fc0408ac10143360c386866715bd02060ff86a514ba035c26b8d7b0da635e202cce271b8635f4760874b1aa9005e00c8391057611243ca82830102016400b8b1f048213ec7718959056e3c3438d8595076a020c1ea8b4f134203144d84017802e076202cc3910506020415d85a9037606e400b8058810300642d480a10bba139a02cc4490f2a0adc416801922862814059871b16be0ecc400803b046239f430486cb01023bdc3c4808f0656016455d852287671c6c4168295024a43249278bdb0ab61e243988e7d1f1602062e68a8515262a3c54d8a8c8033075400c401785060e442d4808121f6498c00b80a10bba1ac48fd856906c6223a00bc3910b5202040e081a109f643ec931828308921e5415d801712b20eca00bc3910b5207040ce81a121f6498c00b8db7077619cc44782810082116227dc01d02090eee1c885a90382068487d9263203649a41dd804109710eee38d888f1e723d1c2d788cb00864a6436783b50a36065c1dd8bc30d760bcc0f08d90877730846148bc51536306a1dac71b1e1a25ac4ca80c51349020614180810d622e5c25291fa81030e440dc91d5050611243ca82bb0b521c6c0408337153215ac3c48125007608c496586050c120164398832b260e1ebc2e283ba824b0a5419990c9065502061c881b923aa0a0c15d8449002e1e546db808111b63ccc00c914300422dbc2ad8161076a13ec50285ef076604940cb871b03c607840ff93291a5917361ea895c87671c6c786859501060ecc0f08d2c8b2b13844ea44fba4422c7200cc01913e10a0e14181d8856f25444c0835312f10a0e82186730bbe0e442d4909705760a0c0db81bb056e223c12182411e6a))) (q (q (ReplayFast.packedGroup 6 0x6653e8390802f3f440088009002e0e2c31a40178f2a29f41c885a9202a16ec9318019159e2b045638ab515e20f2c81f401181520e2c00b80110dfa18d2008c01701520e14004801900b6112421980111c1e08cc563405b81520e2c7e88634802f02a400484430f4a005c5678af315e20e141c58ac711f223d44af89eb07ea3e14392819500d60bfc46888d319f6080c41188af0efe29fc1b4904308262b94114869b0a6a375437c40178f4a110c1c280190102016c00b80d9156e211c00e40d9870a0e2c5638ab5104e27aa00bc01707f22a9a02dcacb00b62ae2054c00901524644059871b15822bc456783cb0c8502a657880090f4a02a41c4844301b22b3c39b8ac111f223d44af89eb079601ac0eb8e4519f202cc37f83fa81532bc40048acf0152036617f895e81531e9422180a91c8a2bcc1fa8ac681530f2c560408195522b0c02dc017008f08cc00ece051126476c8ec8e2b1cb60ac46b240119126476c8ec80111c59005e00b83f107fe2b4a00bcaa907ea2ae2008ce6f0562359a004c00900220c2c00b84050025006e7a3869c802f076400e801b0e120024008830b02221d0c915874f072e10d41c883310e260d641a7835701660cf400b935706de1784784912523fe11247e785f90ce61a5c34f85850b321494054828b028a20bc1ec883710721fc441d8047097607842b2887910fe207c434805b0f3e1a2c0fe8a1b146e43fc801405ba22e361c12c8d94808f08445638ae515e61c940c9401da41a002200dc0090036110c7dd401b8012004418580138f4e1122008c0090e8600441c2801b0882111c520935700263d6c38883b70d5a1dea00dc011070a0e2c00485e10f4e24f49ab8fb906b20d3c1ab833d1f9e17e482b84ab0efe1e4497e882f048247642c6895912be078c0f087dd1a520974662401180120044202801b088e004c2f08f8f23fe1a8c13f871d064a0eda00dc011080a005c224401985ea0bfc4aa40178f4e0022009cfb924b21d9a008c1b5001300242038269076e0c142c98221002201645858013063e0d2c47e80ef05160a3497780bf0d06196c07986c8802700241828059080e09a458583b70442004c559832306da0b8c00e80f1045a03ac05f930325a246ac4d3894680270024203826922e206b41db8305072215642d491b1002617d409d930316de43248ac4011802e00444904017a41e005a008c01100120c141348221080e00647c4920f03a222041c8827122962d9c07d88c50c1a493c364875a8033005c004840704d20edc1828019070a2acc1b8836d05c6007400d8047130e018487a4047820227aa00dc5550b421ac4289883c80330024203830508921e5400b801104d20edc18880191132130c53f8963158d0066203830508921e5413483b7062227ec5368963146d005e004840704d20edc8b8830507160e242d480190ab217d40238013002e425c289875b05ca1814927922d0e31005e083805b23722c7c0e0401387120e2c17482e30cb622fc8f38247163e42c2008c009080e09a48b8830504423f443a487a50d8a03747b987c121121e3c005839100221c9c3618a29045627bc8fc400983b200247e081a90b1622042048f89142a3f449078013088e0c2c2fb85fb22e24d0413d85b10a7e024c33988dd0036262c35d8016803727645368a1b145e28da009c0091f8206a42c5888101aa452c2048db71f1228547e8920f0722004c00d81ad11de03dc05f8fbf01d208a414a8f39111e019c04284928037004c004920f1241004e004920f1f12102422483910f2a3f040d4858b229636dc50a88811fa2004c00d88ef01ee02fc7df80e904520a5479c888f027e021401c88ed066a1c5406c8827158d006e00980091f12102422487950036262c413906f158d006e00980091fa2005e4ea820915e5004e004920f1f1210241c88fc10352162c8a58db7142a3f4400981ad11de03dc05f8fbf01d208a414a8f39111e296c04289348027004c004840908921e547e081911f1228547e8920f0b4a235c50d89ff146d004e0048fd1241e29b2004c1d9003600241858059035a02cc0098405070a005c89581af00c244da00bc71b15e206bc0c48af314fe2b0455a816d0e1a100c6d64013801206b4059801b06160164009912b02d616742a7899d0bd607f48798b29162a1c949c28827104220943ca8eff0fbe217c88c837f036612145a0401395e22bcc0098ac7002e2ad200dc009035a0c2c02c808100360e141c48a6b02030184515401b80120c2c02c81ad020227ec1c5800f0b521c6c99486750ce6273465d926300350406004830b00b202040d680b30202043c1c58a6a821f0c2c1c8800f236219cc5ff8c8918fa279c33382f50a62150c731410180120c2c02c8081035a02cc080838b14da28dc50d89d9069104061858059035a0e4438d800f0b5219cc06b8c27180e005c5e140d787aa1c348628cb51ca23a940dd926304a6097467a408181020e244f5408195e229fc5638ab5002e2bca02cc40b0f4a1122004c00900b2082402c8961001101664c3800980123dcc1c4838513d625244ec8059010501860598189218d01660ff89f507aa27f2009ca77002629d200bc79702d1004e3cb8826801300241c585ac8013002422191910882102c1c8871b0b52405469293870b76004c00b8059036e2af458f8ee324de) (ReplayFast.packedGroup 6 0x1c6c33983cd010627a44e5859b1d4a39444fc92c904b205c440e406b835a483438d8673236216a41c48fd10f4a4c2c22483db082a01ac0b880d718fa3224648866710f501ae5908c07182e30745268bc2808f19cc5608af115ba1c341e586671d49005e00881ad0166002400b838b070a2b3c5228c2f02d606540238c5b0bc22be47848c4f12a63132023c009061629442b88c5d032a05ac2ea854f0f2e209c5ec8047189a254c2848c4f18a615240639244808f3c2482185bd0b82313c80c91b318a62bf42654017802206b4059830b0012011c00b8391031201ac2f087a715f23f3c1c08f09081e337c25580950102468c33a409596322bd2040cdb1147e07f4344406b835a02a462d401786160024007920d002e316c2b88c5d181631343cb90ca802f06b4906871b0b520e243d287c11a4a11242dd841524c6316c00b8c0a808f0024567401d864e09da00ccab515ba08cc33382988023076402380110032007403582090f4e17841c2838b0012291451b82ff07ea3f3c1c0905709561dfc52b88df010101ae00e80110032011c3d385e1070a0e2c0048949136e26bc1fa81fd12e63f3c1c0905709561dfc46f93231a1a110417582f519f900760088019008e01ac1048011003200741c58a6c80d700744ea404780221e9c2f08019070a0e2c004804712be27ac0358acf158e0fd417f8fcf0702415c255877f15ba02063338d0d088233f2023c01100322bcc00ec7a70bc20e141c58ff324623fac3b4844120ae0d5c97e401980320044004801d0882111c182920d0bc23f3c1c08f8f20ae12ac05981890126237c023808116220f240b88cd68103302c6268171138d011e55a8af3159e2b741fc86671a190076008801d0f4e48341c8840f01421e9c9068391081e041200ec011003a0e443d3840f0c6900769068010803300443d1902d003100460048011003a11042238305010202541c5838512563f44100804713a608245378a39143a276418b931e812b02541c4810914d502561c887fd01b10206008801d088e0c14220800901020e2c1c283a51fa202540568209079a27644888e88815b27544d7899f0f2e462204ac0e9136d0206008801d010200242208447012a0f340419191015a018487789d8815b111c8c883cd01060c1422083890b521ff480a89cd0b76498c0ff80c4812b464404a8389015102564db83910ffa03aa040c447232202cc182844100123f440568019157e1c6c943878f270e34948ba8fef01020f3404a81ff26523a1c70a8d711cee1d441598313161d025638d8f0d1d0e35c40f680dc8103302c1ea870d218a3a1c6b881bb157a3b8c0f6886512dd011e04a89b8803b00440048081003a011c1c2838901de08241c480f3081e15f2079c389070a1e5404180950792082451640ef929626ac4dc83c901061e542078ad0808f0074023838b124102561048a46808f0074040801100120e444e98047270e40548c884490b9e02cc1ed8c5b038e327439e8c25188232241e48171077202c40c7404780120044040801d0f2a020c62d83c91849007604080110012007402383850712103404a80ef079a455404140ef881a11241c483850f2a020c1ea8209144102564a489b7079a020c3ca840f12c1011e00e801101020024023809501de1bf4104838b0b3d03be00880ef079a02540048081003a011c1c5844301e6244417f8e4481e7082400840ef812a004410480090022020400e80470716291204ac0090022020400e80470716025437e8104812b00240088081003a011c1c589b7079a1e5422189d5012a25cc4a489af11c2239444483f5032a15344688e450452208c6f1824b0fa902561c589e2808f176c04a8047079a020c3ca91910dfa02cc07781ff16522c8499491511fca05c42bb881a81df07fc5a84047808e1bf4075c1ff166902564db83cd01061e548c880b30e363c344d789a90626431404a8e76803b00440408009003a0e141c480eb079a020c3ca840f020a08241e680830f2a464408040eb808e4644054c0611815011e3ca808307aa302a00ec0810022002400e838b008e02a407483cd089210cc179829d1c0608241198a3681d3082452240a9808e00741c589b7079a11242199191053a02cc4a4816b135e08cc7018d8906aa46846e38257202633b2023c01d0716110c02383cd015203a43808e4504120c5c51d40e98412235c7228317144e287a054c3cd01d202a44cb83f9136503a672282f5133d02a61fa83f11345011e22189b7008e08245184047936e082450b8a4911ae0ffc023401d872216a400e9015232211242dd80b30e3610cc93180e9079a1cdc05482f31c06394411991268153071c4d783a1015103a66178233136e0bcc7078e0d0ea6380a00ec7950886020c2c783cd07aa30342488bbd15ee0bfc00e40818f4a2afc348808100220e2c4f640dd92da0fc44b440819fa2004404080d992ba274a040c3910b521e9480a85bb24c6464438d80b31a4a3f44040801081531c6c4d289951e1a292a040c3911746005e1ea870d01ae38547288673095e09446834011801200442208447060a005c02d8acf15e22bcc55a83f90d763a2475f83cb0d9e2b04352838b0efe237c68740179fa22b3c4af8af114fe080c4f5838b07122b048ba910d158d0046008801700b72bc43cb8af2802f00443ca8691002d)) (q (ReplayFast.packedGroup 6 0xb92194c52b10cd06d613681b4864f4a9402490af04590c861f6877c863f16fc5e0431d849e33ba18dc1110626017c4f2431998c6017c56e431786620d4a189c3f70d290c2e0ff8ad6860f0e1c60843059dea1e2421f42f380be257a175c39506360e4a174c4d10c310b9604f805d00410b8e0278f7717a906460c883be8577441c77242b786da225a14ec2e906e60b9a14cc00901210a56314867c8527114c1de841b23590a469678f18851f10940dc4059871e0162146c4df00b10a2e89e805881bf037c02c400b80160162144c8b700b106d60da8058850f1d6c02c428589f201620d6c1ad00b10a0e3208058835306a402c428194d2016213fc89f00b109f6143805884f74d5c02c42779b32016213ad30300b109ce8b7805884e34b4402c426fa58e0162136d2c300b109ae8718058817f02fc02c42699df601620a9c15300b1098e140805884b30a1402c40c981920162123c27b00b1090613e8058846709ac02c40c181820162118c30700b108b614a805884570a3c02c422985160162110c26900b1030e06180588423259402c42038d4e0162100c56900b1031e063805883b700dc01f8d050362368a0ebc3e906cd0016403800481bf037c52a406581be01920dcc0df0a9906d606f844e82f7037c0bd41b381be1a120d6c0df0d4106a606f878a8347037c19440ed81be03b20cbc0df20d5065606f84268327037c94240bf81be02fa0c8c0df1e65063e06f84bc80ff037c03f416981be3f6a0a9c0df1dd5053e06f86208043037c010414794222b1a092c1431259043e3338adc8213282402c41078012036606c8916820b0a3402c4101935a016207dc605230103de2df915e81e7037c10f90ec81df2a9402f8bbe81d7017c56040e9958e2b3c7c28af281bf002447c805f12350026004805881bb0a4402c40cf83da07da059c29300b32a7c3ed80b317a22ed40678bd101ba02cc54f805f173e4c4c02f8b9f0f4a2ed43ed871b17a63ac40ff81fd03c60f541e68985141635545c08059028e349206ec0b3153e017c5cf8bd101ee2ed43ed80cf86a62e1a059c0df153e2e3c06e80b3019e03ac5cc80e9131e0e6c39b890300be2e7c3ed80ef141e03cc0fe8bb701ef3f4458340f382d60f3439b81c70b36153c2ed85eb1f0a13741fa88cf06323f8c77f8f9113ee0e9c7b3875f0cf602743858275132103be1cd87db2362151a074c05f173e082407440eb81d62c1c02f8b9f03fa03a2075c05f173e483c507820904e6263a06eca9f00be2e7c06e80e98716283a06ec05f01ba2e7a06fca9f00be0e145cf40dd835a40ba059c0b300be2a72059c0b3173d036602f88f481af311402f8ace818b247435c8912815b0dd41b883b68153018c3db40a1877a0dac229409595f6017c538409196ae017c54240818bca068c8e9406b8e1a2b02030c5e326c9016e17a886a808f199c2b9898c803303e45c54017838a4b62009d0eb0cdd00462d98278801f0ffc35d80de8013076400881ad0166005c0078019010216740b581c7070a153c18580470bc21e9c0098af90702002478491250a4a07f402d8061186e3ea461e4061832a254c5a08c7f18ea0bac39e872516aa284a02dcc39191631bc64181950e4a199c42d4047810216740b581c7070a0e2c185804700c2016c048844903fa02540508c41193a1c9403540a182d6071c2ea854f0e6e02844a983ad21e6065443c88ef0bd230f2050cc7f14b230da04acc891872322c5a28797070502460b5838506161e542218091012a31f40388320812b05ac0fe809511de43cc4a98b4080b705ac7e881fd16822d1433a9242808f05ac0e38385035a0c2c88c8f0920861e5422187a50b7a016c0488095188232740238c90812b071c2a78737079a133c4c48c928123322461c8c8b0e6e0f341fa855106aa3672040c38b010229ac2f087a715f20024784912514b629b452b8a610e7a1ae40ed408187160e1451b81ad06160f34040867314ae01843338a5b0d36115c75092a51d19020688c90430f4a296c52c8a6c80d7153c0ca806b12a632045a1873d11de0bac63b938516aa2082035cc71168e01c447781b3190a3f743ec40618a92031c0a7815300a61f9404882290c1a4cdc19a405b8a96406453390b8808f1cf42804019801e0e141c58017002206b4059830b13d62b1c0ca80190bc21e9c57c80091e1244945728af315ba2ba43928582803327ac5638af10e6e06b4059859d0a9e006402d8af31322209c2388ab5008e19cc56e86670a122ba42a18f0522022b948399274808f06b40598f09208616f42e08ae5203246cc574851114fd00660d680b30f4a446488a84490ce62b7457284150cce115c55a801905ea119c72f40099f9e0e0425585850f4e17841c2830b001248c439f87691fd649741ab832f111e0514145400f802e00440d680b30616003c1c888cd008e01842f087a715f20e047849125081e149403581fd0cea2d047c68b4480d728ac52d8a5714c20f240b88a950aad01860408061184a309c3cb806a80c30f24030808303fa1e542078b4e81032764535806b879a020a023c391119a27ac56081ad016605b402385e10f4e2be47849125129d011e579873d00b62bc41e581d6801f005c00881ad01660c2c007920d236219cc38d8047038e01ac0408c2518fa32241e486670a62279c2a18e968103) (ReplayFast.packedGroup 6 0x23c40ba40338abe00ca054c34b056d0166014825900b201ee118802880b3379c0048029028634140218d6d048238cc03a8059012101d615882a9055a3aa47098b951d050166656824d04b6384c7508b630ce647b42d380a8806b1b8c74c402980520eec03a8e13006a341472680291d521b8c74c8145045a016406e4035808635b401a8e4d00523aa41538251053101d601a80431ada39340148ea9054e195c8eb88311a0a379c12b8298806b00a47548e4d069a010c6b680351bce041411686e307763a640a280091a0a095c03a8e13059e3a0c21b81ed15f64bac86d818e80eb00d46f3822d00523aa472686e31d320514682802704ae0eec0888bed05c500d60218029006a0b9c02cce4d00523aa437183bb1d32098c9358043029500d60148831077500a601a8e1300b220c47508059006a384c726807501ba04e402c80351c2601d406e8041008635b4726834d1a0a097401482dd1d06063c21b81ed00122bea014ce4d00b200d470980751c663414021815100f6037402080fb00520f4c74740299c9a016401a8e1300ea38cc682804302a201ec32d86cd0cee09746b6804d01360a6c0888029091a01dc3dc880504c901ee12e80431ada013404d829b022213fc2a0853d01ce3c6c3e78e8f0f7a00a405e40758cb60b4c253884123ae49fa02cc0351c26196c726834d008635b4082822d06920b4c05188bb018609e4004818500b20a94124841d1d05016601a8e13020a129c021854302a100d672680431ada016403a8de7020a08b4063807b113a009c01a8d0519d63a3a03dc43d086e3ab474182d7077d01d64218059808635b472682a100a23a845ee88030fa2044402c8e330136039c27f82530c9a07dc06e81050082201c40987bf0ffe13f40678e8300ea051468286ed1d5a1e1c063830304ca081433b807b0d9218142024075826e393202cce4d1d42016468280750273051409bc6ef1d3101d672680431ada2f7440187d1054201440888d47012e0cac07184ff03da3a0c16b86cf0f0e1bb4756405980ce39340218d6d17ba1ffc3fa814b00b210dc74182d710820ec46f34059808635b45ee88071026094c15081110605010e08880751c9a010c09f813b1a0a037402c81370e520b644918513094e19247508e831c26097421b804f053e08e209bc043027e341409d8d47004601d41168e4d02223aa41dd86391062384c2068251009e0a8c2304059808601d409d80dd1c9a3ab402c86e11d51016675682d90dda3a82021c0751c9a04e435883b3020a08b4021813700b2410c2d392a308de181431b90b50771016635883b3045a0c9c27784e500b104e674c8e8f001204e402f814120860a4426985291a8e04dc4cd429180be08ee0048c6482833a64747800902820c6209cc07502723a6472686e31d5208ec747814115b908ee00480751c9a3c242f087a900121e1c741843715ad0506244829082733a6472686f11d5901d60a08e9900ea3ab488c86730dd63a8203ac4091bce050474c813d1a0a044403a8ea104b60f640278e13124e1b9a03ac4091bce01d409e8d050272351c011811112fa384c1268673090620cc3dc87bb100e1fd41118ee5066217f411d835f071d1026123807582823a6409e8d0500ea120c24782918ce63a8203ac1391a8e38cc04c80b3027a341401181411d32044414884091d1e12dc26988310c72384c206804f00ea1eec205c7c50171102609c80b30282102c204440d836249bc6d1440b828204e482182918166102c74782911e35102e6a38e9908aa134c27b8adb00be002462f44098d620122203d31d1d32115426984071056321a203cb0506aa184c7554405890612342358e8e8807094412e8e1312fa3a821ffc05f11090c2e33a83ff061626fa1ffc05f040e043c4a843fb87f208c448043f9846200244df8b3b00120c2a0c2c197240901860c280610319008601b809f00410fde02b8b6287e312c43db42a5854a07b421b8b12857700b415d43e99b7e37043698dba87b3009c46a43d784620a621e9c54b0a9211aa1e5c369137d0efe3478f1e877739341dccea10dba3aa21dac05d24d10ece02490431e310e9656e8fdd15d10d163b2834f22f10d0e1a183451bcd0e863c188448737157c4e8439195da017c634438f888e0e321a9c3190cce0d4c5b6438b899225ea1c4c51918d50e169588a4e8707319402f8ae487030bc4041437d97c231141fc8c6c8457029404f822a867b200c3e891cc85ef44542bd42f186fa0bc41ba805f18da0cf41be82f106ea017c17b8c6711de057217bc795222a13fc1be82f106ea017c3ca89dd0bc216e42bd82f6867b082419e437d86ea017c9b889dc86eb2b5c3cd8af286e31b44820853b116242aa1b7c2fd05fe26fa1a6c21b043e041218ec31d06990dae0878a9086d314bc29b8c6082d33bc43c6868302d10c6e3d0923e86274784045407186360c4c4a4895b00be01c43a343678c6626ec4a2435d918625421a9c05f152107ce0cf81f30592416a18ec31d1c2e0934686431d84b60c721a6cdef1b92095467143498d1e1a0c082402180a600821a0c5d70ac10cf6004879b137d0b1e163830e8067112c01983d326ce212a19ac2c31ee90cce29d92190d621252077c00901dd0cbe392848081431d0c050401f8a56007a183c389060d0cae150865085cb00d4962421d843a)))) (q (q (ReplayFast.packedGroup 6 0x379c01481051c9a047412b804d054e1acc02887f30fea201c40a88290606384c1dd8e4d086e206474140518762089475083631d1d010e0168e4d006a00a40168105014639346b68de70036010c7098051049620a43ff87f5044a11947474043805200b435987e1077500b60148d6d1bce32b40168d05048238cc7b688090d0e010c74c805900c71e647094059a38a0126127926b1d41010e0168d050052090436d8ea1001200dc00d8cad061e010c8ef923709420fc2021c6b3003632b417687931ed219cc32988ac805b00a46b68de7048238cc04d82b11eda202440587f70fa20ec4750802d044a3a3c1b18e990a06203a016c2411c663db440487f707623a840048027049a384c32b802d044e18bc79b8eaa805b09347098657079e38cc6568331071a0de41b9836d0732047c5038e98805335b46f38d47045a02cc014802d1a0a002400d830f009a044c04b8297057e0af474180491c2500b693580b3045a379c00d8ea1005a093c0218e12805b02cc116801b005a010e15e803980120c3a016cde71d42351c0168e13238a1ffc3fa905c80531acc37380291a0a006c6b68d471d3204644718503043e00b404b82130d661fbc7098051056a039c3e787cd109e001c3e280331d1e13dc26989c908be02dc18281670072368a019c4a90ce500a66b68e990a06351c08c80970d661b6c75080291ada351c74c811900363a3c27b89c309a63bd44e440299d3218dc019824d005100ce6b680cf00533c94709401b8052341404480431ada013403180331d4201646a3801b1bce00b404b8111029a149400483b10fa61fcc3fc81e50f961f243df80b900ee2bfc0488487091a07f407286bd114100a601481491d32018c0198ea100b2006c05980431ada351c04b811100ea384c0678ea900f6020419a407b8052016400d80b30222010c6b68d47012e018c0a48e9900ea384c0678ea9058600cc750864d1bce01ec367808181021bac75640818052018c0218d6d0f0e3a0c15983d680f71964313802d012e044428e84c50012417415d87fb00be22345b585310cd101d60148149006601d2031c0331d42006c6f3802904b6093c68280811c2500ce656807b006618140558e130486091403187b70b4e19ca055c0ab1a0a01ec019862300b2351c00d8de7049a02f43fa91b4817b010c6b680591a8e006c6f3802d00f600cc31186371d1e02ac682824d017a3a643ff91c51d52150c07d40bd8916134c22d9314815702ac05e8ea88157010c6b6802900f60fdc709805102923a6401986371d1e01646a3801b1bce00b4059811101f602ac27f80ef05663a0c77e867281df134c04b80e708161f3205ec07b006618dc74780591a8e00a40a48e9909a60fdc7098125008635b435982b50a062fa494186728113010c6b68059003602cc01482bd1c26014415f8e8305863aa414b8de71a8e025c0888049849a0cf48e54033808635b40148f251c26014402c8d47012e04440198d0502923a643d88ea90c9e0ad428180e70dbe1f3c7568687088e19cc11e808917dd00ce0218d6d00523c9470980510036379c02c8d47012e044412687b11d520ad48e288030f7e1f4457f80e303da0814741844116ad006e03d801b106200ca00dc0491b463a84937807b026e03bc0218d6d017a341400d80591a8e1914747848d262a1eec426935f0a863a6209bc0331d52006c01480431ada08bc4188e331d420ac43728ead088e0242077c0491b4601ec07d926e817b00a411880bd0065033e02882b5178d02f60148149106201d2040c14900eb24c43734049805201241178e33003601ec02c8d47008635b40ef8075150900ce0198e128093384c01482310067002400d8029008635b4048824708f5006e0218d6d00b2351c04b80290222006c68281491d3200cc7198009046201246d1802b03be02d43e188050f963db475489311c260144154874b01ce038c1308e8309fe07ac294839708621e1c88a875c8093002400d88951a0900ce1238028803700a400d82471c65006e0198ea10c7201646a38023008635b40268097022220c470982a924de368c040855d00363aac2af8e8f100201241a584cd1ce6055410b80ce80370d5c00d408180663a8431c88311c2649bc6d18009017a4c6c07783951e8e0e3491a80810e3903be4188e130c7249bc6d180bd10023a3c0148231008635b415480ef00b2351c011804d012e0444755862d026e059405a876f0f8e3a6442784ab113611742b78860826f112c10b80431ada01646a380970f561ecc425880b08ba3db4241886f1d5102f601482310012010c6b682a900b2351c0118331069639cc0aa80bd0c022424448805f02ee202205ec155042e008c02680970f561f0c0ef8738806701646a38023008635b404b802904aa384c1178e3300ea08c40548e73006620040778e8f0896189424680bd08ba212c4029367062a098205ec8011d1e112c0148231008635b41178e3300ea03bc0048cad1e8202a4739821700b2351c011804d012e04442ae80bd1b4606f40c5926e817b05540b8830c806700a40218d6d045e38cc11880a91ce601d410b80591a8e008c026809702220d541ab8da31d5605540198e8f017a157402484cd019f02e43e387c3000e20145f340bd9ce6368c0aa80290462010c6b68e3300ea085c02c8d470046013404b81df0362) (q (ReplayFast.packedGroup 6 0x14c166851322c5003612c8de70006384c0008ea900360934099811b1d3235b402882cd0a261fe44288b9310ea3a3c2668993244e120c8c18ea080070004754801b00120b1a000c0011d3200346a3812d000500360008e99002209647e54001800234140068e4d0262000e004801c800300240008053001a000c06e86b30f020eea000c00d0006037465680631ada38cc33f80010c9e2712001c00d1c9a000400882631a8e008c709864f004a35b49868117012e1ffc3e28002804b00ec9878eab00361db492584ad094a06ec7478da30ade04ac1cd402380220034359801b11720eea00ec00100360d72006c011048e003471940038002004400d897b00be000a006c00d1a0a00240008011003609646a3812706b9003600080110436006c01d800904b2351c00e8d6d022a230c006401d8eda007402f9043071500765448951040e025418782c90371003604c80111eda045440587c9000702d4001802f099a214c747400180360074004800d1ada00441238e331eda202c3e482591a8e025c08a8023000202d402f89be80470074004801b001a35b400882591a8e04541238e3305623db440587d1012e038c0f58901137d00760068d6d0022006c726801d00463414026811d04ba238c7508263050218e49378e330696368c10b809b1eda39cc01280308047004400e80411c9a00346b6821b0d66006c01180bb0126384c1298ea104c612bc1898e99060a0ce2011c011003a006c06581bf0036004400e804126c6393400686b3195a38cc0118ea104a6384c02b8a87053a49ea011c1bb1b4606fc00d8011003a01049b1930f1d5600346b68cad0c7222cc7b6833b24ee20247478483107d0076008801d1a0a00ec0068d6d1c9a351c00d8023119249bc198834b1b4639cc0ef8155043200ac08b88e3012e3cf43e387d7000e05cc02581af0115008e00886b30c720eea00ec00d1ada39346a3811701ba0a9c008804d04ba09440118ea11c2618e432b881924de368c0068d6d1a8e025c008821b0d66006c00488b5044208cc0a7802706960db400e40279d06006c4718e73043205543d687cd01c607ac1b387451f65003600880271a0a00a40068e4d08060372006c011004e3414014803505be00446828f6b1c26013c0168d470c22003414b82c1059238cc741867f013209944048687047a0d7c1b08e730696456498d400d802234147b58e13009e351c01182471c6619fc04c82ab001a006c7a7400d8c2218e49378da31ed6384c10a801b007e0d2c98d8009001a38ec1968f7b05d500fe7198e73076e0e640aa8267120e35fa01ac0271a0a00440148d470046006c75082551c260b1411786fb05b602a471986051d0639cc1db8399042e19fc04c926f055e266413389071b4601a4018c49b101100a601482591c9900a6020809f003632b412e82511d42384c31c8c4700ba478c10e865724de0de41bb81a70ce2127424c84f30199009e008821b0036014c01d808f004e027c01082591c9a00c475084af0022009c12c8e4d013e086c01080311d42098c0144031803600ec925819d00a6023c2d58cad04a6384c16d927b22ae1edc23b91b88053004400d803b2496086c010819d00a6023c2d586b3195a18e462384a1095219540bc85971cf213cc07b8161098e1c0c0a740278022006c6568027006200a46a38011004e00c41238e3301323a64709841110161f248f48da3005604b48e740319a8e006c01d924b00a6023c2d58cad1c9a0374079819d0062384c1298ea109523a3c27b840680630b4454340279a8e006c008803b2496014c04785ab195a12bc24f8ea1004e393406e82531c261edc99b40278022006c65682471c6602640138029858a1bec23c91d8804f004400d82471c66014c01d808f094a3a3c2418e1308222c148f488091d5620fc6d140119bce00a40138011006234140298035045a010c0594035995a1e04750824f00c500c612d8257049a00d2008c031045a0414726834d004e00a400d8cad00ea01cc70983b50022008410e8d05007e076c098851512910046234850d076a455c0698011201a13ac9c1407380ea00c4116802900ee34140398b9080ef00c41168e4d004e379c5ea8f5700a101ce018807500520d34726822d00e63a0c1158105004e006c656812f0a1a0044275914280e70f6c21b80731a0a00848ab8b9080eb00c411681051c9a0d3401380291bce1acc14b82d105aa08847098e83086e01cc682802122ae01d43ff87f5044a3a3c1b183ba80eb006c726843700ea002411b8afb03fe280a03ac009060625c44da881707e61a1c11b407382622f92016c64f0c9600b2008c0a503e20ebc008405985e626fa018c031001200ce00d830e8063379c14b80311a0a00a41628e1323961ffc3fa80270582014405940318012009c0148de7003647a46d18031061e0b141608e131c66001493587f320ba3a82013c0290d66009c6828fcd0dce379c8f48da30062006c65680331d1e18c402180b3006e0dec45984831e6e3aac1a190d91719010e004801b05820c3a01ace4d005b3a847b58e12804f1b5c01a8e4d1d3200a46f38f6b1c26093401380431c65009e1268009004e001401687f3035e088c19883948087002474c801b0482351c094835c805b0aac8e588030f7e013c03c853700e500a60168e4d006a35b401680431a0a) (ReplayFast.packedGroup 6 0x26fc01f909718ce03642398b4d17c2113433381d8807f00241e6906102c607d4632403b801217740cf91d3236241840c0871f0a320002015c009005e0f04004803b005e3194477803b23221e542ee85a100620f3401780330d36000438f92df0d52186c015800918ce172c5f0403b801200bc96783c08073149c260854f0b36115c2f48340805746442ee85a1006610ac015823102f500de10489bf11de0bda019c0090f4240948248392806300c400490071f120e4a018c00901ad00be004802f00be00c401b8ae9007200cc06b40398f3a017c34c8ab507be14842d4909700522b9201bc00900be00c44af802f004e00cc06b83c706021e7401b8ab507be4cac4744037801200bc018803301ae017c1e38037085600e41b28ac707ba19cc1b58e80807300bc02f895f078e009c29681d90ce6043c74b403780be257c18080270a5a2b941b5893a8067401c2904031801200bc02f88ef15d200c406b8423209e457435b8ab501aa08345724031804e017c4778ae908e600bc0198ac7006246c439d8ae5156a14ac26086930d7a1a342824033805e0f1c02f88ef15d2009c0d592eb085242646ee908d156a07e42e2852b07be0e842f880348063017c4f5802f078e23bc574802707ba00c43ca852b006a17bc2a485f115ca1a4c0148033118e2ad4576885d08561dcc1eb817a806b39fc2158787156a1af474d40338ba614ac22b84c10d261a6c4974031804e23bc57491150e1e46445728ab512662bb2017c05f004e2bc43d08011204a1a5c4f5820f12be445447783c523222b9457486b30ba22bb2016c7a1051100ae00485a10d621ea434c81831699005621087a100221da431d801480530f1c34982f91ff9009e0048318804b42143b0402385f2433a010c32704d63c6c2d080c30401007672c8cfb091a395200ac74902d1004e11484ed020900160048203020a02cc063802b0192001408381b900261e542f382e9005a4ac2009c00905120bc4101876701660dc43a784cd0406009400280130bce1dac2e1876702120a2400a80b3019203040638105001232bc36890ab01ee00742d6802303f60234006802100e2336c68d8d09005233a2011c0090356065c37a861500be3c040628027004100762f39014802736bc6f88e3d1d1200a475e40058bce007480a8203003a0a24059876706e21b440128caf2156002406384cd05e2041401180090e9e00840138031000a00bc000862b114620147b68f4d1ae500163a78dbf07d218ac00988a31b1600141268fd8806300243a78df31bfa0a5445188051eda3d346ae402f80120cfc0148ec905ca1fcc4028f6d1e9a35ea013ceaf1bfe3b740148dc0804338e40108e4280470b2c36740219ba2363471f8e41109218a433c83a2803b1e8401380210f2a005401282030166031c08280090046410c00e802f084a0c3a017c00907964ba41ed83930a2a019c01740278042005410180b3018e00241748011070e10ba010c015040604140108203001200441fd84308043002410180b3020a031c01287a10046009c010800907290086083851500420e3481e8f4a802b0054080834f08a60744389827b0f2a080c05980c9020a410c85484f3005b149410180110046031c004801d005900a64528848802b1d0c10180b30192041c014801503220c8c01940298202080c05980c7001200a417482030166041c06f8025006616a405081a10b8a0704056805480531d0c0e88292804b009401882030166041401480c91ea606340838009018e00cc0d9830e806700241c64031804a00a410180b301920414004801106b2040481a8031030e20ac27486b080630e1c82d81f3085900be178831901ae0e445b68c6718da166c023402d805a410c004820300220bbc063801d061626fc59d86f7238207fc454870715a900b64df8b3b03fe1c12012c02504f61e540048203002202cc0638105061e00741fc40258052080c05980c90bce00b4274802f004a480c0c3402f8376179c80a8203016600a401684e30182056c064802f06b21d8c592818c805f080c05980290bce00b42d481b709d200440048105208619cc01180c900c208441c385c30e8210bc3978759063a0762016c6b125624b6a015c2030166031c01c81048053080c08280110046080c0598105018e002418780c707f6009e00a81a522c606941649156804b2a8c0c34023a08614ec2629219212e0ccc1669270803b0324063874f00be410c00482ef099a0c6406c895f0a4223dc579890111e614dc2d490970cd62ba4239801d156a0fb42a98321088a198c33286ae803b00241779359051e2a4437a810f0965006e1d683908023178418d4001803600240008058800700243d4400180063934011801d000639340008ea9004a144c0084025804a00dc00e8003069a0004754801b004e35b40298021231a04bc8de81cd0a8a0b8482d808c804f000c0908e4c804b00740018e4d00023aa46a380dd022e168c6b640238262341200ec003026a3932008c1211ad9000e0048002801b0b349a040038006003468240038006049c6a3400d801a35b40008ea9082e000c6a3812d1d31003600181151a8d000e0018e1300023aa40068d0500223a640918d6d059a00ca008c2591bce0004754880d1c66006c0088d6d003a0cdc2328e8f009217fa00ec4af094a3a843bb8e8e8023))) (q (q (ReplayFast.packedGroup 6 0x24002803b15ae002c0108b3b03fa07fc00c8a4f137e178498585910f5100860048005209e0dbc0ec401d8bbe00660048b3b15ae07f40ff83850a8626fa00aca4f261626fa005c009000a00ec0058c3315ae319c00a89bf209e2cec00c842118da07f452791b118ca00dc47f85e125a6009a00cc009000a00ec00c8c6d002a26fc06c801d0012001401d801918da0bbc01086b3044245c400480050076319c63284c10a5200544df92e71e120e240138353244500660048005007600544df904f1676002c6198ad703fa293c8d88c65006e08848b8401594860012005c009000a00ec0058a43137d002e0048005007609b46088ad701b200541c083d518d606d413f800b01f231942948c668017002420c800500762b5c136801505160c8c192838118da036413481b504fe075407c80f10032002c6328c67017e218c45485d909821ae413a82710d2e054c4d3804509b61bcc11f81d903ce094c12e8cd4802b0024002803b04da304420c8ad701b21d2400a89db07aa0a2c00e83250a320654000863d0c7618fc901827118d20344862400b8012035407c931718cd0016004802d00be00144df81ff00622cea002c009005a017c002803318c90016004802d00be002c63680050d72319c2a1803e800b0024118802d00be413c00582f10082001463680d91cde399c3d485ef007a00dc61940418a4a00fe0048005005a017c0058c6d006200cc3588b3b18ca31a40e281ff03fa26fc52783851a4a16f42f0879502b2276c18b8c670e6a30445aa8387119e3f8461940338012177c016805f00622cec0ff81fd137e15241c240318012017c20f8f7b209e0f02009c0090a4a177c02f86d10be6009c2c385370a5626fc7828c66800b0024359802d00be002c63682f1000a319401989bf0062276c5b888a911563e647c890830c3a1c941ea80128063002402f803080670024016805f000a319400582f104421acc636839701b200cc13b803d1866178401b403d801210640da828b01aa03e4078832318ce02fc053852904ea21b434b89f2806f002402f8b3b080207f47848385004e150c2ba4033801208c402f8c6505e20a5c4ed87a90d36394c7168e6d07aa493c8d586830d9218fc31e80f91bb639846b382e51eba43da002c009005a017c00291b1209e2212009cc1104da30ca002c009000a002c110802d00be26fc009803184ee2412009c00905e21ea436880270a6e39a4009884303de0762002c0090d66002c1788221005a017c63682cb04620a2c4df81d9006209b46198725000a276c3d48d270da2234c01388af0a6e21aa002c00506a20402018c0090442017c608838107aa31ac134827d000900863628421254e0a1a005c0090e9210841109171005a017c1418b3b004a002c06c801513b60084632851903fe26fc2c88c670a5207b4784802706a61d3442b86f880430024016805f0e920a0c59d80d90752007600a8749084208841de85c922e20a2c3628231018e152413a822909ea06b41ce920b1001002e00484210e9200b402f80d9050608840058b3b077a45c40e981ff03fa0e1497389bf149e152c2a4823100fe009c339802100390096210822122e21e54012402d8012036456b8033006e29fc110802d158e0f9c01e8af3084200548b8800915e229fc56b8901040a3c2490d823113d639748d88030807b002456b803714fe00b456383e7044200cc10289eb120200f42f0831f15e20c444b1402d80122b5c01b890100122b5c13680eb083200dc53f803301b208c401f8af30e92005495392ab005a2bc43598ae915ca1a6c2eb83d10a52180c0f68e44807f0024118841915ae00dc53f803301b21dc41f78e5d0f5209fc0da8ae501aa03e4574866b0a52029c7eb8580807b46c457285a91e1217d401385431b8a2ba201dc2fd03b100de82793590a4100ce004805f11ea1e74178801515e100b602f802d066246c44f59115259e1e8457681890e362bc40b6806b1b4d00b602f83d1005a2bc2018c00900be00ac53f8ae90f2a2b9434d803101ae07241e38989000249441a98ca88063017c57285d70d362ba426080270a5600ac53f803115da153c2cd84570d7e135435986bd10c64a9c55a8ac724aa066439183a48063017c572802708e616842ee80310e3e4b7c415866d08aa0d14453826f0d7a2ad2018c5dd0b42017c57285d70d361304013852b08e600ac53f800107a203ac1ad882b08aa229c26a86bd10c62ad443682730a660bca015c009005e2b5c0048033005e31ac01d802b00120e4a015c009005616d401d802f004e00c401b8a4f02d60f342ed8737038e06ac214803d118e444c3af8c650d2e0d9401f845506fe220c3f481e9015e222c84c403f8012009c146904109ee13cc4df8369019207ec036808d1a0100f6004816b0fce405c0f483ad06fe02bc6328455213241341b2810c806f002401585b5005e00ec5278795006d00ee004802b0b6a00c41e685db0e6e071c0178033004e16a401d87952712405423a85df08fe08ec22b80390a32319c000851324a23a4436c8e8c80770024013802b0b6a166c01885a90a9e0f3439b802f01b2076433986671956158c63291b10bbe425c4df8c6700de0bfc00f85531a06216442a8be10d2e1dd45a684bf019200f2015c00900620f340178033004e16842ee802b033e40548e987950076) (ReplayFast.packedGroup 6 0x153c28f90770a3a009c238859b08ae430c636878707123acc9528eb48043157419883d50e1a1c6c74e4019801200144df854315ae003c00c8b3a8037002400289bf0a86006a00ec0090722001494889be801b003c006801d001500360068531004d007e004800f121d006e0078b3b15ae1e5400ccd251379003600680090a4a003c00289bf0032004e2d38477010a12d423190550b7a1ec485c400d8012003400289bf001e2cec56b80130bbe0c244de4013801e0062006c00d001f002400288ef137d00362ee8018800f2304619400580122b5c0ff82091676293c2d480050f2a17dc8c885fb204a173c2ef83910a4a276c005854f01620bc428c90070056035c29f81c70e6e0eac00a400580122b5c0ff8b3b0412293c00280070012401c8168a24800f00240038015001a002c56b800503c20824527800117c231b400780d7144a43740108347119e15b40138eff0035003e004800117c22b5c0ff8b3b0412293c0cf8f89240a30cc06a800f03b1001e004800d00162b5c1048a4f03fe2cec0008be11536036c59c8c6b10e640b4469800718d900360048ad70412293c2d481ff167600045f09043212e009c015801518da1b0443988d3000f4374460856701ad00160048ad70412293c2d4811100022f840028c6b205a31b422886bb000e425c367830f1c9d001e0048111000216a422885e10bea40b400580b1061e393c69c86cf26820d1c54c851a800b002456b81ff16760824527874f000a002495f904300550016004800117c20bec56b81ff16760824527819f0222002c05881f51536058c00a851501fa450c1878d388003002406c800700262b5c0028001137e00344ed801f0f2a00b459d802b04122d348218a4f010e002c4a08514805b00240098ad7000a00041d4401f8012004c0028001137e2b5c48286e9000d00360048013000a00044df8ad7000e036401c842b12090016004801315ae001c00280d701b228941e4876900221e840d48193182100060048013000e007c59d8ad7000231ac2f087a1202a26f2000c009000a035c0098ad7038e1d3c39b85db0076293c8d8800b0a3200b40008027249e3ec42988231006e00c45068543117a00542f4800d160500de8d8800b0f2a00dc9858014807700240098ad7000e007c0ae40398ed200443d0863b034500de004801315ae176c00280d70e6e071c3ca8039006746441c8403180121ac41c880070026276c0028ad7144a00b401380d70e6e007c2b1800b23620ffa016c009000a035c0098ad7038e001c2d3854b256e4acc8219389002a0e44005854f1311007e015842b01ea152c90f4013800e017c009801f005a29fc2e0842b2259004e0098520805b017c003801f14fe3c24017401f80be0f84009c007002600543638925000e1a64480401380be001c009879d205a2bc2009c009000e001406b80d90026067c017842b1cf62d34821905b13b6236c00581c3078e05fc4c4854f0721004e02f8a7f1202002400280d7039216a400391b100163f1c29489db0e6e0f1c01685d70d361a4c4c48001117a153c653924f16060e442a585ef0462073c006cc9f0dba32a2003c009002617841788007001a017c579801f13d616a48d88f090bea002c0138543002a07641a982fd00f9007e004800501ae003402f8af30e7a001c17880130bc200c400a820514fe4bac784801f158d00c6006805f000e009647789c0801b002400382f10026178400280d715ae31b40e380210e7a00345278025002a23bc00c402580121cf40fe8b3b25d63c24619801f8a12009a006c0090bc246c42b6800b09764ac41c885430a9e132c00a40078012003402f89bf10fa002400280d705e2003402f8c6d004a30cc7c288d1104640cc4678eff1fc61f8c010873d0bd626fc0e380130bc24ac42b6839103b2153c2ea8157110e001c00f800b16aa00541a38a23004d007e821853b004e00542cd801e800f002425f83910baa001406b83f500be245448c81c7052e0e9c12f809d0d020994404800703d202bc058800b04060a12003c16f000e066c11a87d4804b0024006805f137e001406b8021070e21f2010c00900be05f41c0400d8012004c2f0800501ae2b5c579895f06020f8c01080250a424ac40188425207a0e1c08183c30cd639140068e84806300240ec8ad7000a035c57983e30e7a0bc40098ac701d21c940e588cf11a2234c1e19033104622bc2b6839100620d1c82180150016057c5aa857f073e075a018c00915ae0c04013810f00de166c37b84970d6619ac22b92190015009629a852f0a6e002c00a8539004d008600485ec802b0024574805f18cd004e00487a900120bc400480150016004c01089db15ae001406b8a251972002404181c718da262452c8c67186623bc1c383c0802b00240108ad7257e44541e04013801200140108ad7144a276c59d82f10f52005400580131d3e15241d44015801232e400280d715ae071c4c481ff03fa005463340218012276c02f8ba90006009453f805f040e257c010802d8012001406b81c9078e32e402f8989040a2ba498589ea804b002402f89db000a035c1e38af307c62ea4744842501d200244678f9100be276c00280d7078e00944af8ba92226083c00592bf13d50096004805f15e6276c4778ae90f52082c010d115001700241c14005800a002401282f0800b)) (q (ReplayFast.packedGroup 5 0x402f8ab500060384106800b0bbe07ac006c52f0a56257c01391b1123d001e002800100be2ad435e80070a5e14a4295895f0016009c2ef85b8800f3a6c21d8ed080070004002805f156a1af4002805f14fe001c00185290a56003a001c009001a0014000805f156a0be427f801b01aa487c00e83750d9e3b4400185e11e124ac401389eb0652076200ec00907b6001402f802b0846169c88c80d71f8e00d41e389da803700240068001000a017c55a80170056169c8218fc70016006610689da802f0024002800100be2ad417c84ff06ea1b3c7688e671aee000c09e85e11a223c24958801191b20762006c00500be257c2978011001a177c95885208023001402f895f0a5e000455a80db0a164504007c0272086002a003c00500be000455a8525001e001c4af80db0a16450401385450015003e004887311a61494002805f14fe000455a8007001a1514017837515e643741978146801b0004002805f156a257c06d800b041a2bc42f0800d0f2a4054290400d8012001402f8001156a036c1068af110e6234c43688a910ee2044011869700222bcc1f690dd065e03fc15c80d7158e1ccc12f81d108360ef2003c009000a017c53f8001156a152c2a48027005e002c1ba8af30c3e145c0a340058012000456b8be1000a26fc0068015001e005c59d854b0a92009c015800b18da239c17890a70af221cc06b88d31f12001a00bc009001e14940068015000a26fc0008be10a961524013800b08e6197c35e887110da40cc45481d900b6199c3ca85b70065003e0048001001a005c473800f002a00144df8ad70bc23c2435892b10d9e009c1c88a4f0a5615ec74d81e3018e353a00bc607001f005c00787951a49003e004800f002e276c56b8019062e0c1a00cc009002e003c4ed8009001a005400289bf00022f848d885c7001614640ec8b3b05ea038455040178012003c00289bf15ae293c00b800302ba4134784802a802f002400c800f149e276c00289bf15ae22c41c881fd167644542fc801700150066004800f149e1e54178800915ae37740ae40178012003400a800117c22b5c7c4904d01ae3124636837d038e141a007c0090726002461989db001a005400289bf15ae000406c86b123620e44005800f002e2cec0328c110a52008200bc009001a00540008be115ae07140cc83fd210d003e004800d002a00045f08933004d00360048005137e00045f08ad701b2003c59d800d003a150c00d8019003e293c8d8800b256217844ed802118220c1c61983fd005a035400b87eb0fda3e444578389141a035c90081d901da0bd400983530df100b60048543256217842de91b10aba) (ReplayFast.packedGroup 4 0x900060054000800500be2ad400685a9000e425c7e3800b13b61e7400789010872401c1f2802901ad003e0048003002a00342d490970016001c7e389db0d36150c94892b10722003c013853108ae002433983531d863b32007d2910a8616a400981dc801b000c00a800500be27ac0128520800f0024178800500be2bcc001801500022ad400385e12562150c4af8207001a43744608146801b00240018015000e17849588525068e009c000800500be2ad457986bb05e2234c457805b03b1001e0048003002a16a484b800b0002001402f8ab515e61aec17882f913b61ea4355869b0d4a4c2c46986b522fd000e004800d000e0004002805f156a000c07081eb120208142a489eb001640b400c400d800e1494000800500be2ad400183eb01c207ac27f866115e61e6c2c0890111a6152c439865f004d001e000800500be2ad400180e103d613fc0038661120208144f58017236214a40054007800e001402f8003040a34944f540078012001c000800500be2ad400180e103d61e843c389db05f2083400585df001a177c000800500be2ad400183eb01c207ac27f8d751cae042c09e91b11a163c24008400780120004002805f156a000c07081eb09fe1af400387a113b60834005800f1aee24dc085400f800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27397 : (runProg 6 (evenMask 217) (s27397,get4 s27397 0) p27397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h60 h78 h84 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z780 16),(R Z4939 u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1591,(R (R Z5585 u60 60) u124 124),Z1591,Z1591⟩,⟨(R u49 Z2500 49),Z7496,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z176,Z3713,Z176,Z176⟩,⟨Z1127,(R Z5071 u78 78),Z1127,Z1127⟩,⟨Z1833,Z5816,Z1833,Z1833⟩,⟨(R u49 Z2700 49),(R Z7771 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z344,(R (R (R Z4304 u60 60) u84 84) u124 124),Z344,Z344⟩,⟨(R u56 Z1221 56),(R Z5209 u22 22),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2000,(R Z6850 u94 94),Z2000,Z2000⟩,(R u113 Z2928 113)⟩,⟨⟨Z501,(R Z4797 u84 84),Z501,Z501⟩,⟨Z1404,(R Z5432 u22 22),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R Z7193 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1613,Z5637,Z1613,Z1613⟩,⟨(R u113 Z2521 113),Z7558,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R (R Z5100 u22 22) u78 78),Z1154,Z1154⟩,⟨Z1873,(R Z6497 u94 94),Z1873,Z1873⟩,⟨Z2770,(R Z7787 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4612 u60 60) u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1287,(R (R Z5244 u60 60) u124 124),Z1287,Z1287⟩,⟨(R Z2047 u111 111),(R Z6892 u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z547 107),Z4824,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1477,(R (R (R Z5478 u22 22) u60 60) u124 124),Z1477,Z1477⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7260 u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z5004,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u92 Z1656 92),(R (R Z5705 u60 60) u124 124),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2556 113),Z7629,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1177,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1177,Z1177⟩,⟨(R u45 Z1892 45),Z6709,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2807,Z7817,Z2807,Z2807⟩⟩,⟨⟨Z389,Z4738,Z389,Z389⟩,⟨Z1325,(R (R Z5282 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2082,(R Z6983 u94 94),Z2082,Z2082⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z613 u80 80),Z4867,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1518,Z5515,Z1518,Z1518⟩,⟨(R u109 Z2317 109),Z7291,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1063 u22 22),(R (R Z5039 u60 60) u124 124),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨Z2628,Z7672,Z2628,Z2628⟩⟩,⟨⟨Z320,(R (R Z4038 u60 60) u124 124),Z320,Z320⟩,⟨Z1194,(R Z5164 u78 78),Z1194,Z1194⟩,⟨Z1972,(R Z6784 u94 94),Z1972,Z1972⟩,⟨(R u56 Z2849 56),Z7852,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z455,(R Z4766 u78 78),Z455,Z455⟩,⟨Z1371,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1371,Z1371⟩,⟨Z2176,(R Z7098 u94 94),Z2176,Z2176⟩,Z3184⟩,⟨⟨(R u16 Z683 16),(R Z4909 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1575,(R (R Z5548 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7443,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z788 16),(R Z4952 u22 22),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1601,Z5596,Z1601,Z1601⟩,⟨(R u113 Z2508 113),Z7507,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨Z1137,(R (R Z5078 u78 78) u84 84),Z1137,Z1137⟩,⟨Z1849,(R (R Z5835 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R Z7775 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z349,Z4383,Z349,Z349⟩,⟨Z1235,(R Z5220 u22 22),Z1235,Z1235⟩,⟨Z2020,(R Z6855 u94 94),Z2020,Z2020⟩,Z2946⟩,⟨⟨(R Z508 u78 78),(R Z4802 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1445 92),(R Z5442 u22 22),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2229 107),(R Z7206 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨Z1617,Z5652,Z1617,Z1617⟩,⟨(R u49 Z2528 49),(R Z7569 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1160,(R Z5104 u78 78),Z1160,Z1160⟩,⟨Z1879,(R Z6581 u94 94),Z1879,Z1879⟩,⟨(R Z2781 u120 120),(R Z7791 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z366,(R (R Z4684 u60 60) u124 124),Z366,Z366⟩,⟨Z1302,(R (R Z5255 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u56 Z2052 56),Z6905,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z4835 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1491,(R Z5487 u22 22),Z1491,Z1491⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7264 u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,Z5011,Z988,Z988⟩,⟨(R (R Z1675 u80 80) u94 94),Z5716,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2575,(R Z7654 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1182,(R Z5136 u78 78),Z1182,Z1182⟩,⟨(R u109 Z1931 109),Z6719,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2834 u120 120),Z7829,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z398,(R (R Z4748 u60 60) u124 124),Z398,Z398⟩,⟨(R Z1333 u28 28),(R (R Z5295 u60 60) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u112 Z2090 112),(R Z7007 u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z634 45),Z4876,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1525,Z5522,Z1525,Z1525⟩,⟨(R u109 Z2326 109),Z7403,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3378⟩⟩,⟨⟨⟨Z147,Z3675,Z147,Z147⟩,⟨Z1070,Z5046,Z1070,Z1070⟩,⟨Z1779,(R (R Z5776 u60 60) u124 124),Z1779,Z1779⟩,⟨(R Z2652 u60 60),Z7677,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z328,Z4070,Z328,Z328⟩,⟨Z1198,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1198,Z1198⟩,⟨Z1982,Z6792,Z1982,Z1982⟩,(R u56 Z2855 56)⟩,⟨⟨Z471,Z4770,Z471,Z471⟩,⟨(R Z1385 u28 28),(R Z5373 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2202,(R Z7119 u94 94),Z2202,Z2202⟩,(R Z3207 u94 94)⟩,⟨⟨Z696,(R Z4915 u78 78),Z696,Z696⟩,⟨Z1579,Z5559,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7458 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u16 Z801 16) u48 48),(R Z4964 u22 22),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1605,(R (R Z5614 u60 60) u124 124),Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R Z7531 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1145 u94 94),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1858,(R (R Z5850 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2725 113),(R Z7779 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z353,(R (R Z4544 u60 60) u124 124),Z353,Z353⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨Z2029,Z6871,Z2029,Z2029⟩,Z2990⟩,⟨⟨Z512,(R Z4811 u22 22),Z512,Z512⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R Z5452 u22 22),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2238 107),Z7235,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),Z4991,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1622,Z5662,Z1622,Z1622⟩,⟨(R u49 Z2532 49),Z7584,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,⟨Z1164,(R Z5108 u78 78),Z1164,Z1164⟩,⟨Z1883,(R Z6590 u94 94),Z1883,Z1883⟩,⟨(R Z2786 u120 120),(R Z7796 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4724 u60 60) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1307,Z5260,Z1307,Z1307⟩,⟨(R u56 Z2061 56),(R Z6937 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u16 Z576 16),Z4847,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R (R (R Z5496 u22 22) u60 60) u124 124),Z1507,Z1507⟩,⟨(R u45 Z2306 45),Z7273,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,Z5019,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5732,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7658 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1186,(R Z5146 u78 78),Z1186,Z1186⟩,⟨Z1953,Z6736,Z1953,Z1953⟩,⟨(R Z2838 u120 120),Z7841,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4752 u78 78) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1342,(R (R Z5311 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7027,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3169⟩,⟨⟨(R u109 Z660 109),(R (R Z4891 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1532,Z5533,Z1532,Z1532⟩,⟨(R u45 Z2334 45),Z7422,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩⟩,⟨⟨⟨Z161,Z3683,Z161,Z161⟩,⟨Z1083,(R (R Z5057 u78 78) u84 84),Z1083,Z1083⟩,⟨Z1784,Z5794,Z1784,Z1784⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7697 u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z332,(R Z4135 u78 78),Z332,Z332⟩,⟨Z1206,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1206,Z1206⟩,⟨Z1988,Z6801,Z1988,Z1988⟩,(R u56 Z2860 56)⟩,⟨⟨Z478,Z4774,Z478,Z478⟩,⟨(R u92 Z1390 92),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2206,(R Z7143 u94 94),Z2206,Z2206⟩,Z3211⟩,⟨⟨Z764,(R Z4921 u84 84),Z764,Z764⟩,⟨Z1583,Z5566,Z1583,Z1583⟩,⟨(R u112 Z2478 112),Z7467,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4973,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1609,Z5630,Z1609,Z1609⟩,⟨(R u113 Z2516 113),Z7543,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R (R Z5094 u22 22) u78 78),Z1150,Z1150⟩,⟨Z1866,(R (R Z5861 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u56 Z2746 56),(R Z7783 u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z357,(R (R Z4579 u60 60) u124 124),Z357,Z357⟩,⟨Z1267,Z5236,Z1267,Z1267⟩,⟨Z2041,Z6879,Z2041,Z2041⟩,(R Z2994 u124 124)⟩,⟨⟨(R u43 Z531 43),Z4815,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,(R (R (R Z5461 u22 22) u60 60) u124 124),Z1467,Z1467⟩,⟨Z2242,Z7246,Z2242,Z2242⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,Z5000,Z959,Z959⟩,⟨(R u16 Z1635 16),(R (R Z5684 u60 60) u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2552 113),(R Z7604 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3866,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1172,(R Z5114 u78 78),Z1172,Z1172⟩,⟨Z1887,(R Z6597 u94 94),Z1887,Z1887⟩,⟨(R u56 Z2795 56),Z7811,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z382,Z4734,Z382,Z382⟩,⟨Z1315,Z5267,Z1315,Z1315⟩,⟨Z2076,(R Z6973 u94 94),Z2076,Z2076⟩,(R u45 Z3117 45)⟩,⟨⟨(R u92 Z599 92),Z4857,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1514 u94 94),(R Z5508 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),Z7285,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1002,Z5027,Z1002,Z1002⟩,⟨Z1743,Z5742,Z1743,Z1743⟩,⟨(R u113 Z2613 113),Z7662,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z3892,Z309,Z309⟩,⟨Z1190,(R Z5156 u78 78),Z1190,Z1190⟩,⟨Z1966,Z6759,Z1966,Z1966⟩,⟨(R u56 Z2845 56),Z7848,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4758 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1349 92),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7051,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3179⟩,⟨⟨(R u16 Z673 16),(R Z4904 u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1541 u22 22),(R (R Z5539 u60 60) u124 124),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2338 45),Z7429,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3432⟩⟩,⟨⟨⟨Z165,Z3707,Z165,Z165⟩,⟨Z1094,(R Z5063 u78 78),Z1094,Z1094⟩,⟨(R u107 Z1818 107),(R (R Z5804 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),(R Z7704 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z336,(R (R (R Z4180 u60 60) u78 78) u124 124),Z336,Z336⟩,⟨(R u56 Z1210 56),(R Z5196 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1993,(R Z6820 u94 94),Z1993,Z1993⟩,(R u56 Z2866 56)⟩,⟨⟨Z488,(R Z4786 u84 84),Z488,Z488⟩,⟨(R u92 Z1395 92),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2216 43),Z7166,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3236⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4931,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1587,(R (R Z5574 u60 60) u124 124),Z1587,Z1587⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7480,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z782 16),(R Z4942 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1592,Z5586,Z1592,Z1592⟩,⟨(R u49 Z2505 49),(R Z7503 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3715,Z178,Z178⟩,⟨Z1128,(R Z5072 u78 78),Z1128,Z1128⟩,⟨Z1837,(R (R Z5820 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z7772 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z346,(R (R (R Z4357 u22 22) u60 60) u124 124),Z346,Z346⟩,⟨(R Z1222 u22 22),(R Z5214 u22 22),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2006,(R Z6851 u94 94),Z2006,Z2006⟩,(R u113 Z2934 113)⟩,⟨⟨Z505,(R Z4798 u84 84),Z505,Z505⟩,⟨Z1412,(R Z5435 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z7197,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u22 22),Z4981,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1614,(R (R Z5640 u60 60) u124 124),Z1614,Z1614⟩,⟨Z2522,Z7560,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R (R Z5101 u22 22) u78 78),Z1155,Z1155⟩,⟨Z1875,(R Z6499 u94 94),Z1875,Z1875⟩,⟨Z2778,(R Z7788 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4640 u60 60) u124 124),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1292,Z5245,Z1292,Z1292⟩,⟨(R Z2048 u111 111),Z6900,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2999⟩,⟨⟨(R u107 Z548 107),Z4825,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1484,(R Z5481 u22 22),Z1484,Z1484⟩,⟨(R u107 Z2270 107),(R Z7261 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u84 84),Z5006,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u92 Z1658 92),(R (R Z5706 u60 60) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2557 113),Z7631,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1178,(R Z5127 u78 78),Z1178,Z1178⟩,⟨Z1913,Z6713,Z1913,Z1913⟩,⟨Z2828,Z7818,Z2828,Z2828⟩⟩,⟨⟨Z391,Z4739,Z391,Z391⟩,⟨Z1326,Z5283,Z1326,Z1326⟩,⟨(R u112 Z2084 112),(R Z7003 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u109 Z3141 109)⟩,⟨⟨Z618,Z4868,Z618,Z618⟩,⟨Z1520,(R (R Z5518 u60 60) u124 124),Z1520,Z1520⟩,⟨(R u109 Z2323 109),Z7292,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1064 u22 22),Z5040,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1773,(R (R Z5758 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u56 Z2634 56),Z7673,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z321,(R (R Z4039 u60 60) u124 124),Z321,Z321⟩,⟨Z1195,(R Z5165 u78 78),Z1195,Z1195⟩,⟨Z1973,Z6785,Z1973,Z1973⟩,(R u56 Z2850 56)⟩,⟨⟨Z459,(R Z4767 u78 78),Z459,Z459⟩,⟨(R Z1381 u28 28),(R Z5362 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2177,(R Z7109 u94 94),Z2177,Z2177⟩,Z3185⟩,⟨⟨(R u16 Z685 16),(R Z4911 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1576,(R (R Z5556 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R Z7453 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z789 16),(R Z4953 u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1602,(R (R Z5605 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u113 Z2509 113),Z7509,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3721,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1142 u94 94),(R (R Z5079 u78 78) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1850,(R (R Z5836 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R Z7776 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z350,(R (R Z4460 u60 60) u124 124),Z350,Z350⟩,⟨Z1241,(R Z5221 u22 22),Z1241,Z1241⟩,⟨Z2021,Z6857,Z2021,Z2021⟩,Z2963⟩,⟨⟨Z509,(R Z4805 u22 22),Z509,Z509⟩,⟨(R u92 Z1451 92),(R Z5443 u22 22),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2230 107),Z7214,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R (R Z4988 u60 60) u124 124),Z927,Z927⟩,⟨Z1618,Z5653,Z1618,Z1618⟩,⟨(R u49 Z2529 49),Z7570,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1161,(R Z5105 u78 78),Z1161,Z1161⟩,⟨Z1880,(R Z6583 u94 94),Z1880,Z1880⟩,⟨(R Z2782 u120 120),(R Z7792 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4689,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨(R u56 Z2055 56),Z6912,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z557 107),Z4836,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1492,(R (R (R Z5491 u22 22) u60 60) u124 124),Z1492,Z1492⟩,⟨(R u107 Z2277 107),Z7269,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z990,Z5012,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5719,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7655 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1183,(R Z5137 u78 78),Z1183,Z1183⟩,⟨Z1939,(R Z6722 u94 94),Z1939,Z1939⟩,⟨(R Z2835 u120 120),Z7831,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4749,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1335 92),(R (R Z5300 u60 60) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u112 Z2093 112),Z7021,(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z637 45),(R (R Z4880 u60 60) u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1526,(R (R Z5529 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u109 Z2327 109),Z7405,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3382⟩⟩,⟨⟨⟨Z158,Z3677,Z158,Z158⟩,⟨Z1072,(R (R Z5054 u60 60) u124 124),Z1072,Z1072⟩,⟨Z1780,(R (R Z5786 u60 60) u124 124),Z1780,Z1780⟩,⟨(R (R Z2675 u120 120) u124 124),Z7681,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z329,Z4098,Z329,Z329⟩,⟨Z1199,(R Z5177 u78 78),Z1199,Z1199⟩,⟨Z1984,Z6794,Z1984,Z1984⟩,(R u56 Z2857 56)⟩,⟨⟨Z472,Z4771,Z472,Z472⟩,⟨(R u92 Z1387 92),(R Z5374 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2203,(R Z7139 u94 94),Z2203,Z2203⟩,(R Z3208 u94 94)⟩,⟨⟨Z724,(R (R (R Z4918 u60 60) u78 78) u124 124),Z724,Z724⟩,⟨Z1580,(R (R Z5563 u60 60) u124 124),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7459 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5622 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z7535 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3738,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1146 u94 94),(R (R Z5086 u78 78) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1859,(R (R Z5851 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R Z7780 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,Z4562,Z354,Z354⟩,⟨Z1255,Z5225,Z1255,Z1255⟩,⟨Z2032,Z6872,Z2032,Z2032⟩,Z2991⟩,⟨⟨(R u43 Z519 43),(R Z4812 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5453 u22 22),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2239 107),Z7236,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z4992,Z941,Z941⟩,⟨Z1624,(R (R Z5669 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2549 113),(R Z7601 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z265,Z3831,Z265,Z265⟩,⟨Z1165,(R Z5109 u78 78),Z1165,Z1165⟩,⟨Z1884,(R Z6593 u94 94),Z1884,Z1884⟩,⟨Z2787,Z7797,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4726 u60 60) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1312,Z5262,Z1312,Z1312⟩,⟨Z2062,Z6947,Z2062,Z2062⟩,Z3105⟩,⟨⟨(R Z589 u28 28),Z4848,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1509,(R Z5497 u22 22),Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z7277,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z996,Z5020,Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5735 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7659 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3884,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1187,(R Z5147 u78 78),Z1187,Z1187⟩,⟨Z1956,(R Z6739 u94 94),Z1956,Z1956⟩,⟨(R u56 Z2841 56),Z7844,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4753 u22 22) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,(R (R (R (R Z5324 u22 22) u60 60) u84 84) u124 124),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7033,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3171⟩,⟨⟨(R u109 Z663 109),(R (R Z4901 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1535,Z5534,Z1535,Z1535⟩,⟨(R u45 Z2335 45),(R Z7425 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3405⟩⟩,⟨⟨⟨Z162,Z3684,Z162,Z162⟩,⟨Z1089,(R (R Z5058 u22 22) u78 78),Z1089,Z1089⟩,⟨(R u43 Z1789 43),Z5796,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7701 u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z333,(R (R (R Z4177 u60 60) u78 78) u124 124),Z333,Z333⟩,⟨Z1207,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1207,Z1207⟩,⟨Z1990,Z6803,Z1990,Z1990⟩,(R u56 Z2861 56)⟩,⟨⟨Z480,(R (R Z4781 u60 60) u124 124),Z480,Z480⟩,⟨(R u92 Z1391 92),(R (R (R Z5394 u60 60) u84 84) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2212 43),(R Z7144 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3232⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4922 u22 22),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1584,(R (R Z5569 u60 60) u124 124),Z1584,Z1584⟩,⟨(R u112 (R Z2482 u111 111) 112),Z7473,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3569,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4976 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,Z5631,Z1610,Z1610⟩,⟨(R u113 Z2517 113),Z7544,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1151,(R (R Z5095 u22 22) u78 78),Z1151,Z1151⟩,⟨Z1867,Z5862,Z1867,Z1867⟩,⟨(R u56 Z2748 56),(R Z7784 u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4580 u60 60) u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1281,Z5237,Z1281,Z1281⟩,⟨(R Z2043 u111 111),Z6880,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u43 Z532 43),Z4816,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1468,(R Z5462 u22 22),Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z7247,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,Z5001,Z960,Z960⟩,⟨(R u16 Z1641 16),Z5687,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2553 113),Z7608,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3868,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1173,(R Z5116 u78 78),Z1173,Z1173⟩,⟨Z1888,Z6682,Z1888,Z1888⟩,⟨(R u56 Z2796 56),Z7812,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z383,(R Z4735 u84 84),Z383,Z383⟩,⟨Z1316,(R (R Z5274 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u112 Z2077 112),Z6976,(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u92 Z605 92),Z4858,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1515 u94 94),Z5509,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),Z7286,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,(R (R Z5033 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1754,(R (R Z5750 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7664,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z310,Z3976,Z310,Z310⟩,⟨Z1191,(R Z5157 u78 78),Z1191,Z1191⟩,⟨Z1967,Z6763,Z1967,Z1967⟩,⟨(R u56 Z2846 56),Z7849,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4759 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,(R Z5339 u84 84),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3180⟩,⟨⟨Z676,(R (R Z4905 u78 78) u84 84),Z676,Z676⟩,⟨Z1572,Z5540,Z1572,Z1572⟩,⟨(R u45 Z2339 45),Z7433,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3433⟩⟩,⟨⟨⟨Z166,Z3708,Z166,Z166⟩,⟨Z1122,(R Z5065 u78 78),Z1122,Z1122⟩,⟨(R u107 Z1819 107),Z5806,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2687 49),Z7708,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z340,Z4202,Z340,Z340⟩,⟨(R u56 Z1211 56),(R Z5198 u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1994,Z6821,Z1994,Z1994⟩,(R u49 Z2902 49)⟩,⟨⟨Z489,(R Z4789 u84 84),Z489,Z489⟩,⟨Z1397,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2217 43),Z7169,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3237⟩,⟨⟨(R Z776 u111 111),(R (R Z4934 u60 60) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1588,Z5575,Z1588,Z1588⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7484,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z783 16),(R Z4946 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1599,Z5587,Z1599,Z1599⟩,⟨(R u113 Z2506 113),Z7504,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3716,Z180,Z180⟩,⟨Z1133,(R (R Z5074 u78 78) u84 84),Z1133,Z1133⟩,⟨Z1841,Z5821,Z1841,Z1841⟩,⟨(R u113 Z2712 113),(R Z7773 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z347,(R (R (R Z4358 u22 22) u60 60) u124 124),Z347,Z347⟩,⟨Z1229,(R Z5215 u22 22),Z1229,Z1229⟩,⟨Z2017,(R Z6852 u94 94),Z2017,Z2017⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z506 u78 78),(R Z4800 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1440 92),(R Z5436 u22 22),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2226 107),Z7200,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z906 u22 22),Z4983,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1615,(R (R Z5650 u60 60) u124 124),Z1615,Z1615⟩,⟨(R u49 Z2525 49),Z7565,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1156,(R Z5102 u78 78),Z1156,Z1156⟩,⟨Z1876,(R Z6569 u94 94),Z1876,Z1876⟩,⟨Z2779,(R Z7789 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z363,(R (R Z4662 u60 60) u124 124),Z363,Z363⟩,⟨Z1293,Z5247,Z1293,Z1293⟩,⟨Z2049,Z6902,Z2049,Z2049⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z551 107),Z4826,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1489,(R (R (R Z5485 u22 22) u60 60) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z7262 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u84 84),(R (R Z5009 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1660,(R (R Z5714 u60 60) u124 124),Z1660,Z1660⟩,⟨(R u113 Z2558 113),(R Z7652 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨Z1180,(R Z5128 u78 78),Z1180,Z1180⟩,⟨(R u109 Z1918 109),Z6714,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2831,Z7823,Z2831,Z2831⟩⟩,⟨⟨Z392,Z4741,Z392,Z392⟩,⟨Z1327,(R (R Z5289 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u112 Z2086 112),(R Z7004 u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z622 45),Z4870,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1522,Z5520,Z1522,Z1522⟩,⟨(R u109 Z2324 109),Z7399,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R Z1065 u22 22),(R (R Z5044 u60 60) u124 124),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1775,(R (R Z5765 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u56 Z2640 56),Z7674,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z322,(R (R Z4040 u60 60) u124 124),Z322,Z322⟩,⟨Z1196,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1196,Z1196⟩,⟨Z1976,Z6788,Z1976,Z1976⟩,(R u56 Z2851 56)⟩,⟨⟨Z465,(R Z4768 u84 84),Z465,Z465⟩,⟨(R Z1382 u28 28),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2178,Z7110,Z2178,Z2178⟩,Z3195⟩,⟨⟨(R u16 Z686 16),(R Z4912 u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1577,Z5557,Z1577,Z1577⟩,⟨(R u109 Z2361 109),(R Z7456 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z791 16),(R Z4955 u22 22),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1603,Z5607,Z1603,Z1603⟩,⟨(R u113 Z2510 113),Z7510,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨(R Z1143 u94 94),(R (R Z5080 u78 78) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1853,(R (R Z5840 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7777 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z351,Z4490,Z351,Z351⟩,⟨(R (R Z1249 u84 84) u120 120),Z5222,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2026,Z6858,Z2026,Z2026⟩,Z2965⟩,⟨⟨(R Z510 u78 78),(R Z4806 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5446 u22 22),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2232 107),Z7226,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,Z4989,Z928,Z928⟩,⟨Z1620,Z5657,Z1620,Z1620⟩,⟨(R u49 Z2530 49),Z7577,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3828,Z244,Z244⟩,⟨Z1162,(R Z5106 u78 78),Z1162,Z1162⟩,⟨Z1881,(R Z6586 u94 94),Z1881,Z1881⟩,⟨(R Z2783 u120 120),(R Z7793 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4691,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1305,Z5258,Z1305,Z1305⟩,⟨Z2056,Z6915,Z2056,Z2056⟩,(R u107 Z3044 107)⟩,⟨⟨Z559,Z4839,Z559,Z559⟩,⟨Z1503,(R Z5492 u22 22),Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z7270,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5015,Z992,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5722 u60 60) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7656 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1184,(R Z5138 u78 78),Z1184,Z1184⟩,⟨Z1943,Z6726,Z1943,Z1943⟩,⟨(R Z2836 u120 120),Z7833,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4750,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1336 92),Z5302,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2098 u120 120),Z7023,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3153⟩,⟨⟨(R u109 Z657 109),(R (R Z4886 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1529,Z5530,Z1529,Z1529⟩,⟨(R (R u109 Z2328 109) u111 111),Z7406,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3384⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨Z1076,(R (R Z5055 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1781,(R (R Z5787 u60 60) u124 124),Z1781,Z1781⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7684,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z330,(R (R Z4112 u60 60) u124 124),Z330,Z330⟩,⟨Z1200,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1200,Z1200⟩,⟨Z1985,(R Z6797 u94 94),Z1985,Z1985⟩,(R u56 Z2858 56)⟩,⟨⟨Z475,Z4772,Z475,Z475⟩,⟨(R u92 Z1388 92),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2204,(R Z7141 u94 94),Z2204,Z2204⟩,(R Z3209 u94 94)⟩,⟨⟨(R u16 Z732 16),(R Z4919 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1581,Z5564,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7460 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4967,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1607,Z5623,Z1607,Z1607⟩,⟨(R u113 Z2514 113),(R Z7537 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3739,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1147 u94 94),(R (R Z5090 u22 22) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1862,Z5852,Z1862,Z1862⟩,⟨Z2731,(R Z7781 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4577 u60 60) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1260,(R (R Z5232 u60 60) u124 124),Z1260,Z1260⟩,⟨Z2035,Z6875,Z2035,Z2035⟩,Z2992⟩,⟨⟨(R u43 Z522 43),Z4813,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R Z5456 u22 22),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u107 Z2240 107),Z7237,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z944,Z4996,Z944,Z944⟩,⟨Z1625,Z5671,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z7602 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3854,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1167,Z1167⟩,⟨Z1885,(R Z6594 u94 94),Z1885,Z1885⟩,⟨(R u56 Z2790 56),Z7804,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4728 u60 60) u124 124),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1313,(R (R Z5265 u60 60) u124 124),Z1313,Z1313⟩,⟨(R u56 Z2065 56),(R Z6950 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u45 Z3108 45)⟩,⟨⟨Z593,Z4849,Z593,Z593⟩,⟨Z1510,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z7280,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,Z5023,Z999,Z999⟩,⟨Z1731,(R (R Z5740 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z7660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1188,(R Z5150 u78 78),Z1188,Z1188⟩,⟨Z1964,Z6750,Z1964,Z1964⟩,⟨(R u56 Z2842 56),Z7845,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4754 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1347 92),(R Z5328 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7036,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3173⟩,⟨⟨(R u109 Z664 109),(R (R Z4902 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1538,Z5535,Z1538,Z1538⟩,⟨(R u45 Z2336 45),Z7426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3412⟩⟩,⟨⟨⟨Z163,Z3686,Z163,Z163⟩,⟨Z1091,(R Z5059 u78 78),Z1091,Z1091⟩,⟨(R u43 Z1792 43),(R (R Z5799 u60 60) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7702 u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (R (R Z4178 u60 60) u78 78) u124 124),Z334,Z334⟩,⟨(R u56 Z1208 56),(R Z5194 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1991,Z6804,Z1991,Z1991⟩,(R u56 Z2864 56)⟩,⟨⟨Z481,Z4782,Z481,Z481⟩,⟨(R u92 Z1393 92),(R Z5397 u84 84),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2213 43),Z7146,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3234⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4924,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1585,Z5570,Z1585,Z1585⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7474,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4977,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1611,(R (R Z5635 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u113 Z2518 113),Z7545,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1152,(R (R Z5096 u22 22) u78 78),Z1152,Z1152⟩,⟨Z1869,(R (R Z5872 u60 60) u124 124),Z1869,Z1869⟩,⟨(R Z2759 u22 22),(R Z7785 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z359,Z4586,Z359,Z359⟩,⟨Z1283,Z5239,Z1283,Z1283⟩,⟨(R Z2044 u111 111),Z6883,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z542 107),Z4819,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,(R Z5463 u22 22),Z1471,Z1471⟩,⟨(R u43 Z2246 43),(R Z7257 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z962,Z5002,Z962,Z962⟩,⟨(R u16 Z1645 16),(R (R Z5690 u60 60) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2554 113),Z7611,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3873,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1175,(R Z5119 u78 78),Z1175,Z1175⟩,⟨Z1889,Z6697,Z1889,Z1889⟩,⟨(R u56 Z2797 56),Z7814,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z385,(R Z4736 u22 22),Z385,Z385⟩,⟨Z1317,Z5275,Z1317,Z1317⟩,⟨Z2079,Z6977,Z2079,Z2079⟩,(R u45 Z3121 45)⟩,⟨⟨(R u92 Z607 92),Z4859,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1516 u94 94),Z5510,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),Z7288,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,Z5034,Z1008,Z1008⟩,⟨Z1755,(R (R Z5751 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z7666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z315,(R Z3980 u78 78),Z315,Z315⟩,⟨Z1192,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1192,Z1192⟩,⟨Z1968,Z6779,Z1968,Z1968⟩,⟨(R u56 Z2847 56),Z7850,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4760 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R Z5341 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2155,Z7081,Z2155,Z2155⟩,Z3181⟩,⟨⟨Z679,(R (R Z4906 u22 22) u78 78),Z679,Z679⟩,⟨Z1573,Z5541,Z1573,Z1573⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7435 u94 94),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3436⟩⟩,⟨⟨⟨Z167,Z3710,Z167,Z167⟩,⟨Z1124,(R Z5067 u78 78),Z1124,Z1124⟩,⟨(R u107 Z1827 107),(R (R Z5814 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z7769 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,(R (R Z4244 u60 60) u124 124),Z341,Z341⟩,⟨(R u56 Z1219 56),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1995,Z6824,Z1995,Z1995⟩,(R u113 Z2921 113)⟩,⟨⟨Z499,(R Z4793 u84 84),Z499,Z499⟩,⟨Z1398,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z7172,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3238⟩,⟨⟨(R u16 Z778 16),Z4935,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,Z5576,Z1589,Z1589⟩,⟨(R u49 Z2490 49),Z7485,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z785 16),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1600,(R (R Z5595 u60 60) u124 124),Z1600,Z1600⟩,⟨(R u113 Z2507 113),Z7506,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3718,Z182,Z182⟩,⟨Z1134,(R (R Z5075 u78 78) u84 84),Z1134,Z1134⟩,⟨Z1847,(R (R Z5825 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7774 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z348,Z4379,Z348,Z348⟩,⟨Z1230,(R (R (R Z5219 u22 22) u60 60) u124 124),Z1230,Z1230⟩,⟨Z2018,(R Z6854 u94 94),Z2018,Z2018⟩,Z2942⟩,⟨⟨(R Z507 u78 78),(R Z4801 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1442 92),(R (R (R Z5440 u22 22) u60 60) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2228 107),Z7201,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z908 u22 22),Z4984,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1616,(R (R Z5651 u60 60) u124 124),Z1616,Z1616⟩,⟨(R u49 Z2526 49),Z7566,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,(R Z5103 u78 78),Z1158,Z1158⟩,⟨Z1877,(R Z6577 u94 94),Z1877,Z1877⟩,⟨Z2780,(R Z7790 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4664 u60 60) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1301,Z5248,Z1301,Z1301⟩,⟨Z2050,Z6903,Z2050,Z2050⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z554 107),Z4827,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,(R Z5486 u22 22),Z1490,Z1490⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7263 u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z5010,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u92 Z1669 92),Z5715,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2574,(R Z7653 u94 94),Z2574,Z2574⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1181,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1181,Z1181⟩,⟨(R u109 Z1924 109),Z6717,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2833,Z7827,Z2833,Z2833⟩⟩,⟨⟨Z395,Z4745,Z395,Z395⟩,⟨(R Z1330 u28 28),Z5290,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2088,(R Z7005 u94 94),Z2088,Z2088⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z628 45),(R (R Z4873 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1523,Z5521,Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R Z7402 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨Z1068,Z5045,Z1068,Z1068⟩,⟨Z1778,(R (R Z5771 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u56 Z2647 56),Z7675,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z323,(R Z4052 u78 78),Z323,Z323⟩,⟨Z1197,(R Z5171 u78 78),Z1197,Z1197⟩,⟨Z1981,Z6790,Z1981,Z1981⟩,(R u56 Z2852 56)⟩,⟨⟨Z466,(R Z4769 u22 22),Z466,Z466⟩,⟨(R Z1383 u28 28),(R Z5372 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2180,Z7117,Z2180,Z2180⟩,(R Z3206 u94 94)⟩,⟨⟨Z688,(R Z4913 u78 78),Z688,Z688⟩,⟨Z1578,Z5558,Z1578,Z1578⟩,⟨(R u109 Z2363 109),(R Z7457 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z794 16),(R (R (R Z4963 u22 22) u60 60) u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1604,Z5609,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z7511,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1144,(R (R Z5081 u78 78) u84 84),Z1144,Z1144⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7778 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z352,(R (R Z4542 u60 60) u124 124),Z352,Z352⟩,⟨(R (R Z1252 u84 84) u120 120),Z5223,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2028,Z6862,Z2028,Z2028⟩,Z2979⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4810 u22 22) u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (R Z5451 u22 22) u60 60) u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2234 107),(R Z7229 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z4990,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1621,(R (R Z5660 u60 60) u124 124),Z1621,Z1621⟩,⟨(R u49 Z2531 49),(R Z7579 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1163,(R Z5107 u78 78),Z1163,Z1163⟩,⟨Z1882,(R Z6589 u94 94),Z1882,Z1882⟩,⟨(R Z2784 u120 120),(R Z7795 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z369,(R (R Z4722 u60 60) u124 124),Z369,Z369⟩,⟨Z1306,Z5259,Z1306,Z1306⟩,⟨(R u56 Z2059 56),Z6916,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3045 107)⟩,⟨⟨Z565,(R (R Z4846 u60 60) u124 124),Z565,Z565⟩,⟨Z1506,(R Z5493 u22 22),Z1506,Z1506⟩,⟨(R u45 Z2300 45),Z7271,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,(R (R Z5018 u60 60) u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5729 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7657 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3882,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1185,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1185,Z1185⟩,⟨Z1950,Z6730,Z1950,Z1950⟩,⟨(R Z2837 u120 120),Z7837,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4751 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u92 Z1337 92),(R (R Z5310 u60 60) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7024,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3158⟩,⟨⟨(R u109 Z659 109),Z4887,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1531,Z5532,Z1531,Z1531⟩,⟨Z2329,Z7408,Z2329,Z2329⟩,Z3385⟩⟩,⟨⟨⟨Z160,Z3682,Z160,Z160⟩,⟨Z1077,Z5056,Z1077,Z1077⟩,⟨Z1782,(R (R Z5793 u60 60) u124 124),Z1782,Z1782⟩,⟨(R (R Z2677 u84 84) u120 120),Z7686,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z331,(R (R Z4128 u78 78) u84 84),Z331,Z331⟩,⟨Z1201,(R Z5181 u78 78),Z1201,Z1201⟩,⟨Z1987,Z6798,Z1987,Z1987⟩,(R u56 Z2859 56)⟩,⟨⟨Z477,Z4773,Z477,Z477⟩,⟨(R u92 Z1389 92),(R Z5384 u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2205,(R Z7142 u94 94),Z2205,Z2205⟩,(R Z3210 u94 94)⟩,⟨⟨Z750,(R Z4920 u78 78),Z750,Z750⟩,⟨Z1582,Z5565,Z1582,Z1582⟩,⟨(R u112 Z2475 112),Z7463,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4968,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,(R (R Z5629 u60 60) u124 124),Z1608,Z1608⟩,⟨(R u113 Z2515 113),Z7541,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5091 u22 22) u78 78),Z1148,Z1148⟩,⟨Z1863,(R (R Z5860 u60 60) u124 124),Z1863,Z1863⟩,⟨Z2734,(R Z7782 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z356,(R (R Z4578 u60 60) u124 124),Z356,Z356⟩,⟨Z1266,Z5235,Z1266,Z1266⟩,⟨Z2038,Z6877,Z2038,Z2038⟩,(R Z2993 u124 124)⟩,⟨⟨(R u43 Z528 43),Z4814,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1466,(R Z5457 u22 22),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7239 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3603,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z4999 u60 60) u124 124),Z958,Z958⟩,⟨(R u16 Z1633 16),(R (R Z5677 u60 60) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2551 113),(R Z7603 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨Z1170,(R Z5113 u78 78),Z1170,Z1170⟩,⟨Z1886,(R Z6595 u94 94),Z1886,Z1886⟩,⟨(R u56 Z2793 56),Z7805,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z380,(R Z4733 u78 78),Z380,Z380⟩,⟨Z1314,Z5266,Z1314,Z1314⟩,⟨(R u56 Z2068 56),Z6954,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u92 Z594 92),(R (R Z4856 u60 60) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1513 u94 94),(R (R (R Z5507 u22 22) u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),Z7283,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,(R (R Z5026 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1742,Z5741,Z1742,Z1742⟩,⟨(R u113 Z2605 113),Z7661,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3886,Z308,Z308⟩,⟨Z1189,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1189,Z1189⟩,⟨Z1965,(R Z6755 u94 94),Z1965,Z1965⟩,⟨(R u56 Z2843 56),Z7846,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z429,(R Z4756 u78 78),Z429,Z429⟩,⟨(R u92 Z1348 92),(R Z5330 u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7044 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3176⟩,⟨⟨(R Z665 u78 78),Z4903,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1540 u22 22),Z5536,(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u45 Z2337 45),Z7428,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3415⟩⟩,⟨⟨⟨Z164,Z3688,Z164,Z164⟩,⟨Z1093,(R Z5061 u78 78),Z1093,Z1093⟩,⟨(R u107 Z1815 107),Z5800,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,(R Z7703 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z335,(R (R (R Z4179 u60 60) u78 78) u124 124),Z335,Z335⟩,⟨Z1209,(R Z5195 u84 84),Z1209,Z1209⟩,⟨Z1992,Z6817,Z1992,Z1992⟩,(R u56 Z2865 56)⟩,⟨⟨Z484,Z4783,Z484,Z484⟩,⟨(R u92 Z1394 92),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2214 43),Z7160,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3235⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4927,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1586,Z5571,Z1586,Z1586⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z7479,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4978,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1612,Z5636,Z1612,Z1612⟩,⟨(R u113 Z2519 113),Z7552,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1153,Z1153⟩,⟨Z1870,(R Z6457 u94 94),Z1870,Z1870⟩,⟨Z2769,(R Z7786 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z360,(R (R Z4610 u60 60) u124 124),Z360,Z360⟩,⟨Z1286,Z5240,Z1286,Z1286⟩,⟨(R Z2046 u111 111),Z6889,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2997⟩,⟨⟨(R u107 Z545 107),(R (R Z4823 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1472,(R (R (R Z5470 u22 22) u60 60) u124 124),Z1472,Z1472⟩,⟨(R u43 Z2251 43),(R Z7259 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3287 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z5003,Z980,Z980⟩,⟨(R Z1647 u28 28),(R (R Z5695 u60 60) u124 124),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u113 Z2555 113),Z7617,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z3874,Z276,Z276⟩,⟨Z1176,(R Z5121 u78 78),Z1176,Z1176⟩,⟨Z1890,Z6705,Z1890,Z1890⟩,⟨Z2804,Z7816,Z2804,Z2804⟩⟩,⟨⟨Z386,Z4737,Z386,Z386⟩,⟨Z1324,Z5276,Z1324,Z1324⟩,⟨(R u112 Z2080 112),Z6979,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u92 Z611 92),(R (R Z4865 u60 60) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1517 u94 94),Z5511,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),Z7289,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5036,Z1042,Z1042⟩,⟨Z1756,Z5753,Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z7668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,(R Z3988 u84 84),Z318,Z318⟩,⟨Z1193,(R Z5163 u78 78),Z1193,Z1193⟩,⟨Z1969,Z6781,Z1969,Z1969⟩,⟨(R u56 Z2848 56),Z7851,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨Z2175,Z7094,Z2175,Z2175⟩,Z3182⟩,⟨⟨(R u16 Z682 16),(R Z4907 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1574,Z5544,Z1574,Z1574⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7442,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3437⟩⟩,⟨⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1125,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1125,Z1125⟩,⟨(R u107 Z1828 107),(R (R Z5815 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),(R Z7770 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z343,(R (R (R Z4302 u60 60) u84 84) u124 124),Z343,Z343⟩,⟨(R u56 Z1220 56),(R Z5207 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1996,(R Z6848 u94 94),Z1996,Z1996⟩,(R u113 Z2924 113)⟩,⟨⟨Z500,(R (R (R Z4796 u60 60) u84 84) u124 124),Z500,Z500⟩,⟨Z1403,(R (R (R Z5428 u22 22) u60 60) u124 124),Z1403,Z1403⟩,⟨(R u43 Z2223 43),Z7191,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3239⟩,⟨⟨(R u16 Z779 16),(R Z4938 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,(R (R Z5584 u60 60) u124 124),Z1590,Z1590⟩,⟨(R u49 Z2495 49),Z7487,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27397 ok27397)
