import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 8560027921910960783380) (lf 57349)) (node (lf 33538124898341) (lf 95668115996718) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322785372643846045710) (lf 927853684028194892) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507191861423) (lf 9371900852629469298742) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84122371432581) (lf 138549405089916) (lf 7231970443788607258660) (lf 84122371432581)) (node (lf 133602945163411) (lf 918844284810657864) (lf 133602945163411) (lf 133602945163411)) (node (lf 974931) (lf 900825489865244712) (lf 974931) (lf 974931)) (node (lf 134706416615636) (lf 954875279242330188) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114908697059465) (lf 107213927415852) (lf 6936777505910978658346) (lf 114908697059465)) (node (lf 4094074925) (lf 138548666662964) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 8855337969871575646252) (lf 1925351) (lf 1925351)) (node (lf 1720444884563640382) (lf 950357389318963242) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 125905692565637) (lf 138549404860474) (lf 1153049059901898802) (lf 125905692565637)) (node (lf 15503843527) (lf 954855490583167016) (lf 15503843527) (lf 15503843527)) (node (lf 1080992019110232232) (lf 1144014369366392884) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424565) (lf 1153002877594271752) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3539325) (lf 6936777493816350752788) (lf 1335443)) (node (lf 1062952877763674276) (lf 92368641392680) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 1144046257351671920) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 1080973869248479290) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400971) (lf 12886237342) (lf 9003056033251550101540) (lf 1400971)) (node (lf 11363464594523139899412) (lf 100066162573366) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1630359) (lf 1080956277599633448) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164312) (lf 1004392885984198664) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954846693886673028) (lf 1144021519413788718) (lf 1153029268155433002) (lf 954846693886673028)) (node (lf 140200686117047) (lf 116558433779770) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693605) (lf 900815587817979950) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 116011227922480) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774343) (lf 12886237304) (lf 9002947960054632546364) (lf 127004935774343)) (node (lf 114912455614601) (lf 105564794503214) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 138551351017524) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 8560036922513145774088) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1613957) (lf 10939924538) (lf 6567788577942053109796) (lf 1613957)) (node (lf 61027123585067) (lf 9664151604) (lf 61027123585067) (lf 61027123585067)) (node (lf 132505178595473) (lf 783718697629237288) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 954873085050912840) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 918828891648376964) (lf 783718705078321192) (lf 1044926379994775590) (lf 918828891648376964)) (node (lf 16577454263) (lf 1144006674530418728) (lf 16577454263) (lf 16577454263)) (node (lf 1827037) (lf 900814488306352172) (lf 1827037) (lf 1827037)) (node (lf 1711436586065756268) (lf 950352989795991572) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893321) (lf 13087211572) (lf 1071960072789655600) (lf 10268893321)) (node (lf 140750441922748) (lf 1135017067461705800) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 105564793684014) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 1044951124644003900) (lf 3326217) (lf 3326217))) (node (node (lf 26940786647049) (lf 113260637388878) (lf 1153055657777070142) (lf 26940786647049)) (node (lf 5302231115) (lf 100066161803318) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 1135023662652096564) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539285) (lf 7674692286165279014920) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13356032135) (lf 95668451606574) (lf 1153014974101405732) (lf 13356032135)) (node (lf 1071952929991475342) (lf 1144014370574942262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 1134999473396023336) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 1144030866470584404) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113810124972175) (lf 1080971124227833896) (lf 8781496947082539794470) (lf 113810124972175)) (node (lf 34638710399027) (lf 900815593186852910) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353229) (lf 900814488306401324) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 1062972118612672548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552459926) (lf 107214598504502) (lf 140753326932016) (lf 999903581552459926)) (node (lf 125908377247941) (lf 1144030863786229844) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 927837188803641390) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 1062977069569114216) (lf 3211559) (lf 3211559))) (node (node (lf 32438747504683) (lf 92369178460200) (lf 1153055660998295662) (lf 32438747504683)) (node (lf 1495254455284244548) (lf 10604183610) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 1957999) (lf 927847088569040950) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 1153012773601722382) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 6936723450620822208532) (lf 1106053)) (node (lf 59926672416805) (lf 12886196368) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967755) (lf 1135019266887614540) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 1135007169977974838) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 110512261111941) (lf 92369916772392) (lf 8781496945983028166692) (lf 110512261111941)) (node (lf 133052920774802) (lf 116557897203796) (lf 133052920774802) (lf 133052920774802)) (node (lf 12618104419557378146326) (lf 1144019869743693864) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8523817079) (lf 954876378753957966) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 107214061076526) (lf 1153019372550635562) (lf 10403094675)) (node (lf 139101174472877) (lf 900819991233364022) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990891) (lf 9298086849239174463532) (lf 1990891) (lf 1990891)) (node (lf 141304358985919) (lf 950363986388828202) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1026913085091496068) (lf 109964049014856) (lf 8707718990081450033212) (lf 1026913085091496068)) (node (lf 1646665) (lf 1144006674933071912) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 113254932627508) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 6567779555349635563528) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 8707709960891962720276) (lf 1409359877)) (node (lf 26941189349391) (lf 819749699845537836) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 6420241649148895789096) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 1080977167783411770) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 112163273556044) (lf 1153052357497307172) (lf 13624270987)) (node (lf 34638307680295) (lf 112160790478924) (lf 34638307680295) (lf 34638307680295)) (node (lf 729173) (lf 1144006672785539112) (lf 729173) (lf 729173)) (node (lf 8523849851) (lf 950362884595482632) (lf 8523849851) (lf 8523849851))) (node (node (lf 116558434312324) (lf 13086703668) (lf 1153051258388316202) (lf 116558434312324)) (node (lf 105015642808479) (lf 139648178307130) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906709733) (lf 1080959575597154350) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686273) (lf 129756532932656) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6715398561535624495238) (lf 139651064529022) (lf 9003056046445689634876) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 1144009973467955246) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 109959216431156) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391821) (lf 6936741458422261956616) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 112163273441356) (lf 8560036937906308562980) (lf 1105927)) (node (lf 105015105904807) (lf 113259361976372) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178546321) (lf 7600842277067709333544) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587536) (lf 927853686309896268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 819747502097350696) (lf 6936777503711955402790) (lf 1171471)) (node (lf 105015642841239) (lf 94568201011244) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810587) (lf 1080958476085526572) (lf 1810587) (lf 1810587)) (node (lf 1711436585663037500) (lf 1004393987374891044) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 972861642219094152) (lf 100066497347638) (lf 1071961172301299760) (lf 972861642219094152)) (node (lf 1663171) (lf 1080976070956417100) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1135002771930955822) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 140750105501756) (lf 3375389) (lf 3375389))) (node (node (lf 11342766245) (lf 1144027568137027662) (lf 8707908152260916215888) (lf 11342766245)) (node (lf 13893214411) (lf 927841589400289334) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091597) (lf 138546787582004) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490139) (lf 9002857859474782650376) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188972292462395396) (lf 100066498117686) (lf 936838887815643172) (lf 1188972292462395396)) (node (lf 62125695688749) (lf 131951059927098) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 819747499211669544) (lf 119311307415701) (lf 119311307415701)) (node (lf 64329148440629) (lf 138551351017592) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96217938911367) (lf 1144006675268616232) (lf 1153025969352065062) (lf 96217938911367)) (node (lf 67624193450027) (lf 95667713146926) (lf 67624193450027) (lf 67624193450027)) (node (lf 1826975) (lf 1080958476085575724) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 140752454975524) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 303139) (lf 13087801402) (lf 7010609522600271380530) (lf 303139)) (node (lf 8412634141899923931268) (lf 138548666663032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 9371900848231422787630) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 1099008065611399276) (lf 3162411) (lf 3162411))) (node (node (lf 90068884532267570048622626) (lf 100065759854646) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130306155323589) (lf 112163072229452) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 1135012671428460598) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309929) (lf 846754799298150414) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7010528441314304147476) (lf 1597573)) (node (lf 11611234469) (lf 138549069480060) (lf 11611234469) (lf 11611234469)) (node (lf 113813078204559) (lf 113260301844558) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017710) (lf 113262583201850) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 110512261243017) (lf 10940039220) (lf 8707718976887310499876) (lf 110512261243017)) (node (lf 64325524299827) (lf 1144046256412147824) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023641) (lf 918826691014000680) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 1080980466855444564) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 105564794544174) (lf 8560136020396645777450) (lf 12013756563)) (node (lf 16912982188) (lf 1080963976328511542) (lf 16912982188) (lf 16912982188)) (node (lf 1990819) (lf 1080958476622889004) (lf 1990819) (lf 1990819)) (node (lf 140204578889967) (lf 1062965521945559082) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 88859811120685952419553314) (lf 113262583898190) (lf 7674728343549600366652) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 105564660285484) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 138546787074100) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 8781388844198808289288) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 13087473808) (lf 7674728321559367811092) (lf 4630683653)) (node (lf 61026184060967) (lf 1144008873016803372) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418185) (lf 864785697729773608) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 1135023662652096570) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758505099) (lf 131954482856048) (lf 6936741474914936373286) (lf 13758505099)) (node (lf 11437512784544503578646) (lf 10604445816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991321) (lf 783720897055146028) (lf 991321) (lf 991321)) (node (lf 17114833147) (lf 1004396184921784334) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893319) (lf 113260637044788) (lf 1062947375842476080) (lf 10268893319)) (node (lf 864796144030826654) (lf 116561118691412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443613413) (lf 819750793585803310) (lf 16443613413) (lf 16443613413)) (node (lf 141304157569216) (lf 17181597744) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 1153051259596275772) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 109961766567988) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 112158239719476) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359055) (lf 855758700152225800) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 138549405024380) (lf 765702099828031524) (lf 9597689991)) (node (lf 131404458746027) (lf 138548129792052) (lf 131404458746027) (lf 131404458746027)) (node (lf 1080978823360086160) (lf 819747494782468136) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577896691) (lf 1144026468424073292) (lf 16577896691) (lf 16577896691))) (node (node (lf 1216014783430647814) (lf 105564391890984) (lf 8707664934791293583398) (lf 1216014783430647814)) (node (lf 12953510057) (lf 1080958478770372652) (lf 12953510057) (lf 12953510057)) (node (lf 2056403) (lf 819749694074175532) (lf 2056403) (lf 2056403)) (node (lf 139105067245805) (lf 122606552743972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 483355) (lf 918834390481076278) (lf 1062963868517138480) (lf 483355)) (node (lf 97926681079912863791333380) (lf 954876380901441614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 927847088032170030) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 1071972722542493758) (lf 3490077) (lf 3490077))) (node (node (lf 15637749927) (lf 1144030866671910996) (lf 1153051260938453072) (lf 15637749927)) (node (lf 13893197963) (lf 1135007172259708982) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590573) (lf 927841584031416374) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408225) (lf 8781695088973470040072) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989886728839174) (lf 13087801496) (lf 1098968476816900132) (lf 1188989886728839174)) (node (lf 11216124826914795126824) (lf 109964048859208) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8117540287063797563540) (lf 900812289283145768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306045013) (lf 7822347338732888768584) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6420178585566483398790) (lf 819749701120606252) (lf 801734195516145706) (lf 6420178585566483398790)) (node (lf 94905178124558541550600218) (lf 10201022516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 900825490133680172) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 950362886608748582) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 113260637044794) (lf 9002857882564526833714) (lf 1368227)) (node (lf 5302198343) (lf 783718704742776872) (lf 5302198343) (lf 5302198343)) (node (lf 132506789388489) (lf 9372080992216517935150) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326251) (lf 140753864646772) (lf 3326251) (lf 3326251))) (node (node (lf 1053937981860438178) (lf 112160387760204) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14832738501) (lf 12886196344) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735787) (lf 7822338321638029361206) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244397) (lf 8707709957593427836942) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 846758097833033748) (lf 1597575)) (node (lf 12684992677) (lf 819747500822282280) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 1135023664934125652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 138551351017530) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7379454317793297612932) (lf 107214598815798) (lf 8707800041680603316260) (lf 7379454317793297612932)) (node (lf 33538661720085) (lf 92369581178920) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728663) (lf 8855392010868080934952) (lf 1728663) (lf 1728663)) (node (lf 1144050111280365750) (lf 1144030862041350228) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5704687637) (lf 107214061633582) (lf 1153024870108856362) (lf 5704687637)) (node (lf 69823216705583) (lf 12886147130) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852597349) (lf 9372080991117006307372) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099734106334) (lf 140751649718314) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 131954281570416) (lf 1153029269363392572) (lf 96218610196615)) (node (lf 114912455614661) (lf 1144008873956327468) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 113262583201844) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 747672308155727880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 10939924532) (lf 1153052356423565332) (lf 11074084997)) (node (lf 34637770743847) (lf 105564794388526) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178595533) (lf 8855211866882985787432) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363561) (lf 138546787582010) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13758734481) (lf 138551552622716) (lf 801731996492890150) (lf 13758734481)) (node (lf 12282388647) (lf 783718704340123688) (lf 12282388647) (lf 12282388647)) (node (lf 14564270233) (lf 9371729710346070769708) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 1098994317085540366) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 116561319460916) (lf 882808885621522480) (lf 10671546503)) (node (lf 1144019320927797406) (lf 139650862874750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16443547813) (lf 8855256906177794457646) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 1099000916571226162) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 1135019267223158860) (lf 9002947961154144174142) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 131951999451188) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 113257751363636) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375445) (lf 140746615554056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 10940039320) (lf 7674611236765148987428) (lf 10134610055)) (node (lf 131403384938639) (lf 954863186225037366) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 918826688061014056) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1144027567935701070) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365063) (lf 927833893154439208) (lf 7231970444888118886438) (lf 87420906365063)) (node (lf 12886393000) (lf 95667712589870) (lf 12886393000) (lf 12886393000)) (node (lf 2056347) (lf 819749698234925100) (lf 2056347) (lf 2056347)) (node (lf 141304224719069) (lf 1004406082002976804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 499733) (lf 954870335600754742) (lf 1071984262045827120) (lf 499733)) (node (lf 125907840344261) (lf 1144027565251346510) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1135012670891589678) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 1044951125180874820) (lf 3227941) (lf 3227941))) (node (node (lf 128104447385737) (lf 138551552344184) (lf 1153051262549065832) (lf 128104447385737)) (node (lf 59928820162629) (lf 112160789856314) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 1135007169977466934) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3514795) (lf 738668407435853838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499207) (lf 116559172534356) (lf 8707664933691781955620) (lf 110510650499207)) (node (lf 1369155862660481064) (lf 131954281414768) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 729171) (lf 1080956277062320168) (lf 729171) (lf 729171)) (node (lf 139104664461525) (lf 9298113886230101524552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7600842271574581174406) (lf 105564660326444) (lf 1044928579018031146) (lf 7600842271574581174406)) (node (lf 68723570860085) (lf 113259898847284) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 1080969475228827692) (lf 1925349) (lf 1925349)) (node (lf 69826975227967) (lf 140748629106726) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29140078370853) (lf 131952334995514) (lf 9002866889763781591090) (lf 29140078370853)) (node (lf 5302181895) (lf 105564391850024) (lf 5302181895) (lf 5302181895)) (node (lf 1080992019110461640) (lf 954863182198259764) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211569) (lf 6936615357632695353352) (lf 3211569) (lf 3211569))) (node (node (lf 1417261) (lf 10201727096) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 954873082769211464) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 927841586850152502) (lf 132507192058063) (lf 132507192058063)) (node (lf 3342703) (lf 6272631656766815633428) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8707601874500905631764) (lf 90117)) (node (lf 59926403964965) (lf 10604380212) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920481182758551566) (lf 954875281792467020) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203773485263) (lf 1080963974181027894) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 92918464454789) (lf 138551552573564) (lf 7674692301558441803812) (lf 92918464454789)) (node (lf 100067571941522) (lf 1080973871396290632) (lf 100067571941522) (lf 100067571941522)) (node (lf 974919) (lf 927847087629516840) (lf 974919) (lf 974919)) (node (lf 1135041812513980628) (lf 9298113888429124780108) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14026940553) (lf 1135001675037114412) (lf 7010564482205951082538) (lf 14026940553)) (node (lf 68723570810925) (lf 139648178307124) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 900814491527741484) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529086) (lf 846770194004541482) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 774711505958748292) (lf 138551552344122) (lf 1153051258925187122) (lf 774711505958748292)) (node (lf 13893165191) (lf 1080956280149770280) (lf 13893165191) (lf 13893165191)) (node (lf 1080992018976014504) (lf 12885377076) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3506485) (lf 6125057697579801018376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3359103) (lf 7010564470111323176980) (lf 1597587)) (node (lf 1433647) (lf 1134999474738790440) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 138549069316216) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 954875276826345530) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 12886196291) (lf 1153049058962374692) (lf 1663115)) (node (lf 11363716799950764785684) (lf 10604445754) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2023575) (lf 9298239969427482083368) (lf 2023575) (lf 2023575)) (node (lf 1693419988264484952) (lf 1004393985495842824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 116558434312338) (lf 100066497314868) (lf 8707800044979138199594) (lf 116558434312338)) (node (lf 106115691307167) (lf 131951596798010) (lf 106115691307167) (lf 106115691307167)) (node (lf 7852564549) (lf 918829986595897390) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002353) (lf 122608297689136) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059360903) (lf 13087801464) (lf 1153035866433257532) (lf 100617059360903)) (node (lf 128107132035269) (lf 954858789118050350) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 139650862661684) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342661) (lf 8781397851398063046664) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 13087408186) (lf 6936723459416915230756) (lf 11074183301)) (node (lf 61026049810447) (lf 12886081588) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178579145) (lf 6715398561528040243240) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 1080973874617516104) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 112161729937546) (lf 878297596123529256) (lf 1062940778772693030) (lf 112161729937546)) (node (lf 12282290327) (lf 783720903363379244) (lf 12282290327) (lf 12282290327)) (node (lf 1810643) (lf 918828887084269612) (lf 1810643) (lf 1810643)) (node (lf 1711436586065756220) (lf 116008409235476) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10268876937) (lf 138549404860468) (lf 1098981670956531760) (lf 10268876937)) (node (lf 565315) (lf 1144024266716463176) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 918829986595946542) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 1062965523153518652) (lf 3162383) (lf 3162383))) (node (node (lf 57727649128485) (lf 113262784872526) (lf 1153035866970128452) (lf 57727649128485)) (node (lf 7181279307) (lf 105565331374134) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 1144030862041055284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490135) (lf 8560136001704948105224) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 107214061895726) (lf 801730896981262372) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 12886081594) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308436063486623812) (lf 1144006672784982056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528306159701) (lf 131954281218160) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113811198713999) (lf 92369916461096) (lf 9002857875967457067046) (lf 113811198713999)) (node (lf 34638710399019) (lf 927837190951125038) (lf 34638710399019) (lf 34638710399019)) (node (lf 138553297895628) (lf 918828887084318764) (lf 138553297895628) (lf 138553297895628)) (node (lf 139104664527069) (lf 1098994318561935396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552459918) (lf 1135007172595253302) (lf 1099009158747635760) (lf 999903581552459918)) (node (lf 117111747289221) (lf 131951596863600) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 8855392014166615818286) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 1062977070374420584) (lf 3227943) (lf 3227943))) (node (node (lf 32438747488267) (lf 94568201715756) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027432139) (lf 138549069316154) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 954868686333313078) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178857) (lf 6567806580245934718990) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 765693303735009300) (lf 1138821)) (node (lf 59927477755949) (lf 116558836924500) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858267791) (lf 1144026466142371916) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452463) (lf 9372080996614564446262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 92919001391241) (lf 94568940027948) (lf 9002857874867945439268) (lf 92919001391241)) (node (lf 1089971177395601554) (lf 1135023663994601556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777875) (lf 8855337967672552390696) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 9298113889528636407886) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 7010609518202224869418) (lf 12013707411)) (node (lf 12886450348) (lf 918834389742878774) (lf 12886450348) (lf 12886450348)) (node (lf 1925315) (lf 8855392013067104190508) (lf 1925315) (lf 1925315)) (node (lf 141304358953199) (lf 950367284923760682) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1026915284114751620) (lf 109964250579016) (lf 8781505966376422457404) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 94568603615276) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 116553870164020) (lf 7449960491) (lf 7449960491)) (node (lf 3424567) (lf 6936714436824497684488) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 9002857866071852417044) (lf 2483101701)) (node (lf 61026184060971) (lf 94567664140332) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434569) (lf 774711498374479912) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 113257751363642) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 113262785183822) (lf 1153055656032239652) (lf 11476885643)) (node (lf 34638307680279) (lf 113260302106702) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 9372080988917983051816) (lf 5973385289) (lf 5973385289)) (node (lf 8389615731) (lf 1044957718224109576) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 12886237236) (lf 1153055656434892842) (lf 1237015)) (node (lf 140200551833775) (lf 109964048924744) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443580645) (lf 95665565106222) (lf 16443580645) (lf 16443580645)) (node (lf 141304291885296) (lf 129757338239024) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8486322024707362447522) (lf 1080973874818842696) (lf 1153049060572987452) (lf 8486322024707362447522)) (node (lf 128107668971721) (lf 100066161770548) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930605) (lf 1135017065582231604) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457357) (lf 7010528434717234380808) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006706695) (lf 131954482741360) (lf 8781397866791225835556) (lf 1006706695)) (node (lf 96218744414351) (lf 116557896908852) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823360118984) (lf 8855220874082240544808) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011731837136) (lf 954875284074168396) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1215997189164187654) (lf 878301994170105896) (lf 7010564480006927826982) (lf 1215997189164187654)) (node (lf 135802505322675) (lf 105564660236332) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056415) (lf 94566053478444) (lf 2056415) (lf 2056415)) (node (lf 141304224768245) (lf 950352990869733412) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1269787) (lf 107214597996598) (lf 140750239547440) (lf 1269787)) (node (lf 1613893) (lf 112160387563596) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1144009971319914542) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 140751649865788) (lf 3391773) (lf 3391773))) (node (node (lf 92919941079177) (lf 1080980471888609364) (lf 8781695128555888640080) (lf 92919941079177)) (node (lf 15772262603) (lf 954863187164561462) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 139646433427508) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539291) (lf 1153024867827154952) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989884648439812) (lf 107214598766646) (lf 1044925280483147812) (lf 1188989884648439812)) (node (lf 62125695688745) (lf 9664659514) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704738771093) (lf 9297978760649094119464) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867109) (lf 139650862661752) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 113810124955783) (lf 1144021519011135528) (lf 8781695105466144456742) (lf 113810124955783)) (node (lf 94902964506261946789871642) (lf 1135002773810544686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 729169) (lf 94566053527596) (lf 729169) (lf 729169)) (node (lf 9445872513900345131228) (lf 950352991003951142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 109962102112314) (lf 7674692309255023198258) (lf 319523)) (node (lf 8412670170696942895236) (lf 139648178307192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 1080959576134516782) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195179) (lf 140753327874156) (lf 3195179) (lf 3195179))) (node (node (lf 90068884478223274941366282) (lf 10201727034) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432133) (lf 113262583857230) (lf 14027432133) (lf 14027432133)) (node (lf 69826438094895) (lf 1144019870683217974) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342697) (lf 140747018207246) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8707628896098669903892) (lf 1138823)) (node (lf 130303739125925) (lf 139648581107838) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 1135020366399242318) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 116561118134330) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6198790635083801870468) (lf 10603749428) (lf 8781505953182282924068) (lf 6198790635083801870468)) (node (lf 29140480991253) (lf 138548129792120) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 8855364989270316662824) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 9298239993616737894484) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 107215270035502) (lf 8707709972986590625834) (lf 7748434236364146507923)) (node (lf 1564735) (lf 100065759658038) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 9372026947921477763116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889919) (lf 1071972721200316458) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 88859811084653856798556166) (lf 113262785462350) (lf 8560172059089269456956) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877828) (lf 954857689606422572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 139646432919604) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 9002749773083725561864) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 13087522960) (lf 1153035863748902932) (lf 4630814725)) (node (lf 34637904994319) (lf 95667175718958) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965261) (lf 7379472340983537303592) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 1144030862041055290) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13758734475) (lf 10940039288) (lf 7010528451209908797478) (lf 13758734475)) (node (lf 11437512780695877238806) (lf 138549069545596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901705) (lf 864786797509853228) (lf 8120901705) (lf 8120901705)) (node (lf 16980599027) (lf 122605076348942) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 113262784528436) (lf 1098976173398310960) (lf 12282175639)) (node (lf 1144019871287656622) (lf 131954281480304) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676933) (lf 864791195690647598) (lf 15906676933) (lf 15906676933)) (node (lf 3252619) (lf 17181696048) (lf 3252619) (lf 3252619))) (node (node (lf 1384489) (lf 1080976073842098252) (lf 1153052359107919932) (lf 1384489)) (node (lf 8560262142083443769540) (lf 112160789856308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630630988) (lf 1135019264605519924) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440975) (lf 1044909887320358920) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10134560903) (lf 138551552508028) (lf 6567806592340562624548) (lf 10134560903)) (node (lf 131403384971407) (lf 139647641436212) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080978823225868432) (lf 92362869473320) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16846332147) (lf 954876383585796174) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365067) (lf 107215269986344) (lf 9002812839971183280166) (lf 87420906365067)) (node (lf 12953510041) (lf 94568201519148) (lf 12953510041) (lf 12953510041)) (node (lf 1728667) (lf 864791195556429868) (lf 1728667) (lf 1728667)) (node (lf 139105067245757) (lf 950357388916310052) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10671579283) (lf 927841589735833654) (lf 1071971067906097200) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 1080977170468044878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 954868685796442158) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 1071979319612260414) (lf 3522845) (lf 3522845))) (node (node (lf 128104447402121) (lf 131954482544752) (lf 1153052360450097232) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 1144014371514466358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127393965) (lf 954863182198292534) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440993) (lf 1153049057083326472) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989886728839172) (lf 109964250251336) (lf 140748494602276) (lf 1188989886728839172)) (node (lf 11216124826914795126824) (lf 112163072114764) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002018649834406036) (lf 918826688061063208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528305913909) (lf 8855365006862502707272) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600770206283894702214) (lf 878301994438541356) (lf 846770192460939306) (lf 7600770206283894702214)) (node (lf 1548349) (lf 12886147124) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 918839888643194924) (lf 876647) (lf 876647)) (node (lf 9335178535360133824700) (lf 1044957720237375526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 113262784528442) (lf 1153024870645727282) (lf 1400995)) (node (lf 6912811079) (lf 92369580359720) (lf 6912811079) (lf 6912811079)) (node (lf 132506789388457) (lf 100059450884148) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 140753864745076) (lf 3375405) (lf 3375405))) (node (node (lf 8633859947400709554314) (lf 113259899387982) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906480325) (lf 138551351296124) (lf 15906480325) (lf 15906480325)) (node (lf 132507192090831) (lf 918834387595395126) (lf 132507192090831) (lf 132507192090831)) (node (lf 3342701) (lf 8781496933888400261134) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1062930883168043028) (lf 1204363)) (node (lf 130304812884133) (lf 92368640884776) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 1144030864188883028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 139650862661690) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 10940039226) (lf 1153035864822644772) (lf 2885804043)) (node (lf 64325524299813) (lf 94568604434476) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827015) (lf 954855488033030184) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 9372081013107238862932) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108257235091) (lf 1135002774548742190) (lf 8707718980185845383210) (lf 117108257235091)) (node (lf 69823216672815) (lf 109961363914810) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258181) (lf 819750793317351470) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099733975230) (lf 140752455024682) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005338443943) (lf 131954281152579) (lf 8560226102284798001212) (lf 127005338443943)) (node (lf 128106595147973) (lf 95668115243054) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 116561118134324) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 6936723444023752441864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 13087408180) (lf 1153055654958497812) (lf 13221568645)) (node (lf 25841409253391) (lf 95667176276014) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858316945) (lf 774711502937882664) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 139646433427514) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13758734469) (lf 139651064250494) (lf 846767993437683750) (lf 13758734469)) (node (lf 12282388631) (lf 92369177755688) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 819749693805723692) (lf 1007691) (lf 1007691)) (node (lf 1144052860663513322) (lf 140752454795278) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 12282224791) (lf 131952334995508) (lf 936852081955274800) (lf 12282224791)) (node (lf 12953575613) (lf 954873082366558280) (lf 12953575613) (lf 12953575613)) (node (lf 15369543845) (lf 819750797746552878) (lf 15369543845) (lf 15369543845)) (node (lf 3211529) (lf 140749434413106) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663433) (lf 1135019269370642508) (lf 1153049060707205182) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 10604183604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873101) (lf 1135020364117164084) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391829) (lf 6936777487219280986120) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 13087522968) (lf 8560054952304818077732) (lf 11208351879)) (node (lf 131404458745999) (lf 1080963975791640630) (lf 131404458745999) (lf 131404458745999)) (node (lf 1990867) (lf 954855485616848936) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 1080980471687282772) (lf 16846315699) (lf 16846315699))) (node (node (lf 96216999387271) (lf 927848736896958504) (lf 7674692302657953431590) (lf 96216999387271)) (node (lf 12886392984) (lf 819750799894036526) (lf 12886392984) (lf 12886392984)) (node (lf 9224371956932425629850) (lf 9297978762848117375020) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719037) (lf 1004407181514620964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 156134677889044) (lf 1080963977066709046) (lf 140753058463792) (lf 156134677889044)) (node (lf 112713432342661) (lf 1080980469002928212) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 900815591039369262) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 1062965523690389572) (lf 3309861) (lf 3309861))) (node (node (lf 15637749897) (lf 139651063988344) (lf 1153052362060709992) (lf 15637749897)) (node (lf 12249124497688531386436) (lf 113260301500474) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9298240007368015970476) (lf 1144014369366425654) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195235) (lf 6936714440123032567822) (lf 3195235) (lf 3195235)))) (node (node (node (lf 92919001325703) (lf 116561320018004) (lf 9002812838871671652388) (lf 92919001325703)) (node (lf 1466419) (lf 12886081656) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 92367030272040) (lf 729159) (lf 729159)) (node (lf 1135041812513980628) (lf 1135017065582624840) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7600842271574514024582) (lf 107215270019116) (lf 1062942977795948586) (lf 7600842271574514024582)) (node (lf 4094124077) (lf 116558433779764) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 105564659974188) (lf 1990885) (lf 1990885)) (node (lf 1720444884832141422) (lf 140752454991910) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88255274378863047984037892) (lf 131954482479162) (lf 1153025970157371442) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 900812295054622760) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110461608) (lf 1080963973643681844) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244337) (lf 7010402333927667777544) (lf 3244337) (lf 3244337))) (node (node (lf 26941055131685) (lf 138548666826876) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806795) (lf 1080973872335814728) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192058031) (lf 8855392018564662329398) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375473) (lf 738671705970737172) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 9002749779680795328532) (lf 90119)) (node (lf 59927477723179) (lf 100066162507830) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920481182758518798) (lf 1080976071359070284) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203773485231) (lf 9298239977124063477814) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110510650499205) (lf 139648916717694) (lf 8560136017098110894116) (lf 110510650499205)) (node (lf 133053122240674) (lf 1080976070419546188) (lf 133053122240674) (lf 133053122240674)) (node (lf 581655) (lf 1080969474960392232) (lf 581655) (lf 581655)) (node (lf 138554908639444) (lf 9371900864724097204300) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 114358941237384) (lf 1135014320024813612) (lf 8707664936990316838954) (lf 114358941237384)) (node (lf 8389107765) (lf 100065759150134) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 9298059827641410191404) (lf 1892547) (lf 1892547)) (node (lf 141304358985975) (lf 950362886877184042) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1026915284316102818) (lf 139648916504634) (lf 1153052358436831282) (lf 1026915284316102818)) (node (lf 15503777927) (lf 92369580916776) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 109955995090996) (lf 1925227) (lf 1925227)) (node (lf 3522869) (lf 6272631650169745866760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 9002812830075578630164) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 1144006673993547816) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 139648580960376) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913457) (lf 1080976068271767610) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403045515) (lf 13087801502) (lf 9003074047650059616292) (lf 10403045515)) (node (lf 11363716799950764670996) (lf 12886196376) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002143725928598) (lf 9372026945722454507560) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693419988130267224) (lf 950352988990685192) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 954846693886673028) (lf 107214597963828) (lf 8781695107665167712298) (lf 954846693886673028)) (node (lf 140200686117039) (lf 10201530426) (lf 140200686117039) (lf 140200686117039)) (node (lf 7852564517) (lf 927837185984856110) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002305) (lf 116011630624816) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005875364007) (lf 138551552901244) (lf 8707908141265799938108) (lf 127005875364007)) (node (lf 114912455598217) (lf 95668115800110) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 954873077803057204) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408201) (lf 1153012773199069192) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 12886237328) (lf 7010510435711887654948) (lf 13221666949)) (node (lf 61026049777679) (lf 109960827043892) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724066449) (lf 783718698031890472) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419314385) (lf 109964048662600) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 112161729888388) (lf 92369915904040) (lf 1071947978161651750) (lf 112161729888388)) (node (lf 16577388711) (lf 94568200962092) (lf 16577388711) (lf 16577388711)) (node (lf 1810635) (lf 927836086473228332) (lf 1810635) (lf 1810635)) (node (lf 1711436586065690684) (lf 1044951121959649300) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563877013) (lf 138551552344116) (lf 140750105313328) (lf 14563877013)) (node (lf 1614019) (lf 927853683625541708) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 954858784151781422) (lf 7449927719) (lf 7449927719)) (node (lf 3244303) (lf 1062972120223285308) (lf 3244303) (lf 3244303))) (node (node (lf 57727112224777) (lf 1135020366734786638) (lf 1153049061109858372) (lf 57727112224777)) (node (lf 5167996939) (lf 900819991636017206) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823949) (lf 131949449314356) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359067) (lf 8707709954294892953608) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 10939990068) (lf 846766893926055972) (lf 1122313)) (node (lf 1071961176664227982) (lf 113259361976378) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544182333624451366932) (lf 819747495050919976) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 66528306159669) (lf 1135039060378615920) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 96217938911371) (lf 107213658980392) (lf 1153024869840420902) (lf 96217938911371)) (node (lf 33539064487979) (lf 954858788715397166) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 927836086473277484) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 1099000915631702052) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552427150) (lf 1135014320695902262) (lf 140753461166128) (lf 999903581552427150)) (node (lf 8412670172896167502018) (lf 1135039057694261360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 954858786567913518) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 1099005866588143720) (lf 3309863) (lf 3309863))) (node (node (lf 58827831894059) (lf 95667713343534) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758980293) (lf 139648580960314) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574767) (lf 1080969475899916342) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211625) (lf 6936741461720796839950) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 6567806583544469602324) (lf 1204357)) (node (lf 59927477723173) (lf 131951999713392) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 954876381304094798) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 109964048269370) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 110511187435657) (lf 107214061944878) (lf 1153024869706203172) (lf 110511187435657)) (node (lf 33538661834789) (lf 1144030863249358932) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827033) (lf 9298059825442386935848) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 9371900865823608832078) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 95668450836526) (lf 7231970447087142141994) (lf 10403111059)) (node (lf 16913006781) (lf 927841588997636150) (lf 16913006781) (lf 16913006781)) (node (lf 1925283) (lf 954857687056285740) (lf 1925283) (lf 1925283)) (node (lf 141304358953151) (lf 950373881993625642) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 112163072270412) (lf 9002866895261339729980) (lf 1368103)) (node (lf 44535120437257) (lf 819749700785061932) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 131948912001076) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 8560027915313891016712) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 1153024868632461332) (lf 4630585349)) (node (lf 34637904994343) (lf 105564660170796) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965263) (lf 6715389554328785485864) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 1080980466318344250) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624500363) (lf 116559172583508) (lf 765703199339659302) (lf 13624500363)) (node (lf 11437260579116744491030) (lf 116558836990036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901717) (lf 783720896652492844) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 140752454746120) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 13087801396) (lf 846774590507466800) (lf 10268893331)) (node (lf 140200551833759) (lf 112163072180300) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241477) (lf 1135002771930906670) (lf 15638241477) (lf 15638241477)) (node (lf 141304291885248) (lf 130856849883184) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 8486285992611741450374) (lf 109964249989192) (lf 8781713131959281877052) (lf 8486285992611741450374)) (node (lf 119311039013001) (lf 10603675700) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722466349) (lf 954875276826345524) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490125) (lf 8781415865796572561416) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617319431) (lf 10939924600) (lf 9002758795676143108132) (lf 2617319431)) (node (lf 131403384971431) (lf 131951059927092) (lf 131403384971431) (lf 131403384971431)) (node (lf 941365585509941392) (lf 783718702192640040) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153054011731804368) (lf 1080976073640771660) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9961593105863866925062) (lf 92369915953192) (lf 7674647266661679644710) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 927836091439497260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 1135001672419278892) (lf 1826971) (lf 1826971)) (node (lf 141304224768237) (lf 1004396186398179364) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 221203) (lf 105565331415094) (lf 140750642249776) (lf 221203)) (node (lf 46734412161093) (lf 1135019266484961356) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 900825490267897902) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 140752455172156) (lf 3440925) (lf 3440925))) (node (node (lf 128104447402149) (lf 116561319755860) (lf 1153049061915164752) (lf 128104447402149)) (node (lf 13758980235) (lf 1080963976731164726) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 1144052852273938484) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 8781505937789120135176) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 10939990074) (lf 1062939679261065252) (lf 9740205152082650513412)) (node (lf 62125695672361) (lf 138548129792058) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704470204565) (lf 9371765736944066543656) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 7600977402648716738632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198697607) (lf 94568939159596) (lf 1153049059096592422) (lf 113811198697607)) (node (lf 94905178124558541550665770) (lf 1144009973065302062) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 23623041104) (lf 1135001672419328044) (lf 23623041104) (lf 23623041104)) (node (lf 9445872513900345131196) (lf 1004396186532397094) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 352291) (lf 109964249595962) (lf 8707709977384637136946) (lf 352291)) (node (lf 8412670172895966150788) (lf 1144052854018785404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 1135002771931463726) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244331) (lf 140753462091886) (lf 3244331) (lf 3244331))) (node (node (lf 129204361732267) (lf 12886147216) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832771277) (lf 116561118740564) (lf 14832771277) (lf 14832771277)) (node (lf 110621361578709332567834670) (lf 8855337975369133785142) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3178861) (lf 6936777490517815869454) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1153014973027663892) (lf 1204359)) (node (lf 12684992683) (lf 774711504548495400) (lf 12684992683) (lf 12684992683)) (node (lf 131405532684431) (lf 1080980469405581396) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762365821102) (lf 131954281152570) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7379382255801213173892) (lf 13087522868) (lf 1153025969217847332) (lf 7379382255801213173892)) (node (lf 64324987412517) (lf 139647641436280) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 927833890268758056) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 9372026969911710318676) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 1080971124630487086) (lf 8781496949281563050026) (lf 1220629)) (node (lf 34638576148527) (lf 1135007171857055798) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1135001672419835948) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 1071979318270083114) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88859811120682653817520134) (lf 116561118781524) (lf 8707746011679214305340) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 94568604172332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 109964048269364) (lf 16846282987) (lf 16846282987)) (node (lf 3506491) (lf 1153011673687425032) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122437) (lf 107213659177000) (lf 1153049057888632852) (lf 1122437)) (node (lf 61027123601455) (lf 819750799357165614) (lf 61027123601455) (lf 61027123601455)) (node (lf 7583965257) (lf 7600833269868454576168) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363565) (lf 131949449314362) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11611021445) (lf 13087522936) (lf 8560054953404329705510) (lf 11611021445)) (node (lf 11437512784544503480342) (lf 139648581173374) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 783720901215895596) (lf 14564368585) (lf 14564368585)) (node (lf 16980599019) (lf 950363984509779982) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546515) (lf 116553870114851) (lf 140749434142768) (lf 10671546515)) (node (lf 1144019871287656606) (lf 12886147192) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 7527091332868290822190) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 950362887414054962) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 112161125761100) (lf 1153055657642852412) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 113260301500468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824881924623630630956) (lf 954876376337989684) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457359) (lf 1062924286098276360) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 139648916652158) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 105015105872015) (lf 100065222279222) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 105564390981672) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 1080977173152399438) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387275) (lf 900827139132686376) (lf 1153019372282200102) (lf 96216999387275)) (node (lf 12282306713) (lf 1135001674298916908) (lf 12282306713) (lf 12282306713)) (node (lf 2056395) (lf 7822239236948668891180) (lf 2056395) (lf 2056395)) (node (lf 139105067180221) (lf 1004400584444756004) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579275) (lf 927848737836482614) (lf 140751447654448) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 113259899191374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1080969475363045422) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 140751649882174) (lf 3178789) (lf 3178789))) (node (node (lf 11342749833) (lf 1135039060579942512) (lf 1153055658985029712) (lf 11342749833)) (node (lf 1679437) (lf 12886196282) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 1080963973643714614) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473761) (lf 1153052355618258952) (lf 3473761) (lf 3473761)))) (node (node (node (lf 84122371432583) (lf 112163273506892) (lf 6936777502612443775012) (lf 84122371432583)) (node (lf 1369155862660497452) (lf 113262583742542) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9002984002601856041108) (lf 927833887450021928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 8855392028460266979400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 94568939208748) (lf 855777391849898026) (lf 7600842263877932630150)) (node (lf 33539064504365) (lf 109961363914804) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 927847087897952300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 1062965521677123622) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1466531) (lf 116559171977274) (lf 7674701316454277955634) (lf 1466531)) (node (lf 4899528711) (lf 819747501761806376) (lf 4899528711) (lf 4899528711)) (node (lf 128108474212521) (lf 105565330522164) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506477) (lf 6272532570977943535624) (lf 3506477) (lf 3506477))) (node (node (lf 1053936882281627786) (lf 116558434271316) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906611405) (lf 139650862923902) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090799) (lf 7822347328837284118582) (lf 132507192090799) (lf 132507192090799)) (node (lf 3162479) (lf 1153024868229808142) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1098959680723877908) (lf 1335435)) (node (lf 15906218149) (lf 105564391735336) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 131951999516784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 927851479636181050) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171595) (lf 13087522874) (lf 8707908128071660404772) (lf 1171595)) (node (lf 64325524299797) (lf 95668116062254) (lf 64325524299797) (lf 64325524299797)) (node (lf 1826967) (lf 9298113868637915480104) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583272) (lf 1135039055815180400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235077) (lf 1135014320159031342) (lf 8781505956480817807402) (lf 117108257235077)) (node (lf 106115691372719) (lf 112160387203130) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047258149) (lf 95661404356654) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099197104318) (lf 116011093688368) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100616656707719) (lf 131954483134576) (lf 8707800054874742849596) (lf 100616656707719)) (node (lf 110514274869385) (lf 819750800296689710) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 131954281152564) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 7010510420318724866056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 100066498052150) (lf 6272640672762163413028) (lf 1220741)) (node (lf 61026049810471) (lf 1144009972528431150) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595529) (lf 9297933724652820332584) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 918844288031883336) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 94567664795780) (lf 774711505823563816) (lf 855775192826642470) (lf 94567664795780)) (node (lf 16577388723) (lf 954855490180513832) (lf 16577388723) (lf 16577388723)) (node (lf 1007643) (lf 94561892728876) (lf 1007643) (lf 1007643)) (node (lf 2072701) (lf 950349691261059092) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 131954482479156) (lf 1044938474622779440) (lf 12282159239)) (node (lf 17248559295) (lf 1080973871933161544) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 9297978763947629002798) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227913) (lf 855787288863948860) (lf 3227913) (lf 3227913))) (node (node (lf 57727649128487) (lf 1144026468625399884) (lf 1153051259730493502) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 138549069316148) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057873069) (lf 1080980466318344244) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424597) (lf 1153019370268934152) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 94568939978796) (lf 8707628904894762926116) (lf 13355835527)) (node (lf 855780147877691534) (lf 100065222787126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 1080956277062271016) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 116561118429268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113809185431687) (lf 1080956280485314600) (lf 8560136018197622521894) (lf 113809185431687)) (node (lf 12215189656) (lf 95667712639022) (lf 12215189656) (lf 12215189656)) (node (lf 14832804045) (lf 9371765739143089799212) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653533) (lf 1044957720103157796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105014032031887) (lf 1080971125167358006) (lf 1071986461069115440) (lf 105014032031887)) (node (lf 125908377215173) (lf 116558434074708) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 918829989548884014) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 140752455237700) (lf 3326245) (lf 3326245))) (node (node (lf 1044928033423917192) (lf 1144052856904466556) (lf 1153055660595642472) (lf 1044928033423917192)) (node (lf 1495239061920104516) (lf 116558836432954) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9298226494919463764140) (lf 900825490804768822) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3228003) (lf 1153011674090078222) (lf 3228003) (lf 3228003)))) (node (node (node (lf 110511187370119) (lf 131954482806896) (lf 1153019372147982372) (lf 110511187370119)) (node (lf 32439284441139) (lf 138551351181436) (lf 32439284441139) (lf 32439284441139)) (node (lf 974937) (lf 1134999473396072488) (lf 974937) (lf 974937)) (node (lf 138554908754148) (lf 9372081006510169096264) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956873) (lf 918841537910636588) (lf 1098971775351783466) (lf 9731956873)) (node (lf 68723570860077) (lf 131951596798004) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 1135012670757371948) (lf 1876163) (lf 1876163)) (node (lf 1720444884832141374) (lf 116009885630506) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88255274414894044026257412) (lf 10939727930) (lf 1153029268692303922) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 918826693564137512) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 100063611633716) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309873) (lf 6051198663690790535176) (lf 3309873) (lf 3309873))) (node (node (lf 33538393350187) (lf 139648178454654) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028331806735) (lf 109961766961224) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 954863184614424630) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457393) (lf 6567779561946705330196) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 1153011674492731412) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 10604380218) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920480632667160590) (lf 112160790216780) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131407411798191) (lf 9372026953419035902006) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 110511187370117) (lf 139651064201342) (lf 8707709969688055742500) (lf 110511187370117)) (node (lf 1089971177395601554) (lf 1135020365459718222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 105564391538728) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 8855392031758801862734) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 95668450787374) (lf 9002812842170206535722) (lf 10134659219)) (node (lf 8389107757) (lf 105565331324982) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 9371846803936382615596) (lf 1892515) (lf 1892515)) (node (lf 141304358985967) (lf 1004406082405629994) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8412490009117514285188) (lf 139651063988282) (lf 1153055656971763762) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 1134999475678314536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 112155286782004) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 738665108900970504) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1153019371074240532) (lf 1089541)) (node (lf 34637904994347) (lf 94567664091180) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434573) (lf 1144052854421438588) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 954876376337989690) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476787339) (lf 109964250300488) (lf 1153051257985663012) (lf 11476787339)) (node (lf 1499191) (lf 109961767223368) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1134999473396580392) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 122604673695752) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 10939220020) (lf 9003074050948594499626) (lf 116558232961156)) (node (lf 140200686117023) (lf 138548666662970) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778560549) (lf 954858784151732270) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904001) (lf 127558314950704) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127005338427527) (lf 139650862964862) (lf 8781695117560772362300) (lf 127005338427527)) (node (lf 128107668906181) (lf 1135002774213197870) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722662989) (lf 1080973869248479284) (lf 62129722662989) (lf 62129722662989)) (node (lf 3424585) (lf 765686706665242632) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 13087801488) (lf 7674593222366639472676) (lf 13221798021)) (node (lf 61027123585039) (lf 112159850332212) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178579089) (lf 864786797241417768) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731837160) (lf 1144024269400817736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112161729937540) (lf 107213658423336) (lf 140748628820006) (lf 112161729937540)) (node (lf 105015642841255) (lf 819749700382408748) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 954857684640104492) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 1062965520469164052) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877001) (lf 139648916504628) (lf 1062953972912341040) (lf 14563877001)) (node (lf 1630403) (lf 954875281389813836) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 95665565155374) (lf 16040927463) (lf 16040927463)) (node (lf 3293455) (lf 1099000917242314812) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128457) (lf 1135020368882270286) (lf 1153052359644790852) (lf 57727649128457)) (node (lf 7181295691) (lf 918834390145531958) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823917) (lf 1135039055815114804) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391835) (lf 8781496930589865377800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134925950981) (lf 13087473716) (lf 855774093315014692) (lf 40134925950981)) (node (lf 26941189365801) (lf 116557896908858) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308436063486623764) (lf 7822239234749645635624) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 68727329415221) (lf 1144046259633373296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 113810124955787) (lf 1134999476013858856) (lf 8560145025396877279270) (lf 113810124955787)) (node (lf 34638576115755) (lf 1080959578282000430) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 954857684640153644) (lf 2089183) (lf 2089183)) (node (lf 139104664395965) (lf 140751649669156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 12886237242) (lf 140753863868464) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 1144046256949018736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487820840) (lf 9298113871936450363438) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 140753059438696) (lf 3326247) (lf 3326247))) (node (node (lf 90067113590792198824411146) (lf 10201727028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480331) (lf 109964048973896) (lf 15906480331) (lf 15906480331)) (node (lf 62129856700463) (lf 105565331062838) (lf 62129856700463) (lf 62129856700463)) (node (lf 3228009) (lf 1153014972625010702) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 6936741465019331723284) (lf 1335429)) (node (lf 11068532865974057410602) (lf 10604380280) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 131405532717255) (lf 1080977170870698062) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017742) (lf 112163071557690) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 110512261177481) (lf 10603626531) (lf 7674701308757696561188) (lf 110512261177481)) (node (lf 33538661834773) (lf 1135039057157390448) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777863) (lf 8855355982071061905448) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 1135020364117508174) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013723795) (lf 107214061125678) (lf 7674692304856976687146) (lf 12013723795)) (node (lf 138551351550124) (lf 954863186761908278) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990851) (lf 9298113870836938735660) (lf 1990851) (lf 1990851)) (node (lf 141304358887615) (lf 1044951123436044330) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724216359) (lf 112163273834572) (lf 1153025970828460092) (lf 30239724216359)) (node (lf 57729259970569) (lf 94568603664428) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 8053538868) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 8707601867903835865096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 10939990160) (lf 1153025968144105492) (lf 2483200005)) (node (lf 26941189316623) (lf 1135001673762045996) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 774711498777133096) (lf 5436448841) (lf 5436448841)) (node (lf 62129454063665) (lf 116556286296122) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611021451) (lf 116561320067156) (lf 6567806593440074252326) (lf 11611021451)) (node (lf 11437512784544503578662) (lf 131951999778928) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729161) (lf 6715398563727063498796) (lf 729161) (lf 729161)) (node (lf 8523833403) (lf 950352989393338382) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671562903) (lf 112161125400628) (lf 855781789896425520) (lf 10671562903)) (node (lf 140200551768223) (lf 113262583808078) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241445) (lf 1144009971319865390) (lf 15638241445) (lf 15638241445)) (node (lf 141304291786944) (lf 134154579509296) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 8486322021408760414342) (lf 1135017070347386952) (lf 9003074060844199149628) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 12886196276) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429645) (lf 1080976068271767604) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539277) (lf 846751500763267080) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617368583) (lf 13087408248) (lf 1153012775078117412) (lf 2617368583)) (node (lf 105015105904783) (lf 9664659508) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823360118928) (lf 9371729708147047514152) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011597586640) (lf 112163071918156) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1216014783430647818) (lf 107213658472488) (lf 8560090982201348735014) (lf 1216014783430647818)) (node (lf 9076653868811560468630) (lf 954857689203769388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1144008871808237612) (lf 1728715) (lf 1728715)) (node (lf 141304224768189) (lf 116009482977316) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 221195) (lf 107215270101046) (lf 1044949469739221040) (lf 221195)) (node (lf 42336097181701) (lf 1144026465739718732) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577847527) (lf 918839888777412654) (lf 16577847527) (lf 16577847527)) (node (lf 3473693) (lf 1044957721847988286) (lf 3473693) (lf 3473693))) (node (node (lf 11342766217) (lf 1135023667417153620) (lf 8781713142954398154832) (lf 11342766217)) (node (lf 15772278987) (lf 100066162311222) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 105565330554934) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375457) (lf 1153025967338799112) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205152082650513412) (lf 13087473722) (lf 1071946878650023972) (lf 9740205152082650513412)) (node (lf 1369121227842879528) (lf 139647641436218) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9003002018649834406084) (lf 105564391030824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 8855355999663247949896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 107213926858796) (lf 1153055656166457382) (lf 113811198828687)) (node (lf 94905178124558541550665754) (lf 100065759117364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1144008871808286764) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 122606686961702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 112161125400634) (lf 8781496953679609561138) (lf 1351843)) (node (lf 1630279) (lf 774711505488019496) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 1144009971320422446) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309867) (lf 140753863868499) (lf 3309867) (lf 3309867))) (node (node (lf 783720904639398026) (lf 109961364504648) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906513101) (lf 131954281529456) (lf 15906513101) (lf 15906513101)) (node (lf 110620845065368920025317422) (lf 900819989085880374) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195245) (lf 8560136005003482988558) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 801722100888240148) (lf 1335431)) (node (lf 15906218155) (lf 92368640835624) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297862) (lf 116558836727892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762097385646) (lf 12885884986) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7379454313395251101828) (lf 100066498166838) (lf 1153029267752779812) (lf 7379454313395251101828)) (node (lf 64324987412501) (lf 1144052853481914492) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 9371873823335123632168) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 1135023662652391508) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425491) (lf 95668451344430) (lf 9002857878166480322602) (lf 5704425491)) (node (lf 69823216705591) (lf 1144014371111813174) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 1144008871808794668) (lf 7315726437) (lf 7315726437)) (node (lf 140204310388927) (lf 1098994318964588586) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100617059377319) (lf 116561320345684) (lf 8781532987974186729532) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 1135001674701570092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 112163071557684) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 107214061830190) (lf 1153051256911921172) (lf 10000343173)) (node (lf 61026184060943) (lf 95667175768110) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858317001) (lf 7822194198753371848744) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107217) (lf 1135039055815114810) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13758505093) (lf 138549405139068) (lf 1153014974235623462) (lf 13758505093)) (node (lf 12819292339) (lf 774711505085366312) (lf 12819292339) (lf 12819292339)) (node (lf 14564368537) (lf 9297942734051098345516) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 1071979316391034894) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282159251) (lf 116553870237748) (lf 855787287454646320) (lf 12282159251)) (node (lf 1144019871287591070) (lf 138551351246972) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16443547845) (lf 7822239238048180518958) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1004406082942500914) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 112163273244748) (lf 7674728344649111994430) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 116558836432948) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016382146554406048989228) (lf 1080977167783411764) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490127) (lf 1071931485487235080) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355786375) (lf 139651064135806) (lf 7010528450110397169700) (lf 13355786375)) (node (lf 131404458746023) (lf 105565331259446) (lf 131404458746023) (lf 131404458746023)) (node (lf 1745107) (lf 900812289283096616) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 113262583545934) (lf 16846348531) (lf 16846348531))) (node (node (lf 113809185431691) (lf 918826693899681832) (lf 7010609516003201613862) (lf 113809185431691)) (node (lf 12953395353) (lf 1144008873553674284) (lf 12953395353) (lf 12953395353)) (node (lf 1663131) (lf 8855256905078282829868) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 950362886474530852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86871821664394) (lf 954863187500105782) (lf 1062977062656868400) (lf 86871821664394)) (node (lf 117111747322053) (lf 1135020365996589134) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 105564794191918) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 140752455188542) (lf 3195173) (lf 3195173))) (node (node (lf 15637749925) (lf 1144046259834699888) (lf 8781713156148537688168) (lf 15637749925)) (node (lf 59928820162635) (lf 109961766567994) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298240007368016167084) (lf 100063611666486) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490145) (lf 1153055654153191432) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92918464454791) (lf 113262785134670) (lf 8560090981101837107236) (lf 92918464454791)) (node (lf 1369155862660497448) (lf 116561118625876) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9003002017000365523092) (lf 954855485616898088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 954873080219074632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842271574581174410) (lf 107213926907948) (lf 936842186350526506) (lf 7600842271574581174410)) (node (lf 4094124085) (lf 112160387203124) (lf 4094124085) (lf 4094124085)) (node (lf 1892581) (lf 954868685662224428) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 1098994318696153126) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 116561319460922) (lf 8707718984583891894322) (lf 1351717)) (node (lf 6912860231) (lf 92369580408872) (lf 6912860231) (lf 6912860231)) (node (lf 132506789159081) (lf 927841584031383604) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178801) (lf 639585917098639368) (lf 3178801) (lf 3178801))) (node (node (lf 1053937981793255562) (lf 131951597060208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8707854109071898132676) (lf 918844285750181960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735783) (lf 8855364996966898057270) (lf 140203907735783) (lf 140203907735783)) (node (lf 3309935) (lf 6125057704176870785044) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 140747420860436) (lf 1597579)) (node (lf 15906349229) (lf 900812294115098664) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092016033906830) (lf 1135039058096914544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 954873077803057210) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 12886196259) (lf 8781695104366632828964) (lf 1269899)) (node (lf 64324987297813) (lf 10604445748) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 9371900844932887904296) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583256) (lf 1144052852273938552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 83572884127876) (lf 1144009973803499566) (lf 1153025969620500522) (lf 83572884127876)) (node (lf 106115691372703) (lf 113259898847290) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693637) (lf 105564793634862) (lf 7315693637) (lf 7315693637)) (node (lf 9445881518900173848766) (lf 122608163455024) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127005875314855) (lf 12885884963) (lf 8781587031169715273788) (lf 127005875314855)) (node (lf 128107132035271) (lf 95668115292206) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 12885884980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 7674593206973476683784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1351813) (lf 107214598701110) (lf 747687701318516772) (lf 1351813)) (node (lf 34637770743823) (lf 100065222246452) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858284177) (lf 9371720700947792756776) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347177) (lf 927851487286640712) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112159850840196) (lf 878296496611885096) (lf 936839987327270950) (lf 112159850840196)) (node (lf 12819292327) (lf 92369178263592) (lf 12819292327) (lf 12819292327)) (node (lf 1558312546783019034) (lf 105564659417132) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 68727329366077) (lf 1004392886789505044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893333) (lf 10939727924) (lf 1062952873400696880) (lf 10268893333)) (node (lf 17248559293) (lf 109961364308040) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 9371765740242601426990) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 1004407183125233724) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241161) (lf 954876383787122766) (lf 1153052359242137662) (lf 57727112241161)) (node (lf 1663051) (lf 139648580960308) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 116556286296116) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490133) (lf 7231970428395444469768) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 107213927677996) (lf 9002776810074652622884) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1135007171320184886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 92367030222888) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1135023667215827028) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 1080956277062393896) (lf 8707709970787567370278) (lf 96217938927759)) (node (lf 12886278296) (lf 105564794454062) (lf 12886278296) (lf 12886278296)) (node (lf 16980353237) (lf 105564659466284) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653501) (lf 1062965521542905892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999886538786652302) (lf 100066497855542) (lf 1099008059235991600) (lf 999886538786652302)) (node (lf 117111478853765) (lf 1135023664531472468) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 9371864819434403758126) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 140752455336016) (lf 3162407) (lf 3162407))) (node (node (lf 1400875) (lf 10604445840) (lf 1153052362329145452) (lf 1400875)) (node (lf 1495254455284244554) (lf 131951999451194) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 9298240007367613317292) (lf 918839889314283574) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309923) (lf 6936723447322287325198) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110512261111943) (lf 13087473784) (lf 7010609514903689986084) (lf 110512261111943)) (node (lf 32439284424723) (lf 139650862809214) (lf 32439284424723) (lf 32439284424723)) (node (lf 680007) (lf 1144006672785031208) (lf 680007) (lf 680007)) (node (lf 138554908754132) (lf 8855365009061525962828) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14026940559) (lf 1080971124496269356) (lf 140748897255466) (lf 14026940559)) (node (lf 8389107771) (lf 10201530420) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 1144019870012129324) (lf 1876131) (lf 1876131)) (node (lf 1720444884832075838) (lf 122606955397162) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 125905692598437) (lf 13087211578) (lf 1153035865762168882) (lf 125905692598437)) (node (lf 13490512007) (lf 927833892818894888) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 1135007169977434164) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391797) (lf 9002677715489687502856) (lf 3391797) (lf 3391797))) (node (node (lf 59926672416811) (lf 92369581113384) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920481182758551622) (lf 1135017067864358984) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140203907735727) (lf 9298113876334496874550) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 6936714443421567451156) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p37545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3df88190fb2201c413881f0d361bec30e86c0987748544034c31810201d40124ab78d124ad245ec8bd18620b4c55b4c3985de30de3c48c3590321e423c3c8250f0d30ce3028c2c985f4b1c4024c2d8d1e1a4c2894473896e11ca615c82b0f6b1ffc3da4b6f8d621c6a45ec8bd16dd30a634591f0942b12b445fc4550cda1b0c0ac8466917b30b445e8493186230bc0a884a70922123c61d8ab7142a12dc25c8c371866115445f8c3f25e21c943938c3d18720bfc356866d25824c0a45fc4e918761a2c35783170dfa208c413882510321f3c3e384ed097e108421483bf25ce30d245ecc31185a4c2c61f832709d222f445f8ab7142a04bc0b08165255230bc0a980df01b207bc61481a9004a0c54040814925b630ac13e90cb22064c36112912ea61730ec3458c2f0d5e0c5c37e882710321e44615930984fa480a983c4b3260b157c3515303895e10d4276530181c210da97fd1e900491076220841ca5fb16e435a86ea830b14bc0c252fb81c610da97cc4d90ddd4bde14d907ca5eb202c3c552f38bfa105a978c4e7064e1c6c26c8160a5df1ae435b8512a5db00f408f801b01894bae22d86b70cb94ba61219140a5cf038420c52e588ae137423952e388ae11ca970c35708dd4b7e22b846ea5bb1f643eb529b8b1a18cc94d52db82160a0a96cc4e7065e17fc38f52d782720dfc25252698a8e14a4934460b8c0a182c28952d58be217dc28952d389d20c7c968c13b02c14b3e0aa80d302bd4b3695887baa597164c0f952c98f9e4b1e4128822a58b13842e486f0a5870c548bd52c1a4261b0a95fc819102d4af640d92b708cd1ef63de86c31016206a95dc27d05454ae640c87a4a56f202c3de52b58d524aac37e92b3902e4ac640c8826a55f151c38c5213a426205a3a5c8190e954ab63eb87d910194aae35486c2a55305540b0417b806605ea7d5c4dd06ae11c23afc0a1049a3eaa2abc06d0ebe204439c45558aae155425252a78d2a1c6a933c1710aae499a943c17105b20b142528557250d0a26284850d02220a2294bc173252d4a9601e80c4a547028405e52a18a9a49aa94fc52b0af54a7629692250afd4a6e29485d8a53305cc050821503e94a5e2c980a1042e07d294ac26f248349043ab52938dca14c42ee52738156136a063c17524e5030e061800b018d48a62a98599245206c2165c5490cb20b2c3868698a51705d494552918a6e19f2947c58b0486026c0f5528d8a8e1842945c10b1f594a2604d823b03d54a1e03081ac8f431f343d05285a47a1d52941c5290bb24a06280857aa4ff031493ec3e707ea136a93dc03d023d49e61f284daa4ef1524289527586fe00921a9c34308c20d4a145c1750a0214240d88015051549ce009801b0362140c1455271821649be0ba8288a4db12d4252526b8a5215ea934c6330af9499e03081aea437011490d47e790061f9a932c4e10ddd498e3b687331f3949862848610a4bf092c02d81f30a0206c292ec75f10221ddc137525b807e062e0b7818aa4b348cc13b436d868a0fcc1b652578686148c2308354a3cf05bc8f3525582de14d40c446f582de14bc0c446ed8dda131c37a52538a9a15ea928c34506d9493e03084a4a49b151c2be524b8b6a49261389247a4821fba922c16f007e08640c1524380b606b2920c8130ef148fe29c87f382de061239bc7370fe548f6408875ea47705bc023853b03111d8e2a3857a8e671ccc3b147e189ea1cdc3f05239868e017420a8551070d48de2c7859109b548d613892338ebe20443bb476b90261daa2efc16f0bbd48c61a280470a760da2917c70f0e5d48b61a280470a760daa3b4c8110ed148ae26e83f6a453004c0f9479f90061e7a913c16f008e14ec0c34fcd807e02f23acc8030eb13ec62ce80ad03e93eb632a82888fbb1ccc3ee84f49f5716640f945df85060a1400684fb0315176e2ed84f90bbd3e760b6804f0476064a7cbc52d0af103e629986ea81ef03dc00980f89f27293c544867515253dee02685430325340e61d85631a0532666518ca10cda3262120cf7b1f263ec41208fb69f2708ac1138fcc9ef73e9c7d682351f553dde7bb8f971f4e08b47d54f779eee3e741138f989eef08e41128fb09eeb3ddc7ba8fab04523dea7bac233044e3dd27bbcfb11eee08fc7d34bfb8a2617e42ec46098b1a0d241f385130c120f4a5bdc0a70b2607da2c1c58316f62ff42b08bfa9f1b2ec45dd855f1771160e2c18b850abe2e0a2c1c5630aca30722c0c58309ee16027bfc1bd036a3e327becf7d1efe0a4c7c94f7d852e0a547be520b89ca482a912c3a707361292911c5990c25488690c860e8caf129426d86570a261ae434c521fa3f6059c90ec15500490ef61be837f03610ede1de848f076d486e1a2846d0a6e0db290cc5970b2a136a90bc7d1242b20643dd521390321f42908c3c107b9483e27384a50e0a136a906c4e7094a1c4c26d443789ca0dec1e484370831482e1bd841ca4130f241fb520785ae2e12902c65b0511185e2cc81f68c2b185c2808614a407054417b82eea40302ac0fa51ff8b1216d28fec5410b1617ba8fdc13502a6059a8fcc259036147de29585788b7f16fc8fac5cf0a2547ce2e085d10a2547c613e82b0a3df250449f8512a3db052404582d8a3d705840a9811ea3d3027c05184daa3cf010c0c551e582d205ea8f1c03d017d) (ReplayFast.packedGroup 6 0x1e0640587808f8720643e147a990321ea23bfc8190efd1f1641287c48f1f20943c747998f321fe23e6c7990fd51e8e3cc87a28e8f1f343a3473f8f9a1cfa3e5c8110fe91d0e408874289eb1f7c27a47c98fb613d225fc7cb097d1f1e3e484be8f8b1f1425f47c38f8e12fa244c7c3091106560b58194a6f3195408782bb050d4b8625a84dd25c14dde097816088df137c23752af89ce4aba9a4c4b926914aa627492a8a5b705d496d52578062495a947c16d251d490e0b892428ebf05cc3af4b7b82e62dea7d6c1751f590ef60b883bca40b05d4902461782e6185a0c4c16f03110d961a2836486d70d141b5465d88b61972900c1732401044e22e8112830f05bc0c3418382de060a0d7c171035d06c60b881b083df05cc0f741ad82e206b20d5c171035506a60b881a888ef115c23b447188ae11c223ac45708e90f4e1a483d286cf0d141b34369868a0da220cc4e508310e1e1a3838683ef05cc0fb41f182e607c20fac17303e907ce0b981f28837139420d441789ca105a20fc4e5083d1c8627387208e33139c38c471d89ce1c72143c175050d0a0e0ba8282850b05d4142416589d205920afc4e902bd058627481608e37139c38d471f89ce1c7a95ac32125694bae34792ea9f6305cc7d851fb89d247ea9bac12d0291059e2748166a6e70df425251d1886616a48e8537186f610fc1dd43db87820f6a9b7d2cf0049058e2748162a6db30bc34f536b865a30fa9b4c5030af54d9e35493658d124cda237c4570cf211ba957c693255d4d8e33c867725a94d862dc8c2ca6bf15242bf535b89ca0dec25252cf89d24b3a9a0c4611e5d4af633a92bc8f5b1f643d652bd88aa0c1495e52b98f7e207a1cac37124220e5495c87a8a57b1b0c08c92bca5e730ec3504817902e2b2a411c0d301b2009240bc82319f61ec467e88bd26b6123c25384b7097233dc6788565102e1cc42c0830f19be0bfc8d5481799fa19b422a8cdf09ce054417f86ad0d86205c40a8819104a1f443e284ed097e108421483bf25e633d2997c4ed265e10b4516934117214d76224808d029212841dd535b917a1ec467e8cfb104628b45c88cdf05fe4d6c258812f19be1ab4361881710321f442768421100e139c47c88fb266e1a2c669832d0d4a05840b292a90ab615940a980d919e230c40129349008a0eda9adc66f197d4cde2589336a6b31a2c34f482390462b2a9abc6890d520c143379337a6321b0a45fc8070d351eee34486a9095a19b434f880710321eec40b88be90471ec467d8cfd19fe337c5c886890d5228b499b86fd1046209440a92d1197d4d5621a8630830b05bc0c253538966159435153518d6a1acc289534f88760fda9a6c4c909b21bca3d3c80b0f4d4d2e2e1934a8ea71e6c3a9534b8b72144a9a4c12f011a05229a3c55b0c994c86358832f26414ce639186b126714d163518805267f209441186fc90031f5c2238800a66b4ab435152b18d5e0c5c34686fc8f234ac43c850c58d5e0c5c9844801825e13a406f815f02a6055461892a502911f5e09784e901be04140af80750102054c90e47b195962e4499a8cff0d6233ec99f8723145a22f467c8561096204bc27490c509ae20046788cb319ea10b427687cf0fae20943ec87b1101a4d0c3518cd30d0e120c196872102ca1784973c0c9080932ce274837b087e4b9a400c561096213a498184350fae1f6440688012686334c19686950e4205942f080df0c6209ac65953438d161a8a862ccf909d223e445e816102be0cb4197870f01b203846698cb3035233d413585e7031e43129a0c0e119e94cfe99a8cff0d620b64953c4e9065a4a9a99cc30b25894cd666f88bd267233ec37b93350e5d4cf621084e911f223ec217842919e633d407083c902be10640a9815507064cee05b8024a66b1a24258933b025e4cd4351869f0ab6159432f8cf1145a12e4357812f266e112404686fd077605241db882306f604541a5882519ea1ee43e784ed084a33cc9708cf708cb1154232533999f61a2466f88bd09624ce467c85610d464cee357933b10094ce667d8cdf117a1a2435793392677209441186fd266e28b299cc4b10d1220143e786a309da108499c8a2ca66f04bc99b53398ab615943278cf10b924ca299bc4e906260c640b280df19654cd635784c909c233cc274816102be28b418980e10dfa33d44118425104a4cce3e784ec9a0315842b28d00a6630d341c9532f886610d42168cf319e210dc67a47358cbe11ca003c0070f9a1cd2239c45709be11ca996c08d08920412995c14902660b62994c4b9011a041404e80c5008200f41da8fa3894205223dfc7d90f7d3e467e88f9103723e8a993c8250f614c9601a80bc8ff71a243fd52cb82e64b2a15ac31b05691fee2f286310e024b1c3fd532189ce4c82991c455095a04643398466a5c3115c9704fab88ae3eaa990c7230bfe1c723fec7ff0ff94c7e27085c90dd54c7626d86eb25fa17241e947b789c21baa237c35d08dd1e3627086f08f171e343c587d910161edc414840309761c0a15ac18f05694c6e21e920aa6331a7c987d30f102d4c5e61d869ea62b0f2426d531382360092988c6770a254c3e40c8806a6171d443ec881e987b1aa43448455095a19b461e52d18d5a19bc960c2f90d854ad634a8b6f89ce1c945b751f188aa19b42334c3f899213049684c3d88ce)) (q (ReplayFast.packedGroup 6 0x1292a20d4370de21bb4359943f8a721a0261dcc3b08cd50062959400a87b05b40fd817aa843080410390fea5ef5084a1e92f722e550f61488295211950868559421236950ee2e485cb018150e6346933fa67e13b2a1bc535043a062aa1ac0e102bd50ce27484e706712986344868b14c150c62568673262d50be3398a50a6db19bc354936d0df950b6344868b1c0150ae96e84eca8531a7ca13d2ad09d95096344868b162d3d1e16b81229e73026c11481e69e6f3ce47a38ed9052a3cda79cd4251e720a6c76a542585220a347725423842e4b2aa10c28d230d507e256941d8cda4c5a407c785101d506e3df8782a5770be495d54198ce619bc5af54178926058298ccc2f256130de98c92d0856309f418b868d218a30dc15854158ed61de2a09c7bb160550469b692b0a81f0dec21e83baa81b1cdc2db540b8bfe1c7aa04c5ff0e394cfe99f87ce825313842e483f6824704a40068122a80f4f8420254058cda1a7aa01c5e50e011fe605387f8a80314a437653ff81de107a9fec6a925794fee2cc824d03e54fe635783190df94fc61a484daa7b717f420b53bf8cea33ea99ec4a302cd4cbe18c93bea5834bbc38c514d8d121a7a2bac56f0aea144a67ec58d0a2533ee35692c089eb13d43d0835099e709643094cf186424bbc38d4cdf8a9a00240d74cd38f461d7265fd14d08c2407a5c8d2e325be1bac08e8acb8a660da2516c15501ce057a47dd327080123e61c384a4902f0c1481548038a0619f21e2c79710410d66401835919e22b2c40b8cfb096204fc1e2865f19e6203496e84ed17224cf451643c591f623e456583c5197e200c09f8143023a046c26f84b725be2e4451692cf004a036408283eb0189200e1e28cbf159612dc99793db02910d661ac8802997f33f440b8acb05aa33ec65f8cd30cde1a2c18293370d5a337a329c6530cf94f962e485c306d14cbe3d88acb011628b267fc09d017933e624f83ba90074fc43d88cf919f612c499787d30fb6200c32f8cf3a7ca2b2a401d3f115960f143d884df19f233ec258932f0fa212dc96f880319e610cc1a587d30fb61ea43e792c705aa334c34586a307c2168430e93f919fe1cbc37d86a70dd54fe6358830b0de54fde1bd841690070f149f88cf919f612c499787d30fb61ec49708802a7eb16fc9a886eaa7e701ec0988148a7cb1a7c34593e4a7e333e467e8cbf19f612c499787d1257e4b4466f4803900633c29f7c4bb07bd488e1299222a6c3170c9b047c587821f129f6c491094605229f3c5c9088e193a9eec04106cd4e561b891eaa41312a4217834d272933de06e802499eb059c400c0e501d200921e2c80119e233dc25483c519e610bc1a684ed0fa248549f68462878b0f149ee880119e22b2c2e484e127ce10842148a2d19ea4824020836b09ee14b429d881701160774324810505aa1e6e02d879aa7cf20046788cf7095213b43e987db27ce33dc9f6ccfb0ce632fa9f5c56526850f164008cf115960f142108429145a33d440b808b17224fa60708104878b33f44008cf119ee12a427687d30fb60f149f3d3e719f50f163368cfa87870f141e18006a41310e490453e795961a9434f85650d1622f49f2c2d519a54c16346938c90072b2c16a93050d16334a400d3dd06b3205c40185771596024425c88f911f62e44516880108924e841dd83b705aa0ef41ac804503160772401c5771596200c51653e38a7649429f0c7b50fa94f7e21291eaa7bb33dc2548cf919f64cbc3e89215264632fa9edc12f17214f6622283b506b602c401253d78b1a17629eac34b0cbe4b7a9e9c49f083d4f461968160a79f0d2c1ee5317a62e119a9e6c04106d11b0695c86c0a7970ffc61586faa793128c0b0419f833e1a5c2ac53c78d2a0cb4390409580a202529dec68927794f1604a93c3802a047a9e0d35109b54efe2f286fea77b178c37d53bb807a02f29dcc5bf07960fda9dbc4bb0df50226044835f07694ed628993b3879e17cc20b53b1904e4afc96b53af8d524eb634486faa757006c08f53a98d5e4e9e34486fca74b486420983d2a74714c42eb53a1811e15dc08283b700824e7e04e80c4902704f4409539d808203129cdd21708c54e6636a84daa72f30ac1ff53818ce64e029cac465242a4e4e3e884eca72304d4012538f8d124e3635486fca71714dc1b453898792105a342c5e7080919fe34284fb0cfd4e1e8f2924104f14e1628e91e4a70719b49c0c4ed242e119a9bfc13502254df690c8612800f001c27a537b8d2a1c6a9aec52d06d14b5e35682ff0d854a2605080c4872f157c1cb525f8b3207d2914c0470a76062a90fc6b10e3147e69b18718a3d70f041ff4f7fa5be3dee022836897f70f2420c48258bca0c6c3804819806e00ec2384813826e0092408c58d17f518260518608901713a490f480989d247aa401c4b926b90ad634682b4883b139420e417b8a4e05ea3ffc4e925ad1fe60b9925e8feb05ac94447ef82e648a23f5c1bb1efd1f660df8f7a8f3705c48fc419382d6064a0c8c16b032107ae0b681ea83cf05b40f341e982da07a21a8c34306a10d561a1835482fb05a40be446788aa119a231c45508c51e5e3cd87968f0b1e6c3c247c78fb21f1a244c7d909111d463ec87508e7b200c39e47c990261f223cec8130f391d5e40987568fbf204c3f747ab8ffe1eaa3edc80b1011) (q (ReplayFast.packedGroup 6 0x542e32f92e0aa131134a83c64f081a191aa82c17102de0772a81c04308ed505e264941708e954065dd868b175553fe021804708e153f6282850b0c2553ee27f800f0a22047c33e92e2a9f306c434985530e41530ea618af6a6332194433931915f210a457a89e729ef0d5ca31531988724c628fcc6f123f21bbaa7ac4430b92193a6d9cdb30b5616a46614db39b6616b466654f3896a503aa78c4bb07fd53be0b284d70942107aa76c7db260d53ae32a94e98a6219f2a71d2df29c64b8aa73c2850cb6196438d54e5a5c64b7c08594e3808a047aa70c4490aee0eeaa6fc69f185e1beaa6ed3510ca55336a668822a9b711447d5844ea9b3128409c841907a20092a6bc4d702cd3eae25a8faaa9ab12d41dd54d38a0215e2a68c4c902c1533619180df299a5222a67c727064e0d02a66c16309261324a65c03d2993010423853978bd60dc41e093970e05208ea4c8822a6c34e440af51f98d624d848fc54c78a520772a62c19904b9208e411921da93205940b181392439522e616871ea8bf035406d8024a86f020c03b8024a82700fca1b53e983c2445a9ecc6ad0d854e8604e80f4a63317f41e4864d082e15b42b9849f258140769778c338e3630cc38e48178f4a19fc40b82d705a22bfc57d8aef160212c4345866d0d3e201c406921525ba118c2768a9f1e8e2bf480e8727282540761a589e728c62bd41c5838d291647727a3d303086610b457a8af71e8e279a3d2c81705ae2a7c16b881715fe1e9457e82d115de12c480e833d0e4a2c0c4f393a116062bf4345948902ca2bc456c80e1062e1abc98c85e50c2a4524317933ea743526443388650926128409c93a109da4c0c2198af515ee023c9ec53a195de4e4e3e791c3a58e4ac4578501d85ae407458186b1064e46dea40871d0946279c16b82d115de4b3c1a094890c2e2bc41848ad928de2b1280ec2d715fe2bf41688aef0d161bdc4f38af1062e1abc98c933f0abe10cc2168af515ee3d1e9808af88f4b0b5c40b89e705ae205c578872905ae205c57f84b115f62a7ca2f8af70f4a407457a834d236e10bc7a3808315f20d9c22091c2a36f46dc7a38af908824fa280ec449203a4e828dbc421084a04140708af8a063037c06986169e8f0d3490887a927251e9616b881715fe2bec1688aef09622a7ca2f8af71e8e156c0ed85730aee2bd41b2842f069a40c42208af906e20e4c3d287a9242140c6082903101be056456c9191062a0cec8db545f8e52205c16b886710ca13842e493e7088e076c2b9810528be02c405b80d90676526401254c3884210942178af915ea17f42bb864ca9831abc99f54bf89aa0fdaa5ec0a70c2d52ee24984a1077152e622283b6a96f0fdc26a931ea96b0e0c06e8418a967082482b54b1976610945da54a78a121a028b5c2f522d5518e0479462a9471a2498b5441807e5102a4cc153026a0582a49c27d17c152366698350a6ff00948fdc15326fd47d60fd912ca0471a7c98786c8a03b172c3274acf8b1a47d240bc2d7159e524c7a382d116262ac440b831306760c8c1938ae916d62c9434690c50d5e0bdc13e8793186a4064808d2f5104e0abc1188702902f0b5c1688b1316ba524c7a38817203a40448fd82d705a22c4ca498f4702ca2c9414184a304fa2dbc811831716d50ac609582b0a0230b5c7a382d11626205ca4989f916ba034c06f83412022407633f8b690cea40ea808cae906122b4c59281ef03c20c54808481796ba12a419f88170e4a1ca45b58b63203a1f3c3c790c5164940762769303085a10cc59f89f916aa4c045a5481796ba524c40b4acf9e8e0b5c1688acf203a523439294a2a91b0b4416b948ca03b12c4339932302324c5c90a868b284a201c3e887270e4a1a942768b110cfe18bc80e4acf85ae0b445679499291b529c258867302325232a4cc327155a523e5508aa3054719cc991811905ee09f41514acf85ae12c47a382d106822b3c339811929320d0416882d7291e2b3aa57c569295b01b4a55c73f0fd152a622493a0959f2b3ca53cb0f16c22c84a32d0c50f224ac2567d4a316de1ac418484a30d1e1c741428b0f155a2b3c59092a904fa5194a4489f4a8cb2c84572861728c952960a984daa94712c45878b5f16421a2c61b54a1881a113aa4fc035017d5276212949b8782100aa4cd31720761a1c5b7867ea92f172c378549589aa1c72a49c11916b94e4609c9390a923037c0b148178cfe2da433a8816a91f0464256867305a20b5ca46d425262d50463459410a8f31ac4a3c548b83b63f5aa44c32301be0592a43c49109264bc2a42c341064a184aa41c4c9098e0c9c9e49481864e1c6aa3fc32302c951f619384910e3551ee2ff8646a6331a2c98c8b02a5e712b49798466a8f31bbc19d8b6ea8ef1ab42d486c4a8eb03bc0b154738a121762a38c7c7103d51be18a81e1223d51b635c8720a837119c151d41b054551ae13e9464a8d3094c0f754678b621b12a32c31503c2440aa31c57708920edaa30c68b0d12382a61bc66f186d517e37886ed0d661a02a2ec1fb0412081c889545b8402080c89f54598a061a02a2bc53903155156a289453973a0c645e05451a89e0c5c5cf47fb8abe1feaa27c31506362f92a26c5cb0441512e0229250a893038c08254478d1a2c4a98cd3190d45511638092c9a59213b21d5c3ab073e1292a21c54b0a92) (ReplayFast.packedGroup 6 0x233c4668c7709be2ddc7bb8a1aa08b4254154904ea0630b5c40b808904fa23c45b784a30e4a1ac438e92b5154627ac436886f02ca5224479879b15ba17c4591826922960aa48634f77a996208a479c4df0d6230b433c94c30dd523c683c8b6f09220c2434384a30e4a1ac438e92b511e232f466888f711ea2e3c5158ac929324aa40b290312912208c618879b1962052416b8115008604747bb88bd19ce063c33992f3038a071c81f48f1a0f202245b7849106121a1c25187250d621c7495a9045197623cc4788b8d14522b1ca4c92a902ca40c4a44882318621e6c657814905ae0454021811d1eee22f466a867325e607140e39131837e40fa822c4a3092209f447688ef1716289c5629499255205948189489104630c43cd8cad02920c5404180431eee22f40c790bd0382411283cc08906124ad483c8ceb19b209f46655079a56a02245b784910612128c39286b10e3a44c4a4c92a902ca1e6c93c93191b1e25f44bf8a6b164a52244118c3102920b5c0219078a63349e413e893f12824aa4a4c8a4f15fe30c4411803d029149e6954816528d252646be895f1bae258452e8b13291230c44118d3b0292078416b804318d205e41339050a2634ad43d28088a0f309f46a38c7b031e05e4133903e8f4b2eeca498bce81132dbc95a872529ce0c2424b84a30d621c7427380891f6216640fa920100164aa426d84df0dd21b9c3d2818320f2434689a907d0412460a83ccb952a262e2a37ec6fd21a244c40fd9078a1a307fc10190629fc7006c09346fda20a43c410490528b9f1a4c25184910d6205c40d581af0c0a002400a801900aa3f8c61640898b9e2dbc34984a309221c94358871d256a022437e8171035606bc3028009002a006402a8c2d05ba3f8e0a4812709be545a37ec0890b9e4ad439294e706122dbc37e912f21a2414c88290f1215e08247f150d196de0c2489792b50e4a539c93c913121a241e40fd8fe2a4f30c24897872520fa080c45e9135036a4352897c4a30922060c01c804302913f8e0da88bc8dfb022495a82dc8113173c5b78491256a1c94a7383090d621c7416b881709be1bac33c86fd220644148788fe3215e08b404482092996062c8294fe383921e6c8298fe3041208cc04446fd8e4a4ad4358871d29ce2dbc2e784a3102e137c375867905ae49e411190b902e21e6ca7c8165002a004c24b84e70dfa055c90c50b9a25e089c11c90b8a25f44bc11290caa4f31c94358871d06122dbc24885cf102e137c375867905ae125c273951d23d249e443086fd0a16532c4118a9c8dfb124498c94cd185a006437e527989ce125c8f484a3092252243029319299a031408f815724f211c2044c67909be124442e8ac30c0a4c64a668c2d023e0222a8ec6b106122dbc248881709be125c273951ba3d2532c05e5515a5be049aa61c4912985173e37486e50e4a1ac438e858d16de12442e782d7102e530ea7192df0a6653322e7c6e916de125c35884e723d20c2495a82dd16de173ca615513972619cc8c345cf86121b9439286b10e3a16345b78693092e128c273931f0b9e4c64a66858d24fa02f40ab947d02c9533601080231859530e2518491254a030c0628081029151f6a4480e10c25511e29a87f2a72700f40935319801e0044616479b8aa61e6a8e1c5490d3146de37b9425288d3d1e592866f164d27c64fb843313e11bf608f802501130d142384083902e0b5c1688aff15de2a7c258868b0dfa0cf47a3872716060224041865f0d3e470c402408985ae1bf47a3872716061ca458086a9067a2a7c1688aef15fe1a2c258886710ca205ca66933e8107219c432842101122bdc9708af50852279c57c882301c2020c08240898842219c4328425085e2be457a89e706f612d404488229e8f0b5c57f84b1153e0b445778afd2a3a1bf419e82d7153e52641688aef15fe1a2c258886710ca205c3928b0127263d1c26384c909ba1f3c3e9816302c22bdc99387db0192124c25084a3027210cc983872115ea1784a4d8af901ce103404480248dfb0b5c54f86fd1606520c16b8a9f0dfa2c0c19391b716022bfc1688aef0d1612c44338865102e4e4c57e95130ae64c6427687cf0fa64c9c3ed869f0cbe530c2e285c70a664b7ca8a947ca987191c32785e10bfa2be4a618af7088e279aa61c3c107fe279c1b8844915e94c6698c94c2a72712c47a387d10fa61ea43ed869f260e197c57a84b525c24b7c57b834b086616a41f046fd85ae0b44577939305ae46dc58086a915fe0b44577868b09622a7c4338865102e3d1c2768afd0842546c1a082f32a3e1bf4a66c31b15b253344f3551f904e20a495f87db0d8a1a8c2d0855b0c9d546e21086a909620c4c37e8af1104e20a495f87db0d46156c32785a105fe1b128dbc2d715fe12c454f82d115de546c57e91b7064e5476a8e8b02a36f0b5c57f951b15fa0b445778a9f2a3e2c0c35891b6aa3f12c4a8ed3931e8f3d1c276551b902e0b5c57f8a9f05a22bbc43388652a360d044f38309104653345788ac500162b640f7946eaa37137c34584b106760c8c1938ad915e22c0c95888290fb61a7c32f92fd0dda172c56281f103c20bec88c551989be170ca8bc6790dd5545626392ed08ed544ea89871d0e3e1a4c97755138be217dc61692ef2901503e2bb940eaa230c9c411550f886613b2a86c09d017d)))) (q (q (ReplayFast.packedGroup 6 0x3c1e25484ec8d831b0423342ed88da0daa175c2ed097a0baa77fc5470b2a144a76cc4b127053b4605394689d671ca42284eb19d623bfc79682431d653b367688ed91e0e081c7664ed983fa3b62768cf1f1da2080477f54cd89ca040ca664f2b802602f2770d5a31dc2081c1068f2a9dc33b441058ee086db0104299836cab673ba47a682071e653cfe76d8f3f040e3c8aa2acbeb084a2fa2a27c5fb0bea144a48ec91b123a144a5d4c4e709d22ea4a27945517a556c673585eb1cad56be68c85eb1a11508e0509422ab5b167c2895233809e48ca3ecc16b0fb156ae0cc80629d4f01540494ea19d423a9aad4c1030179569e0b981f50a16009276cc1fb1db1569600780c4ab473d1478f82091db1568605081f5007e567e27c8186ab3b02840f7559b87fa2d4aaccc2bf2b2f15340d555958a5e076401c8186ab13074cac44edd80da1cfc3ad4eab8a021762750cea11d56070476e4ea183863a82ac9c54d2b1d56462a981aeab1f18fc9354f27875e025a0d3c505034e0092753ced11d4e0714793558d8a9a06baac5c769251d56262a6957580aa06baab8c58903d53a860e38ea09d93139c2748ec92ae255d2ac3c55303553bbe02d81a89d9313a45ea4ea39d463bbc75381b71da13a8e75181b503763a82751cea303823b222dbc5870b6d2ea627384e928aa2ea2ac2c05503593ade02a81a89d633ac475b55838a9a06b2779d5832b0a3b240e18ef2ab0b06f40da8edcab073b4479381b91ddd560626584c1292d325e27284e72afe313c27284e72afe179c64b557f8bca178c624557d89ca139c6528c4b0bd6324aabdc4e92afa55ec5b8557d89ce13a45c4557b86362dd2abcc4af1c8155de18b8bd4aaeb13a45d05573809a5582ab8c31917e955be2a981acaadb1d5c3bc8272832b01340ca4f1589ce1cba75bcf1504523adaab4c4e509d20274ab4556b8b1607aaab4c0fd2aa5559e3128eed8a8215a2758c4e509d2088c1158231046e3bb4758805b013a03eaab2c04f048a5582ab1c54709ca139c2c686330c1d55862a28192aabf026caa444878b16121aa2ac4e709d25152aaec58b0456026c243555b80da556639e877aaaaf15a4aaac7cd0ecd554e02880f2aaa313a454c5547813608a4243d54704dd0abe2a99242855b0abc24382acaa9f029c12581f2aa9b07ecaa5c02b23c933ce2c685530c6e103467955498b1608ac1399547a82a07aaaa2c04f0a8648ce11782732466064aaa1c4ef09e616da3d1c7a30e8152461919490aa8317ac37f550d86e210a42004e7f8bce10b42014e73806a03f4a864e6f9ce639bc2148e7e9cdb10cc21684351cd939ce212842f1ce554fe2c685d4aa7b13741e484390b8a54ee1b083f6a78313849e05539875214b401d836aaa6f12bc21484ecaa6b04240528024aa6712bc276553188821922997c6af265d53e602d94f8aa5f04ec18f8164aa5b10b42f1847b0df611f424184ed27c20ffa23dc82b105a1ed496e83ff08f613b2a95c4b7010204740a45529895e10d499f5527814207daa92c03b0a5a0ea41b455238b2614d410985d8aa43084401f80c4aa3f084ca2354df8d12537a878c7fd0fa942e626f84e124a142be0b9817102ea42e488190af045a43c2898c00f003a138406250f98a6614dc3764f9998ba157c62b4f839f32070c0de81c71f053e6687c81c503723e6287cd1311f0d416e6889111210a07ec89e4d119a2207f4103905a9a2341ac10090f89a070c540c790e69a0322f46808d031a21547625884332851545e0dc81bd20c9544e319926aa9cf007c00880c4a99b0fbc22754c3a1ea419c1009136a927524ca619091041641faa61c20704124622a49d067228e083489b5427849a06aa350c4b1284e1a823c2c6730f094c66a00857aa5e700fc0c15279902e0b72044c0890e4a0d02897c08305b941e6665827d19d5417e050925e96df0c545cd40f989be19e407c92de8f0b4c8c08c87c10f0a0a92479d05f214a07fc83840898e4a1ac438e808911e3166494c45cf852a40ea044cb6f061223cc95a872505ba44bc2e788f10112128c63a90791ae6314417390ff175628fc13394891a3541e663a86b10e3a41e4632817920e64184113826d1a6217fc6ea48f38106173c478808916de0c2424b87250d621c7495a84e705ae205c26f88f3237a41e458251bd9f62166490084daa0f331d417390ff2063418414a820922561b9489448f389be12440b794ff031613e427e88f298eb447c8a581fb03fe4254a0991bc8c0b078413490f48b9f173c04185cf11e241e40448b6f06121c94358871d0d261a1c25192b518ea17fc306860520620aa493c82e725e62dcc5da90c317714bce954816503ea1e6c85b50458962411293ccc531b1a3624861c4b10ac210b4822d4270d4540c681890e9035e09348a58009223e060c0fd9094a063063416e914b225e41140fd9299223d31d60d5869f18ea447c16e914b225e07ec8224c75855242dc17390c7044e3472567d0c3040640fa34fc59903e1173e478907901120c245b787250d621c7495a903105ba49e42ff860d225e09f4349868f0d0e1ac438e869f208a05c40d785cf0012004c00c8acf01891a7e258829502f21a7c63c8c75101a10b4a15527996de0c2481892b50e4a022483c88f105ba44bc258827d0d261a1c24881ab208a0a4c14a8179262e) (ReplayFast.packedGroup 6 0xd8423b5405895a5012364c5ab0d915b06a6580bea72b108c9ca56bf8c165a7ab5ec5650d3952e61ab808d29715aee24a84daad6f075492246538cfe1354263865306c25adab5cc4d5098e4b841ab86532d6f14c41fb5429896250a2b5ac5ff2d3d4a46238929125c55ace224864e967b2d4c9ca8b3cad63157c25987db0d4a120c98356af8ce636eab56c5610abe3202b55c1312cc1503e048940ea6e71a5c9b95639842258e21b2c53306c95aa61bd843f2bbd5a9e8bd902f05264252b52c19703b94cc62189330ad4348c4b508368ad47158434e56818cde19b46935607ad02581c6e35275868e49d2b50c53304415a2e1a583e0a7ab4d44b4546a58fb61e9c35293d507255a7e34a832b0e415a7634a832b28155a6e23f87c2ad331a5438c569783f64232b4ac5290af15a4e33686c2ad2306640ee54678d5a519ab47c67925c55a3633c85d10de50eae1d5857ea41710fc905568b8de21bbc33b91f2ad1313fcb43c5110cf95a1601f9632900713dc401568389fa143c33e5681ac0e19cc749567f8aaa06bab3ec4fd0a0a15ea681c171118a241c4938d03124559ee282850f0d3257dab3cc4fd0a0a15e2b3bd4430af143ae28283470a160d24875567589fe141c2bd5317895a4c5ab39c313275159c66179358a7c7011c9f150f9a1f20d92957d2af26314a0627c9280acdf010c0c4566d875e1602b35c43f289159a634b869123e5599ea21926aaccb06a40d5805f0aa9457e8d7915f040e4292b31c0ad03ed59861bf83fea8e713eca39565f840e429ab2ec59303e9596e96393a6ac5b1c94b1656598c3615847cc535d87464d728f8c4ad23e1582e26d92192c15595e1bf807f0771595627c85090cf9594e0288092a6f70c849bd56518d161a2463656198d165862b27c6ad0d5231fab26c53700824942b25c6950e3d592624684daac8f14c42998476ac8b0f0421285eb08f61c02b21c37f077559062c981f0ac7f1094276563d8a6a062ab1dc0dd020958e605080c099ef035c67b5637a4760edab1ac6ed2c6714e40c4536d8d124db2b18c441083558be88c90ff040e4182b16c6b10de158ae30080e3083558a6272837b07fd589e0f0826721fd589625886732735588e17a81e12231587e336866f1af1519ea3382fd03c2587ab10c319267d519e3569466ac3f0f14178546785fa519ab0ec68927f1586e2128e54ac331a247035617864e03840b15615834a1562b09c36d076d58461bd83d0a73710bc1a6939b09d9583e29c867cac1b106c20f837b08a551b6a9f946d0ba9582e30683d2ac1312d49ad56078cda19bc6de54a789f2529a541c42f150558161928088ac070bd4b00c1e105e157fe29c86f2abfb20640a4530fa61e1a7250fc55f0ac2287aafdc5e72935169e93782ce8b47169c2d187c8a2ef15b42b992eea1f741b4a2d90fa9bd71a2c3448deaa20b4414337866d1b3544166d086731cbd0b8e171911b22ee0b948c442e385c6444c170910485c70b9c171916cabf307d427c818aabef0d1c22c84a4abeb139c22b84df0d6247a2af9c0af016a00929bac4b702364dd2af8c3830895449e06d81a32b9143f62458499029123ce47990fd041207ec89350fda2be080c87e55ef89f214042bf55ed825a044aaf5c13100c557a606d95ab86fe56aaaf3c4b9011a4caaaf2d4470fe614e437551c5869a15948e255e39f9e46ec0e29094abc33ec413186010bea0f4a80cd1392286118480c4fa3891e3e8aae4c37f00c556fe04695c92b7d577e1dd83b50a5a4942aeec051006a025aaedc6b10bfe1c8c38c55d98972052404882d880e7209c61a82ee80e301c400080728d3b1a7423e86a4985730aca4d46c1895a1b0244cc89711320092aebc13100fa0522aeac6b1065e1c6a9e5c6890d5e178c9e555d38d621c6c619849101f1574609d832902c9573e26b815eaafb141c0b881730a1a183c12f54a3837a5512a3cc4b129454e0639294789cdf12c49c041a782e2069a64bcc972af939b67368e6e904b1a34412554d826a057aa90c1c12a99516e0fd945aa8a712c45ae5451a8a61bdca2842ed8a6e0bb2a89c5472a25509e2a99426a7a30284a90417b82764f420b4c16902f51fbe12687eea74b196428485030c26196c390446f896a11ba936c6930d1e4bbc96a871c87ff115c936439d88520dc41ff40a989b602a49d2405780ae0e741c355cd87825432ae5c6af2a593f461a283470a0a13f425a8fd0a247448c8a881fd233916c62d88905137616b44ea542ba85624e43368944ab93141427e857f1f4215eaa15c6730cde273a3dec6750f79412ea15881e91fb12a433687bd8f7a119a2d8c8fd0b5216c447f48fd936616ac47e4fd187660ed4047857a9f233f447c881bf038a412aae3c4452b4557161a2850f09fa12dc33e92de8d8319b436055c3812256fa8e4d1c9229e18848e555c1ab4626aa681c5611a0543ae308841ea13f136437850498bce178c4904fd19fa243ac0db909e9f671a2ca8e4fa18892568a3f5cf831f661fac82481c11f4156fe1a2834709720ee2adec011003e02f40628129888e04a2addc75302b556e6a938220a3eb47d483a55b789ce11641a38f2d8d2a3cb2adac43902530d141a48128ab470d141a39469811a12e41da538388820d241a393da9f673e0c7d9906b036e4302796c13309490f4606b83d10831)) (q (ReplayFast.packedGroup 6 0xbfc3568a4b147e19b4bc1c68b266d5dbe193812f25e21c9c0b084d90e42141cbb75781825e4bc4393832702c2136439084d309924aa4a4c84e9096e57f425292390aa249d4bb7c50d28fa20e26e4c12f064e058426c97811b921c9c38e92a70f3635f418a808318be063c8744dc9825e0c9c0b084c92ede36fc22a80891b921ab40a58dc5149e03846dc842d1e0e1f3c3e887c5257e36c4b6980b919955e060978d2b2912293aa02d2d710361f6ca024909a9120364484890700495b160b796c503115dfe8a590e9037a06ec0da91bb1f9e4254bbec0390de95dee6938d8b2ef3063c18a90e8aeef0c441a057759a5e02246965771814e07bab2cc2d32cb2020cbb8577388ba115c09353998dd24e62bb8c05b0f3604bc27481af03521534a44825501de193432381610682134c2aa84b9089a17242e68310acb3016c169879b025e13a4bb8948904aa03bc0b084d3010606bc2a68555097211447cc91db22aa29327ccd6591f3215946d3577180b60b4c04181a8a2ab5dc48ad862322a95dc6313862523995dbe1698d8f127e250409795fd096e115c2748d7d149e522496788232eda0c4c193807501b2020c6e596650d5e0ad434695c91b8a54a46d455fd896e0474afe4c2b896e30aabb6c4b7025e54ac615c2d3004a054c08d95ed25c61e2e32a8284856b0ad41698d7c856b363c357812f291234ac49f89410d1a1e2cbb580c901c2036415a8db9084a36c46159397816e208a615c2a7025e52246958d8f0172020c19d8ccb18be06a417d818f04ce42ea3c5c447272e36c215ac68d127e25046158db1088e5dac0708db90bd61c0c3c5882b0f6a10141b7848506e236a425c808d29c20ad462f4c2b927e25049cb976b01c236e42f58c2b0e055dae09792cf02be04140a98c30a72f11042248db9272e36a2bb4c6b10e464a9a988c4df2a324c4437557678a361f641a8879d0ec15d9600580f4aec712d4a6557618b3607d28b5c27d22d55d7e17a81e122015d2699392c72e915d7620b841b070603c2badc01303595d66027822f03255d5e02a81cb01315d56230829f1b595d4e2aa88f8aea3166c0f8574f89be1ac4375574d8212047a341c45708b61a0a897d12f05b55d2e34a8720ae9310142018483276d5d1e250815eae8b1804b925743825e0592b9fc2bf2e7d5d061c78350ae7f09540e481a880b3016402e84a5028a0b6ab9ec283050a005428181b08b3b16740f94669896230da27ac5230cd213d2b31ce1b0bc6385293cd27905b556ae03f95aaabd3023caf455fb884e57ea9c4c32527115776254846688c712a423155d781fa5772aa6c4b92bad0b1e0a9954c85171674b3140c7858e0924063828b03ed4c769f8931caa37115ca8d54fb804253ea5c8c4df17214e5e2119396a9b304d4a6c4cf18d2a33c21cac42307294f4e9e9871eae7719341f48646ae730f2c2cf57378cea38ba2e2c5c50c9d1ef625487bcad87515cb61818aae1f1aa436256f384124232b5dc60d2e495026a0496f31c85502621a970ea7131c9ca04443989ca0f2421c96bb2711584621f9610ae6315c4b984397869a0e5ab9ac03f2c715cce24982ceae6315ac289572f9b6a10b46de57298ce634b29f8c45927e15abeb578e8aa6c75ca453847198d621c8c38c85fd0bee139c22b84b726c6129400b8386ae5b10a453a572b89fa143c3405729886a29e2b93c5c908860fdab92c0e308765c8e1e4841a9aa310a46a85721a96a0092b0fd61f1bfe19cc6bf56d38d5a16acb69571f833257aa98ac4e526290d8e1b18470ae3b1e743f247e18cc21f82b8dc69506421c7a9edc44127b55c6637886ef0b861a02b8bc37b2db55c562b583b698d731ac2b08e04ae2719cc9919215100e1a72b79c4352de55bd6b7a8826ae2319cc2569359100e4854991570f885a38fa97fc49902624bfa1c0c38109495c36180815aae17510c2bd4045808a0ed2b84d5f5004930ee258867318755c1e27692ad2d455c16219961aae071abc9a2570185f60d62b7fc56126855bf632f951cadf71ac439192c4adf3003c010811ea77347a4062514d8cbe45322b7c4e1088a023c97083570cee0edc2b793b90ae949b69718477096a48c21bcd26d0e35001e1bc8006adef10d42198e3cadeb30d417856f388523952b78c42f1a995bbe2128e5885db0114176419d833a018ab76c68b260d1e663cc8766a6ab157c9aa538b88e24e2c97156eb8c8604129a2c68926895ba60218182adcf16fc37956e5a2961c2c8a456e38972532ab70c17502e20b3ab6fc5cb061555ce0dd9572a24f01e409e9126ad7f19dcb5f56dd8e461ac498f56db81c6180420e4c3b8ac230ec34e56b981720d62b43c4451f56047497094b92d7214acb4356b9896e137422b8fab06ae0234b5c811b076a126c8f49274ab7756ec3e056d980b606bab6bd37500494cd62b0868b266914c6299853125bd4f3e3379358869f0d3c0034bfb88762fea743c3c1279d38862af85651909387670e8435085238a270ece1d085a38824b5c96b085225c2738ce71086a10a47434e719cea10b473856d5885e39028d7c3030b5646ba342c3710d091b2618186c8ada70bf436256d1903e5b3e96e9302ad9b014401256cb897211141dd56c988920ed29f5c4b327d54f761f593dcab3f00fc05082112b3e07cab63c0752be55b1627e8024ad87) (q (ReplayFast.packedGroup 6 0x5aa408a84e30cfe25441a083130b1e11242de95df076e0f4c289849b0ab6136c97586a70cfe0ad425892f7268a370c0f2941d1b990ad633f92f71b9636fc6d88db9056a10944da458f8af617541dc85910b1e25be24d84da92a3023425c833d2b1e0edc1dc8449093e51b4395492f811a02e425c8149034e512c093801b08ba042408582d3002a06bc0c496a9042e24bc224932d2bbe0edc24d855b12de138c4a8833d0e4e526407d81ed07a6136c35389b9138327048228c0528c1270625894b118260c143379367257a306a4dccc17095226d4a5892bd182526d678387d117c22eec61192bf277d25be39489518c960d042cc825b03ed24be10b808d017212e40a481a728960b4cadf88dd0af61fac1db83b9084203fc24f815f125e24c63509206925f4d4448486810dda1c9416992072ca250a45b9867317012426169865d0cbe481ca14868b16e923760d3808d017212e427f8507001e008416b925111ba049c0a448dd811a12e425094bb2d9215ea3d7c68b0cd1069e3d7932d089202340d382d726ea02e416988dd11662244007801d002e24bc4848898925f14440b9816f02e213fc0ba82210b9619f444487eb0c7e4bda484c68b0612226c33488b691bb0b4c288850d02e2141c27f8175025e522407088dd12be47bc4be88e3136a270448b827d084a063c86648dd81c204bca4482d3001e007446e89271212248c4978931000e0c543459645128d237616985110a1a05cc0b781710a0e13fc46e82210b9619f44a8868b12de19a44dc88e7123a2714212818f05ee436a4a8c94912c625444a982f70cde10948d048dd85a61434283830906760cfc10f93770c96136430c94810d0e25bc33488dd12c525be4b78971130230ae212893691bb1444286850709fe09f433490af123923062bd87ea8f5f069c286816f02e2141c27f8175011a12e43d7812f29120b5c169857b26e21fac46c8613118a232447188dd119a230434584b105ee30dc13e85e711ce0c248b747af834e05bc0b8850709fe023416b857b0fd622220d3c1a70f470b5cadf41a7811a4dd422b80b9097202d405795f324ea553409882d705a6340c3d7830908de137c3d1921b034e371c6bc85cb042e36d46e4805b1855372609882d305ae023422b84b92b9224d407f83bb24d6544ca218c972af650cc7a94db59b6a24d45b84db5acca06ac281854d050e3a8479b8c409af3088437986b503ed30aeb3295871d61069e184808d2be62dfc05a80af24ea517c99695eb034e4d4437986ef0b82085c392833d0c1e098a607c66f0d1650a240ec15b0e9a1f6c34e47af8f5e02349ba95f316fe12e405a80af24ea04c416b8d0305a6115c05c881d1b8e303c21083bb0ab652c4609866f0d3a201c95f92d117b610945ec4c13982610946044c0f811a2dfc25c86a108924cb41dd805b0ab630145e88ba7170e063c6bc4c05896213b43e987db0d461a74337950096ff10fcb1d481d85a60b5c04694892cd6517c082932d08421a8640e8bb316fa2f1c60486a118092076615881d07822f245da8c0f16fe1a86345866f0ac21a82615c4b117a2307c6158b86903b12c427687d10fa61ea43ed83df0b522f349e78bb88f5f12e404693752be6553405a80af24ea04c416b8d03022a02e46da94892cd6517c082932d0842301c6118bbb182230741e083050b520f7c3d787ab0ea620740ad84bd0d8936d616982d708ae023425c8db51b8f13a406c96652bd536d609882d305ae115c04684b9240e2f3c6038ba5031e36d4b3281ab0a9a3a826dad5c901fe037460884251af33e7c82381c1217d35de5b98b87186e2dda681d23b031214bc1dc4c2ba66a13b249dc0a703ed24de3379428926b3a8cb3387ea8f47023425c83b50772112407f857b0a9a57aa34dc51b071e01c43d1835083cb1a243458d80800f04bc27483270112058426982d303ca1244003869b2912294234dc089010631846bf86f72eea599418a818f21d21c9c6e3826b2179001e6e482d3064e04bc34d80071276020cb3a8d03124b522441c400785fe1ab40f286871b9204bc19381610992022499b866d000e571449c40079b921ab417f81e50d0e4cdc3368083064e0224169869b124a04bc0b0814b09924aa406489352912036407088232eda36d40138dbd2d02179c0034935896204bc5268a1714965bfcafe880d18564b7407584ed085a2922492c12f02c21324492469b85fe1ab40f286871b920b4c097832702c21324044869b124b249449193372c3e57f44118a3e8d370c9c097816109b21c9c38e85e125524e2430b8dc92cb20794343849101121a6c0418c41062a43a488f82252dc91a6e17f86ad025e058426493370cbe19b4bbd95fd2b8a4b8c96f869b2ef2241a34dc1b3247604bc0b084d906f2208c0a1852d2bc60c54519466b885a50a213fc4b10abe4c0c956869a83cb37241698327025e0584978872709ae02240f28d7f1b8e12c413f87d30fb65bfc0418c6084ff13b4981842d1b5629446598dba83cb5dbcbc08327025e058426c87210bc24bc43938dc905a6052c04480c92f0a522407094fd1046009c0038d792c3e35dc6bd92d7085a078e40f92dd1e0d001e25882ff0d5a1a2cbc386610cd619b4b408937126a36d4b97831509da1f3c3c7932705e20bbc20281e503c609fc1bb8006af0f0bfc3569336af0b) (ReplayFast.packedGroup 6 0x40ae03a808d028223e2546c1d12b1906560158195250a4792545d66505864a1a241d327258e47ac24186fa95131a2413f4a77806e049a533d2b328ed2966191834094970c6417e879127f1282e2b28429208927d65058a7705a627d2505ca4b14ce2964505815105ee2a2453b87af151626e454686af062e01ce13e8073256140960a882fb2c0140867aa966521d10bf635682fd2c010bbe35682ff02a20bba808c33b067e452a802c5eb078211ecaa04ffda54e11fe26c817a880f1f0c3da847f080d3f2603081ac9f3f5d243e74f73a362423410191189ea74cf43904f3790324e2a05dc0b301760092714c13b02c1389618c97029b93109427687c50f9d371e138877b0e6655926dbd2630fe936d6b23847725c60fcc25a93cc9b63092c2a692429b5f14b41b54d7983f21762681c4930586326264dc54d1933499c0d7805f094932561d48930992302f4643c09f02bd0a6e009800b012d0a666488299190e0a6c14690249923324464a908b052e41d264ac28f053a41ea648cffd1ffe0a448024c878532408414a902a85330a7c14c829322e13186009800b012530f60a98112982718842db4c05858a5622600c2c525392df604d928f019a1d1c3b74abf8ece1dc40c9800503d5271626c8166938317f461692c0936b042c99449318a5a15fa03ec4b924ea009403e83b491cb0c8ca3a458f957e2e14510858f190e04bca448c4d18f6238c47282d318d20c546538c5f04fa24c465483272a225264a958283193619fc33a917892630b4c6348c7b136a209c61a90c48b1f28845c28c87126204bca448c4d18f626e465483190d5e05442c789b50612209c45e8c5f186a580a4dcc327011126d69588c7a92a30384220976a926b1f3c963932e8b1f0a9c0979489189a31ec9678c5f05ee09f42c788bd03de0784baf85df050a4b6c82a8655201e0a7c88b458f98be0a9c47288e3025e52246268c7b259e24d4142828309f614240068153031207dca88815f1952038411080b90d5e172c2c7493584fa0bdc18a9169225a0c9c65486af0d1a43143c98c35202124c61698c68925f01449d0490982a6057a47dc13101b2057a46ec08d097213741ab8fab088a5b8c1da811b016249d23a6c33b05b51b060db81c1218d1aee35d86c1200e0a3c83e46c185320a3481346bba11a40b414991728d433f2c1c791988a6f14dc9e645bd8a5619f22c8c015003603d2271c6250c56477a1cfc009002a049caa642b598c2317c62e8c63187a316a0f2c28325b6043c0a441a78212055a085c1a7102e2374adf810b025a04c4af9410b816a02340d388dd2b7e12e40a4810b09f20ad4093839f01725aa400d83d309ee0b4c00a81af03ca139c35d859109c61facb19923b0b7a0edc21086a08b231124393864e89c7023405c81a702160ad425c96a909f20524093801b07a62374adf839f03ca139c35d810908ba04542c896330b7a138a2c8c08d0172069c08582b509725aa427c8149024e006c1e988dd2b7e0e7c0f284e70d76042422e81150d82138e27184db0d4e16445c38b830b522df2360c3090112088419295268d7713dc16984b90292049c00a81af0212117408a85a10ba249542e3893509c6136c3538591970e481c3608b80873f04240af859101fe584a0f2c10b09ee0b4c04684b90292069c0938015035e0ad408a839f0e9a1fac91d83b7084211240f285610d751d36b288b8128622dca35dcc151cde2ee21cfc10b09ee0b4c04684b90292069c0938015035e0ad405c96a9073e03249968908873f023425c96a9073d1646084801b104652240af833b03ee03fcb1b8220873f12e46038c11240e305c1e084250fd63c1c68187cf06de23ea15ac2d3011a12e40a4810b09f613e427b80b9034e5aa408a95bf11ba156c29785710a5214ac2968127002a006c22e8109035e0f4c15a8591073e1aec18486ed0b7a0cf4a4c874d03ca24264978c1c83cb411448481e4925f30945f08c0718220f04ae54909a08a39bca16474da9621d346108c1d182a1ef634494308e9b10b42198c008d770f4c27184db0d4e1aeca8887bd12120bcc19f8c130e9a47442168c008e9b2f34497874d1b6e10946d7492f9c4a1094714474d82a2056c3a687812576581c60e4909921226e425894b1182619bc95e908b1f92438c0db8b80921352c41828c128f7b5444350c6a1136a305a2c8c4b90292042422e855b022a0b4c1da8421094a1a1c8e185bd09c6136c906920f0d4e52641a082f3208a16422dec3090e4a1bb215ac4e71d46183c15a872b1e663db47b98f6b0c42326215ac4cb09820c24379410b811a12e40a481a70172512c0c4810b06fa0ee41da84210a9a156c169812708ba510c27484e71d46481cb2890448217062404680b9097205240d3944b2d5204541698127002a006c22e810902160bcc184833b067e138ca4c82b508924cb4aef83b7043e03ec24f849b0ab6192ca0580a90d4e27042c8cbbb18461ef460b42b5811a02e40d382d3035e12e40a4944b0af61fac1db84210569163e6508c91192a32a41e0952c856b0b4c498410b85a6023425c8149034e049c00a81af0216042422e81890172512cadf88dd125e088415a935123e6172c2bd8935076e0ee421080ff093e057c48442b5831224bc11095bf11ba023425c8149034e049c084810b0172512c00d845d05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x10b48224cb18b02340485a90ed067a439c11390c0995b22f4097948905622b5c0c786bd259e0a9c0b8961f2b0e499c0d58eef03525cf41898327067a0cecbb584f71006057c0048cb7030e052c26b80c525ee41e420f8445199e33246668cc095af32c465a87af19590ac60979489120626e456b82b1117a5a7466e84b119c61584b7f9345100a1abc96388251961338e664807319d133766758073199533160b18165243a132424994cb102d32e62709314856332e41ac82a715ae0ac4b4e8ac900e62b12158c2b115ad32e648183590e522b5c346812f29125a7465c88ef11da32b44a88cc52c8a37546618cc109c21724682934911ba1bac08a8cc70cbe51e46654cb9ad3a1a3403988f711ea32c44a88ce52c8a37546718ce12692237408a8ce7120a33aa039c1510d5e0bdc0394ad7920634546898ad719720b5c1ac4cb99a32337456b812f117a1ec4394948919de32e46678315031e09f41568787100a345c25893eb2686341c2ad94f51369346656b82d505a61ec268acad71a2a3374274812f06b252246778cb9062a0b5c45e826b031e34649818d07097202348088ccf03ca0bdc13e8f352cca432268cc7cf0f0e33bc66e812f291232e418a818f055a09f46674d1595ae0b4c1ac4d0f8bce54dc1b894069a1310b42f18f9e9a0b111c2e484e109aa1acc1fb864f0c9614b477f4ced8636591266dc15f09ae32ca666c4b3260e157c4029345264e4b1c357842b19c91ed641587b5272932de346868b1a2d10ae1b8842b0bc653c49d647bd82321ef25cbc319237d2b5626b83f6945f4f8c0ee490395aa28bc4818b96920b19cc345931692070d644828903025e52246768cb719b6346419395110102333468284b905a60b5cb0f81e52c2622f2666c12f06b2336c68c832702ca0384684890512065444a958d0f1a2a54dc3e892152646333266dc35919da56bc85f8cdb2562209c61a90c5199956be1ac8ced025e522465b83190dee56bc1698cdb0e063332b94c32f2e17037cba15471a8e251dab4dc12f02c2057c06f8332a7974f2cb4d8826ae070cb4b2556e5a9fe515ab64c6810dd5529692797528f231174a5247038d1a1abc86287910e055aa618e9584ad3b0c6c18b8cb0a4cb1acc9329472a78b00dc9e2542d813a478a86bc68f05094026016942c99e30c84b2585f719e117162b885c48bbf42ec7f4823b21e50be613e82f921920a1496d85df0caa4024821829f21c542ce0c7831521660b9486b52f5831e4bd2b09ccdb199a063cb095587857e561ab40c14324360ee2b33d3e701890ac656389e3158a2b241589488a197526414190caacb353d416e89b5889226d29e4c32727124b6426c93c8a0f333ac3568ccb20f20be461ccc39055958ee0d595870d26487ab1bc16502c6128c26c9480ac3f06ac77781a90a0a002490e5619896e13a40978d392bfa59ec400561384fa4bd618a90ca8f271e4c97a82aca7e3007c011815727e1582e281857eac0f511c91f86ecac0712d496f92e306be2022b00d23f292a060a8fcc4df0d6247e22ebc5290c66175a7cec23b009e3e7406587470ec94d761f5935ca443136c3589220abbf14b49e655db894a0b14b3f55558a8615a4aaa8f9cab971f2c2f75557896e4b7aa81c1bf0a860e3c016851f2ece1f642d6955686a700c41a9405380a6050404945678a86159aa58c5090bb9525e400880a99a7334c0b45495808e540aa3fc7290612525aa1cc17b09b24f1a9e9c0df2ba14ede9c884a4a61717ac35786fe9f3f3e7c7834e078d5e50e2701c68d1ba937de25884291bee543499393329bef12c434484bb267d37b63448dd49bcb3c7435f8f2e9bab54dc2f587cf264e4b1c9db839c9af70c648124b1192b62c4266bd49527a52f3600980be94b7137c26d495da616056a4adcd7b1c0e256c4ae8cd7179a296c09781651baa0c4c3578e030962586499f84212ed534e6097947e99af379452d8d7b19ae380c258961909da1f3c9638bcd1af6381c06f8dd527f234e266bccd71bda10a46fb80e11799335e7018d7b1c0e58640858cd71baa1abc5e680df1a724fe4702c3191bf7209c61a90249af7256c4ae8bcd025e379419389b902c205946ea8e051c0613246bd881f25ba1efc52d951101c257f46fb8dfb2a6e47c4a588dec9af74b446bd55c98b2e0f4a802c425200955ee05b8fab11ba5d32a58c11526922c42a3ac3190bd61abc381546d96ee0c645c4545b8a5e5c2aa17c5392cdd50b628d97408feb48f43b48f9d09e61fd22b3c1932aaa159aa15c4dd06ae0fdaa0ed1b3223208f487253f7865e03bc39084d509b2107c2508166a7431c9cb4e533d9002093ca4c533580b6092c0d452ff985a576a960c09f017d4aee6c797371c714ae600b801d01e94abe2a185891b6d436e93190daa55b116c9375287825e057a942d2631775436e86d8bbca3df50ac8f75263a4c6308c33a8c16a4c719bc3398c18a1b719b45db4f2d89ce3cb27c9cf9321b627d2907d1051cd2397433a8d9ea3df27344a0867513b147ae336866f176d3a76b038e9d1b8a19d474851dfad025ca46b351d185ce08e41548d30a2f304b497f516989ce1c1cb0550db8cda50ba2a4c549244a1602866d0cd28ba516c87950cda0ca421c0ff9054a17f0384a9750bd8cda4b5c95c91f0a0eb0fbc06150478d624aba2f9c5f327ed) (ReplayFast.packedGroup 6 0x1abc4538899085225cc99f48af91a60b4c41988d3025e52242748877106a3e84457967a91ab1abc18b933e918712c43579620915f006428281b1002213f416b81470afe06243f588d511d6230cb288dd4906b139c39382d3106a04bc4dc83272906521cafb96372b8a1a1c00389390cd20a8c4b2483589ce236c3458895054622bc33488b90d62137c9f848339066234c674812f09d2004428284fd00320b5c16981892cf606bc25c81470afe20d2674c01f00321c9c67449d193a233ae1939376906b1fac41a4ce9864e4f2407a9636999b26e441949d1a5a633324d5c8170afd23864d5855f0aca23824d5c9ab0ac223524e7c9d10cda27724e5c9cb0cda275249cc9cf12b21ebc49c4ce7a21e43dc103905899cb10b44254ce385aa56fa670c4b91e593376a8793e12729333e35683c128e13336097967a9993037c9434cb7a23245140ff91b093931374ae249c388b20d1c25b8f2c937f12dc26f84708803108c1e08371272a272420049a988861734a1548d391a6211a4a7c66d2809234e4df887711a626a44a788a4935310a4664494f934626a434486af09624cfc18b8319196d234e4d184b1137e234c43b89c3133a10b445284ed0fa61f6cb7f894f0a1614149e986132871270e45289c31993262cadf88709387268c21489c3134a3324a9949c3aed20b624dfc9a310ee211c43889c3137d27261228237048642b24e1c34528c6262c21484b1114a13b43e789c3258e26a495889c9196f253c9e9891293870d14a31898b114a0b5428280190f9e1f4499392bf196e2694990891303620dc40948723131e4f7cae68245046e431a4dfc8a5138621dc4ce842d199a26fc4d249c39346267425889c2999b268c25884ed19931f4495f8cb7a5a224b24dfc87710e233244ce842d134626fc65b8491243e5754a7e4cc9933a10b44d189bf0e5e32dc25b89971e0e1f4490a9323125932de1a384591e5a253c65ac68b2089272635786890bd61bea4e3c6b127e1270e43b842d134626a435785e325924eb245fc6c3257e22fa4dfc55b0abe570c4c549bd84b203d24c9c4a9273525ce18b88ba915322a445c895585fe51da46dc0110046007c00c88988f8b10b44de89dd11b6054417f87c528ee11e4825493389b21baa46dc6af0d5a2772455c8572b4626c243bc993126625cc46d89bf115621dc4aa48ab91565a0c4e148ab915626e44e449c393861a2c1a28669138e137c96f849127022726a3289c891b7008c287926f12e6270c008850509fa006422f86732e5621dc4aa827d102e236c0d7818921a641ec0da913290ef0b4c43b4cb183b25df2656c4d10996129261ec4c10986510a56bc5932a9d28f6264909e946b137c96f491f872201c228cc519071e0d4a47fc1d52c65078e0f193be8f73049c004976480e701cc19187b9146d23de9c7866d276101ce3dc831f06460c9c1898a3d146a01cc51947b991ee1ee4191832706262b74576807315b123de3dc831f06462b6a3dcc8f706460c9c3dc8d4b1a8e1ef468e47b991ee0c7c1918327062623fc69f8d3b1a361abc991965b0f7123fe19188ff1a560c9c1918d6f062601ca47fc8f711fe0c8c1938d2f0d5e1a2c256831f2562209c4149215257e1f6c19e82d7142a1a8c6208d2d0ab615842b28d292cb2348247fc2a311ef0c7c1918327062613a419e833b05ae23dc22b84b72cca30f456b891f11fe243261ecd311a7e34ec6218d1b0d5e12c417b9345228a06f48724ad789d204bc193831f06260c8c47b84b72cf654ac19d833d259e2b5c6a58d471a3a1a3425893571a92137c61e811b004a23ec06c84d92ed61bbc210865f285130f625b812f259e30f256bc313064e0c8c18f88f705ae2b5c47f8d6f1a5e1ebc6b84ad785ae0c8c18f8313064e23dc22b84e9096e5994097967b06764b3c26f8ad71a5e313c13e82f7193230f60a492e318621e2c61e4c9982864b6c7dd912d0376432256bc327063e0c4c19188f705ae23fe9588073105234ac62087db09624d649f596ff0cbe348469492e1136923de69b8d691a8a01cc69348f59f1606ec82148ef89524cfa244c4e901be5244a44848909a6055424984a3193214042a981f504c5122606f949104ba09940aa925e85570aac15382dc85f305cc0b880df06460972172c18f062a435485b90e905ca0ac619d90e4855723bc158812f29124b3c45e82a715ae063c656868b05563e849a4932d011a045406c8eef007a507c24482f90f5e23b217cc12f259e023424486bd054e0094188937505f2331a244c8f52dae339a155c2b1117a04bca448ad7031e32b434588ef054e13a447f88f711ea32f4670895127d612cc6728805101a0dc43c38cb105564db46778727064e521c81042ab91ea0a9c189969d0556587c67784890e4e3be2658c8f5054e0ab4189969d2932587c67782830e4e435247fc8ff031e0c5465a827d196132d666084b31c4a333c3938327000e58da658c2ad0f1230d41774cad99d60c540a8907891ff159467087af198123be158812f291222f41538ad7031e32b400c802311fe23dcadf88ef2cf224040d482830ac209f48674cad917a04bca4482b115ae063c35e92cf03de0a9c6568cb126924b6c65a90d5216e0c4487282e5060a32f265ac12f29122b5c96781ef067a0cfc0b280e1196a42cc97a4cb599d233ac67285610d16)) (q (ReplayFast.packedGroup 6 0x490c280954e896712cc3524397895a0e5a4e7c4b71721273626e96c293971384b9349c7811e53821aac03306a926ee31890f11e0d26dea1981b100be493a4d9c54d03a65aa4ac449b1825e54ac41149af867605924d6c03519fd261e01a80a12b51260e0eb963292ff149ca46816892f701041b683f329aa2b2a157c259055d25ce114809b2ae125b60888fac92cb0a2490c494b85260a5c855436389ba0d8a48accbf22cd23ae10a88eb03660cfc19d8941129607bc0fa84f90a02164c2cc82652b4200d43f589150af5258606f9770929705cca4c89412b4e07bc00c80e92439251627083108b9f173c803494182e6002c00f80a724392486a4c926e92035dc40f7815502c523ae10a833b11d65dc406f890112420c4249ecb0b163a51945a749218112020c16b82d1124124e6290954a924327ac48ec9fd28ca27a248ac0df0c962454323491982760b7248ac57f0886030a480c21511d6029c0fa85930a1213e419d94992ee203a4ad39761120204bc9bb84c92bfa0cfcb648310921f12e4043814892030854475977101be2782475c33b042a13a40b184c909a613640aa91bd04ca07ba470c1b504de1dec3ac873323ca13bcbac48db84a652f2469c33b293122a614f9166913b5264021889d09925d34093814505ae48ecb1992de913b010ca4c9377023d220e27d936890ff18349fb487d865e18340778cd727ee1c147a948778d621c8c38e4833885a37d23d9cbcb17561bee25492bc8cd7088c0d592f48b6311242bf4483a3c21bec8e3442b8f6620a42154129890613a4094850f0a0a20cc43e812f110621fc4b684b92bee16c434c8ce3108516c6094887d0b6213a4441887f12da12e44e884c910ee26e44c195c512ee19b444e866b12f522767d08ce8910716c4094868b05a6252a43fc12910fa21fc48785b110ee10a409784b109da37543e787d1130e4c9c90a92bf064e26e49bb81651306132406495c52a1a25dc25d8a1490ff21f40948835108521f6094886e90eb5a0c427c11f08ed21261a280110046047cb418474906704a44b446fb88c240e2241c129113911ee1e0847b09061bec3e7847d09d91e8e1e086a92a5916c64bf81298252213c43f81290f46274c46985b1116a26e44ed86af10ee20d448c932f0632401441689b725ba571ca9b89ac8f47234c2d8812910ee22d44dc89db0f460b4c4b08317106601cc2f58703128120ce9bb84c909b251fcade45b18252234c43b85b113a621fc41984b72b8a130426489d1116920ce4ec887f10660bfc0a886ad068a0d244e6845509523c1c6e487cf0fa226dc3c792bf0d8a168445a884f106a111c05c891907ee240417e84c906264dda419c429109e3e844d645b18252276417f815110ee16c43d189c9136e11e6a3b8ccf103e11e43e2d2dd2a1d1e8e094887e8b6304a44ec89cd0d5a12a495e8940825321dc46984b1106610b427687cf258e212c09485b1110e26e442d45b190ee20cc09484b1085a13b43e892bf0b62220c17f947710e916c62168883096213b43e892bf2da6217c05c8830825321dc41984b1085a13b43e792c710961f4495f87a3025227743e292d71392273a094c7a310ee234c09484b1106610b427687d1257e485442485b1139221f4ae389c905ae59e428784fd0cf6238445491ef235122a617b82ff128916c642487a310ee234c09484b1106610b427687d1257e4854285850f0046007c28284fd0baa22a4097832705a64ddc0b282870992571443e883528fa07dc17185b1021659e422591c905ae2382424c7a310ee234c419884911d612c421684ed0fa24afc3e793270a16143c28284fd115204bc41a832726ee059426480c92b8a236c4dd95fb123923ae258842d09da1f4495f87cf264e142c287850509fa2724ae388db135e22e41b8812f106a0c9c48e81650bce4b9a46dd1ef25ad21263d18877106610b417984b109da1f4495f92151092272443ec85313ea1ab450a484990a651dc42447a391a61e8c6668877106612c421684ed0f9e4b1c42587a310ad21ce25c8345068e0ecc1da80912cf91e8e46987a310e621dc4698129106612c421684ed0f9e4b1c425844b09c222ac43e89b09157139c46d487d90ee234c09484b1106610b4276855f06e259e43e792c710961f543fe93270a161414307887d106a22ea43ec50b003e07dc82489210c621014114912490e7234c43b8129106612c421684ed0f9e4b1c425850b0a0a568cb3c88730abe4734392860f1176472c0979489209121cead188ab1372229a425c6af277920ce43b88d3025212c44198873109620b496e84ed2a6e1084ae08ce4909722c409789b913ae1a24a3a89152912212a439c12910f920ce094887713aa21cc41989b290e712c4b1f87d1257e4b4449e4833825221f409489d505fe1ab446982d313922c444e59782825320cc469887711d621cc09484b110b621d44dc8425110e1abc344933f11860c5c43193d310d521ce25888830d5a0bfc43988752c7e1f4495f92d110cd21ce44184b1088e24e43e8953710e6259443d92bd10cd25960088023023e3eaa49cc3450692485495f86c5142a1684915887a91d720cc41848db9372271a457c4df068a0044011811f08e1226634488c2906b04bca4448339066234c43b8835115e226434488ba91333e8416988bb09620044011801f0032) (q (ReplayFast.packedGroup 6 0x308c25882a30d16306425b8d17023a046c50882d7027e35dc252855124ce19ac5d3945f0682097410a83109a7f1c5435884d9166e4ddc5f94d3b84fa0c54881930d21950d7627b84d1098e538c96f8015020e0d7447c4d29a8564b8405c93a29a431ac426c8d21177a4ddc5804d218d6236841938bbc936f15544db4a778e1246d23c9ca770f25346661881489a2f12dc948495d82a2257496b4d158cde19d46fe4d1389b24dda683d0bb048a4502677c535298d32f616a8a8a99431c240b04a77848a08f43d0cfed127644023aec45d25591d6e12597708eab092c5bd46f9846e09ca341cec71ed211847ad45198d7e3d92243c1bd02f91166009861684ab0afc12a8eee874b154c12b81b08523072cac2428d8456121a059c22b2ad500be0178ecb051a5adc059428d805e3b2c059828d03ae4912146cf0f1dfa3a940e3802f1d9602cc01f8219197a4914a098ce50316515c91481c91e223b0428a8f171e163bac31585190a8605feb8e85688167116c22e926f1e023c140178ecb08ae0a4422d845d24de3c040598ea5005e3b2c01f8f051dfa0d4c78781c702fe0a321a9c1d70de905fe7528efd005e3b2ca098f11041613442618f0f0c5632f40908d951b4e3304a3f817f0d0636ac35f8f168243115c24a848b07720eec1f593e281673c140178ecb282604847888f05005e3b2c26884570986075447f80b324763c5c3798ec11e161afc14dc4611b8104860178ecb03aa0482148c291287e3c5a146cf0f00ca00bc7658495091648ec78583b9071e315a090c02f1d960a3c1488ec1285e3c5a059c03908ae1174090402f805e3b0453b86f8805f0a6c78786f9051a134c22c845d093200bc0598eaf02be3bf40e18cef0eaa48f40be8eeb02e2073c02a95f313fd05f62a19758816702cc78b86f908b6115c6838680816702cc14681f9005e0a6c787851d053e05f43ad87a10df20e9478583530716040c78643a58df20a3422c845d074a3bac0b880552be502ce14681f9005e0a6c787851d053e05f46508f0b01663bac1d2c29b1e1e150c0dc86f900761d743e68755247a115c77e97591d5e341c1b58389074a33f43178f0c9a0f13fc66b40b388b2117437c803b02e2015401281cf051a115c66b80b324a213dc37c805509a612640d782bf02ce280a67ec51d0372150c2b44ca188ae11844fa429b8df20a340fc845703b654e478580330a4e328467e8ec105c23c5c14f817d0eb61e8492b835307aa0e2414d949e99fb328437c81db09a612640a180370126594c02a8eeb1dfa057c0da8a9899431be4146845708ba00d405c81031e1a328410f8f0502b23b04090c1430241328637c84572a723c2c78883d914ee3b0437c84572a723c2c17097551e2d1be677e8ea500560a340fc81c119de1d543ae8757247a1f343bc86f91e1a328478986271a0a09cc7758223046a3c244eb8f0f0a3a0e44ab34ca19d4a1be4786802b038233bc3ab8779051a07e46508f0f0c5e09e2650cea50df23c3401581c119de1d6c39f84570a8e328467e8171001e3bac026806d07120e346d78f0a99433a9437c8f0d0056070467787570ef20a340fc8f110c5a09e237ccea500560704677875b0e7e1be4757804b00d11be675286f9197a3c3c650863b0712103407f845099433a9437c8cbd1e1e0e246838f128df33a940e0802b19de1d6c39f8ce91d5e1d5491e80ff1a2a3c3c6898d170df218eca5046f99e1e1084752802b038233bc3aa923d09a23c4c6828eeb1e3207442a6805b151a06b432282bf2d3e32946508f090df2411268bc61b29423c4c68286211dd63c6478881d12b25344e14681f91a2534560e0802b19de1d6c39f8ce91d5e1d743e6851d2ace3c4c4de8eeb009a01b2689c3d507d625fc7854d078056070467787570ef21d5491e828d03f2341477581d10a9a341c788862104e6088c11b92431d5d341e29486410af93416118957299df0a340fc91e50a4a147478b82e11e1d32f622b8cee94ef115c22e8a768d370e3c34d42e188b6115c5c8428d88ae3bf414682e11e2e3c6436d867e85c33bf417082091e220a346828cbd067e3c62682c29f19ca3b0265ec28d197a1af41874cbd88ae0db47858ce51d8211846e086df1e310b8677e828d1e320cfc1ac428d851a3c3c0e18f05040e115c170428d9e0a081c22b828d1dd606d4170c8bd102e0d62146cf05040e074445e81c11d4a562415f82b91e123c0414682e1197933f622d84590a5233f2681c035092a122c04c809302060eca677c389071e0e4478593dd1e1933a6025806c99cb00f4bb94ce3845e238266bc03508b2117404e96cc999f122cb244ccd8a8a55943cc85ee81e348c4a1792de8033006400f80f0997f139424a841109b50cc61989699066d2e46295868092271ccc3f8488d8d2249da431c4b125924eba41bc913111a20dc09480e100e605940978862937b027407f840d00b626f25bfc4a31a052df61218b7c8d3700b4bb34431805a1a6a1cbc431072d25fe019897e8e070c5c3814acb8e4e4f2250ac3272c6d01ee03d971e93bb01e45bf43558a4e0d524b9c1ff12e5276e12b95868baf16342eb45f3856e0a12291c3cf0be50d4e291835293b300e4bab49d783a256622dec6510b792756875812891ff00e447f459d843a511a056c0ad0b39274e9c1812893a356d409446a58496) (ReplayFast.packedGroup 6 0x1a5409488b900321c540b38d3f05fe1ae435384d1098e139c362881f0f7e35bca72964708ee123c28985492c2935be699870900321c5469f816709b21e843379323157911fe3c984d90e120c940b18129117252644008161092611fc38a84c7299649e2694c4d5098e54ea55ecb5b16ba4b4440d87db2d46205c55e48fd8d6e1ae4305948a91731c54384879309b22164a48882e8f271c5469f81670d4e34cc3c988b90df62c3c3d78b5c91731e4c699871502ce34fc17f84d90d4e22e408c88fd0f4122e626c817b15591e4e3c98d3300321c540b38d3f05fe1ae435884d5155e2ac425892d11d4a207c4ef8aa925ba4c0c2768aa7084234a23c9c709064e1c5435b86b108fe1364263816129321e4c2498139100619f4b07852b252206c408f8819117134ce6b7871509b234ca6b7c715153d2dbe5b78baa9a9719bc2b08de89a2f19bc5584c39a2e2438c8c691d1222d1c461558ac680331c5438486b70d621364263872700320c9c61c847f0e22521c0b08163094604e438f85fd025235bc07a8a77252249e261cc7090e2a4e8461c92789a2705c40b9825e98731c24393801925b2124426c887d02521c5435884c729f6352a44bc6b70d724b54a4547118d6e1c2400c847f0e4e1c5435884c709fe19f438892788033006438a8d3f02ce225c5c2cab10f5e2a8244bc715003244ba44ac033270d1d4613e87b280331c5442c86b70e121c9cb8d84d5274200643a892d48f1319bc3d047518e2a2a7c384872706421c540b38d3f0d621d4433789df05a20d0418885c7153237a42ad85652d662a9a3a8c71509b21e8238acec71a7e059c17f88950e121d4413e86b7050a1ebc26c8ceb170a2e9435c88970e2a1e2244bcd3f02ce225438488970ea21adc14287af09b233ac5c28ba50e4e34825c2c1671a7e0bfc38484d919d6225c44a87510f5e2e1445988b50e4e1ae435883250bfe344ca4585c72eed2e1645988b504fa1c9c0a886b70d721ac435384c72e6245dc5fe8b85095e1ecc5d283250bfe502ca4584910e0a305c931811928351ece18a818f18711d4626c8ceb0d6e1ac435384c705fe05445e792d10f66207c68b87511b4d225638484d919d622540b38d3f0e12136467588970e4e224417f86b10d4e13442738ec7175654045dd808316e64cdc86d84b71a9659945cd8b6f031e0ac4bbf4ec785a61c226f4d30f25ad225e6f484d90e1233ac69f8167112e3074757c7af05a62c4244bc1671a7e1c246f484d919d61adc35882d30d4e1bec2638285112e1ebc60b8d17022a283c13e82ff02a23abc5fe93031d831f443a5815a9d5f22cc46e810b180e0c442ed85a922d9225e17f8897179e1ecc25892d11d4a207c5028bc725ba23749818bc49d4b10cc82594769bd31c2426c8ceb17721c2416984d919d6059c69f8bab1776540450184b101062dccb7f8561100e411495f84352da62ec40858b8a9b4f04540ad4d778b0246aa699c17b225d1c2638484d91a660a9c16d4d33954a05ec5834a7780164eaa496c2d514391c2653b84c70d621adc68b811d0236045425b95c5125a0c340b38d3f0e122fc4337871385fe2572384c2ff0d72136426a84d1098e139c097817b26ee057c38487150e260cbc90689b7127601746998a7b13424dba699c7af283a34ca53bc92d0d620c340b38d3f05fe1364353920f0cfe29dc5f88bed023223f2496c6b1125a483c33f86b1061a059c69f82ff09b22ebc53bca7726ed24b6495892d0d6e1ac426c84c71a2e046c08e8baf148635c609788fb26dd35be19387270d625444a4c8341001257cc1884d69ab764c8a6a5c7270d72131c19285ff0e0a522a00cc3470252274c00c85fd083d35260c790c69a7f059c26c86a71a7e385c6c1866f060a1b0c40d87db17aa12c49e7817b1b9d34fe26c8d3f1a9233ac5d64d4995e234fe0b38d3f164a0c1426c86a70cde12c4361881b15461f6c0bd93cf160934fe26c8ceb1a920b4c69f4d49860a1a9c361866f17c134fe40d87db17c212c49e78bc09a4309f49614d138e4e51ea650d1c1067e463245cc1dd05b91e860bd8ab08f27136426381612932124ca714711864e5264a4394e28e0b14c469f416789b21c443828ceb0e221c1409784d9194234843588e1905ee0c3438281670d6e1ae43539703050a37a413e916f0f420c4c19792030f2635623d0c7051a261c42382c1671a421adc35c86b117e62f8c17b870506420c941428bd1174e09f43c4c33b22de44b411582370f411c1669086b117c60bdc45c8bf3116e1c440b386b70d72131c61182d3050a2f44151827d183212dc68b8705291614c43c48c1f1a7f191c64cc52d0a564b7a3c4d1852306188489a47058d622f4434584b109a2139c38282d7067e04fc6bb84a524ce3262388cd210d6213645938b3715660c9c5b48711162a34fc3c4816113f604aca488c29062a2baa69fc6b1164e2acc26c86a7186a352c98447118d6211fc55941678d62352455986b709b2059c0bd828482cf352469f87110e2a1ac426c81671ad22c520b3c13b059e059c16882ae9ad31ac46a48b69164e348469f87070e2a1adc26382a316be521ca4c92912996047a6a5c31515d652444fd4d498e2a34fc26c93770d620b4c5e886b10e2a13649bb8be30d62348438a8d3f09b24ddc38382d30d6e0a1438884d1098e139c13e88b71172)))) (q (q (ReplayFast.packedGroup 6 0x49440628013013e028c04c8d03199e136c24d83b29e1b348c62d8f0511953c26a97872906820c241688d2304ba18042fd817105720b140948929248a2a6c1ad8c5b0dfa3c2417390611e1743fc10491289e132ddc782c1791e03418469d907292531b9436a89289a474a6447892971a453bfe26f94ca9dd7110420c4eab81be522417c84890926205c4578cc49b0f003c0108126925319749a54805a6a24c421adcd8706b62a7c775833f1d5624a440287cf01060cec1698b7317562eec25884ed18ea5dfc9a18421284e4d1a494d2c706b624a477593a91775361e1ad8d8717713bf6b02959c9dd724fc7754ef9802a00240934eeb86b62efa765c0a12b4d35a608c8d689d8f200490e4c67896e357a62dcc5b18cd361e1ad8a9f127e2efc6c38eab9ade0b4c5d54d8786b624fc5df89290d5e2a7c501815105e62eec34484b1139654a499f8b9b176210b4046966b17693496b0287252b3a43fa691c64b0c8e1124af7493f867602221adc93f06b6279c9e9912e927f0d6c4dc892905e624fa68ec0ff20e924fe5818ad9127e2bfa648c0e12c61251e01a89ad19210d6e19d835a927f054434489ca924b05444e5490783de5dc43d0c0ab02bd0d6e09789b912520bcc0b0816502961e841ad8947127e1a244e58925120d272e35781e106325bd49fc47a18252038441d435b9a3a04bc0b084d702ca52644dc89291a46361c15392b1105a4b7475587a1291203bc4008a49085210942168a45148e29341ad89ca8f430a9c519882301c2349421280b70f413aae7838eab1a5612c42764eab825e05842649499291258644fa4d879a3a04bc75594891b0d3aae1698d1a9b0f0b4c51f4d239a5e52245294d1d825e24a44dc92a90612088c0f781e1067e0b4c88f946f1a463602494c92712522eb44dc8d9314822bc441a812f1a3a0cec0b28823136203240708d8b1b1217ac7cf80b7084a361a6f4cb99062e2e3a6b7c3171759357e26f92292dca28d26a1c4df08ed34feb7292de9a7707ec0ff90a69a6b1634319928c9a67348c68e83171a35348e18c831b1ae5319e633906699eb0034088927e99532b040ff9002991b082481b4c73a88615fa634c01b001a02f2633d147040643d2630c00b1fc5316e62d909103f6446a62dc1ff2965314629c925a989b31d47ab8f551f6249cc0f74c458072060a621c2850506142400d81f4986f130426586ea970b080c80d4ac1a026402c1048ff8957b0c5c47b4ab98d1609fa533cac115720c6455d4a37a8720abc0b240f780a203dc07a815526ee31824aecca30abe3232467c50324c1232ea368b70918f231c6218c45062e313a463c8c706320c5463648c798ca0c6c63f48b9a5620bfc5334837917220dc63d8ca918d2519462f48b9906e12c445c88c718da1ebc63148c7906e12c445c9651118e30dc62848c7904204bc41b84b11172054417f964f09d21ebc18b92b1118a231c50b88f7104e522462d8c351882115c25b89b105e2599419d833d21ca08948a248b998a64d5c63f4837904220dc2c788b918ca233c4668c5318f21a2c337951d12ba31cc05b9510917304bc19381650b1e1ab400387af0df6232c4648a191362319a41bc821025e0c9c0b28ceb02a6055426c8acb0e4e53e4978871d0d0e1a3c30b8287117220dc4aec87d143522e64108ceb09b20c9c393871d0bfa04a40a9812f25e21a3c1438acb02aa185c343816529f21af406c8341062220dc43e88cd2be521f6097832702ca19a4003483798f631a46268d3b18bd119e08c846690432de454c86bd240e2dcc5bb8b750f5e2e1a3dcc4b926e116462c887b88f43350c6af8d3528ca348a3c9cadd1a8e28dc3c98d45121a20dc6a08b9f00e626c23c9cd1d023235043c989051a611e4e1698adc8f130f249a747818d1250a238ac07326ed10ae34494ed08551c26b0281f08d8f2e845e1831517a91ae68f492a48d6f137cb4746a782760ca467a425384a6014420681010d4d16de30e85b68d4f029c07a45498a3a07148f2453d89ee3aaa23fc1290c264074307435d8a6a086c8f3416783fe08a44b9941504e5006626c81671a7e1c5400c879306ba21f423f82ff0962277c55796bb1d4a2aa223fc79306ba136443e871515610d7669987151a7e059c23f8b851a661c2400c87151a7e059c35b86b109b21a9c26382d106ba14f435c87a10cde152235cc4c70d621adc38a870905a20d7423f8d33003234fc0b384d9252212d43d0866f0b0637a22a4d2bd157914f6253929108d312a4a29435d8e2a048c35b9271022a152434a81291a6622e43848793064a00640b384d906ba124c25a846908d60b3c2c081a525de14f40bb87891a66059c69f82ff054a1e0440d93d886bb059c69f82ff0e121c543c983250d6e49c426381230d621ae445c81290d2a1b1c273835d0cbe04544ae46c78246144c33e81a529c6041c16745498d2a04a469988b90e121e4c19287150d6e1ae435884c729d2152436385130c16522c0d282cf04be0b4419f8493026e547c14c94e302451b1e2d081671a7e0bfc0a88d6f022a056c699871502ce34fc17f84d90d4e1d4c41087890d8d35be2d084c71add15262d0812911721e4c35b84c724e215243058d6fac8e34cc38a81671a7e0bfc26c86a70f4219bc363881f0f7e35ba2a4c7090f26481408782d10d6e49c435894e90b42) (q (ReplayFast.packedGroup 6 0x8bc0be4f9f9d6a3f4a0bed25902f926ae39480a913563f647cf8fd29fdb002400980c49fc701342a194ae9f4f3ebc1008fa69fa722f47f68fd322b606e40e290c71fc63ee27e9c1c3038206d47e98fe321d93fb68519073038e06f47ca904f1fc7040c02a8341074a19327ecc729015226ac40b892901064f9c97686bb1f770c741434f9f8e52035c75a4f5ba86e07722a7c6d129ba191c2a8854f19593d568a28f5382b2407a7a8d115046e3f9279acd43102d22261a4888893571c244d54f198446565c11690ff218e08e48a5422d845a43a411390b6845b0894116911e9e2f1fd43bb4f138e8e1df2788c4f10bdd3c3e67381fd20d13c3688781fb227526ae06b87291d6a26aa77fc54d2b125b640824eb5ac5e3ad4b4b91449d6b50840fe9072935702a475a85c9135616e43198711082e1ca4a0088170ada24a422d8512882f0d1c1a4841702513ad64d580d701521ca43768eab0e22205c04184df12521bc414284d50d7611b41fb92ec9357035c05486410e1226ac75587118e222a6a755d0cd1d563ad40fe820b20b93ad6836820520a13aae866945d041a43ea4d5c7290c82110409484472802205c2b684df0de2116c9a8470983ae0612127c0a1252e5d8437840d781ae02a4394824f1dfe137c97e8709240207c4a488f08849f3ad4478872901ae3ad43728ca908921b9c3698fb11d62191c29589ab0a02516412781f493573ad406b86e70da63ac47d887290dca32a422486471356093c0f7960501520cec7558f09953e2ad45509465154526ae29587291d6a1b94654844913553ad675a84df1dff02a493c4eb58e523ad494b86f09d6b035c0509760820302840804eb18e52111c2e4905f0c95348e05081f49a0706a43f54ca991e2192a127c00b015629dc667938a81af02a416e872906120d042e586ed02e6205c26f867928fe135435a8b9f049e094444480d70c8d2e7e10895b895871ca418480a913a647e493c4a6782e6125c30b4a5b8c96151c327492989be1acc33b86ee919740f481f81fd208522b645690b103f642ea456c207040242b2444c3471dd604a242fd2ed1b69201639492c527ce172435994010d021bb224bc6010252513a22dc01d2b49035e2b69350815302a419d80d6863b006c00680c4848f32a47fd4101806a031206bc0a90202035a120c1050fd6112463941018e520b4408085cb04821bb206bc0d70e520b44054831d063e07e408081f92b3a1ca4123845b092e2dc22d3c22f2161125eb118b7688b705e422d8179173e0bd4846424783f256745b98af12c4e2e6a121c1232df22012120c0b52c65040619d82d12c0d035e054831d01ae040209bcb99172a51e45c94101863e2a6a06bc7290b960c24ac08a3d0dda0884adc94a705161ad406ac45714b502a639480a901aa192c07f872905a20d0418480a901aa191c0c28d23256a54bc1318f0e81ab02a4394834106120b4469192b50dd21b9436a85c9288e0354a97826315362a74394834106b6098c18480d71d6204048f480c5001a00d40ab810508824c72080c02f1ea2090c75a40d7919605e4133906f048e3f6206ac72906820c242e4939f0e5202a406b80d50a9a03fc32640d581ae0034394834106120b4437286e90152348c179825f0b4e124c09d94e301aa2a6c558835b02f204da06bc011001e170c39483410daa1b9405482d126961a4432e82b901ae0404042857f0c99035e054872906820c241688d2304be511c06a80d715865dfc12086c1209e08b483940d786b605e406b445b84ce41ca06bcf95209e06ec83940d586820c2416892b5117a299c63a40a98e520d0418480a90b924bb477f872906820b4442f80d70bf6340c06a8601025202a42e495c90daa1b9437480db06b60bcc6da849702f2554422d881111124d2a408c5110d223c24012445b801e00349a5815708b64e6224bc137156102a63948d03015203fc32741378f0a2ab2054c0d71dfe1ca41a0885f06b6340c18482d11a46061455880a90dce137c47986731e0205e45c040a995620b4418481850c76180409480d50bf617d41ad87290152135436986b311e619cc09b92ed018a003493786fd027b0a5414b9006826f0fdc4988357115a5cc2054c0fd0c76180409480d50bf617d415786eb05c214ac2bf80a9016e04f40108137111a513c14082ce827b517c08f85111f561a02054d5c9018a00340208157199e02a424d83b481af3bfc42f8d030e520b441a08309256a04f422080d7092e3c340c2864e892f17e427286e90dca1b542e485c327e220440ab80a9092e1d7449484992dc1204601088110d223c26140865c827b4ad439482d110be3bfc7848d03055e0d04184861909ee151c3f993e71e1a1ba436a813d0b4e005400d80fa827b126424e813d0152029407d4f098e520d0418484f90b721fcc7864eff8e520b4468182af256a13a4a4c92d3187e04ec9e990bf09a604a42d386190a1a259497e94a710460b3c2488efe90bf1ca41688d03055e0d0418492b5117a2a6ca4c92d3187e04ec9e990bf10be1364af28f0925fa18642d3c5030d2e169a784d3d3027630fca4c8fad059e124434b861909f21434a5388232ec620642bf87ea9a071ca41a0830905a24ad4a978f09248a340c787ca9b1e1b1ca41a08f0d06b5340e37486e50daa17242e186370c66041497680351b6a) (ReplayFast.packedGroup 6 0x172ca2382411d6a22f475186e30cae4bdc388488b8152090c2a782d7026e170c2bf85030b9609041698fba8dc7170c2e586e30da21714a2c485fa2ce42ac0e08fd68a97153c054813d05ae04dc12185c30afe152c281935f04821ca404081430282051c61e8cad27165c62388ccc3198232ec21785651969195e66c82ab1729194645e92971d9917de25b81431e6d171625b845729964ee22dccc57085e316229bcce70a6e0804786454f84864a5c2a7456b9d6a22f22a7c729015204f416982430b960b5ca238f9e8a6f3c3c84143398ca21a62121c729027a1bb4054833909be529c1a082d30486191c16b96850a6e3f4ca268251173d14de0fc8d231d550ce60548729027a1bb416b96850e52090c32380a9027a0d0432784410de21ad41698129067258b430c825105ae3aaca268fd286cb051c81543398e52191c37684f70a06141c2fd85f70d02137c25b86f1067204bc2a742438e5204f4376824101520b5c09b940126be15fca2c854b09be12dc3788cad027e53249c5424181520b5c09b8729088e4f9c2e48a5b048504f609b8729015204f422393e70b92296c2e4872905ae090a09ec13d06121ca4054833b05ae0b4c09f814301125ba412088bd06ca20d42b5816501b2340a1b2c5371f9e40440e0909484831ca4054813d05a64b6c18482d72dd20cec0448143028a04fc1b2835b2b7a116c18e8fed007a4a94672939310464e7c05084df0dfa316c29c85b92b1a326475182408b73191cac8885e86cb04f418481370e5202a42dc92930daa273c14bcc61254904f605482d3027a172409b85b906124a4c05487290daa1ba480d82d7288e116c18e92991fda404c14b88bd0cae0d9419d80890b8a20d409792cf035230c43f5429786123fb418e845b05ae511c36a86e906b60cec04482970e2214e441a88c718991c4616b9447201a1c440fd9017053e44ca388d44711a50a5e0bc8711111647a461882971f12418c0e381bb20ee563482042979efa23b414b8ffb038e06ec800958d1fed23b683881c703764284ac6904c91a7401c4a5907c91173af476982971dc51c4676a8ebf052e3b921b2c3090b9216e494987290daa273c1b28cc3198e33048e28cca827b1ca4388864711e204f2402c53921a104f640287290e22191c09e844701520b5c184833b0112491407f81031fda56443f5885f18b622f242fc25d2079201616980a88e2302a416980a9026e1c4416b95ef25311c4639480a906120b5c0c281370cae1c441ad813d0c76110409484470dfa116c18e80ff02063e8c87e833b18b6098c5d49597159e57ac123829711e61b4c373852b23d215fc0129459096e532a388c78b2025195e18482d7030a0cec044856b1716171414284fb2c15171629b96a68ad720d448082ab1e3232ba09ec0a905ae0c2409b87290c9e192c52d8ca9030a15fcaf784fb09fa13fc295833b05a6022477f8285027a22f4bbf853712a220d430c45379bd22e32121c4e10afe24c429594b6826f1ca40548fa105a612e4224932d011a027412193e70b9202e405b85c503ca15dc758925b0a6e04dc9a481492a9a04b432b888b004914de12185c908921ca4962880509aa50aa09bc5370e52112412185c90c964f9c2b580a9016e3e8409b89b9106a186419d850d104504de054824301721ca422485c524b63ac42e482d327ce15dc25c808d03ca04dc32b888a826f045429b80a9048602e439484490b8a496c75885c905a64f9c2bb856b097202340f2932d013a3e8446e9351073e4c7c07d865f2c0a04dc32bc35b0dfa3c1429ccb7704fa2dd229bc0a9048602e439484490b8a496c75885c927ce15ac16984b9011a079405b84e1265a02747d084e501c21e241e4837b06ae201429b813f024e069c67280210cad14de07084e1029243f4096815719ee4c54369888b027b0d6c37e813d11e5090e4da80a881af3ad447640a984860c2406b944d0e52172c376853902de02d40578a3d01520d045619633102e260c4948ff90c8e125c44493610671090e06b80a90e52186c35e89ab1e6a090c56285370e222a6c0d9885f221241f489a82790ef61de43ac87df11a650f4a9091e523fe45f47de80272306023c9f248d38a4214948c191870b9216e4949485f91a60a0a29bcac904fa2b1a121d00b1356090c29b85c90dd2217c40b45378e5202a44d582432026402c1ad8f3501ae23cc37e8295052e091c40b92ed007a111c98f811f14b634a480e4243935656f4805835b1e6a035c05487290cbe1b943c582430dfa205c19d86790cee022462d8537088e4f9c05b8fab0c96076c0e885e1020a3314824860101be2ac455a84b10f02537c357896a998b208ca27903e8a6f035c79a89ab0dca0d6c054878b0dfa090c19d8c5b0112402c40b86770cf2115c37386d32b7a1ca4a54845b063a14dc238848d23d2331407f864f0c960744a2790499e022b3e1498ac123a207ec5674cc5998a055c26d95e1207f514455a503d8fd6231a80ed5bd00420c749a8931ea027404c142501b8252222427280e127e140368299107053e4032809c2830d66006c006931f0189402e05482dc848726ac37386d32b7a1ca409192ed08da546422383f714b60f2c1214f35935648a4394924524b6314429793e725da3cd24d5c729135600fc801d63d28ae1bb27fcc0ff2826193a7ecc1bd02fb))) (q (ReplayFast.packedGroup 6 0x2d7457d866f155a3dbc85f8dc916a120ce17f8ea516b520a60fc831086f3225c1bc479781de059225fce05265d0c3e18b8bca85fb0f54120c24110da20a461c830f05fa26544cb893106b21e5c72d8e610d5e27d49e98d53180637ec99742fd861e31dc61c8829048221b465d9701132a265c1ac84bf05fa1e5e196939713e90bf672f86ad02a239846578d5318060bf461a88270dfe55042f08e53083a27d225fc1512ed239846578d5313961a2472e43fba93220040b2430f987220a463b824110da0c3c65d97011bc604bc72d835913ea0fec25f97291aa6241c13481e1061643ca25fc8331cc21abc346933f096239721fdc435085a39049808e52861f09044148c3918ee21b465d81511bc632a4626830f025e397c1ac86ad195e354c18a82fd03c232743ca87971cc24b7472e84b109da27d4483911922163c0c38784bf083a44541fd8e52995f265c4ca8cae997724c44364ca993a2378c0a8899512625c046548caf959e27d2654c3591aa6327499c8e60993b1a344e54c3990522fb20fbc00b03ed25768ef8d6490670c5c730482998ee0904436882912ba0b4c0978327137220cc0a889f5106a24c448383c50c0a0bfc0978907064e33ac26c816529f252644dc867f06220a0c003866f187118166ff8e931206359c18a8604878b37f47488d0d1d2e359418a83c48d0b3a4c6b38e8b0d0a39e24d5ce711d2235947448d0f1ced2576436824118ee20a41698833182a305c5e589ab12ba30624d5d605173e2e8c5c9826903c23492419c72710660c9c4dc89f501725dda419c2d313ea305c5e5813718321ebc5db482990da090463b8829135627d4097883505a620cc74a8e011d3212c464e84ed0fa61f6c64fd6ff102e327a64ece95084210b464e8e8c906720d40978a4b09622b0c41692dd09da10844198c9da59e0f2407094b513aa057c20c972302a602dc2a886110a1a0092419d72f28ca20cc5884ac3a562316c69b4a4b9bfa51946df49ab90da0b4c4fa8c15182e306c5e584b10d1226ac35783172a522e8c561933e905327d463b82d3048204dc4368c77195220a441bce9b1c023a643d78dc2905320d409b8151105237f46ff8d370d12292c4988cd4905304dc0a894652562209c3a58829022a370417f815a90534ac441487db28ca04dc16b9349193a20dc6df93eb1b49327674b8e7927d63272654cbcb183651945db4ca796c21abc234887910f62c3c5b091b7155a0c5c191933f13ea108441180df0cad31de598927910da21ec43c8aad13ea02dc4254c5ba65e4fe43448e9098b31abc3568e9a8e371a54190872700321c6a62bcb610d5e2b945ae8afb06324e9c41389f5257e02a49688b5e989b0bfc72f4c03863239821e2d6d3078a0bf25d4cb5d161e2bec3d78b5f13722ab25cfc4e10612174cb164b47862a4092120cb2104822f745638e12959f111c3eb4ac7906a27d2120cb2110da384c5ee82411c5a38bc2588ac709da1f4c3ed8acf05a6374a567c4b12dfe205c63b4ac7886a10b44fa8e1f2602389a120cbdd05a638bc0978d451ba6090471989b9064e33ac3938e3102ca1364a7c881718ee362c33f818f0cde43ba120c4b1048238c49ab8d8a848309044fa4ac397f210b497d8c0c94b7080c8b049af883e04a23fdc4350ff5257634584b1176e47ac18290230b5625724d5c4b1104a20a43ed96ff102e2e024aecb93126302e44fa49238bd64eba480c42d2e91234e058933a90db21b4725488b81de535cb06486d968e21b4469888b1d0923b609b89f491a7300c7258e2313723a0c74088d31be21ebc6d648d385a62d1a445ce2328ca36b2436c2d31be11ee604687b890d32574653485da7860262425c31f10451ec6a5285550d3103c6a7f80f12c6649b237ac84b07824f2a1aaccd306a91b8e14382988a9700fc37a424382ea05bc14c413d9b060bfc6d040d781c2110432b841d0c0217f406b813d01c2222422082430a96128409d8eeb09ae058c1998137023e13fc288867d02de05d414c88648a97110407088890486107430085fd01ae04f40af84d7023e32cc775848f02be13240b285110a9604143718333026e4a4440b46e382e605bca9781db0dc61cb431a944d1d562172371c17302de1b8ca2696668dc714440b784ff02ea19f414c892a8a97005c04c810481af04f40708889088213a4097841d02be059430084d70c2e32cc775854b0486035c09b90bf05ae04140a1807302de05c428884ff02ea0cf433e829905cb248c49382e51189035e27f844109ae3bac2a5848f296a180430b84d909a617f419982d52d8a31cc371814302ea035ca26872d0d7624aa06bc0c501ae1cb431a87119d561ec206bc51102ea193c96294e90532035a371c4410209152e040952b27263e8a09ec0e1111211042a5813d0486195e01a81048a9f2224a1b81048a9717f420e413d827a03842a584a1027604bc77584d70e9a058a2a5c41d0bc213fc17980e102be0594264814b09ae0c2c1898cb31dd602e424793cd1256269c4b386af0a961d2496386fe8a97056c08a811908e2265209ec0e1111211040828035048610742fe813c883b0384220841b083a135cba3424381c20094a6c95cf296904f6070813d025e26ba09ed0bf10ca21b4442946510d104de4458729015204f4121854f0c82152c94b82d305ae3bfc09b85c30afe) (q (ReplayFast.packedGroup 6 0xf241c093c088f7109423d4195836e065261cd0db25091f5e24b87d6986713dca2c45b78a2e16da244c32309112dfe24c8b7e892f0d1c24b4549805615224d6c0fd135930ae02d973e86c712dc1b1452380824d7227ac43d0a45108e211921086870d0c27a4c1b9eae408260cc1452d01305e24e9178982b08bc6e34c0d83665dfa244d3d30911300e0b8961e97f7026c7ce4bf9a4ca1bb25eec72719e12f360b9933c97971a5c3484bc9a4ea0eea5dbd1e92d811a4624f869127692ea61fe824519992e8eb2a86129727519454a4aad81be2ab47bb4b81a87248e40b24b618bce3e421fdc13306520fea5afc5c908860f34a154b5da3f62d425adc54d1d450e06272869707010d86289867906c2555a1e6c3cd1f560d5c221811b00f92d4609792cf1a31125e27e850f092d2d1eb6f931096771c8c8fc49af868e0d244d74b21865e574a587ccbd059d2bee09791ec91fb23f46194a9187a25742526cb11149a2a44a328a6895cb33dc9054acb8b3e5ce42628f7f25c50d8e08e836290031e3c86243d18236047440040d787a2035a3dac5eb0f6a5502563c5e119212b0e20c8128955b05c40b9825c94974b1c9c643bd8116271ca3185770779242648480d68873138421c4a2f82a22f824eec4b9281d125e24b834927fe04a24e2c4e127e926ae25285551f91265e1948e28932b1d1c065497786f651a24bac5772d65257605c830a90ff17f498d471f865e1c7ca4c81291d8d1c7e197887f01de128c0b246058d2a0cb438f86050e41170690f85c11859256e7f492e921e525666838fe892af1c7c38e84a313891e8630b88db0f410f8e1f183ed09b524c68469145036a439247cc54b044123b600a812d11f1230eb428220877b0ef4517488b865a2a92305c60d0252182a43ec42d179121b6269815e906f407c96d9134904320845c347c58ba61eda3d6c0e117f51e8e07081648f2f28b407580248f270f54739420f841e02a472d420f8152083c72e4773865a059237ac0d900c518163588730841f02a41078e61048212c4a8787cf258e18146a9932f1c2518160548241041e3984258950f0f9e4b1c187868513ea5c2cb398e12841f181418780a90dea354c5f689f5025e0904258950f0fa61f6c3e7932708661ac40548997132a384c3b98de30d16083c1ac87931ca60384bb5843f260e39023c9c12f0482543c3e793270152265c4ca85e72bf633740648e4102be0e7c3bac1532be51dce19693c702ca178406480e1293a394a37ac30f0d0a5ca44fa468581522fb2302c0a91cbe0904258950f0fa24afc4aa8e1287bf48f43ec43c18d5e1bd2187c0a916610bf604e810481530c3c47683df1c620bf443680a9061e0f044bb89751c5e18146e9868b0d0a38cc5638d4519da389c4a889f48d0b33ac393832709b21c742fe8d8b1856389a1efc30f11da1814054830f07820f7c17e886d13ea20d44da8c59106e1dcc18c86848ee734dca328d268d0b4014342868d28ca36fc6d2842f11851a164ab895912a237d2302c2d301510f7e0978ceb0e4e0b4c0a992f10d1e0a1c3938327025e4bc43438a1505a62b2c33f800707be348413e895d230d0f7e6ff887d1bf90f0618788ed07822f721e2c4412c550f064fa830f01520bf443689b50782305c25884ed0fa24afc60c92d1176d0f062178bf8861f27d41e08e2d061e0f144dc8e950d5e02a409782fd10da52246b18e9118b60c6434488c3104e10bc61a8e75204a042c68543c5878238b474980a91d220b4c4ad87af1b790f0618783c107be27d405489b91c660bf44368433025e52243c98e2f0bca12c4344950f288a1f3c1899327078a05921efc2fd10da0f0418780a91c6204bc21983df1c661e8c713860500e61e5c6a246058bca218c71743df825e0c9c71781650962543c3e7932713ea0f16064948901c21e4cafd8e26878327d405483c1061e04bca4482fd10da0b4c5618a4b105a12c43e243c185fa21b405483c1061e26e474c84b12a1e1f4c3ed82d3193e38021e0c0a9061e0b4c17e886d07820c9c74d888b1d310f06219812f2912059406480e10782042c4d584b12a1e1f3c3e89327257e255434243c182a2241c1e2888b0c090c3e60a8bdd01520f0417e886d0866305c35784b10d124cfc169830e878330541e082fd10da306c21992b51796205c5c08c170ac232d2107c2fb0b5a0784134820f0ee61dd43c787ad27de2d1a1e0c9f517ba0f041ef8c1491170bfc43dc4b11d490f7e05482d310f60bf44368c1917962e8c17f83df062a519c5fc810b17250f061e0960518350f064fa8c1901520bf41e0889710da2f7417f888b1829225e046966a911751dc40f92dd1d4a4c0c2588e7687bf5b44a3b43c1981a30644368bdd084a0bfc60a83c10b5251dc40f87ad07bd20ae0048bcc880f0f042f59541104e101c415487b82a22f7243cc68d19d920ce00c937a81532c8443c883316be02a44fa4879906611a417e886d16ba2d6c5af950f0f9e4b1c43c8b610d5e4ac49d4932f277a4eb45568b0f06262b945a885e102764f4c4454879a56a2ea2419cb21112e0bf443684690d5a27d4419872712622ab443c887b16ba2c3c5b09425194e0c5c572933f200a10842178b51167603844ee9611058e195c012493198ae4f4c556483388d220ca44bc6bd08d20bf44368b210cfe054435689f524f2) (ReplayFast.packedGroup 6 0x14ca2d43af8b020e248d89145170a059c1d78e2913ab46cc31083aa875f01348d8908d00563b7449c4167836a06ec8468fcb0a5e23fcb37902d236a16041d483b1233211d44ea40c18c3645141d791ab0c9e191c0de81671b7e00c601880c09b7f45140de91b1211a082445e822104a655147fa4167a28a0ebc8d581bd2362145c327861b1f9639dc0b396b3088e48c48cc86a11ce1059e30d83af235645140de8e771f9645148d581bd2362145c2a1864f0c36059c1c484430ad24f443e69119196e089471d4167807e45148d581bd2362145c2a181671fea33fc6df81f904220f546f84167837a059c11783d507d61a6e34d91989cef3f2c8d88517228a362e8468c158412177e0159386875f45148d885df170a362c7e583af0a8e18ec64a91a323320f641398ff5236245145c2863b2346151c64a9199196246c484689bd0712575a1d7d1b1228a2e1430d864b23660ebc60a95d71fe9362e5c288bd0c3601341d591b304f21dec3bb87590e7a1da449c908d1b160e240368003042244641129570970b07e410481852119177e5c291448b4f169c2ef4e75807258ca738c02d1fc51f6691a87d8817b07e405e4e5fabda30c256ac4c915a906de47a81b720c9396e1c4858088b3154c22c81ac9c9714bc9264e3b8b122afa719ce3323260e447df4e3387160e347e14e31835606a427b8009030d38be12888fc9c5b118405441b7836e3eba0fbd63303ee230a04cc01300160262714c52f0ec5389e27493b68d3f084434f49cd939a205a2d3c5a71fca08947ef4e2384b60d022d3c2290b4d362e2a38d8a9c3f0e3c6744e0580723a9a2f6c5450bd93806195964a937f50bca1f89bf05bd37fe0eb8dfd8a5e494a1d5cd05046248d2162c54d16fe0b141d54dfb9ea208ac1148ff29beb08248d24a8384920d02226c055006a040c22649d793ae3e2c0e3908493af070c0e08fc291eb23d40e081b51f35261e11895608fe315042a290dc8f9309244eb479f871e2a0a37cd2410df105fe2a08fcb07aa0fbc1f991a323321a84311851b02fe4022330c04b019916ce0b5861d0a82161cab085670ec21f7c3e486610b6516de0ea859c875b4a5c75a43a183a636c2049c9ad1fe900c68d891ab07aa0fac018879f0206145c8a2862b07aa024c87281bd0a8637a488c821103aa22f2049c0391e963d3402a81cb2b22025c049813307420eb42fc4031a33246c48d59145236600c487285b70f3f07e44c38cb68b6f08c40de862b249216da018c103007246c402a81cb012e024c1c48031030707e40c140318a2e16dc3f8879f028600c26f8d1191bd31624112940d157d09ce316822f246609cc92395429b8f01540e98dc68fcb0fcc2ce9199036600b41c68709235618bc28d8fe30fc91fb612b847e8a3f0fac8cc851f07aa304c3f687f1247a1e7c682900921ca46ac0e6854a9ba7029cb2e4da583a243923f2c1c921c91f8e317817c800314742a18cfd0fc61f9491e8757032600048f24d658166000c8f24ccd9f9646643508a83805a146c3b6cce92956559a2fcc2c5094900c61a8803120591136029809707420eb4aed40c1a28a00d48d881032c72446465b844d07120ebc06091ab1fea18ac04d8da4889b00d40819639223245148d88453089a0fe45418ff5199a25cc8d586470eda17e4300873305223592666c61b03b256546e3863b042201548d9941d1999371e01a81031e4d26f61ec897e818346c48d58517228a18ac01f809d01fe030410891190b12370c87289bd2366191cab385410456113c3f183f92b95370e11285430ad21f3455f4dbf81fe54242294167807e114c30d81672c7244626dec22303e536b630e8eec9b4b55248d98da504e61dec3bb87e70ed207ac27884f30ad1369611482251fea43940e582ae950700e4028950703b2025a540ca8108662a0a542c1f90a912a0654284351501368629993cc9aef158c6bb4d8b8a5e15fa0f4c5931d69079e91e87691e72079c0f48ff5000a13cc2c5819323660abc8724ccda1ca161c6664d67a45246626b2c48721c9358e20692229a8b11641d24cc58d4246aa2cdc59b12752e160de81b5037646ac662908c95830c941a047c19f620fdc020836b09f24a623a9c7010dfe1a243578e16848f091c56081fb170912f68f887c1256e1d4c40d815b097a5a4a69bc24f1d6934a60fc86f32ec23aaa693c1bb209d34960fc835b062134660bc826d20c9343e27d94b09a1b07e40614d0b82f20a92683c67528322da21f0c3e10e9d340e6cb834d1b2933de1cc83fe99e307e4185442b97e22fac5f3842b17dd2ede22b8bb699db298462b4ce78ac238921e0c4270781337646d91b2972f17945cb4cd594be51945364cd38d521ab471d4ccba8ca29aa3dac3190f691a46494828522e510f621e86912c51331e35692bc98d70ca40978c3f2bfa0fea525cc6b2e25239619188e501de53ba23ed3fd277e11f45258814998b32c47e54cc380820fda409c8132c510676a1b819d2be5330633c96be997b069c26d4c2f8d12500c61796fe997757d493a49d588c2083a444c12901c222244ea4799899223ea2f6c1930f3217b2657d52b2dad32a606184dd2a35329e9a4811b24e9327e22b96612be21292648cc990af531de210864e9203178c4804c5bad8e041262cc9ff05aa281262bc11928610f863d583e0989b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183409481731c5d0ebe6348156874344348078461222d043e0878282872b466c7e0838f23210b169a8865d23e509c628e85de846b17240f3c137018506de1638aa4832f0d1c1a48ac2818f00dc42e4095836e23d485d406b8ba21702000c001012a072404a806b0422568204ac06b00020254059c24d0b32549a04ac0b3012a06cc84691b1228a01ac00091b30c4207448d5819703ce08d411b918f1fea031c02d881705a2020c3f981b110064bda0f3c5410b0e1884104852104e21dec3bb87790eb21f9c3e587df127205a46d685ef182612bc1ca419783664514104822304e21dec0e7875912723f2a059c06b00020284059824d0c2d02ce84691b1228a082404a81b30a4201ac00091b30c4202cc0b38d55046e3fd49c38a79005603f47e54167832e092c1248b11231e385418b816717dd02ce8d891452366188404a81b3211a082429080010c8e074c2ef8fca812b42348d8914500d6000406091b3016602540f382c5046a08dc8c78ff5057e4cd2162d145018246cc3108a831895079e8d891450a42082406091b30c42079a04ac0b3211a45140e18095235502ce84680c1236245141048521236618840598c8503cf191c3258523112a4662059d1b1228a46cc31081710382070c7e591ab0f920154ac483a11b8e00d416189af0c96202c5f7406ba3620004035861b016645143158dff235502ce035861b223246c4000908d04064514110862d0c56468c8d581d1117a0704b368fca80d7000405981c9016606cc03591b12232000484682030a42451416281e723650b1611582710ef61ddc3ac87691ac9079e0d98ca305a21e6c7fa416d8ef61d64a9040b3a23246c40009145196e02cc8d8911900d60ebc8a28cb7058a16240b68f49236608ac22c91ab0a2e150422688df249609c43bd87770ef21f9c3ee87cb03ce1f7c2b486ab23fa0544609851f895e3722226d1451e9a3d2c00081c71f9611348d1851f0acf01540a082d3028e59fa28fd1b3000238144ec80fd2416566c7fa445980020ebc6fe82c5996e45141d791192362000405982c4875f01ac8d89119000242341019145044222f40e081c31f9646ac4d9834080d7000403581c9075d01ae88c91b10002451465b806b01670abc7fa822912e61da43bb827480d70ebc65b8359228a44648d88001236608ac1628459017209d4726877b0eee1cf43b480b312e6000c0028ff501fe03f48d18fcb085e01aa22cc001075e29e4162d1b3196e45148d88f4d1e96191c325854d0a5e11341628fcb2b1a147c2d8882a875f46c488c908d040608841ac427384923512129cdfb12b505ae4eb90651f5e071489e40c1849a116204ac7c90681024e2a9975b27f500c6b198047137d00260048f2a800303040188093228a43948d881b302d646ac315817d1fea094c0008273042203f476889d51f9500068d5914521ca06cc84681dd01fa0ebc01a82d700020e2404a4253836643948a291ab0c5605f47fa81f904123b444d6908d23663f2c11895031acd05ae8a291b102d6186c310862d2366468c2a38d631fea094c0eb9145045e148c8cc908d00662382129d145041226f20b5d1450366075c55f4093996e44648a290e5236203040d980932356150c28b862b19ba55146f48fcb0f263fd2049c09302d60882049ccb7228a43948d880c10366094c8d5862b19ba55140498fca84a732dc88c9145006243948d880c104a6186c310862d2366468c2b38ff5013a03fc20693bb29b6205a2b3c1b31945094e2c48225036609c44ab877b0eee1de47fa87590e661da43ef89ad013a07ac7e580051272064c8469543007e0f540624031970a46ac8d891450c56439406081b30ace094c01891a30b6608444d6817d1fe916ce8d891450c56145c2a19119196e16246f4842f1b85094e2b38b85235646c48a2862b21ca03040d9908d04120d6411095451fea03f453c864f04a6191a2b3cb85235646c48a2862b0a2e439406081b31f960774026803f19ba08449e8900307aa05f47fa8ed10c8e46cc4cd8e650462161c2f685b326ce159a66ed1b1228a18ac88c8cb70fb308943ec4ca3a28a46c488c8cb7182b1624aa34b85a28a46c40608b850c36188431691b32346075c29191990a8e451487291b1211a082401983590442358c6718ff4970b075c8d8914503662afe8468abf03b63f2a55fc5211829255e0d98957137b075c8464957845e082429082710ef61de43ac87330fbe552c0b497591f964664aa183d52a491fce26f859b0de11f860398a0087b308c41d8d2591a0909ce05082111f9902ae26d80ab0c2d05ae0eb80c082cf255c73340c1a1ca059c1ec9145235606f445e80c1236218ac0b583b10a2e00c410891a3223209cc2c483891b850f6687280c102ce46ac0b583b1007207e465b818709f2348a1d8d145037a46c4315908d041222f411083af000209c41c4877b2bae1ccc2438ff4875f08bc1188cdd1fe905ae8a281bd1f960ebc1d881bd117a01348d8862b11be145c2a1816b007e0844b1991190dda46d41128589157e328c3f08566876346c40fc8cb7244e46643f980a12a0613e46de43af9f9646c428b91450c56362a0b3d0e50182059a139c62d1916575c21782731fe9059e8d89145170a059c45e8f4d1e9616041c483af1f9659b41d483b12346466431683d9137a323c84680350172) (ReplayFast.packedGroup 6 0x84c96583d507d2088c34d41f1a23208940c981f9013a03fc7e6417d9f964394026800119de032c0d9914502fe059c8d985450462064c0fc8dd303ae3ad20b3c58d0a8e1034309860f08fe03fc42240cba28a05fc7e5800102ce46ac06591a30c5e0e4472183b707e625ec726837b2c35032e0b391ab228a3f2c7fa804b036600040be91b30c4a08dc66682770a660fa43bd87770eb21d0c39991190136032a0bec17d1f963fd400086ab0aa600042c69145009606cc88c816d045214d43ce83f90c1e16cc309417d82ce46ac8a28fcb1fea012c0d9800121ca33bc117817d0fc6150c31291a3032646cc0fc866127ad059e7fa81b3228a05fc7e581f1236608dc12581cd02da09548d1862702ce355212ac00102da164c29483ef042e1762125d1451fea46cc11b80010a523f2c02590e52aca0ec42a287652346064c39f874703f21da4125859307de1762125c0012232026c1f7844a83e307c46d2416da11a451488c8eb50452551c13784f102d907c62a380010b1a14a47e58ff5009606cc12a819704e605cc12585130bae4a6c5fc91f703e210dc226860e84e700048a291190ef208bc0c984f32a8d09568a28547000214a47e583510af1092e10b800082ff3f2c0009145049605fc0e0861682ff092c20c817f04aa3fd20bfc24b02fe186c8a284191f96000413991b3046e0c8413b877b0e7a15048d58ccd2e761e4c10992268a83012c00085290c82468c3718389071a46641f993cc84e7012c30d80010c6e18cc8d191ab07221b8c39f877d04ee09e411481f90ebe4462125c79b23661064139805b036605fc30d91451f9600042be91ab0c9a092c2a087e10456162c13b8777013a03fc3e580f507f217ba3cdc2730f361062139c1b302fe186c8a284191f9600047fa81d1235609cc8d9864d199a08dc1f482770ef61cf40e48793a11a00ac67483891b4109ce000827322321aae126942284e73fd48a281d12356000431b91a3072206cc30d822904ee1dec39e8ce900560724846417f88321e4c12a8793228a3f2c35591ab038e10640008ff504e646cc3128ccd046e09dc299877b0eb20c840bf87338fbe0002190c0010b3a0c82139d145038e00042c680c104e61ccc2ce80008f2710643c98fcb0d5646ac8a280010f3646cc31281c704961f7411587e1a23217b656b85ed03f209c484647dd85ae2b9a125d145038e088c12582770ef607243ac908d1d6a15223cdc2d10f351e4e8a28fcb0d5646ac0e384191fea1e4c8d985410c4a333411b82770ef61ddc3f387cb0fba468c1c883fd1e22559a3eed145038e08dc31282770ef61d64000853307d21f743efc5932a461764542908c8fbb07241904793a28a3f2c7fa86ab083200042c6879304e7154c111823304521844139918e8f27154c000858d228a012c8d581c70f26184c1fc94230f3b45140009119013603343a187770ef209ba3c9d1452356071c12681c90e673ad484692950a911aae0008529083215342bd857d83a21062190d14522323ad4aae4273a2320c8413944198832186c8728fcb228a06ec2be83d9236515f68728fcb083245142be91ab0a8606ec30d804d000205f47fa87930326088c1129423223115f60dd80010c6619048d987c92345112e06683f90895106620c90e51f9645140dd857d0d5646cc11885450f92468c8a281bb009a064c00081f91a391aae87284190afa3f2c8a280010d5646ac2a18793037601340c987330001064e92e81928f2707e47688779a8263ad2355d1450376013400085290d5649a48d183890e0a1b8c39f877d04de1cce11187928dc70004036802b0c2f1674846457d9f9645140dd80011fea08bc37191ab0a52185c8d98d050f921d9491e91a30e7e1ddc3b4826f0afa07e43bc46e3a28a08bc7e581bb0002121c91e877704de16741d64617aa2600021a8c389045e06ec00083a30ed2466439c873b0e7e00b491e879d0efa5d6413784ef03f20d441ea929a883310640d98fcb21ca00048a28cef0dc6468c3e491b30e66185a3e4c23107611cce8a280011c461c143998793844a2dec88c4733a28a06cc026826f0ef61d64399819309de552c4de4705a28a00040fc8ed127ae1f9475a46e3800210648728fcb0c2e451402680010d5646cc68287650e7e03fc0d9800107de114e229838907464664016806c8d5716342068547290a183a330c3d507d21a6a20ccff5036643947e58001228a33bc11786ab23460ec48d9858d0fc646ac2a386610c2615e421b837b0bb210640fc828b04de3c5c88c4661a1ca06cc7fa91451f961aac8d187e3235608bc1d891b3000233bc33043b18c4e0ec2330c58d1582151c307857907f20e2421b85d903f209bc3bd87770e7a1d0c67480030cc11aae7fa90e5228a08bc7e5800119de06cc35586e30e0a46cc6828765247a1cfc3bb826f03f21da4b4a877987de14f23b4c389074633a401691988e0b163469a85470af2184c21b843f2a7e1f8404446e39fea1aac8729145045e3f2c0008cef03660134371858d1582151c2bc860f071210dc1d185d9233207e4016955b04dd1b8e000929704c11aae0008617a826077212ac255068117e6006803d0dc50e5671983948bdb084c56b42c3858617e22efc4910e09170621784251c7d16ce2a981710c1a1fb22d8d6f11a9d11fe306825b08fd116607e892e889b)) (q (ReplayFast.packedGroup 6 0x4b4c85f831f10221f9c3f685e5237e0c643f0481195da2c0c4428b5916d6179c21684b109da1f3c3e89327242a57ec2029323169e0dc4054957b16851fb6a9780c9217e4f4c3ef87ed05ee1f8659287e1163d1fb69e990bf2a5e03243f388110fda179418f830923164504168831904d62aea408c5e504d20cfc8a047ed95922b342f18ad28fcf2b8c57487e1885a240425893328fbf2b645788af915fe178e216889882db178c23e816d0646037c17c87ed032e204421087e688fb1f7c588416d8bc605b45b68b29162e2c0c125c7af16d505b62f185ab049611f434694650fc2209459388270d520c1495f86fb2a5205b436180a90ce2542c58e447d8b562c142a2847c8b5716ac56d424b95de2b645788b010fca092c45c8ac501722bda2f1c72b063e4f4c85f86150bc62bf45b38b6316ca2b9c59188138cde0c1418c8ab68bc7204c2f18b6d16522d645b5842d105712c482592d08bc7178c2f291bf06322c9c58f882b1649178e5758ae315d2178c415c42d10c5204e56c8af1172e2c0a3f3cb6d16522c0c44387e690231fcca328b2710de1aa425f86fb01511fce34682f90646037c0cb842110ce2bc425f83170d5e23bc05447ed85f20c8c06f819708422c54582886b15de1f9e0f184bf01511f9657882ff160111f658a8b0516222c5c577932f08fa209c41680a9257e4b744aa92d726062c2c32f92e116111f8618d831516511f7e57e8b6728ca2c8a2d5cad915da519456e424b96062c042d5824a8ce32bd45a18b0928ca2c6a331c2ff1cd111fe06480e1293a2cba1eeca39113229fa1e1c9a7131a26844888999086622621bacb3516722ccc56f84b1126a0dce981847e822f48241a6842f13260dcc1ba811707ba198c33883c28fbb132497c424b849620922e3c5c72b711f2e56d8b0d161617ac23d44bf8646522425f94908f932c4c18a8ae88f6b17849aa456785ae159a1d5c1bb07550ebe04f83ae895712ac998479f88be341a1e6c34907991cce4e887328f3b1abc6bd479b838e1e7a28bc5171b59183e196860e81270934049449d893a2dfa3cac3f31b411e4e27c8aca877b0b541de401b803633d23b4d433136d19ae0d9866a8eab0cf444e43cd86c60f32399c36316bd1c1622e88ec837f06fc7f147018eba2592287c50f10211b8e45688ca892f125c5674197832e195c41146ab819203bc48089f28d4310945a9469b82a20bec4e5466194de0bec518463782760c7c41889f91132108421689f113e613842e983c9293205941fb80410f2d18ce8db85e5164a2c14258831b288a10b42198435163e2c749808b1a8c2f27ac4fe819313c9183e09d8a368bdf0f2421d94b5262a05540a9933a8bdb17b421a8e0c8bdb10b42198e112602383a272cd4d03c238321e2c4e52e8a5b6c22083c501c6125426284d50cae4ee22efc421085226443eb45419cae385c7358de70852381a240d70b06264f4c72289891c1a391c6f587d70d5e150223fd50f08fd0cc639186b1066221da178c1e10d5e0c640a8892505e212043448795186a391496e87c7104e54dc1df86ff158e395a2ecc3c9087652d446945d7a566248a2d9d2b127522f3a2bed63f016e2d3a2a2c31706322b6a2a0c421267d14a69678889186111fe596847f1655101e135840689e709a41368c4689e312a4abc44efadaa090225fc4c909262ab223fc4ed13da10b49808b2e880f10b42f389ba86570cac203812888a710d42af9044889b54dc595444b81c21eb42508164885717f432543258bfe0c946898418847f08cc11f90fe88331c9c2ff9389064a502c47e84c70bbd10363fc88ea880f183470043e98dca4582195c32b11f90ec637f87010d521abc3468dd885e31abc178435188562fd2190d45f18b50a3610f83f684e71abc3da427186322e8212ac4f929a5092e959970e82fb05f45fa4213ac22204a0f8d4991d8d064e35784be82fb55dc5e1416d8b525c3a0b3c1510632101a065d5b11aad03061c88edd0a91029e2198a728003029c8a2817f1f96030400090e5055e46cc06591ab038e189464240cb814e00040be90e480030304053914502fe3f2c0dd8c85143a00048d5862f01fe468a000c17f014e3f2c8a281bb0182000406591a30f92544c8d940cb800214a450e914502ce46cc1188b7901be311a060c0a7228a05fc7e580011fea032c0c991ab038e321431291b3018216740b641938196029c0bed2a10001032e7e58ff50096029c8a2817f000243940dd822f190a032c8d584870c5e18942a18765234646cc0c9873f03f20fbc2ce93d7211a14cc01586a100d9032e7e5914521ca06ec05380012a26092a053c0cb036645147e58001014e468c0f891ab0c5e05f42f6817d014e468c8a281f1235618bc0d98fcb0392423475a827082fb00040f880a7234645148d5862f02fe3f2c1c88e43076e14cc06581b321ca07743e491b30e0a0d640be8213223107c60e880010a52029c8d180cb036645140bf8fcb21ca1f248d9870506b205f446d911882fb0134000822504de064c3bd84ef0eb2548410e908c814f032c8a2817f0002029c67991b302fa46ac31280ff14f105f60658001014e1d5405381cd0196000467991b3036645147e591191d6a08ac146826f01fe0fbc002877b0e7a114a053c0cb036645147e5800121ca01340be91ab03ba150c0f880a72a46) (q (ReplayFast.packedGroup 6 0x21a20c0c2d7021616040fc812f259e20d419d949902ca300c06c80e10c2a086c0a283ab118e1facb3781812d890eae8dd8c1b1f9e40448df86250755086e41a812f02ca038430a80d929320a0c9bb84d909ae300c085858111124b3c0a493ed11d63e8c25b85590cfe1974234816f04365b140c095ac88d316043f588c723765a9c7cc858e88cf0c440bf8467060e0c0417d8d9088cf240c155830505fe35ca22ac839089b215442094651079059e2548166877f335454b43b190ae20fca32884286e729bc5348d0914c90c6e0038a4085df0b4c0424167998e4ff45374085810a059c4f6417b8b360a2c49d816d81aa529a0b3c08513d605ec0b689b902ce02144fd89f90f5e27a20bdc08513d605b400c937b0e4e1a5409d808502ce26e40bd845713ee27ec4fc92d10962207c96e84ed260610b44f7960913e505ee0548467256e206c4f593bf13f505b604289eb02ce021448e808513f227f40b6817b09be13a496984d905de27bc25a831b063f51fc654431b82da02140bd84df13fa27e417789ef096a20c4417831f13ee0c6c4f1863713ca532c0f8431b82da05ec26f831f010a27f44fc82ef13de20bc41886172ec607c2177d2d309b204ec18f81650d12021417789f728fe278c34d89e505a203bc4f08a0b13e50bbe35793032a521f3c18c86ab13c905ee0b382f7010a27ec4fe89f90cde1ab49b2416d8152059c04289fd0f7a27e20b3c9e7010b021416d8167065a04ec0428b1902f605b43d18b2e82db021459a816d0962059cbb48b3306e61f4490a932316621f3c9938019278e0cb409d8695085a059443885e102765b84064847f05be1014596856f06e22caa0bdc085166a21c40b3832d02761a54b708019278e4a9c0b68731166e17f435692d1165e1bec40f8b3110464dacbb192dd089905b6579808582ce02141939499137200644e993890e4e520c9bd9481142a521c16e92790d1e034ca7c94e329f6583c2de8f5a810b05ec0b38327137249e422b80852c2e0384264815502ca124c25084a3109253eca658e26810b059c4dc816d02f649e418d812907620bbc22a8469077e02145918b251e8e3eca042c16d02ce26e40a882f7010a2d8c3d78b64810b12d41939499137211e44408b692a221a2c1af8085208a50a42ad865f29765344a71446996222c545898b05060a21ea18dc167064e112c0bd9499137249e417792e11f560d5c25a84452d12047c01b83b52af612840b042ef825205ec0b6816713720c6c1778b6316ca1ebc59142ef82ce26e40b6927905de2c947a38ab916350bbe0b68167137211a498187cf0fa61e3c3ed82ef2dda2da2177c16d04fa1ebc17784bf0f9111a659f87af16810efe58f8b570f5e2d5218dcb11162a2c4c5828b092da24b420bdc16d02ce0c9c4dc84e927a604ec34a817b26d650e4a9790bf09a60c6c1d883bf08aa11a425a960326e62e8a234c0c90bc248e425284a709da1f3c3e89327257e526c59e8b1f12aa2d5a22acb1d169620ac5a643bf8152119c90b8f0687630ec421986a087632d242168b44863742fc094813b2dc254bc06c949911a505b60b3801902da2bf4393937b225d05b60b389b916022bfc258886510ce54443f28af11d4a02dc57b416782ce2ce4579816d077d0be617b8e1882db059c58c8b390d5e05b406b93d3165e2b7c2f583190dfe11ec4138b2d049730d43ce96b882cf05b406b812902ce092c19180df05f24f4c25f81970152112422381190ce2482449e424b82ce05b406b831b026e0ec45b68b2904962c5a1d8c13707622c9c59283cf89624d5a06bc441079e128409a80d6879f03849678908876316ac22a85eb0a8a1abc38183b10f962c54413882d0df64afc96e80a919f654dc32f83ce88ab2c34a328b1e863722240b3816d026e42fc18d8b6d165222145b58b59109612c496892130af90c6e85f8137063611542348b271e8e2c9418285d7255511a618f8c3f026e1abc18c9541104e20b490a92bf25ba54dc2338469096a5d8ca7d884a88d32cfc9688b4088cf02a4234879f08cd115609b90bf06360c7c61f886115d62ba456e884b0d521bec96880a9103e5d8c96e953715c10c6e5718b57163e204c5aa41679606059c9e987f315dd059e581816d15b2059c577813716020c6c9828827257e1aa443288670fca2bc49558151193a197c5628aff11325a4c21080a908aa2be40708657015e4e44484445596062bbc34688791baa2bdc1e7d2e10ce1059e09b8b010d5254bc85f8af101922be418c954102ce209c57b8c3501721e7456243759b064cbc68f416d82da2bcc59c8375077f2c1ca328b1886eb4f4c0b68375163105b63f0816d077e52242499279115e12fa1dfc7e108fa1f840b683bf162e2c0c1e780e1058e2dac34597110152137c2298671086e12d45a796fd29c50f3e5948b03162e16ac18a8b590bce10b45b584b10d165c442769045285202a43e7855f0cbe1e1c993867118524b8424293df169d0efe3f085ab1112178c07091b70c664fe40a885450d5e209ca94867119660decb08920b098a133c1df84d7079e1f0c0af861108aa124c25185070a8e02a4713881926e1178e3f085ab0fbe18cca328b0d0bc62c4a3f0d2d302964f4c85f861502da0c7c3f08afd16ce2b9c5918b5316c60bdc18c85eb0d12272c8c5830915a11f86a9780c927a6) (ReplayFast.packedGroup 6 0x19b4b578dcd1baa36aa155c2ab198e5c446b642ab9a5634bc3dd8d2c850b0a1415583191b02331c7054373ae2229aa170c32303e10ad61e78a6e85570aac15a8d7f28c2315a15accc711ee3602155cd7d198e3822154cd8f19a64af20c0c08511122544154818109da108408280c905565c446dd8dcd1bee36aa155ce7b2a6e3a3a154ccc7217a0a366d48dcb1c0636e2142cd3d1a36331c69841818f9e1f4c96387db25623a7c65593eb1cf903be01c96c48077021416b803a81d30ec441d403b810a0bbc0218455149a04bc27480810076050c0a3967b01d201cc19e833b04d63d52074c12f293205949548051006a009201dc08505de010c0408a4d007604bc2748285061203a40398323067a09ac0bf8f3102b2407c0a2844d0a8a15ea074c03b050a0c2404282ef00860204526812f26ee52640b284c90192060407780e9025255f4a4b95fd01520dcc1468119055230ec52e42a9ae222e4a146ca531a1229220c0d37709a61324040812f0302300c1a0812f010229342c087eb0eaa052425384b701520a34154971119962a52154c57d14a6293c6178a32851b297451f8a1f2e250a16021803b05de0214097828506460cf419d890702fe581c75a8661144e28aca328a28850b021417780430102293401d812f09d24ddca4c81650992134c26c828d0506032414280ef01d204a4abe94972bfa02a41b982a9097259fc3f5944324d64a7c9a6833f0dd50aa62c084510fd659fc15796d9028a13dc281868105520cfc0b5829905f6289a154d15522ca3f540e090a8850b4ddc26984c9025e0ad42c08181897213140a44081942e286c50c94651449010e04282d705de0214021808d010201d409792cf0286051c10d846900e60cf419d847c808702140c082ef16220a1441a888900760aa4184810b0b020aac19e82e100861faa170c12f035206ac2a288fb09ee140c25b86810fb90aae41a812f2932059460180d907a21faa154c08505de20d40c08b11050a00ec097890705560b849bb9499056a132426982a885c30cf419d96071d690ad69bb8c03051a1faa142cc5d194a519463c4181810a0b5c042812f259e00ec17781810612042c14280750102050c0a3821b08d201cc19e847c850b0604042810b0b0200ec184883505de04bc1e08073067a05fc1708285056a1136a0996850dd90a1696d82850f160a0c27d88cf12521f74006836b0152057c24180ff22a90ad605c82b525ee0bdc32f8c6518f631fc638868d04fd0b8644482e10087010c00692552c69010e09792cf089a051402180b9075511360b7812f02923e8c25b844d0dea57ca226cc2b02be1324a2043c18216160441a8889025e4ddca4c81651806052c06c80e107a21fac05c95f311ae23a446688e3078223621e8c16f2be5060604282ef030202346228143028e086c23482e580e60cf419d82e48303021441a812f120e00ec177818107a201cc19e833b02fe581c2b582e1825e13a41358f53028a15143f5858111064c648e1944306fa30f465682e10ddd0f4641a812f120e4ddca4c8c030992134c146828305521fac45e8c4f18c631b4a358c7e855304bc2748581269212e41544181810a20d4097890700760bbc0c08073067a0cecb038eb5055622f466c8cd10962339a0c0c085106a04bc483803b05de13a49bb949902ca300c26484d30192038430a828d0302051415487eb118e22f4abf9149223a07ec84942a9a88632449c94181810a20d4177812f269205242c084b7015234243f588c7117a0604624428d89b21324af2923f288e0cfc379418184d2064c63d87fb18e1021e30e915280770bbc042812f09d21cac0c0859b07a2050c16b8147090a59ec04388ff247611d40548f931ee240ec8da856702320cec01d857d1819021e1778085025e13a41e881472cf6060416b84850286166c395844d04460c8c38a949909a60a0c2b38c0d007643948b986bb055228fa01dc2230e2a135c2648323293234e407480ef0e5604bc188957d292e57f4043803b1f2619fc228828d15024752226c085028e0b5c177859b025e1514226833b12611136042812f05de0b5c0a3854526ee52640b280f7181a13242be83bf089a059c3cb95fd01510f4604282ef0302166c395812f02fe0b5c23f83d10909166e2cd8a5105fe29022cdc305077d15f66998a528af71faca21926b0af613e4adc454589d23bbc436966487a304bc27481452cf60b5c19d93772932059426484d309461314077957d07a23e4c33f885e898b5264251816509d2300c3f585811106510c648869926b61642251d42f2476010ca8a4485942e286c50c8a210f5e288a23fc149096e12e40548f930cfe160481d91dd02323e6452741818e560bbc042812f259e060403a8081011602340a18147043601cc19d846908fb5b141724469825e13a40a991fb02be0a1407085030cb21c12172c835011601d40d4812f050614a435d817305c9086e0408835111204bc274937702ca208c26980e10a0e144434c83648303021409792cf106a1cac17784e905ae119c0858581030205fc1a080730436051405a80b92ee659941b387eb2cde13dc27d86990756054ca1a870487574e4cb62879901e10d9e15a830505ee31f215acc6318a6317c2dc88988437042c2c08149096e02d405c80a90cfe0d9c48a8159206a3e040e382b5060a)))) (q (q (ReplayFast.packedGroup 6 0x1dfc90a82ad05d60a84232823b03c257ec4bf40f7810a022c13e82f7062a001c98184350f9e1f543c3878f264e1ff4156930905d6063411e823b044a12ec0ef81e10c62100c1ac855b1cae03840ee82190b4d03d601292750de9009e0429729000e355c4d1899f134204bc19693c702ca208c4d88d9f0bc2032407080271cba395c2548119085a13b43e787d1264e485473f84052936577423283c706e20ddc1a140ef825e48e40af815327262d42074c0071cd603a46f394651b3d03a60038e6b1cc602140a893d31aae4cbc413882d0e964b749818e45269204546cf808185ee056a039c0e119b500ee0428007061a198c3988001011602347318e451aee163a003c03b0102021467584d9064e1c9c38e85fd02525204343948705de04bc0b29389000e055426489b901d201cc95c80f506f201440a48ef90a6232640778a6d18ee24da077c0850076020400382ef01d201cc09780ee80e733ac26c83270e4e1c742fe94810d0e26e4a678311021601cc4b58981126e249a074cceb09b20c9c393871d025e059446d938929f2375c6a3822d05ae352463d4081800e00ec1778085010203a40a58181015221040978ceb099257f44dc95c5096e0c9c0b2815502a6134c274871f0f2e009416b80f700ba129434386931922078c49b90451c6e158463e41e388420eec70e4181ae2229520a5c081010a04bc01d80ef864e0c6c0b240e98102001c5354081800e0214097803b064e05944dc80e102520204074868b01de5c4405489b112f226044b8842d126d03be493812f02ca038409489b11b2236246c680a9085a3b64336811504fe4d246c240e9810a04bc01d832702ca03840948007137225f471a8e2b136210b46c780a92576046478392172bb90206042812f00760c9c0b280e10252001c1778b111bae25246e889b1085a35cc05481191cdd01ce097832702ca036467584d90e3a17f40948774800f0214097803b064e0594675815309b213244dc82ef05ae01cc00393890e4e53e4a4094870e3a17f42f88129257203dc61693ed0b22128c2428c990fd5001e0398085025e00ec1938165000e33ac0a984c905de0b5c4dc808101d21214b8887af0d1602a4547885310a257f42b08797208a10b454340e9810a04bc01d832702ca001c13e807305ee0b5c675814b099226e42c78a93109a1ab437d87b3015228ecafe871e810301cc042812f00760c9c0b2800705ae26e41778b1114ba12146a58a5e80e7021401d8ceb02a60bbc141812f064e059400384d9029626e441a80e100e61c9ca67871d06221e8408580b9010209f40748d2122f63cec8848d611ab63574174851e8103021401d8ceb00e626e4a6783110172042c26c872729021a1c097832702ca0384094800705de02043348c5712c626c40544081825e0594070812912be38246f78df3136234544c980a880e7021401d8ceb09b20bbc097832702ca20d4a7c800702a60a0c16b89b9010201cc074c085025e00ec1938165000e09f40708129106a33ac0a982ef05060b5c4dc97110f5e02a44d88507123619ac473407384fa04bc0b280e1025220d42c792f5122e35846b680731ad50206042812f00760c9c0b280e1025220d400382ef05ae26e45888081096203a405489b10a0e1434b4489631192242c4a9947d0cde09ac2f3916281d3331c5254081825e0594070812912be37e47048073936210b40f180a8807700ec1778085025e0b5c03981370e5211540748081028603bc26f84732bfa197c3c58e7523f6060419d86bb02b229020c0c2e102ca1e5c07b415994a6293c51f92b1096259c2077c03b00e604dc17780a9030202a401d8073026e0bbc0ac80a90952021416b807301020bbc01d81370e5204bc5298a4f147e1a343578317267e4d14210855b0c9e172c4a34081810a0bbc01d8137010203a422a812f09d203bc22b84b709be4dd40a495fd09460b84b3287eb288632649a8831e843712c471240ef826e020439480a901de060652a8373148103be25480ef02b333b40b340ef94a6293c51f868d0d5e0c5c99f93450842156c2b2864d0c9e29142e59447073e3e0c1d295e280e7021416b803b05de01cc040859b01de02a40ac81510302294c5278a3f14a21aa434692b1062e4d9c2588827105a4cfc32f9345257e10842ad85650d8a29142d092e10c9e291c19f833d07ae3cf43e34181877e059c530866882cf2a54a328a5c82b329b452082b514d503be0778167077d03be5298a4f0f762942039c08505ae0bbc09792cf00e6050c0a38075011a086c23480ef05c901ce042812f259e20d416b803b05de13a40ac845726ea54ac25b966502920604039833d0676119c0bf810b01720d9c1d587eb2bde171c6394181896e115c06b883511120b5c09784e926ee05944d884c901b2141c28896890d32555c252929d070e52e44da4159810a20d416b803b05de02a425482a9050a0a341558315067a0cec233817f0216056417f82f712860602154c4a90762046415489050ce651e46ed42a9855238e21d8cd911b1e1eec6c9428d810a04bc0b280d9106a0bbc16b8c03293202a42548889259e0a14155828d1046049cb6284ff0a0e42bc9a4857f04fa1fac462428d810a00ec007828d016e26d2146c08505de0b5c41a80a909520a1415583150cfe00ec06b818102b20464650828d0d16) (q (ReplayFast.packedGroup 6 0x46343d0863d2286468488b82270b61032e040800701de366c73080cb28ca4f4c6f140ef810a009c06b80810962001c0c093d32e1612042ef8deb01de0c4cb1294c11b4506060c081a19c7a39247288d4f085222620c0c4b10b8213b43e89215264636546cc8d1f04e6368a07ac30d007603d207bc085004e035c0408007025e111c05c849706b20c2cb80890701ee5bec882867f2342445c27281e11aa103de05c80072e020d641ea8241010205446b48027000e347c1788da281eb441433f872d236903be71e8ddf1c92394421488d4819713bc6a988991cc10206042812f259e009c00380811f42112425c9349011a032ca95811b134203ae4d887d7194e03d44e382bf0a89032e04280810972009c2248007134239743eb84a91b3e331c73480cb2ed21c8c16c89750b920ef2065c085000e009c040844913421f5c6ab812f00e6395c73580cb0d5e0c643a9847b104e092c7274081810a04bc0138007010254ac06b8129134239146cf8e57104612bc17b953706261f3c3c3878f264e4b1c0758de70a8209f49849729055a0bac25d8d57047a0e72075c31327a60cb46ab930b1cd5029e042802702a2001c19987d70842056c3a587d109da12bc6ee94651c8d0206013800709e202040538e451cba379c08c8cc728ca48247348e6b1c9e2574b7d40e7ad36054c9c940a7800e367a040c00709e2009c9e98d571c8a39746cf82f70232331c9048e691c9e5da405c8e6b05e20d62013c007010229e40038081133a26646ce8027010a04bc27492cf014e2c44a3287af2e22399c732820f08ae12dca9589b115f60b6408a8143023632bc06c88fb09ae03ac073856f194e03d4b5592a503a20684347870d183247ccba740eb8706129438b841e81cf0bdc258815128123b0427640a7810a04bc96780070102367417b899d1332009c27493d3014e12e49a4808d00e60b5408a8e55190a039c22b952b02362a2c07a40e7800e083c7378785084a05e4b5c8e4c814f0204003808527a635546ce82f7133a266401384b102a2029c4d882d5065a03dc7128e66814f35a41074081800e054401380eb010203bc0c084b1010a029c27687d10e961f4c3ed80e705ee4afc9688a5714fa4d6432f8da708e506060778081004e001c1078a432e22295a077c08505aa009c2588085000e03ac04080ef041e029c27687d30fb61f4495f84b909d204bc22b937301ce4b440c08847108a287453e8a910ac25a8c26f8a39208a197c64892df04d6453c3438cf68303001c0428a1d14fa1cd4b5140e7800e020452140a7814e3eac1b1811b01cd03be0408027000e02145218119187624b2040c0eb004e12c40a88007010a04bc27492cf269201cc08a812901de0b640c0820f03be13b43e887d30e961ea43ed81e328521a8c32f855b25c20204112422d861a1cc40004225825e01cc094808d259e12e44958d991b2e32bc743965683c70234343868b2cc2253465741df886610b44c888dd1c91060601380eb01de02149a48115025e01cc04684b90962001c0a5842d09da39bc3e787d10fa635d499392c7242a1f6c34592b108ca1a8c6d1834b0ab65ca41dc83b71a3e0dbc22285e727be365a0a5cd992e223782077c085025e01cc094808d26924b3c25c84b1000e13a49e982d501de13b43e892150296083c22b952b02364dcc54580f502de1434b3a88d1132224443098b6082974c8c62a8d991a3e158420340ef810a4d2408a812f00e6001c219842d1b3226447248c8311ba30ec10740eb804e12c4003808501d64d8c27687d30302077c2af80ef041e12dc0a584df2d61052e186803b0e62052c0ed800081df009c07580ee83bf001c5384181800e009c2c080f7029612c4075936309da1f4c04280ef041e12dc26f96b1000e03ac538414b861a00ec39891aa81df001c258936309da1f4490a9323148503ae01384b102a2001c042812f259e03ac0a58181011603bc10784b72a56137c9ba8afb022a077c27687d10fa61d2cb5880811b29077e21094092dee10d41e4898b13125c82077c0270296001c258845f01de13b43e887d3242a1f6c9918d752dda3652077c007010a1084a0496f7086a03841e4841b0f5a262c4c4848f01dd060600382d88297021416a808527a6001c01380eb025e160407b814b022a077c10784b70236060405c96f703c60cb434a95b72dc226c20f1c12f2a5612dc9e992cf09d21cbc44483c3239a26c401282c1193d0606185818083bf001c0ef93031b2a30ec640414b800e03dc04284b1025e13a40a5820f08ae12dca95847309be1adc32f938b08e21a741a2880d25ba13b498194091312313426c85ee8297001c07b858127a6077c78393030296365408c903483bf001c3e787d10faa4b1c90a87fd264631546ca83751a3e368c13587b50c0903ae186803b0e620004045858101ee46aa073c845085a029c0738a7501d610da073c421085a029c4398a75004a039c21b418186b25c04279913c82971084a0496f701c20f2420d922f089503deb568e211c85009e003802714f503a60038a7a80770bdc09e4027800e021409792cf007603a4b9486b11342268c7318d57004e379c6cf82f704fa0b640d980f71c8a4d2425c811525b601cc72b85e70296397422b89b12a56329c713870d0e2e46120a5c4a904fa0c5421684ed0f9e1f443c3878f264e) (ReplayFast.packedGroup 6 0xc2408588170b0203da0c9c03b17362e2c69281e12b3a4462064c151015200ec61c8193184603245de4193895200ec66392d71406207c96e87bf09da4c0c2318421085a2ec41a589771769060607480a9007603bc08b814b256a523c54f414b80762aca08bc4a90076331c54f40f782fe46ac046858281d303a405480f580762f845d6971117820b4c55140e9815203d401d80e901ee2efcb8882d317a503de074803b0d1203dc62b8bb881ef03a407a803b022e03dc0a58a0302325c4461d8c5882971a24254803b05a6225c0a581192e2221f4737414b97562ed46b7842d298103de01d814b140603dc500414b8076042c16994510b66209c90a93231736064c5c5411781d203d416986890d5e00ec08b8a892a5219cc18b8baa822f2ec4b888bc481ef4c8c966932e81d303d4254803b141e309416980e881eb03bc0a8803b01922a7a077c03b156103a6357803b183a2f3c3468317298254a4216843317fa3044603810b25f603a2075c43301722fda074cc1d174a064c5ca40678ac21f4c3d387d10f520e5c2558067022d039e01d8aa281af2ef4a328bd0819700ec4ef408580762aba040caab007701cc01d8017000e386c0408e110bfa10745314081802e001c01d8e1b0032360c70b8085019601cc258896912ce186c0408a631c1a26c4a9b832d0fa6373c3ed93cf26b2386432f87232dba273a065c073002e001c06580a72ed2385c7098dcf2e22360a065c017000e38647098e171b06046418284bc80e7029c00b80071c2a298c00b80071c2e12c44b48967010a04bc96785ed09da1f443e987a90fb6032c25b952b13620cb46e7868b2dfe4c1c8228c6f1c1a156c04588dd194e01cc1dc8e0f1d0e3842065c017000e385c25885ed09da1f4490a8e132646360a053c0070076005c70d408192ce38540538a628077005c0038e170d1212c44b386f7010225a4042812f14c6032c4d88313007601cc0538e111c2a598c2f694448077259c25b8e170d1238342298e1501ae384401d95370852125c3e894291c1e1ea432f8423069628d203dc38300f5032e00b80071c2e384c3de8d828103005c0038e1b002e001c70c8e17079e360a01dcd411c2e38346f68e10804f10bca994017800e005c42284e9010a009c00b80810076039c06584b9000e290c0748a570f5e519453e8a7f09be00645db40e9802e001c2748085004e020401d80e7019629cc4238457096212e4097937301d229f42379769087a29fc53a84252c7e0f743e98a910fb6453423940e9802e001c52180e708ae00ec2588081010a4b4440f92dd2c7e29d49ab837b19c229fa065c4b90e66110c97083cd0ca626a46544081802e001c42280e90076005c0138007010a04bc4238a4314ae032ca3287af0d1612dc53f8a7d00321c8c59d80f90616172cba7865f0e3250a424f8c2d08424ecc04040e9810a039c25b8457025e03a41968b811e5903a600b800701ce02144238c6b1472290c17b8a71096e115c01d802702a204bc2748a7f07ba1abc3448319084210bc04093f914e628b4a9e882706c62f2c3a58c35094a480c0ad838304f604549bf40e78076005c00380cb82a2290c4fa80c985ee35a2040d72d14e100ee0748017804e05440038085025e0204258803b002e4d240398115014e24ac4c882f701922634760963e81934d24053892b022a53dca5c92e1017223442ad865f06b21a744078d0a814f4d2408d808d08923e84097952b096e4b3c0754017810212c4013800701ae005c053817102e626244c689912c7e1f3c99395cd272a03242f0826108022442053c085004e035c094803b096e0204258812f259e054400389b1014e0cb416c8afb0116045408d8caf01b2153c21084ed0fa21d2c0ad82f305ee2cec09e40a7810a00ec01380d7025226c41898017096e0204258800701962bec6f58333022a12042ef94c11b460bdc05340cb825226c4189812f259e12dc22b84b109d24f4c16a82b705822d74252814306de32bc47d84c90342170427687cf0fa64b1c9d48e47191215942594017810a009c06b803b096e115c0408007025e13a422380cb002e05d4283892b131226441c39537085212943e986870fb64d4c46882d5017225341ac830b22d5032e0138447010a035c094803b025e4b3c00389b101960cb416c808b195e036408240cb810a00ec01380d7025226c418984470fae12dc04084b102a2001c19982b716ba045405c970102b61d243a592c70fa24ea42768e470852396201dc081010a009c003812f00763e8422484b9269201cc08a8d870fae032c1de82d901ce0cb441180b52651039e07382411ca639840778d5281cf039c07a86731cde51e4b7740f59b32347c6d180ef884a2262073cd970f7a3942065c0270076112404293491b0e1f5c08a8081000e04bc1ea80b904820d641859701120e42f406596fb220a19fc9f48d58819711249a48d870fae04bc05c890706160d6407a80e70b920b54b748eaa8077001c01d80b901ee0c2c0ba84ff02de14444958d870d020a6201dc085004e035c04084b1000e04bc0659729007603bc6f184ef1c8209047298d9b1aa609f427682f7062a1f3c3c3878f264e0ab4175823d272903be06b84b1000e052c077963f0fa21ea490a93231b2a340c21140ef9bbe5c446cb403b80325da41969439254e0c3401d91050cfe))) (q (ReplayFast.packedGroup 6 0x346454c41f7ab3a3aaa0f2c4470c9e15cc92d4181860606020f1d2a31d550786a4a884e83bf48a469f41a180763c220c9c6d72aad063e26e955682f72b94094843f082d059e21f8fd082b3137c9ea411789a2132ca219350821712dc91d94ff2c66555a078cfff2102118484540ef8c5244f203fc07f2c8503ae08d8112819307dcadc406b9e463c844d54043826e020200bc017102e0b5c04182d101020c2401d8aa315420bdca32827d0d221c9455a4017802e01ac04081370086032454c82d316ee2dcc5c4946516e9032600b806b010204dc02180c91562005c040806b019204dc0218aaf0ac22ad43449045086602e408b40c9826e010c169810b01922f845e78bbb28ca3092064c0ef01d603245dc40eb81d62f4c5e2868908a503ae2b0868b208a114c07540ef97822f7c345845317ad01ae03380810e4a581495a963b173e1ac44dc84e7002e04dc18484df125222acb16818f208e042c25b85f701e24dd400087eb2bea055c06a806b119a0bdc462406b8ba218240354017800e005c039c2d713bd005e00389ff02b203bc040819302b20c24039817b0e52172c376878b02ce45cc00b87a482f7001c5f0407380e603be16980ee82cf0bdc527407380e6059c527407380e6281a0acc03b13be064c04083090366068439485cb2b021bb451e88c302b204bc0af8a5902f50566040819303420b4c50383090e52172c376865f1426035c0ac41a185a600ec5038a130d5e29342b084b1268a0c5c502419381021c940d9818f00ce2e7c35884e709be12dc5db418f90660b720c0c66f26cd052e36b834081ef220c5c840f581ee03d43608d2681ef03d47ca81b51f4903d67dc86c120e503a668b8ab281973e6462f8dc50ac636a2040c03b0102032c07a8c09184603a407b8bd1142226d45ff842f0d1641142b282d7170d03d60658081007603dc6048c23183e12c4a8787d30fb603d416b80e881ef032c169814a81d300ec55980cb810200ec07b818f01960b4c0d080cb032603a4169803b136a060401387d10fa64afc3ed92d117564fac0418b728327032c25882ff007603a47528eaf177103a6065803b17661ebc1698bc6819712c417f803b022e2a7c0658ea525a21ebc5578815103e2a8496392dd0e3603a4b1f8ab515561a24b8b93f91539063e033803b156212dc5078bbb116a22cc0408c0701ee1ab417f8151031e30744da8bfd004e1f3c3c782d3179e51949848c25062a10645d2418f977610cc23c8ea5182212bc5fe82d3011a042c21f8bcf03ca0c448b58b9481ef020401d8bd917c22eb43378aa3140e03dc5e0868b126e54742178bdf136a2f5a08bc03b155103de16980e681d32aa40138aa681932c44a328c208103032403380f7010212c401d8a0717c6226c46e8bd701d22f7c2238bad060a19bc1698bc1079e1a2c5f2893720461c9c21485a108562f6a074c03b00ce226c46e8bd7096e13740c993028193019c07b8081139212dc22b803b022e28440748bbd05ee0b4c0648bd109ce1c9c1928ba7062a0b5c0c740e9916e23745ff84b709ba307c0748193886a5ac43e94117810203dc01d8193022e0684033803b2d0e06040ef92d10cde1ebc40d87db2d7a0b5c5ba41df8076019c4e49687030212dc17f8457175654040ef8bbf09ce1c9c1928b6f1736020c0c7c8212cca063c1588c0c83bf00ec44882ff096e12c418b8ab72982197c21492e5176a046c2ec4193810203dc01d81170326068650287af1405064e03386ad05fe272401d96870302064c96887af103e5b3c5884193896e12c426e8bb91f1a2244a809303086a22fc3e9865f0f4e555c972834b02360e4c2ec8371176906065e287af1761045e169808180762a8c01d8ab3022e03dc0338181010200ec55087af153d020601d8aa713be00ec42c885b00ce2a7c9688815103e4b1c96e953701025d14a9e8a9d17ba587455a41819f564b8408a865f0e25045e01d8aa300762acc08b84e701ee019c26e803b019600649f880850962019c01d8a9f10b24b443d7881f15424b7434a930309da2a9c21680b70426020208bc0f700762acc258803b153e4d5c55a40f780762f84033811701ee00ec07789c9064a28bc6118ba505fe1ab41698bcf17761d449034117807603bc5f0803b1846019c01d8c1d1166283c46e8bfd26061f4495f96d301722e5207bc03b184a00ec5f080ef00762eeca3282d3179d03d660f8bd118465bfc5c340ed89c25b9a074cc1f26062ffa03dc0ed00f5019e054806701d212a401d8a07026e2f8c07a8be50e4e2eb400c81190cea4decaee8bc1242a201c9e78be081eb00ec09b8be309524ff45d640e980ce02a401d80e9026e280c50782a3140a0b4c4ef40e980ce02a4074872700324dec254803b01ea03dc5de971117a103de01d84a901ea331ca80894e81d312a401d80e901ea0b4c0648cc7177e2af45d540f59776331c61140e98196045c09b814a81af519450240c981ae309a033c0a901ea03a405484a90076019c5dc8cc7183e4ad458897111839019e0c080e9015200ec06492b500ce283c50197111409019e05484a9007603dc17b82fb1776224c4478b8b173e042c40b8bb317622dcc033950e81ef1c94b0280a9007603dc0c98119256a1c94b0281a12e2209f45d28b9504d220da0d0d2b50e4a58145ce8b8d03c209a477e90fe81ef) (q (ReplayFast.packedGroup 6 0x174853820520c10176100820d2251015e34a8133256a015cb70832d1141015e95a800309be115c25b8f2d0d2a04cc02e962900d60cb404b95f5034e11c416a8056812f01ac02e84b7047a115c7968cbb0266046c15b811280d71ac4ba5869509ce0174b5581332c5211bc4e18003012e08f40358cc10c1657d4287406b8d625d2c00184df09ce184c380815880bb032425b89c30006025c35892b5047a137c22b8f2d09ce04cc02e838300d60294387860d081e136c0ac8191022203e20c8c4e708ae1ac426f84db2bea069a0acd2b50d2a139c09984b708ae2c3a052c05d1386115c25b8f2d047a0e0c052811b2e110296064805d0266270c22b84b71e5a08f495a8003012e0e0c03580a509be11c49c583eb2e45029611e8457096e3cb41c186b10006137c4e184150816104465f9535014a5a7cbae84730d6e4e2c33b86d70172144c0f7859e80d718141969239101501760018457096e3cb4099838700ba1dcc03540f99f5a11ca035c457096e3cb400183870d2a139c00987050192270c26f86b100d63304b4f955702ae03541f2916880d7115c25b8f2d00060e1c00984e70d2a1c1406489c3012e1ac426f815701aa0a2c9be806b07a60d8422b84b71e5a000c1c3801309ce1ac434a870502ae270c04b84df26fa1c8433b82b70cb901ae27386b101aa12dc22b84df13860f2c91b87930db601ac2e240c98d62137c34a921f1386115c25b8f2d00064ad404b80f9065603242c686eb0cbe180c953815905aa064202bc057265506465f58bf116f210b425897068193184c1bd80c882b3270c0018097256a042e01d8bee819312dc07c8513125219dc18587c5139d025e35892b52ed21c8cb5a8331167617c45a3406b89be0b5408582d3000608f409984b708ae025c064815904425134b3485d323e61b5c03582c52b1e3c542528bb70502555c046839923d22f22064c4df2d19025e26f82d50216088416982d50b96234425b84df000632442e9817102163bcc3f585f7011a2eda037c061058501ae26f86d70ba60da4aab40639dd23d9c0e28eac800712dc22b813307021a5c283850509ee08f426f800305a60b54085806326e6510c2aa84a50aa20e1403584732aae046c0a18f7b004a1fac04b88d300dd025e26f84570d9e47a2037d73b08a232148aa916523b618bc8e9406b8266115c25b869700c612942a885552886137c16a810b05a6000c36d86e50c8e01ac8399165218e456c8b081b90c3a3212035c13308ae12dc34b8063094a154400186db243e0b4ca2186e50c8e0e142aa937309be0b54085823d00d6321427191d90c42476a035c2d305aa12dc22b81330702141c28287eb0286025c0358b5d056e26c2035c64706a1018e26f82d502160b4c001853f054e1af403186db0dca01ac03785471ed63ccc7748efb1eda14843108587041208c40da85b512260642037cef3006101ae2a9854d0c8e3ccc0cf8ee880c7137c16a810b05a611cc0a18235006313a45bc40038006319c34b8133096e115c16982d5006215540d2854d057e3b2476d806b1e7e3d3c0e188bc80630b54169800318ce12dc26f803100c601bc0648ea31de6050c1d484708193000c63382d305aa00c4328806280df319c26f806f117a56cc3ca819280df137c7518ef30bee17242c040639dc20d62018c063047a000c16a8457096e04cc9b994430d2e12941c280310aa2319c26f806f0d96093c3238eab1a0222f4851915b036a43b2037c06300060b4c16a845718ce140426f91e903ea1c42031c23d00060b5422b84b702664dcca218697094a0e1401885070a0a137c368879523d24c4c238403198ce13dc26f84732aae046c0a18f7b0fd622f41f985070a0a234c0f140038d2e141c28284f7026612dc26f8457000600c423995570de6046c2658cad26e60e1405d8f7a8063000c00b8503047a137c03784cb0de20b540188063019255a400b84b725164caa064c06305720adc16a88c30a0208ac13280c88457028400b8f150a0613dc533406385aa230c05084cd026608ac07585070a0a009400b84e900c655a47518b7880c7126c274806318622822115c501034a0322037c23d08ae12dc09993730d2e12941c280030a0e141426f806f04420284012811b271602e416a80971f4501be26f806e810f021c8a791570c3e4562043c0870c52188c8ae4087810e45420f5d1c90c4e18b48eb41958c4a18bc8e7400389be000c037c2d50215000e2e985cb002e08f409984b709be115c10b80032aae0904b5040038ba6172c34b85070a0a08f409984b709be115c36b86d1000647a49b984a527160e1408d95f323c5000e10b81f90a7e0a9c7748f331e3606547b6822b0b16067c2a68efb036a06446db87610eca3aec3ab876b0e7e55a40b481eb1d5a3d7400180052d420e24037419f9eda126c34b819f0ab23d9c0d281c3192d06567998ee90a7e558c2a98f671df614740ca8ead2ad2533475d8f5f0c5e528a120d37309963c54377423d89be04ccafe423596b63a82109c0170469001e04082d30426005c0038a9a84270b44169806709be005cb00803b047a1ca419f8212847b019c26f80172c0200ec69b8d25047a04dc4ef423d80762a64557817904da41ca11dc4df08ae3aac76680b10dae1b341f38cbd1b6908967d880a1252e055cbb08ee101a9084e54f8301155e) (ReplayFast.packedGroup 6 0x38c00b80a502d606bc0fbc1f7040e08348ab41f7a13a082c83541af802e02fc3f582d303661a94082926702d602840218017014a06ac25c8445273a0ee20d5c1b30602032a071d297017f0b4c02181b3002e02949798ecd003a07dc05f9267044a05ac11080e328e6176c29e8023093a06ac0d781792c0a00547678699050e12948318145051e3fea071c1b3002e4bcc02180a5003a07dc76680bf044a05ac82d82d307e60fbc07194490a6e0edc06582f51c390896008800f05a6010c0d9801700ea159caba845d11a614f2110d05b038e070c0b5820383fa3e1205fc01703664bcc021801d017e07de93592830b020df41f983ef28d102fe0d9801725e60294371804320b61faca8b8301017d06e600888d2835309b40434129849206b2071ceb70251030e07180c2834b422c852820b20e1068600881431cbd067e00b81f7014905b639084092749058e1388bf482973c949a08ec281c7005c0528db5015224540fd90ab212e118480340c3a25640542309120808b011400b831118a2491400b9229102e0b5c9768d42808b030c00b80a506b6067c6d9804501060cfc8b0826904da310450b848916e5030e00b80a50296038c061804506220c7419f926f1f5a196c37584df052e091c14f88f28297038c02280e7867e005c78080a481c7030c00b92990a120c7493740c381c60114008800f002e029419d833f0dfa3c040bc816325da0a5c06182d305ae26c429c40e381c6039c0a541638526323480f414ba532028400b814b091a130406294cb294d052e00b83110022028494c80172b3a3ec4061831d02da055c24484bf102d039e07180170da60c42071c017008a0c4419f8c370296038c22b84df0dd65d8453b84b70676004c09f814305a60b5cb3f80f501cd038e0a58045002e0c4419f8c3718c207bc0fa9761044613e428086eb098613240918ef901c6051409f8143102e0b4cb3f88c08297005c052833f008a052c0bc9007129643420a5c01706220cec044833f0296137c23986eb2ec2039c16881a08297005c188833b067e205c07381ef2ec2088c37584c901c6052c9698a988297005c188833f0676205c07381ef04465d8437584c901c62a64206816281c7205c00b80a50e2a038a073c017014a250454c80e385a62012022c007008a005c05285db06b61b9437485a100ce00ec0718b1108662f040a88aa108e6555c08a834b07c25c32071c0170bb61b94003806706760224071811508e60682071c0170bb61b9402286e900ce052c19d8089086600ec052835b0b42038c0a894652e1a2ad43a795570f565a2a071c0170bb61b94a3980070dd2019c071833b0112115c01d86d5067e14f40738a0705ae11cc4e79557096e2ddc935813f02864ca41cc869900c612920a5c017014a0d6c19d803b00ce005c0528089034a052c08a8473155d069601d8bde829700ec0a8970d0e92200461040e386ba49b2022c045000e00ec5e34045802e176c022803b17b1011600b80a506b6519449f803b1815008601b8044801f00ec00788a0803f252c2e7401d8442007a007c00f067e003c0718017014a0d6c0b9816f2262116c0a5801d20e643fc14a820307d2459a00ec17302de40c40b78021003a34ec0fd86d507ce3b9c77484db0076055a0a5c17302de05d483e910903f644d2071c00f00bb005c188400f82e605bc00b80a51d5613fc286800f0bba0fcc0d2851129d206a4121400f801e005c052817302de0cf475a400f81c61ca400b80a502e605bc02e8137001e0074a1d40e3834a005c052814b060205cc4bc8089130a143428380e30c2224340dc85e52229038e0b9808902e255f412e80e3108106e64bc89850a1a05c42838611121a17948c5823921c1052e0d28017014a0bd40b9816f02ea3aac0dc910120aa0a540a59116837305cc0b781b905ce530c0fd907e837305bc0ba91f483535be40c78d86834b00ec448419f80762ee20cac4c7297d064e1c180dd2bd5059e01d8bae825306a4718805b1fda3aac1f78104817f02340458c450196160482d402380ce12dc01184df002e02941ad8d5f29963b34755845700763ad4366823b2771008e01180172b39008e01192970046005c052835b05ae019ca23845709be12dc75a8ecd0d9a1b5ca6593b907e6063a011c017014a0d6c0338023096e357c7554023ac0a20d40038017014a0d6c03384b71abe3b8425b84df02e60284a658d29018a237401180a1096e07d4112850106721c12011d7250c0e07d200fceab014900460ca802309be0d1400f95570cbe00ec0c988ab0022067c45d88b10d122a24a1488a7084221ca00fc03b10b500461a38129069200449ed96db1112008c09b88a48023008c4e88011003e02fa011c023108e059c1a3812906924f6cb6d8889004622920b3c1a50046067c285850509fa17540dc81670af2262c4d2898f133a157c2d4873123b1059e0ca8167025106e6008801f017e06960118195139221c2011c017032a0d14008802329ce272426e8874833f00ec45a41958076019c4524193807622920c8c20d20e501ae0358cb721fe08148b04159842e4a2207cc3cb246e0fda064d0110d2102961ac803b00ce001c5c68b8b014a03245cc9465171d03265c58b8d06b202243928b8f05ee09f419d8690814b02041ac4097832a07aa035ccb703fa082c894405d9ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc4904403a6f219544b685f302c1100683988a9203d0fee08c920886ab3ba41aa8f5c87bb044414143c985720adc12f42638792098a167c695059d007e00f907d07ba461a1f6c5470a9a097a14fd1c1212a0a7c81743e9a13640cc149917e87c3426c8ea829f20650f7614f9026852b46e4847829522e90f5e01d8be887a3186c1e843cf879e0f46b82842d1c910f3eb828e4c879b2fac2168bee87972f0cb888bf087930afc13043c7823600921e2c33504c90f0e01d8baf14060f060118a9e85df005c62342c58b3207d20f5c1eb058a451c0fe911a858b082c16241eba312442c0ff913682ff0cfc04bc17f002d021e04380970c5607aa0c3c50107960882006c00d0171054e27082fb030e49140ca95fe801b02c4223816f001a00fc12780f902be167417d8ad481f3111c05880f8826b1cb432540f9858e153a006c0f907ea003207cc0b9001a1324223834703ca13e429781350c91003605c83c107860034177815308ba038406f844702de13a417d818701f213dc29786490c9e0f140d742ef8a6a061c17743c382de03640dc43c1a8260f0422381d70c910f06a0983c10786135c09a80b883c7005c186413581c2037c06c816f03c606e41a3813509ee05841e2c70f0c310f0e22380b906920fda1e0c0d90b2e16541dfc4e90f2205bc0dc43bd8a360e3c0df432980762fca172c329014e0b945574329814e2fba0f8c32903e107e60fc8d22822f07e408b43b183f2343a0f2c1f925e5078e0fc81e483bf07e40ef40bb83f2078a052c0bb0149005e00b80a4875f07e41e243ab83f24c92151c2a30149024e0fc8092820307e408043a583f20eba1cec1f913990e660fc93ba833b0674052428f851e02921cbc8f901490e4e3e280a4870f07e49dc438583f24e7a1c1c1f918890c760fc831c870307e422d437d83f23fb21bcc1f90e110dde0fc853c86eb07e435c437383f231421b8c1f9120d0dbe0fc89ac86d707e4634401b83f2006a1b4c1f918850d9e0fc894686c307e4ace435d83f21d6a1adc1f90d490d660fc896086a307e4b2e434983f248a21a3c1f924b50d160fc9760868707e4ba840ad83f202b2199c1f928ad0cc6b5080a4865b07e4b1e432b83f25902193c1f928e5089611280a4864b07e4afc432183f24a0a18fc1f92b2906160fc8184863707e4768431983f233fa18bc1f929510c560fc9328862307e4976430b83f21fe2184c1f925490c0e0fc875e85f707e491342f583f23ec205fc0bf0149087610e80a4831707e40c5421f843e029210cc2190149084610880a4842b08540524217842e0292178c1f9240107b60f680a4830f07e40c341ef83f207ba177c5cd01490bae0fc85da818b07e406241f583f207d20f9c1f903e502be05780a4816b02d405242e98ba6029205cc0b901490b9e01d8bef05cb008c50642e1990e0092100c02f040207f40fd8ed684033c741008ece83c334a4050801c82ff075416b881701060b4404081f902fe0cf40f087251e11078626f9229293231440f0417f860205fa169cab10ac22aba162c20521e909ce4ff80231531030e00b92f28013005c97980070012008c16e4009807627fc4ef800f002e0cfc0f38c690012030c94c8ecb09f2140428483630d0209ca061c01718d202941ad817913be0cfc780801703ce251419f86e507e6063c05493930185079e00b81e700890ad600b848925e6067a158d19d2106082489d42ad8c76041208bc7ef03a2191a008c011022d0aae0088d708177004405d40ed802203b2154c01105c10a9e00884be83e300440f842a380220c8214bc011195d0676008819c851f004462d428d80222d42145c01107f50a1e0088a90850b0044590428180221a9a13fc011111909ee008934a84e700444e24271802250da135c0111675093e0089390849700445e6424780224bfa121c011182d0906008951080fb004403e423980224c4211ac011138108ae0089730844b0044af9422180224f020d7c011104506ae008921c835300442ba40eb80224d42073c0111861038e00892ee8197004440540c9802216fa05fc01123e501760088512804b0044012402385ae0174021808100ce008c01d80bf05a62dd45c4946516ed02fe95a8b752c0a2dc40448313256a1c945bb8017014a0c0413e8b8304d2032202ec017014a02fc02e835b02f2010c02280e30366511c169833f019641cc8518ee9037a071c82782251f29038e00880bf067e0cec0218045001e0b4c0d98017014a491405880e3011a050c0a381410206575c618845d00ba0d6c04484e102f23c043e0959d11e2310c239867701d60994b9284cd0f61017602e80be81c702fc0218045016e02c40d99245002e0b4c19f80cb1d421fac93380e307da0c4400881b3248a0cfc19d8045001e0b4c00b80a506b602240bc81a9182e1edc07392990a021424a53869908ae12dc25241a9802e0294bb08f0081c7004402180bf008a005c169833f019606cc92287eb24ce5b2c05880b7001e0294082805b0d4a5b64157802509ee140c0d493750d020dac47981950f6e3a72065c00f036606142c0808d11ba0e7c54680f4817f005c05f81b301960284021928103e9032e05f81b3002e568400880bf001e010c0d98017014a02840718ee1035e0234618845d0ace07dc06581790356545c82141f783ee42146fa913c835f) (ReplayFast.packedGroup 6 0x1660188cf102961b6c007805905be0b64a17814301ca0a1c08d8a09044a2de40d180f481cb052c018805905be0b6467886e70da6003c08a8c6119ca00f49c9828b0212039450480f7294e02e43dc827b07a625ba072ca0901721a145f3920917d1036e678821480b300c4678821500b101ee12582c680b300c402c812305aa00f409183c3024e04240c78cc90796083a02cc03119e2052c373800f08d6532c079813f0236016400980e5044a282202cc03108d6052c37394cb01e6046c33b86790db6003c012819900b20a14305826101b6282202cc03119e211ac0a586e7299603cc08d800f004a066416a813f028619dc33c846d08ae117c02c807b00fb08640ee407bacee15e4274833507d90166007802500f60b5409f81b3006233c40a586db2bd2595cad5807d089e470c4c1805907aa0d52079c03105b65d344cb8aa48063052c007865f2c0a002416b82d1007a0aa455884b115462ad4a088aa08007052c00786d30dca1b6c01886470c9603cc11c80ff048e000c16f423984c609840e882d88007003c12382d904c6000ca1697390471091e323856d03a208e41309739285903ce36d86e50062191c295864b0da63394007812318c23be49c994a718660424123825923c610e41f1844309d215fc07982d503a20f1212cccc901fe098c54683c480631b9c36d86e50da6339400785fb0c0217d411c812318c24e4c0a18145021233c410c825b05b2265c50480b92b92136c0188ea31d420964156425b8bfe17ec16a8339053a0ac419a825b250d0ac69bb8a08853b17fc30085fb199225d40be83351eae1c1214dc3132e961b1a140c02b1dba552a13dc0f7183105ce0b78173003908ee1f782ea8427072caba41e3810a2cbc2138b2c831302ec6618d0c82ab0ac420f820b040e42620a9c6f30dde09ec397414b9052078a072c15501ca057a092c4b91791048601f8152808f011c53f40d781420312048c5990b1a0072023c45b008e0f0c01d80d6808f00ec0038a08805f00bc0238353005e04840ea923a811f08a44b9804b132a1dba017cce501221254245802f002e07941a3852f0772023c686402f807e1254245802f06a60ee2017c1d5092a122c65883b30206024401f8d0d04325cd4017816f19ae504c1c484d308ba5a140c484f702960494aba958505022822092d41304325a1411d803f0312145426884c30de6049422b920e8297134426186f308ae3b0c78e8f291bca052c109423b89a2130c37984d308ae3d047628f651eb2105414e829a824b3da431581251d71084e797829d1b8104962c484d3098625cc3b887370b6a10b420a81bd2aa902460b7845708ba125424582dd088a08ec01f941306e607941a3852f0772595c0488025024a0284017839f0152084a1cfc68303fe052a11dc16f08ae1174052839f002e08ea16ec4cf092a130c24583f7076a0ecc18f821c8477134c26884cf0932130c4f68aa502be03641df421389a6126450489ed02be0d9c87e809d073107be50880231565062e0c5801683d3005c0f480351a1a04041c081ef28260cf40d780f083df005c0f4810103de1de20f4c01703d2084c1d894e903d2005c686941303de08ec01e838502b25bac75a8016847707a410980170762504c0f7831d087907a6a0980171a1a008c0f782eb0476205c18884df2c8e36d46bc86d703d108ee94b81ef002e504c23f8d0d047603fc00b905b00460b74a97847a88ff0c8400b423b802e0ddc935801705d607bc686848108fe0d04a0986d7020a5124070942304751206a09801703de0cf41d6447f802e504c68681ef020a0e1402083b71cda4a5c29b447d85322a7a21ec3c324de0a62101c43d040e080a1e0c2990785080e1018f8683df087c0f38828831f00ec50440f188fa03c436b808081e308ec4ef823b07820cfc00b847d1a1a0f9c1f9836b03f60804766818f272603c40f786cd074a136a1e0c23b067e11f400b87290c7e277c0f782d704e6005c82d82011d9a05aca8b85670dc50e863668386847708ec1e041fb8dba0fd417540f1802e02a41b69019074207ec078423b867e005c766847d08fe08ec00d86cd010108ee19f801708fe0c740118299024608ec040447f80460cfc93d8299004649ec23e801708fe36d4033447f8dba0fd41d8926e88fb0cfc00e447b85a62a621a1d41708ed0c1e17389f683df0c1c50840ad815a0d0c93981ee88f3081c82b43ab81420eaa195c0170656067a1edc42507b511d6b79914488df0d1c75a4469a59e0b1c138418789f2061a233c0232d3511960de87e288c700fc2fc439d873a005a1dec02d0779118606d94c4827304e437a445b8076281a0c9c07503251156097852884a3008c8f640ab84a202aa228c02315f5006e22e801a889b016c082444b808202f221ecfa71f0d10de21b8ecf1dbe082c76b4437886e081c1068f28886f3d0c1048f1c885b3bd477b86bf1de1105626884cf082a14647a0442b97e21a14b898bae883f107c8a8441d885610b420e8f86885b08241058f8a88573ed47c782071f89107e1069068883b08347d7441b86c619fa20cc04d0aae341220bc03b17e110567b18f6109b510462489732847f1e0455a4227847e3f9c1138fea881f12dcaab8f7b25c5103609d810e88170b6416d814303b9102616a8aa482c7058c5ea440787861b9436f801e880b)) (q (ReplayFast.packedGroup 6 0x58417a80a900ce020c40b855b00e603dc07880a11dc20464394834501aa07e40ab81a704aa3eac18e41198cbe008c00b8ab115661a7440392bf0d9203b60218aae8153046403980f700ce025c0788161002e5a9404181dd03360c2c08284210042005c0548023014205cc1a281f90a12049c08e847d01d203b4184412780462ac432f96550e4a08fa08cc09700420584195407381ee01cc03340f780ce025c01080f102c202840b9801706560c8c15482f5102e00f40208343054e343416281f909ba3eac47296551d660622033c03b00cd02f608c810480cf05840938097004203c400b816d0046028405480bd07320a6403340bd812e03c405080230042005c4ff8307017a3434507856106c603dc0fb416d80460284054801700421ca41cc80bd1a1a106c1e0412784e603c40b08021002e10740ba812702da2aba0bac09703f2005a0b6c26d01224a040fb81c520da1874837416182fe030a0a8d0f7040a44ea077c1510c5a03ba0a8d19b0c5644ea0a2d13f234a18948d64097804203c400e8017012e0792078c03b252e504c0784139863206aa063c12325c2031a093c7290101029e12080a6815302a409386d729d5049e054865502ea005c010801d1dc210dc050813905ea07e41a28289024d04fe314862f227d04e605480170caa0c74937412789f2136c0c384dd0cf502a6054803b252e03c208ed15f034a083410491428153008400b811d0176343401d806713be0b5c1b18a0f04e602a433981790349019e01080171a1a02ec54f836300cd04760108017067a00740508023023a049c694813929320ad416882828273005c09c81ef156a060455841278042005c08e80230992049c09c8ab5000e49e455884df030207ba09cc01700421c9439381ef01d246bc5574127a922067a08ec02301060ad454f4111807e06bc18c40f385fa2f2203ec6012a6100860a580f3042a00ec01086db067e03cc10c812701b62824057800f0dc2044405c8be907862f545f88bc307965194345868517ea11cc391807d022a017416c840b02860b9c08e80490366118402d951d08a614941408f751741044600783c305e62fc46b4868508ae11cc25b805d05aa050c5bc81111d42068c5454127867e00ec552411d87860bcc01d8bd5023a105c25883cb17de2f0c342827d0d16555c22982a117ce1e0c1ab92dd2a1e2fa208ec3c305e6015c20b8785041d01f619f872300f9046618d86488227022c1c141118fd607745bc410f809a0e3c01683bd00da09a41ef873881cb00240a5407d8e5e1c3439886db004203942398057021e33c403e410f8e621b8436d80e52aae0d2c3978057245e00841e18bf105ce228c44f8bc309621a2c2298be70f7252e404683cd17d62fa465a942909da430c2ae86650fa21ea41ed861d0c56168c7db873b00e1039601d8bef082e00ec1e1820f02320f2c61d82d516f101f625b8457025e0cbc16c81430ed201f206dc15117a9017608e83c680430cfc010805d01ca036c15b874d07ba052c39184670669036e072805d0c72008419f855b02961c8c08782d905b60f740e884670222036c12f410f81b60f24087811197ea2e845f8821b17a9043e67880b5001e06ba02ec021067e049c397801900ba08f415b85f30e9a091c96d85032bb215e202ec021067e1cc43ae86e10e5e006478a8127001e151c3858763245e1c042bc81db00ba044c309837b0222136c0b68413020a1d74397810f19c227b2088c1270a8e15e4010833f1e2a1cc437087010226184c1bd872f00321d748f484d702220f740ab8ce1196627b2089c33f0e621b843978019004203cc3ae8f15024e1d8c8f485470af21c2c007811302220f740ab82d5057627b40c980df091e0672089c33f0e5e1cc43708019004203cc3ae8f1523d248bc0899168821f0b6c96d810f2bb1044e05c8a09081a0582079c33f19e1008601080e5867e063a010c0e5067e044c397802105be0b6c0e8888b0331008619f81131e2a049c09c8145027e008467296768043049c19f81130e5e3c54398813903da074409f81450dc2006412580f3001e0f0c2ad803b0856115cafe811b2aae4b84010922507460c541e7870d0e160a8c14d829483db156c3b182d900ae18142154139867e044c398824b08e6156c11c820e82270cfc08987230619044e19f803b154a049c19f824b0076156c0898cf10e5a1b8405c840f0855044e19f8cf101e6092c07286450c7218fc39686cf0076003c2ad857704560b6427a8133027207b4893859f044a135c089811b085504e667883c302c60cdc14a80b928a90396125833f024e003c28492eb0e5a1cbc37086cf0cba124424f827f05b207440ed8577031e0b6c678813905b602e420780e50d0904e6007846708a204e4084822484970cfc36d830c83271ffc112411f88662fa2010d61106f610fc0078021023e064c01242478592043a11ec7212e96435a079c33f061a0cfc0eb82df05b20d4c2ad823d01e5049e2ad833f024e08e622f80f283332a94202813b059d049e19f81990a5a14ac27d812705be15cc0e8872f0e621b8411c922f061e11dc96f9271082108e63028aa4824f0cfc296852b0ab6049c18641998a5a14ac2ad833f05b20b6c2b98731024f1b84aab80f3807610aa072c3cb0785021e01d8b7880b3021c172400380b200c467882150005) (q (ReplayFast.packedGroup 6 0x7248d287d921bd00de001803703aa3f12063c229018d00de00181d70c3600dc00191a5077a030e1a491948183000c89f81730366186c843801d014203548d2851d01824e1c0158fc5011609c407e80c28183000c06a91a5003a028489f8077020203140608fc503ba01047f88303232a036e3cd91ac81ab000c00e9087227e06cc03b861b0ae615dc9e691950a4e00cc9c381011f8a03047f880a50c7219148d6919d046e0e34063c2772ab233a2060c003227e06cc03b861b018209e43bd8759018e421c0b48e73232a3f142a491a50aee577a063c003018244fc30d81b304f21dec39e80c700ee4f42063c003036601dc00e8e7301fe3f148ce81d7123e4692060c00300ee030400e803f07090306001913f036601dc30d831b235a0d7486f83d902023f1203bc0031e863d1422391b1233a030484380b900ee3f1406380a7003a033c31c80d50aee2f9c1c68429232a2fac1f897250159035600180c1210e01dc7e2913f0382029c5bc80c7818201dc06340cf800600ac8ce861b234a19241c8851d037e0c0c86f40c7800602e4223801d06b2041203bc003018202e48438447233a186c03b80b106de05cc89f801d1fe2065c16281f906c209248d6858521be06d45d44077800601dc06080b9210e029c5bc8179078501de00180b9011601dc0b981b906de030e16380a88183003405480b900060f541a4811303ca46547e281b308620112054caa5014f010c052c0032361023e00180a1013e3b34100927c8113000c75a407380861cc2037c59303f1019e00184df01aa333c0ef8ecc80c7000ca6181fd08f1014e2798d5504ce3212028c31b0209011e054813c808b000c1bc8045227900c60018030808b000c01f8379282646940ff80cf222100de0e490de806301cc1a04023a14e081c8b040218006007200fc4b72996090a008c1af0271002604d808e800700ec00482190005001e9ac8bc28007002400b84170012005c00f830d0012005c1e1855b2e262fb410f80070006003c01082f309be036c55284b719324dd411281310022052437581150cbe207200fc01f0012001c0188023000607740c680b90012005c06d800707860bcc5ea8be917de12c4a878aa50f9e1f4416a84b70f0e1d2c5e1815b0d1609f4159811502560942018c007001202e410f80170042193c4ba8647088217845f58be917ce4e549f080268047002400b80db0045007e0108003003e018c004801705be0b640998007001e036c0118457096e03d4057806f052d008e004801701862fb200fc0c1001333c40a58007026e01142708009004602dc00f803107ce1b941f986d5102e28d423b974d199d007e003814b026e011405b84e10046003c010837328260d1c1a48379014e30dc03386eb0f1213dc26884d5155e48840444007831e001c16b80e4800f27b400b836b24f6007c01880070506101c0a5401f802e3434922803f0739000e00783c3000600d4b5b801f002e0cec01881e907e60fd41b781ab006e05e4139881708ee1b940404037803e005cb5b80310042000c01b86e5029500de0f483f3212e401c1fa8db51c5a42aa018c03100423c040748f0a803f00dc001801f01fa011c8fd805105b2022c16d4051801e008409d8ffd2ba211a422a82de808f0f0c01b810300060084b5b801f07d22a940468be7085e25745f4401f806e03f400f8655080617cc023808b05b20ae4018825d00422de460682271741011e00f8403154900de4f68021006e0b645048ffd008d00de0a3801f00064fcc5048141006a003c20191fb06ce02949608e73250d007eb5b800300420f0c00f8cf1018e00dc02882d507ba282420292870cb639cc1c9814a80a3031c4f6403785be00d406380530786008400196b70802007c007814705b20ae415b82bd053e00dc04e8cd700a2575c012935b2932554a01bc031001e00840d5825d143a00dc02c81b51fc1031e67896b70006003c01083c3020603f405c80af07c2031c16f828f011a0b1c5f4842f17cd031e007808b036e09c201bc0310042097402c8fdc8007050c00182db154a050c93d8107024600dcba68997058e202407e8459058258a49e24003828649ec0188021002e0cec1b782c718ea089c06380031539031e00b836f0062008419d8c75044e050c93d82c70622031c0e7825d153903a601880211e0234ec52d40c387860bcc6b440c1802e2de2018c0310429022606191db23b218848ad405984662e82018ccf1252e00c40f3814a8063052c072881709be0b441b4833b01120bd401080e901424a644788361068a14043db80311f5601641f58471199e030409b811711d60e92060d1f701820b9202cc64b23ee0162074c03f019f028419240c180420f0c06080c323020a4c85140c389c6458430e862b22c9030681b90390c3a40d2054c30505f1025e01580c08107124467c4067899224ca021c017012e019c1d5833d00ce00d40398097004203c40b981af00850016067800501a1010e0618021002e09cc050802300860b4c0fb928103e901ce033802101e2005c04181d503b607dc03980a902060554180813e8153019c01080f103aa00d405d801680e7019c01080f103aa00d400b80bb00ce0084078803505ae0cf40b981af01d9019e039802301ee019c010801701e2058440b80830152047407484df03c102a60108017012e) (ReplayFast.packedGroup 6 0x3f1401581c1028a00a472d841880b3000c0199087003e00940a291ad227e189c8ce8523232a040c7e2802b038200447f8801d0052074486f956508321d841c482550eae07e40b4402580b20094018c00300c23f140d9913f003e46b40e883d921bd0096001803300b201847e2801d0142007c8d6913f02e600447f88029234a0774b48879b049246540208025058e00c45f740618052022c0424059800600cc843801f235a44fc0088ff1005201648d281c300c246741fe8c9324165c8c645842f191d01860019087227e070c00f91ad00223fc411b81031f8a012c015806903861cfc3be827680b3016401480a50086321202cc0030066421c89f8029036a070486f8fc52b124f4c02c80a48067000c008913f003e00cc86f826100aa06ec0de8fc51962469202fc0030c4e59b48ce40558006007c02a814503ae016e0c2821080ab000c89f80111fe2007c8d69565247a1ddc11b82768067000c00f91ad227e00447f88029006646940a28055038e3f14081919d014a0ff4021805b13b2482c72a405b80520b9a02ac003003e00cc0a291a500223fc489f91ad00aa016c02f8fc50f3646540e482fa80bf000c01481030396467464582fb0716465202dc003003e00cc0a28055234a46b489f80111fe200a490581c905f6324c8ca83fd0f3646740818fc480ab000c00f91ad227e00447f882112abe444a019c0291bfd007e0018029003e437c0198dff000646940018033003e437c2a9913f0052015408182130522467405293d30c5e01660218bee80ab000c019801f21be00fc008913f02e63f140e3805504ae06ac8d8804303922de202ac003227e00cc014801f21be01548898fc50022041402d803f02e63fc430a91b100861c3c8c481ab00b1016e00181c700223fc4025809b04520fe421f843b019a48c43a291950e7a00b470f4055849a1a7a019c003003e437c059801c803f000c89f80111fe2007c02a805b210e02e4671802b00663f14a92919480b7000c02a801f00223fc489f802900b63f1408281bb0a4608448ca9113005a1fd439c8ce90712075c725405b803e00a40ec8e2880ab000c00f8379003a02440fc401f800600447f8913f234a007c88981bd0a862fea01bc00302063f1489f91a5037a043c061401f800644fc0088ff1234a007c7e2810308ca467200fc00300ca44fc0088105000602840088ff1090e48f43bb81bd045e09bc087919507d60392008c0ff000601540528043233a44fc014810b0c4e04fc8d691a50a8e3e5c0018055233a00a40528043021604fc8d2852d227e189c8d6854702e63d0c7a283a905fa010400f80b907ca1cbc398922f00221c2c1109225021a055a00fc00300aa467401480a50086042c89f8627235a1cbc3838731000600a4021810b027e4694296804121721bcc00180fd0082010c0b980291e861b6490d964d096a1cbc01b80a91f463cb400f825080ab000c8ce8055027e469489f8627235a151c052804302e600a47a1872f0e6248bc383805b01c206bc91180b50222007202dc3cd023e2b5465c4055814a00a4024c043021500de06c80e101a6093c14b81e28053000c89f800300aa3f14024919500be46741c6805b005a00a401b80611fe201c403691b080e3000c7e29195233a0e34016861b234a19240e3956f049a031c889406d8006012c31c9583235a088c1fe806d19d21ce43a180d080c3000c02f8029006e0abc3248db10a96007202fc0030092465402a8fc501aa46c48d2863d071e146c89f91ad038e559c3f4873f00e1016e0018049232a01547e2802900b63fc407480d52362469431e80db227d012600180ed234a01547e28029006e44fc0e3804900be193c32480432ade56444ed824d05720b8c637405f8006012402a8fc501da469489f81c7008200a40b8803700ee112407f91b124624f34021801d09ee2de4094849d0195012600180551f8a03b48d2913f038e00a403b861b0092016c030805f1fe2020c22491b1246218f484391ad00560df437c93848107000c7e291a5227e071c7a2919d0106421c00e80cf012d020e91893e301060ffa076c003005200dc7a18f4501da0e9c1cd80f105865632078c0d501d30154226802880db000c0e0908706f208445be911280ab040c001802900aa00dc03686492b06088c8ce91ad227e01dc30d80fd1fe20ff407482751e260012074c003063e03a2036c003005201540b8803700ee55bcac8824d0c02007401f810303e246740c1801728a900a600180770c36437c0148fc500da4654a9291a5227e03f47ec8ff080db000c86f806d000646940148fc5227e03c407e8ff081e3000c0de851b0a8600a47e2861b090e1d9c3e6856907160306081919c80db000c86f80291f8a01dc30d806d210e44fc00e81b501fa3fc4080822f2ada05a2036c00321be00a46588fc48053000c01481bb227d00a6001803700ee186c014806d071203048ca923101da46941c8919d227e00749e680ff09f23fc40fc94a281db01dcaef40c18006186c1de838d234a03548ce4029800600b40158029232a421c814853b2cdd01b6001804d006e186c03687410f9a03048d283bd19fa465491d90868183000c8d880030c7246b420c913e806f00dc06040e982020072072c041018903560018645236100de001913f0c3600dc108911303aa3f1400181b303ae)))) (q (q (ReplayFast.packedGroup 6 0x5c0858aa503161cbc2b08cb50856015c5e14007802e00640c880730e5a001c0438033002e2a94504808d0972021c0c584b111422ebcaf383050cde045401c963f17d64dc4b08887f0ab610ac06e805c80731f443e9877f0fb60a9434e81770ab604f2019c0170316006408b80270fa61f6c5d7866f2d79001e00b818b09622a9400c8033022e009c3e98baf05aa1f6c33780068067005c552801913ba0b545f58bc3084a303c5d74031802e2f5200cc01707ad003e00b83c3001e0bdc01d8bd4801f005c018803b00322fd400781170316005c01387d30fb61f443d4842f00721a249a9808701160b540008033178611045f58cb5071e108a007c01707aa003c25c808d0002112401c842517d613d43dc89dd06f615c411595e7076a04a4a254019802e025c1e18019008e12e4046800102461124342803907961094099869526b62faa023c01707aa045c25780270fa61f6c0238057139e2f0c32f93590315011e07686848063005c02383c303220c14007803b00962fd40c584b10cde00c4b2a8803013658fc0138beb022e08d429587b88137005c33787d1257e4f645ea404b860a06340258117089200e427593570315012e00b830500661aa401d88a3113e026c21784af004e00e43e787d108824c9c3d492bf17d61b143618dc9272a573421185a50b5e199c0a7814d0bd2012c1a7418d811a045c217818c8323005c1944047802e042c0238001086606360818038808f005c023401d803a0edc08b418b802e105a065c22f019505260a4864302d503de030824501ed048e0078122822f005c01d8be6810f005c04340ed87120f541a6811701d9062606f8104830f18fc320816c8303020c034838d01c905fe07f813882f3005c1164175803e02140e180f682cf190c11d401d803a04241c8816702d505ce0fc802082db03b4019838d007100b6034808f00221924069844901fe48c402180e5009600b41c7816d036607920b6d4ad0a2d031e00b96f6806f005c5044029802e2a92011c02902da00dc01180c6806f00dcb2f416d805600dc8b04003800625620b5c003072903be00180ee82a3000c0a8411d800604720b4c00302e5059e001820282c3000c21b41538006054a0adc0030839055e001846e82ab000c100414b800607820a4c0031989051600181548287000c0f54141800607da035c00300d502ee00180ba827f000c23140018006000209ec00302d504e60018252826f000c3f8413180064d32095c003072d04a60018928824f000c2d34123800609aa08cc0032df5045e00190f88227000c198411180063b32087c003224504360018ee08213000c82d41078006524a07bc003208503d600190dc81e3000c84240ed80064662074c00322190396001913881c7000c86c40e180061bca06dc0030de10366001919681ab000c8cf40d380064502068c0031f8d033e00191a6819b000c7f940cb80064382064c0031dad031e001908c8187000c84440c18006415205ac003210102ce0018f8a8153000c78e40a780063c7a052c0031d51026e0018f48812f000c7a540958006466a048c0031f85023e001913c810b000c85d4083800644ea040c003210501de0018fc080e3000c7ef406d80063e6a034c0031f5d01960018fee80c3000c7ed405f8006443a02cc0032221015600190f280a7000c7d4404f80063de2021c0031fd100e600191a28067000c7e54031800646d2015c0032289008e1048010802f010c0018031002e05cc03581f909f21404284808100564f440198023006f082c0c840338006005c23a80a680634a5c00180430ef2005a015c00301d603243c6401d800614da00dc01d00421724015801b0e5d00ae021801d8006007200dc00300361c9400eceb50055006e00186b10056007404782010076022436b816709ce49f40ab80030036042414c402b85d20082014c0030759009607580e30e59007e0019517227a06d4842401380060252008c0032362010c0c7800300223fc4014913f003e46b40128013036600cc86f95650ec21d5c01b9087003a00e47e281dd005610641c4803100060284313919d0a46465412a81f302d100e60018013003e46b489f805300c100de0018013036600447f8801f235a00cc86f95650eca1d1c3b0876b009e44fc11b80552226026c94780cd07fa46740eb80368067004c0e48003007200cc7e28013036600940088ff1227e007c8d682370052421c00e802b014201648d2879b0a3a46543b68389072246741f593cd09f207cc00b8d5480b300e401880128073000c009801f03a20512019c0030026007c0e9814500c1004e001802500223fc489f801f235a08dc0148013234a051462581c3037a071c84390df1f8a0a4401c84f700c9004e001802500223fc489f801f235a08dc014801321be00cc7e28059036a421c297803900be01960c58d5480b3000c0198fc5004a00447f8913f003e46b411b80291896014e31380c08067000c0088ff1004a44fc00f91ad046e00a40dd91b10086014c1774013800600940088ff1227e007c8d68237005215340d692532b0a37fc00984f91f8a421c00e81f303820bba012c003003e46b489f8173002200cc843801d004a189c0a2919d2362040c0218fc50382016403290df04922de49e98cdf0355019600180590066421c00f91ad227e0094313919d0206) (q (ReplayFast.packedGroup 6 0x48cc027402d8c7a1124223800303ba48c408b8643002b4f44008802d03fe0054029401f80d20304047401580b20e3c074400f809a003c04783bd01c9003e1189235130d002601780ed0012003405c4009820a000c0ee80ed24624f8c25a83bb094201fca799505013a0a5c007803b01f50016002862d0c3e034a002c0830c420352001c02f0102011c0028169010e01e4019800901fa040c03a80130136000c00a86392ade007cacf8126802b192406980cd2b06032a001c5e10c9204e4ac1805b000603dc0da823700e1004e09780de801300cc017808700f200140b48081008e004cacf804b00120054096937500fa02e49f180ed01fe18f40bf80df013501f617d831d088e03b2004c02f010e01e400280470026060c017808700f200140238013009600ccacf81690102004405c80af00fa045c08980ed01fe002203ec4490249012e0198005008e00bc04380132b3e0614095401380260082019c087005e011c002804b004200cc009c13d0c8a004a019c093005e001405c8081008e040c0b487d70066021a025c093000a08440958093042200bc05c808700f200140b48081008e0044025807d01fe112408b800983161594047805900ca0024048407d854603b49ba93e28097011c017800500fa021c0b48081020602343eb81170316159402584290129024e017808700f2060c017808700f2011c00280210142031422380930026011c0028087005e01e401080a1018a111c0498639001a2b54040816902c204341d780fd01ae0994073812d028e0684a2182cb06c9035e2a68c0506c9024e010801f01261922064c15b02820e3c05a40c381be00a2009c0131b62041203cc047000a00d401f813d002600843228db10cad018606b8020808f00bc04380050022005c023818b0ac20184048813d01de023c07f826d00ca0844004805880c3040c077404780f2018404380050b02011c0bc86b1014a038494f854d000e02e4222812100250296270800680f301842c0808d00510186b3a858100c200d407e808d00f2246406f40618a96021c00280610926011c0bc80130a9a183c94f96d90262057a030c061025e2462030c087014a220c0028021002636c40308165059a1c348e140a5819202940e080a880c313a464d813b27a626aa002c00500c103061c780e4803f007c0ba80f4800b0014040c03b005101260ac80c503f60bac08881550d9a47a2002c005009200bc081808d010e045c2b18581086a0252030c59d00c2021cac9801280c3167403040058b3a18fc002802f01fa018609e8086800b18d431f8643000a018404340058106023c94b804301a60ff430d805502720012030c63f0c6a167409e8061020e00ba030c63f0b3a04f431a80c3005e03f403082370c6a16740618643010201841fe863f01e2042494b80c08213018430d8005a3fa1fdc3a38004820f1674043861b01fa070c0678065020e4a5c0844107846e09d410b87772b16016207cc187029103ce310861d011d034606880d9071e033a036c06d01c60e3c07a40ed876e05ac08b40df858e0b8206ec0e900be0e341c5805300b20c7c31f8020802f005c08540bd802e058a05dc017081102ae00b81528137005c5d04097802e2fa2039c01707a1017600b922e8097005c5f54047802e1cba01cc017066d009e00b8d4e804b05c40b780198fd60774043400d87e6003426684d309920fac1a48021004e00e400c80470c9200a405681730a0232540c44019801a0d240238349001a009c01c80250992136402082430042012c043801901fa0d6c009805786020f0a025c49706e1011e010809f058900661a4800d00320fac01c8025099213640208243008e192400b81070042133426984c9015a05cc0be82650a023002023c0170042136426b84cd09a6132405583350c9205cc28082c1253900e600b800d004e0d2404f83eb0082009400c84d9099200e455280f902ba06ba01cc01700420104121808b017a04142bb831b1b5e04d414b84b702960bb49f94027801a027c225402587e605a200cc119003213e428485bb004e00ec0124027803217c42dd8027005f005c0c74027888e0de43244025831619f400b811d17e619bc5d74019801a0bc41f983490041003e06f8028801b0fcc00780190162003417d8024801b0fcc00684f90a7605ca006c01907e602c4007800d004b0d14010400d802e0fcc00c81690162003c1f5800d004e193c32480250e0e17ec1a2833702c6050a013c169068a005c2b6802500d500661a483f3008202ea007c3f3001e058422b802f2459003e1f983e507e2136c1a4810c800f005c00c8aa514122ebc0078033000e021c01c811707f62fb416a8bc3004e042c3918bf528ca00c2013c4df096e045c01387d3085e5ac40c54039802e28245528033010e022c00c800f000e2ebc25c82d5178600e4085811f07962fb400b84df03161cbc258868b0d62543ca8e8cb50fa2197c2ad87a9146a03849b8834b0b420f6c5f54039802e0b5425c808b114211244e383cb05fa0dfc7d1805d17d900ce00b8a09154a00645d7800f000e00cc00b800f11421c8c0c58bf50d12315c5f684b709be00e4a1490450cbe156c2b28a3508e6045c1af811b011a11240794039802e2284212842f17d6045c3dc808d2dc618e49ba817a8067005c00c8aa51412003c003810b023e) (ReplayFast.packedGroup 5 0x5bc0d4859c8023003c1bc802d02220554044801b070e0dd436b863f00224d240404011864e0054190400f805a000401283b7297603fc1f7844906fa0c9c1bb800f2846007ca0980190222055404481ad03620e1c36b80110029007e26c86b101d6057c29a801e801f0edc1f7844906ee52ec0129297001e1b3407585350111003e1f7844906ee0c9ca09844901fe0094016811102aa02241c38375121e00a40b2832f001d00b601d80a48027004c0a293d1005a082c087402d82a2043a015c0570001007e05e803900c5003e01080bf0dae07ec055400980920222002c4a109260bec18f83b280030014000804107e614cc1b68d0d070203140ac809f0146003400482fc801b0bac1bb80eb00cd002600280010f2a11240174001800a504c00280090002000c00686d7001e03b41f78327009200ec00ac0bb027e0f0a008c2bf02c9003e0029297000a0024000800d0d9a07ec01781550222006c1bb83752d2a02049a48006801b05e4004c02f000a03e408b84492e2a0054a3180ed2b1e008a002c02f00220024006801701de0014028800e80270044041814503fe4f4402f400d8012004c006801f02da008c00a8116803f0024009800d01da000ca31802c80270024009801f0c9619242bb8002803f007c010800900a1007e0098009002a0c5c17d401581da518c0c240098012111c22480138026005401193d100d5004e020923100c100260048080801f0de4010400981fe00440b48009088a12e41be831d002e16b404b8013007a0a32004c0110002000c0d981170066002401583eb002e007c0078303008500ae01981170022005c01593d12462010c00f403386f200cc010402b804200440a0813d001e18ac1818009005500ce12a81f8805b005408b8011030200b403b862d002d00b600881170302082402240158c36045c0018011002a111c07681810c7208240168379016500b60088209022e00cc0d980d9016a07341ec80e2802b045c00880150c8a060410481ff01ba00b4022c03306f202d2019c38d06f20512016c20927a202ca00ac117002203b400f863d04120054064402789c20d140704009801203fc00181dd005a009c0198016808707fc3158058806700fc19680450c560042013c009002e02a4053800901fe000c0ee802d007e009c008816707de07ec1d04027811e01a400480ff0006077401685ad001e009c1f5843101c9009e00181dd01fe4f44093802700ba0972016c211043a004400b802d011e021402a92af008500b63158059182a0192007c0f301a618ac06740098c36002431e802f01fe111c2248003022e0774918806d01a204dc016800f00d2))) (q (ReplayFast.packedGroup 3 0xaa005c0b1001205a4016800f068a002c06d802b04e2015c001400f801200b40108373069203840ca800d80ae040c000400b816e00b422e80090162009c199810d015a01ec1a2802b001200b406d83c300520c040458002801300240588351001e00260048035018a05642db802d022205548f486cd01110026037800d0f2a002400585c9018a00fc011863f0c860072005c00b001f504c00d400b802e00240068001018a0ddc01f811703165a542af8d108013002c058800f28260022007c2fd0b86190c0ab400d801e0fcc1b680410a660e0406281590146027c17e84490019003e037800f00221ad435986cd0112) (q (ReplayFast.packedGroup 2 0x3401d800709ba064417f800b000200240ef80030045003601d8030801702e40174009811600ba002c03b006e0034004800f004200fc00580c5013e0e141be831d02d20bf40098011002e001408b8015055610bc04b4015804200fc06281d50131001618b8315000a030a008c0c72c2201ca007c00b0202) (ReplayFast.packedGroup 1 0x1e18001031612b40018191198e0032001c0050076002c0034001810200ec00084b70d09000601d80070d0a0004002800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37545 : (runProg 6 (evenMask 217) (s37545,get4 s37545 0) p37545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z792 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,Z7197,(R u1 Z3 1)⟩,⟨Z1100,(R (R Z4770 u8 8) u15 15),Z1100,Z1100⟩,⟨(R Z2018 u47 47),(R Z5285 u15 15),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2823,Z5697,Z2823,Z2823⟩⟩,⟨⟨Z178,(R Z4114 u12 12),Z7454,Z178⟩,⟨Z1296,(R Z4868 u8 8),Z1296,Z1296⟩,⟨(R u43 Z2217 43),(R Z5373 u32 32),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z5825 u124 124),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z386,(R Z4360 u124 124),Z7579,Z386⟩,⟨(R u14 Z1536 14),(R (R Z4989 u12 12) u90 90),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2511 113),Z5477,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3236 u47 47) u64 64),Z6406,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z928,(R Z4546 u93 93),(R Z7726 u64 64),Z928⟩,⟨(R u107 Z1827 107),(R Z5202 u15 15),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2679 u124 124),(R Z5597 u90 90),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3566,(R Z6763 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7239,(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),(R (R Z4796 u8 8) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2049,(R Z5309 u15 15),Z2049,Z2049⟩,⟨Z2844,(R Z5721 u93 93),Z2844,Z2844⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4214 u15 15) u32 32),Z7481,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1328 u28 28),(R (R Z4925 u12 12) u15 15),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2239 107),(R Z5412 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3076 u28 28),Z5972,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z507 u78 78),Z4420,(R Z7617 u64 64),(R Z507 u78 78)⟩,⟨Z1605,(R (R Z5006 u12 12) u93 93),Z1605,Z1605⟩,⟨(R u49 Z2529 49),(R Z5512 u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,(R Z6462 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z972,(R (R Z4578 u32 32) u124 124),Z7785,Z972⟩,⟨Z1870,(R (R Z5225 u15 15) u32 32),Z1870,Z1870⟩,⟨Z2734,(R (R Z5615 u32 32) u90 90),Z2734,Z2734⟩,⟨Z3639,Z6801,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4006 u8 8) u93 93),Z7400,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,(R (R (R Z4827 u8 8) u90 90) u93 93),Z1163,Z1163⟩,⟨Z2085,(R Z5327 u90 90),Z2085,Z2085⟩,⟨Z2878,(R Z5755 u32 32),Z2878,Z2878⟩⟩,⟨⟨(R u70 Z296 70),Z4258,(R Z7507 u88 88),(R u70 Z296 70)⟩,⟨(R u92 Z1393 92),(R Z4951 u12 12),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2313 109),(R Z5434 u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6182,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4460 u90 90) u124 124),(R Z7657 u88 88),(R u92 Z599 92)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5027 u12 12),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z5532 u32 32) u93 93),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3359,Z6582,Z3359,Z3359⟩⟩,⟨⟨Z1001,(R Z4662 u124 124),(R Z7817 u64 64),Z1001⟩,⟨(R u45 Z1892 45),(R (R Z5247 u15 15) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2769,(R Z5641 u90 90),Z2769,Z2769⟩,⟨Z3715,Z6850,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4066 u12 12),(R Z7422 u64 64),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R Z4848 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,(R Z5350 u90 90),Z2175,Z2175⟩,⟨Z2947,(R Z5778 u32 32),Z2947,Z2947⟩⟩,⟨⟨Z335,Z4300,Z7536,Z335⟩,⟨Z1467,(R Z4970 u12 12),Z1467,Z1467⟩,⟨(R u109 Z2363 109),(R Z5455 u93 93),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3200,Z6336,Z3200,Z3200⟩⟩,⟨⟨(R Z773 u80 80),(R Z4504 u124 124),(R (R Z7684 u64 64) u88 88),(R Z773 u80 80)⟩,⟨Z1774,(R Z5046 u12 12),Z1774,Z1774⟩,⟨Z2646,(R Z5569 u124 124),Z2646,Z2646⟩,⟨Z3500,Z6674,Z3500,Z3500⟩⟩,⟨⟨Z1044,(R (R Z4735 u8 8) u12 12),(R Z7852 u64 64),Z1044⟩,⟨(R (R Z1969 u6 6) u46 46),(R (R (R Z5265 u15 15) u93 93) u124 124),(R (R Z1969 u6 6) u46 46),(R (R Z1969 u6 6) u46 46)⟩,⟨Z2787,(R Z5665 u32 32),Z2787,Z2787⟩,⟨Z3774,(R Z7094 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7206,(R u65 Z19 65)⟩,⟨Z1108,(R (R (R Z4774 u8 8) u15 15) u32 32),Z1108,Z1108⟩,⟨Z2025,(R Z5290 u15 15),Z2025,Z2025⟩,⟨Z2830,(R Z5705 u124 124),Z2830,Z2830⟩⟩,⟨⟨Z183,(R Z4190 u15 15),Z7458,Z183⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z4891 u8 8) u124 124),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5381 u32 32),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u43 Z3005 43),(R Z5840 u124 124),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4372 u90 90),(R Z7587 u64 64),(R u65 Z437 65)⟩,⟨Z1560,(R Z4993 u12 12),Z1560,Z1560⟩,⟨(R u113 Z2515 113),Z5492,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3241,Z6418,Z3241,Z3241⟩⟩,⟨⟨(R Z933 u90 90),(R Z4554 u32 32),Z7772,(R Z933 u90 90)⟩,⟨Z1837,(R Z5207 u15 15),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R (R Z5601 u90 90) u93 93),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3574,Z6782,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,Z7261,(R u1 Z37 1)⟩,⟨Z1151,(R Z4801 u8 8),Z1151,Z1151⟩,⟨(R u48 Z2054 48),Z5313,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2852,(R Z5734 u93 93),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z233 65),(R Z4224 u15 15),(R Z7487 u64 64),(R u65 Z233 65)⟩,⟨Z1371,(R (R Z4929 u12 12) u15 15),Z1371,Z1371⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z5416 u124 124),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R u45 Z3108 45),Z5994,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4428 u90 90) u93 93),(R Z7629 u64 64),(R (R Z511 u78 78) u90 90)⟩,⟨Z1615,(R (R Z5011 u12 12) u93 93),Z1615,Z1615⟩,⟨(R u113 Z2549 113),(R Z5517 u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3305,(R Z6478 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z983,(R Z4588 u32 32),Z7789,Z983⟩,⟨Z1879,(R Z5234 u15 15),Z1879,Z1879⟩,⟨Z2748,(R (R Z5622 u90 90) u124 124),Z2748,Z2748⟩,⟨Z3672,Z6809,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u8 8),Z7406,Z88⟩,⟨Z1185,(R (R Z4831 u8 8) u90 90),Z1185,Z1185⟩,⟨Z2094,Z5333,Z2094,Z2094⟩,⟨(R Z2889 u88 88),(R Z5761 u32 32),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z300,Z4266,Z7513,Z300⟩,⟨Z1398,(R (R Z4955 u12 12) u93 93),Z1398,Z1398⟩,⟨(R u109 Z2317 109),(R Z5439 u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6296,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4470 u93 93),(R Z7664 u88 88),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5032 u12 12),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z5540 u93 93),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,(R Z6597 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u92 Z1017 92),Z4672,Z7833,(R u92 Z1017 92)⟩,⟨(R u109 Z1918 109),(R Z5251 u15 15),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2774,(R (R Z5650 u90 90) u124 124),Z2774,Z2774⟩,⟨Z3739,Z6854,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4074 u12 12),(R Z7428 u88 88),(R (R Z162 u8 8) u12 12)⟩,⟨Z1205,(R (R Z4855 u8 8) u93 93),Z1205,Z1205⟩,⟨Z2196,(R Z5360 u124 124),Z2196,Z2196⟩,⟨Z2956,(R (R Z5786 u32 32) u124 124),Z2956,Z2956⟩⟩,⟨⟨Z343,Z4310,(R Z7545 u64 64),Z343⟩,⟨Z1481,(R (R Z4976 u12 12) u124 124),Z1481,Z1481⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5460 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,(R Z6348 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4516 u32 32) u93 93),Z7697,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R (R Z5054 u12 12) u124 124),Z1780,Z1780⟩,⟨Z2651,Z5576,Z2651,Z2651⟩,⟨Z3517,Z6694,Z3517,Z3517⟩⟩,⟨⟨Z1064,(R (R Z4739 u8 8) u12 12),Z1064,Z1064⟩,⟨Z1981,(R (R Z5269 u15 15) u32 32),Z1981,Z1981⟩,⟨Z2804,(R Z5670 u32 32),Z2804,Z2804⟩,⟨Z3799,(R Z7109 u88 88),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7219,(R u65 Z23 65)⟩,⟨(R u70 Z1127 70),(R (R Z4782 u8 8) u15 15),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2035,(R (R Z5295 u15 15) u124 124),Z2035,Z2035⟩,⟨Z2835,(R (R Z5710 u32 32) u93 93),Z2835,Z2835⟩⟩,⟨⟨Z187,(R (R Z4202 u15 15) u90 90),Z7464,Z187⟩,⟨Z1314,(R Z4900 u8 8),Z1314,Z1314⟩,⟨(R u107 Z2229 107),(R Z5394 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z5857 u124 124),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4382 u32 32),Z7600,(R u65 Z449 65)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R Z4998 u12 12),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2519 113),(R Z5503 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3248,Z6434,Z3248,Z3248⟩⟩,⟨⟨Z958,(R Z4562 u32 32),Z7776,Z958⟩,⟨Z1856,(R (R Z5212 u15 15) u32 32),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R Z5606 u90 90) u93 93),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,Z6790,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3976 u8 8) u12 12),Z7272,(R u1 Z44 1)⟩,⟨Z1155,(R Z4812 u8 8),Z1155,Z1155⟩,⟨Z2061,(R Z5317 u32 32),Z2061,Z2061⟩,⟨(R Z2865 u64 64),(R Z5741 u93 93),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4240 u15 15),Z7492,(R u70 Z277 70)⟩,⟨(R Z1383 u28 28),(R (R (R Z4934 u12 12) u15 15) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z5420 u93 93),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R u109 Z3134 109),Z6120,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4442 u90 90),(R Z7639 u88 88),(R u107 Z547 107)⟩,⟨(R Z1619 u93 93),(R (R Z5015 u12 12) u32 32),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2553 113),(R Z5521 u93 93),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z6490 u64 64) u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z988,Z4620,(R Z7793 u64 64),Z988⟩,⟨Z1883,(R (R Z5238 u15 15) u90 90),Z1883,Z1883⟩,⟨Z2754,(R (R Z5629 u90 90) u124 124),Z2754,Z2754⟩,⟨Z3680,(R Z6821 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4042 u8 8),(R Z7411 u88 88),(R u65 Z115 65)⟩,⟨Z1189,(R (R Z4836 u8 8) u90 90),Z1189,Z1189⟩,⟨(R Z2100 u112 112),(R Z5340 u90 90),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u113 Z2921 113),(R Z5767 u32 32),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z4274 u32 32),Z7518,(R (R Z325 u8 8) u15 15)⟩,⟨(R u92 Z1444 92),(R Z4962 u12 12),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2323 109),(R Z5443 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3189,(R Z6304 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4482,(R Z7674 u88 88),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1754,(R Z5036 u12 12),Z1754,Z1754⟩,⟨(R u113 Z2613 113),(R Z5544 u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3456,Z6618,Z3456,Z3456⟩⟩,⟨⟨(R u92 Z1024 92),Z4692,(R Z7839 u64 64),(R u92 Z1024 92)⟩,⟨(R u109 Z1931 109),(R Z5256 u15 15),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2778,(R Z5656 u93 93),Z2778,Z2778⟩,⟨Z3759,Z6875,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4084 u12 12) u32 32),(R Z7432 u88 88),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1223 u32 32),(R (R Z4859 u8 8) u32 32),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2203,(R Z5364 u93 93),Z2203,Z2203⟩,⟨Z2960,Z5796,Z2960,Z2960⟩⟩,⟨⟨Z347,Z4322,(R Z7567 u88 88),Z347⟩,⟨Z1490,(R (R (R Z4980 u12 12) u90 90) u93 93),Z1490,Z1490⟩,⟨(R u49 Z2491 49),(R Z5464 u32 32),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3208,Z6366,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4526 u93 93),Z7703,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5194 u15 15),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2666,Z5586,Z2666,Z2666⟩,⟨Z3525,(R Z6710 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R Z1090 u93 93),(R (R Z4743 u8 8) u12 12),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u70 Z1987 70),(R (R (R Z5274 u15 15) u32 32) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2815,Z5681,Z2815,Z2815⟩,⟨Z3813,Z7141,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7229 u88 88),(R u65 Z27 65)⟩,⟨(R u70 Z1138 70),(R Z4787 u8 8),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2044,(R Z5301 u15 15),Z2044,Z2044⟩,⟨Z2839,(R (R Z5715 u32 32) u93 93),Z2839,Z2839⟩⟩,⟨⟨Z191,(R Z4208 u15 15),Z7475,Z191⟩,⟨Z1324,(R (R Z4921 u12 12) u15 15),Z1324,Z1324⟩,⟨(R u107 Z2234 107),Z5404,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3047 u124 124),(R Z5861 u124 124),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4412 u124 124),(R Z7604 u64 64),(R u14 Z478 14)⟩,⟨Z1587,(R (R (R Z5002 u12 12) u32 32) u93 93),Z1587,Z1587⟩,⟨(R u49 Z2524 49),Z5508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3258,(R Z6446 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z968,(R Z4574 u32 32),(R Z7781 u64 64),Z968⟩,⟨Z1864,(R Z5221 u15 15),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R (R Z5610 u32 32) u90 90),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3613,(R Z6794 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3998 u8 8) u90 90),(R Z7291 u64 64),(R u65 Z64 65)⟩,⟨Z1159,(R (R Z4816 u8 8) u32 32),Z1159,Z1159⟩,⟨Z2078,Z5323,Z2078,Z2078⟩,⟨Z2871,(R (R Z5750 u93 93) u124 124),Z2871,Z2871⟩⟩,⟨⟨(R u70 Z289 70),(R Z4248 u15 15),(R Z7501 u88 88),(R u70 Z289 70)⟩,⟨(R u92 Z1388 92),(R Z4938 u12 12),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2277 107),Z5430,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),Z6162,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4448 u90 90),(R Z7653 u88 88),(R u107 Z556 107)⟩,⟨(R Z1624 u93 93),(R (R Z5020 u12 12) u32 32),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2557 113),Z5528,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3351,Z6528,Z3351,Z3351⟩⟩,⟨⟨Z993,Z4642,Z7806,Z993⟩,⟨Z1887,(R (R Z5243 u15 15) u90 90),Z1887,Z1887⟩,⟨Z2762,(R (R Z5635 u90 90) u124 124),Z2762,Z2762⟩,⟨Z3707,(R (R Z6828 u64 64) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4054 u12 12) u15 15),Z7417,(R u65 Z125 65)⟩,⟨Z1193,(R Z4843 u8 8),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5344 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z5773 u32 32),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z331,Z4286,Z7532,Z331⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R Z4966 u12 12) u90 90),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u109 Z2327 109),(R Z5451 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3196,Z6316,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4492,(R Z7679 u88 88),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1769,(R Z5041 u12 12),Z1769,Z1769⟩,⟨Z2626,(R Z5549 u32 32),Z2626,Z2626⟩,⟨Z3491,Z6634,Z3491,Z3491⟩⟩,⟨⟨Z1031,(R Z4724 u124 124),(R Z7845 u64 64),Z1031⟩,⟨Z1955,(R (R Z5260 u15 15) u93 93),Z1955,Z1955⟩,⟨Z2783,(R Z5661 u93 93),Z2783,Z2783⟩,⟨Z3763,(R Z7070 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z174,(R Z4098 u12 12),Z7440,Z174⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z4864 u8 8) u32 32),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u43 Z2210 43),(R Z5369 u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2989,Z5805,Z2989,Z2989⟩⟩,⟨⟨Z351,(R Z4330 u32 32),(R Z7573 u88 88),Z351⟩,⟨Z1526,(R (R Z4984 u12 12) u90 90),Z1526,Z1526⟩,⟨(R u113 Z2507 113),(R Z5469 u32 32),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3229,(R Z6397 u64 64),Z3229,Z3229⟩⟩,⟨⟨Z894,(R Z4538 u93 93),Z7710,Z894⟩,⟨(R u43 Z1802 43),(R (R Z5198 u15 15) u32 32),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2675 u124 124),(R Z5592 u90 90),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3546,Z6739,Z3546,Z3546⟩⟩,⟨⟨Z1095,(R (R (R Z4748 u8 8) u12 12) u124 124),Z1095,Z1095⟩,⟨Z1996,(R Z5279 u15 15),Z1996,Z1996⟩,⟨Z2819,(R Z5690 u124 124),Z2819,Z2819⟩,⟨Z3825,Z7189,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7198,(R u1 Z4 1)⟩,⟨Z1102,(R (R (R Z4771 u8 8) u15 15) u90 90),Z1102,Z1102⟩,⟨(R Z2020 u47 47),(R Z5286 u15 15),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2827,(R Z5702 u124 124),Z2827,Z2827⟩⟩,⟨⟨Z179,(R Z4116 u12 12),Z7455,Z179⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4872 u8 8),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2222 43),(R Z5375 u32 32),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2997 u90 90),Z5826,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u70 Z392 70),Z4362,Z7580,(R u70 Z392 70)⟩,⟨Z1537,(R (R Z4990 u12 12) u90 90),Z1537,Z1537⟩,⟨(R u113 Z2512 113),(R Z5478 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3237 u47 47),Z6413,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4548 u93 93),(R Z7729 u64 64),(R Z930 u90 90)⟩,⟨(R u107 Z1828 107),(R Z5204 u15 15),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2680 u124 124),(R (R (R Z5598 u32 32) u90 90) u93 93),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3569,Z6779,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z7240,(R u65 Z32 65)⟩,⟨Z1148,(R Z4797 u8 8),Z1148,Z1148⟩,⟨Z2050,(R (R Z5310 u15 15) u124 124),Z2050,Z2050⟩,⟨Z2846,(R Z5726 u93 93),Z2846,Z2846⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4215 u15 15) u32 32),(R Z7482 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1330 u28 28),(R (R (R Z4926 u12 12) u15 15) u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2240 107),Z5413,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z5976,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4422 u90 90),Z7619,(R (R Z508 u78 78) u90 90)⟩,⟨Z1606,(R (R Z5008 u12 12) u93 93),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z5513 u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3292,(R Z6464 u88 88),Z3292,Z3292⟩⟩,⟨⟨Z979,(R (R Z4580 u32 32) u124 124),(R Z7786 u64 64),Z979⟩,⟨Z1875,(R Z5229 u15 15),Z1875,Z1875⟩,⟨Z2737,(R (R Z5616 u32 32) u90 90),Z2737,Z2737⟩,⟨Z3641,Z6803,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4008 u8 8) u93 93),Z7402,(R u65 Z69 65)⟩,⟨Z1164,(R (R (R Z4828 u8 8) u32 32) u90 90),Z1164,Z1164⟩,⟨Z2087,Z5328,Z2087,Z2087⟩,⟨Z2880,(R Z5757 u32 32),Z2880,Z2880⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z4260,(R Z7508 u88 88),(R (R u70 Z297 70) u78 78)⟩,⟨(R u92 Z1394 92),(R Z4952 u12 12),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2314 109),(R Z5435 u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6186 u88 88),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4462 u90 90),(R Z7658 u88 88),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5028 u12 12),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5534 u93 93),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3382,Z6586,Z3382,Z3382⟩⟩,⟨⟨Z1002,(R Z4664 u124 124),(R Z7822 u64 64),Z1002⟩,⟨(R u45 Z1898 45),(R (R Z5248 u15 15) u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2771,(R Z5642 u90 90),Z2771,Z2771⟩,⟨Z3722,Z6851,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,(R Z4068 u12 12),(R Z7423 u88 88),Z139⟩,⟨(R Z1198 u88 88),(R (R (R Z4849 u8 8) u32 32) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2176 u46 46),(R Z5351 u90 90),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2949,(R (R Z5783 u32 32) u124 124),Z2949,Z2949⟩⟩,⟨⟨Z336,(R Z4302 u124 124),Z7537,Z336⟩,⟨Z1468,(R Z4972 u12 12),Z1468,Z1468⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5456 u93 93),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3201,Z6342,Z3201,Z3201⟩⟩,⟨⟨(R Z774 u80 80),Z4506,(R Z7685 u88 88),(R Z774 u80 80)⟩,⟨Z1775,(R (R Z5051 u12 12) u124 124),Z1775,Z1775⟩,⟨Z2647,Z5573,Z2647,Z2647⟩,⟨Z3501,Z6676,Z3501,Z3501⟩⟩,⟨⟨Z1056,(R (R Z4736 u8 8) u12 12),Z1056,Z1056⟩,⟨(R u70 Z1973 70),(R (R Z5266 u15 15) u93 93),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2795,(R Z5666 u32 32),Z2795,Z2795⟩,⟨Z3793,Z7096,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7215 u88 88),(R u65 Z20 65)⟩,⟨Z1110,(R (R Z4778 u8 8) u15 15),Z1110,Z1110⟩,⟨Z2029,(R Z5291 u15 15),Z2029,Z2029⟩,⟨Z2831,Z5707,Z2831,Z2831⟩⟩,⟨⟨Z184,(R Z4194 u15 15),Z7459,Z184⟩,⟨(R Z1306 u93 93),(R Z4892 u8 8),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2226 107),Z5386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),Z5841,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4374,Z7597,(R u65 Z440 65)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z4994 u12 12),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2516 113),Z5495,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3242,Z6422,Z3242,Z3242⟩⟩,⟨⟨(R Z934 u90 90),(R Z4556 u32 32),Z7773,(R Z934 u90 90)⟩,⟨Z1849,(R (R Z5209 u15 15) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R (R Z5602 u90 90) u93 93),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3575,Z6784,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,Z7263,(R u1 Z38 1)⟩,⟨Z1152,(R (R Z4802 u8 8) u93 93),Z1152,Z1152⟩,⟨Z2055,(R Z5314 u90 90),Z2055,Z2055⟩,⟨Z2853,(R (R Z5735 u93 93) u124 124),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z237 65),(R Z4228 u15 15),(R Z7488 u64 64),(R u65 Z237 65)⟩,⟨Z1372,(R (R Z4930 u12 12) u15 15),Z1372,Z1372⟩,⟨(R u43 Z2244 43),Z5417,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3111 45),Z6012,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z512,(R (R Z4430 u32 32) u90 90),(R Z7632 u64 64),Z512⟩,⟨Z1616,(R (R Z5012 u12 12) u32 32),Z1616,Z1616⟩,⟨(R u113 Z2550 113),(R (R Z5518 u90 90) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z6480 u88 88),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z984,Z4608,(R Z7790 u64 64),Z984⟩,⟨Z1880,(R (R Z5235 u15 15) u90 90),Z1880,Z1880⟩,⟨Z2749,(R Z5623 u90 90),Z2749,Z2749⟩,⟨Z3675,Z6810,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4036 u8 8),Z7408,(R u1 Z89 1)⟩,⟨Z1186,(R (R Z4832 u8 8) u90 90),Z1186,Z1186⟩,⟨(R Z2096 u112 112),Z5336,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2890 u88 88),(R Z5762 u32 32),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4268,Z7514,(R (R Z321 u8 8) u15 15)⟩,⟨Z1399,(R (R Z4956 u12 12) u32 32),Z1399,Z1399⟩,⟨(R u109 Z2320 109),(R (R Z5440 u90 90) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3185,Z6298,Z3185,Z3185⟩⟩,⟨⟨Z618,(R Z4472 u93 93),(R (R Z7666 u64 64) u88 88),Z618⟩,⟨Z1731,(R (R Z5033 u12 12) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z5541 u93 93),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,(R Z6598 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1018,Z4680,Z7834,Z1018⟩,⟨(R u109 Z1924 109),(R Z5252 u15 15),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2775,(R (R Z5651 u90 90) u124 124),Z2775,Z2775⟩,⟨Z3741,(R Z6855 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4076 u12 12),(R Z7429 u88 88),(R (R Z163 u8 8) u12 12)⟩,⟨Z1208,(R (R (R Z4856 u8 8) u93 93) u124 124),Z1208,Z1208⟩,⟨Z2197,Z5361,Z2197,Z2197⟩,⟨Z2957,(R (R Z5787 u32 32) u124 124),Z2957,Z2957⟩⟩,⟨⟨Z344,Z4312,Z7558,Z344⟩,⟨Z1487,(R Z4977 u12 12),Z1487,Z1487⟩,⟨(R u48 (R u16 Z2453 16) 48),(R (R Z5461 u93 93) u124 124),(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,⟨Z3205,Z6350,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4518 u93 93),Z7699,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R (R Z5055 u12 12) u124 124),Z1781,Z1781⟩,⟨Z2660,(R Z5581 u124 124),Z2660,Z2660⟩,⟨Z3519,(R Z6700 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z1065,(R (R (R Z4740 u8 8) u12 12) u93 93),Z1065,Z1065⟩,⟨(R u70 Z1982 70),(R (R Z5270 u15 15) u32 32),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2807,(R Z5671 u32 32),Z2807,Z2807⟩,⟨Z3800,(R (R Z7117 u64 64) u88 88),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7223,(R u65 Z24 65)⟩,⟨Z1128,(R (R Z4783 u8 8) u15 15),Z1128,Z1128⟩,⟨Z2038,(R Z5296 u15 15),Z2038,Z2038⟩,⟨Z2836,(R (R Z5711 u32 32) u93 93),Z2836,Z2836⟩⟩,⟨⟨Z188,(R (R Z4203 u15 15) u90 90),Z7465,Z188⟩,⟨Z1315,(R (R Z4901 u8 8) u124 124),Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z5399,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),Z5858,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z455,(R Z4384 u32 32),Z7601,Z455⟩,⟨Z1572,(R (R Z4999 u12 12) u124 124),Z1572,Z1572⟩,⟨(R u113 Z2521 113),Z5505,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3250,Z6438,Z3250,Z3250⟩⟩,⟨⟨Z959,(R Z4564 u32 32),Z7777,Z959⟩,⟨Z1858,(R Z5216 u15 15),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R Z5607 u90 90) u93 93),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3593,Z6791,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u8 8) u15 15),(R Z7282 u64 64),(R u1 Z45 1)⟩,⟨Z1156,(R (R Z4813 u8 8) u90 90),Z1156,Z1156⟩,⟨(R u48 Z2063 48),Z5318,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2867,(R Z5742 u93 93),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z283 70),(R (R Z4242 u15 15) u124 124),Z7493,(R u70 Z283 70)⟩,⟨(R Z1384 u28 28),(R (R Z4935 u12 12) u15 15),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2250 43),(R Z5421 u32 32),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3137 109),(R Z6124 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4444 u90 90),(R Z7641 u88 88),(R u107 Z548 107)⟩,⟨(R Z1620 u93 93),(R (R Z5017 u12 12) u32 32),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2554 113),(R Z5522 u32 32),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3322,(R (R Z6492 u64 64) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z989,Z4636,(R Z7795 u64 64),Z989⟩,⟨Z1884,(R (R Z5239 u15 15) u90 90),Z1884,Z1884⟩,⟨Z2755,(R Z5630 u90 90),Z2755,Z2755⟩,⟨Z3683,(R Z6824 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u8 8),Z7412,(R u65 Z116 65)⟩,⟨Z1190,(R (R Z4837 u8 8) u90 90),Z1190,Z1190⟩,⟨(R Z2101 u112 112),(R (R Z5341 u90 90) u93 93),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2924 113),(R Z5768 u32 32),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z328,(R Z4276 u32 32),Z7520,Z328⟩,⟨(R u92 Z1445 92),(R (R Z4963 u12 12) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2324 109),(R Z5444 u32 32),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3191,Z6306,Z3191,Z3191⟩⟩,⟨⟨(R u109 Z657 109),Z4486,(R Z7675 u88 88),(R u109 Z657 109)⟩,⟨Z1755,(R Z5038 u12 12),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z5545 u32 32),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3458,Z6620,Z3458,Z3458⟩⟩,⟨⟨Z1025,(R Z4712 u124 124),(R Z7841 u64 64),Z1025⟩,⟨Z1939,(R Z5257 u15 15),Z1939,Z1939⟩,⟨Z2780,(R Z5657 u93 93),Z2780,Z2780⟩,⟨Z3760,(R Z6877 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4088 u12 12),(R (R Z7433 u64 64) u88 88),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1224 u8 8),(R (R Z4860 u8 8) u32 32),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2204,(R Z5365 u93 93),Z2204,Z2204⟩,⟨Z2962,Z5798,Z2962,Z2962⟩⟩,⟨⟨Z348,Z4324,(R Z7569 u88 88),Z348⟩,⟨Z1519,(R (R (R Z4981 u12 12) u32 32) u90 90),Z1519,Z1519⟩,⟨(R u49 Z2495 49),(R Z5465 u32 32),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3209,Z6384,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4528 u93 93),(R Z7704 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),(R (R Z5195 u15 15) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2667,(R (R Z5587 u90 90) u93 93),Z2667,Z2667⟩,⟨Z3527,(R Z6712 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z1091,(R (R Z4744 u8 8) u12 12),Z1091,Z1091⟩,⟨(R u70 Z1988 70),(R (R Z5275 u15 15) u32 32),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2816,(R Z5684 u124 124),Z2816,Z2816⟩,⟨Z3817,Z7142,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7234 u88 88),(R u65 Z28 65)⟩,⟨Z1139,(R (R Z4788 u8 8) u93 93),Z1139,Z1139⟩,⟨Z2046,(R Z5302 u15 15),Z2046,Z2046⟩,⟨Z2840,(R (R Z5716 u32 32) u93 93),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4210 u15 15) u93 93),(R Z7478 u64 64),(R u1 Z206 1)⟩,⟨Z1325,(R (R Z4922 u12 12) u15 15),Z1325,Z1325⟩,⟨(R u107 Z2235 107),(R Z5405 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3073 u64 64),Z5862,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z489,Z4414,Z7608,Z489⟩,⟨Z1590,(R (R Z5003 u12 12) u93 93),Z1590,Z1590⟩,⟨(R u49 Z2525 49),(R Z5509 u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3260,(R Z6448 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z969,(R Z4575 u32 32),Z7782,Z969⟩,⟨Z1866,(R (R Z5222 u15 15) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2725 113),(R (R Z5611 u32 32) u90 90),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3620,Z6797,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4000 u8 8) u90 90),(R Z7292 u64 64),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z4823 u8 8) u124 124),Z1160,Z1160⟩,⟨Z2079,(R Z5324 u124 124),Z2079,Z2079⟩,⟨Z2872,(R (R Z5751 u93 93) u124 124),Z2872,Z2872⟩⟩,⟨⟨(R u70 Z292 70),(R Z4252 u15 15),(R Z7503 u88 88),(R u70 Z292 70)⟩,⟨(R u92 Z1389 92),(R (R Z4941 u12 12) u93 93),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),(R Z5431 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u93 93),(R Z6168 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4454 u90 90),(R Z7654 u88 88),(R u107 Z557 107)⟩,⟨(R u92 Z1652 92),(R Z5023 u12 12),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2558 113),(R Z5529 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3352,(R Z6529 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z995,Z4644,(R Z7811 u64 64),Z995⟩,⟨Z1888,(R (R (R Z5244 u15 15) u90 90) u124 124),Z1888,Z1888⟩,⟨Z2763,(R Z5636 u90 90),Z2763,Z2763⟩,⟨Z3708,Z6830,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4056 u12 12) u15 15),Z7418,(R u65 Z126 65)⟩,⟨Z1194,(R Z4845 u8 8),Z1194,Z1194⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5346 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z5775 u32 32),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z332,Z4288,Z7533,Z332⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R Z4967 u12 12),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u109 Z2328 109),Z5452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3197,Z6320,Z3197,Z3197⟩⟩,⟨⟨(R (R u14 (R Z696 u6 6) 14) u46 46),Z4498,(R (R Z7681 u64 64) u88 88),(R (R u14 (R Z696 u6 6) 14) u46 46)⟩,⟨Z1770,(R Z5043 u12 12),Z1770,Z1770⟩,⟨Z2628,(R Z5556 u124 124),Z2628,Z2628⟩,⟨Z3495,Z6638,Z3495,Z3495⟩⟩,⟨⟨(R u92 Z1035 92),(R Z4728 u124 124),(R Z7847 u64 64),(R u92 Z1035 92)⟩,⟨(R Z1964 u46 46),(R (R Z5261 u15 15) u93 93),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2784,(R Z5662 u93 93),Z2784,Z2784⟩,⟨Z3767,Z7073,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z175,(R Z4100 u12 12),Z7442,Z175⟩,⟨Z1254,(R (R (R Z4865 u8 8) u32 32) u124 124),Z1254,Z1254⟩,⟨(R u43 Z2212 43),(R (R Z5370 u93 93) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2993 u124 124),(R Z5814 u124 124),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z352,(R Z4332 u32 32),(R Z7574 u88 88),Z352⟩,⟨(R u14 Z1527 14),(R (R Z4985 u12 12) u90 90),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u113 Z2508 113),(R (R Z5470 u32 32) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6400 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z906,(R Z4540 u93 93),(R Z7711 u64 64),Z906⟩,⟨(R u107 Z1815 107),(R Z5199 u15 15),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2676 u124 124),(R Z5594 u90 90),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3547,Z6740,Z3547,Z3547⟩⟩,⟨⟨Z1096,(R (R Z4749 u8 8) u12 12),Z1096,Z1096⟩,⟨Z1999,(R Z5281 u15 15),Z1999,Z1999⟩,⟨Z2820,Z5694,Z2820,Z2820⟩,⟨Z3826,(R Z7190 u88 88),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,Z7200,(R u1 Z8 1)⟩,⟨Z1104,(R (R Z4772 u8 8) u15 15),Z1104,Z1104⟩,⟨(R Z2021 u47 47),(R Z5288 u15 15),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2828,Z5703,Z2828,Z2828⟩⟩,⟨⟨Z180,(R Z4118 u12 12),Z7456,Z180⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4879 u8 8),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2223 43),(R Z5378 u32 32),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2998 u90 90) u124 124),Z5827,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4364,Z7584,(R (R Z404 u80 80) u88 88)⟩,⟨(R u14 Z1538 14),(R (R Z4991 u12 12) u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2513 113),Z5479,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3238,Z6414,Z3238,Z3238⟩⟩,⟨⟨(R Z931 u90 90),(R Z4550 u93 93),(R Z7731 u64 64),(R Z931 u90 90)⟩,⟨(R u107 Z1830 107),(R (R Z5205 u15 15) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,(R (R Z5599 u90 90) u93 93),Z2681,Z2681⟩,⟨Z3570,Z6780,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7246,(R u65 Z34 65)⟩,⟨Z1149,(R Z4798 u8 8),Z1149,Z1149⟩,⟨(R u48 Z2051 48),(R (R Z5311 u15 15) u124 124),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2847,(R Z5728 u93 93),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4216 u15 15) u32 32),Z7484,(R u65 Z231 65)⟩,⟨(R Z1333 u28 28),(R (R (R Z4927 u12 12) u15 15) u32 32),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2241 107),Z5414,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z5978,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4424 u90 90),Z7624,(R Z509 u90 90)⟩,⟨Z1607,(R (R (R Z5009 u12 12) u93 93) u124 124),Z1607,Z1607⟩,⟨(R u49 Z2531 49),(R Z5514 u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3294,(R Z6466 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z980,(R Z4584 u32 32),Z7787,Z980⟩,⟨Z1876,(R (R Z5232 u15 15) u124 124),Z1876,Z1876⟩,⟨Z2742,(R Z5619 u90 90),Z2742,Z2742⟩,⟨Z3653,(R Z6805 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4010 u8 8) u32 32),Z7403,(R u65 Z70 65)⟩,⟨Z1167,(R (R Z4829 u8 8) u90 90),Z1167,Z1167⟩,⟨Z2088,(R Z5329 u93 93),Z2088,Z2088⟩,⟨Z2883,(R (R Z5758 u32 32) u124 124),Z2883,Z2883⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R Z4262 u90 90),(R Z7509 u88 88),(R (R u70 Z298 70) u78 78)⟩,⟨(R u92 Z1395 92),(R (R Z4953 u12 12) u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2315 109),(R Z5436 u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6214,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4464 u90 90),(R (R Z7659 u64 64) u88 88),(R u92 Z607 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5029 u12 12),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5536 u93 93),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3385,Z6588,Z3385,Z3385⟩⟩,⟨⟨Z1005,Z4666,(R Z7826 u64 64),Z1005⟩,⟨(R u45 Z1899 45),(R Z5249 u15 15),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2772,(R (R Z5647 u90 90) u124 124),Z2772,Z2772⟩,⟨Z3733,Z6852,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4070 u12 12) u90 90),(R Z7425 u88 88),Z141⟩,⟨(R Z1199 u88 88),(R (R Z4852 u8 8) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2177 u46 46),(R Z5352 u93 93),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2950,(R Z5784 u32 32),Z2950,Z2950⟩⟩,⟨⟨Z340,(R Z4304 u124 124),(R Z7538 u64 64),Z340⟩,⟨Z1471,(R Z4973 u12 12),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5457 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,Z6344,Z3202,Z3202⟩⟩,⟨⟨(R Z775 u80 80),Z4508,(R (R Z7686 u64 64) u88 88),(R Z775 u80 80)⟩,⟨Z1778,(R Z5052 u12 12),Z1778,Z1778⟩,⟨Z2648,(R Z5574 u124 124),Z2648,Z2648⟩,⟨Z3505,Z6682,Z3505,Z3505⟩⟩,⟨⟨Z1057,(R (R Z4737 u8 8) u12 12),Z1057,Z1057⟩,⟨(R u70 Z1976 70),(R (R Z5267 u15 15) u93 93),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2796,(R Z5668 u32 32),Z2796,Z2796⟩,⟨Z3794,Z7098,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7216,(R u65 Z21 65)⟩,⟨Z1113,(R (R Z4780 u8 8) u15 15),Z1113,Z1113⟩,⟨Z2032,(R Z5292 u15 15),Z2032,Z2032⟩,⟨Z2833,(R (R Z5708 u32 32) u93 93),Z2833,Z2833⟩⟩,⟨⟨Z185,(R Z4200 u15 15),(R Z7460 u64 64),Z185⟩,⟨Z1312,(R Z4893 u8 8),Z1312,Z1312⟩,⟨(R u107 Z2227 107),Z5388,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),Z5842,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4378 u93 93),Z7598,(R u65 Z443 65)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R Z4995 u12 12),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2517 113),(R Z5496 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3244,Z6426,Z3244,Z3244⟩⟩,⟨⟨Z936,(R Z4558 u32 32),Z7774,Z936⟩,⟨Z1850,(R Z5210 u15 15),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z5604 u90 90) u93 93),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3578,Z6788,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7264 u64 64),(R u1 Z39 1)⟩,⟨Z1153,(R (R Z4803 u8 8) u32 32),Z1153,Z1153⟩,⟨(R u48 Z2057 48),Z5315,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2856,(R Z5739 u93 93),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z239 65),(R Z4230 u15 15),(R Z7489 u88 88),(R u65 Z239 65)⟩,⟨(R Z1381 u28 28),(R (R Z4931 u12 12) u15 15),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2245 43),(R Z5418 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3115 45),(R Z6028 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4432 u32 32) u90 90),(R Z7634 u88 88),(R u107 Z542 107)⟩,⟨Z1617,(R (R Z5013 u12 12) u32 32),Z1617,Z1617⟩,⟨(R u113 Z2551 113),(R Z5519 u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z6484 u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨Z985,(R Z4612 u124 124),Z7791,Z985⟩,⟨Z1881,(R (R (R Z5236 u15 15) u90 90) u93 93),Z1881,Z1881⟩,⟨Z2750,(R Z5626 u90 90),Z2750,Z2750⟩,⟨Z3677,Z6815,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4038 u8 8) u124 124),Z7409,(R u1 Z91 1)⟩,⟨Z1187,(R (R Z4834 u8 8) u90 90),Z1187,Z1187⟩,⟨(R Z2097 u112 112),(R Z5337 u124 124),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2891 u88 88),(R Z5764 u32 32),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4270 u93 93),Z7516,(R Z323 u8 8)⟩,⟨Z1404,(R Z4959 u12 12),Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R Z5441 u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3186,Z6300,Z3186,Z3186⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4474 u32 32),(R (R Z7672 u64 64) u88 88),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1742,(R Z5034 u12 12),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z5542 u32 32),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,(R Z6600 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1019,(R Z4684 u124 124),(R Z7836 u64 64),Z1019⟩,⟨(R u109 Z1925 109),(R Z5254 u15 15),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,(R Z5652 u90 90),Z2776,Z2776⟩,⟨Z3756,Z6860,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4078 u12 12) u93 93),(R Z7430 u88 88),(R Z164 u8 8)⟩,⟨Z1214,(R (R Z4857 u8 8) u93 93),Z1214,Z1214⟩,⟨Z2201,Z5362,Z2201,Z2201⟩,⟨Z2958,Z5789,Z2958,Z2958⟩⟩,⟨⟨Z345,(R Z4318 u90 90),(R Z7560 u64 64),Z345⟩,⟨Z1488,(R Z4978 u12 12),Z1488,Z1488⟩,⟨(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R Z5462 u93 93),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64)⟩,⟨Z3206,Z6352,Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4520 u93 93),Z7701,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R Z5056 u12 12),Z1782,Z1782⟩,⟨Z2661,(R Z5584 u124 124),Z2661,Z2661⟩,⟨Z3521,(R Z6708 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z1072,(R (R (R Z4741 u8 8) u12 12) u32 32),Z1072,Z1072⟩,⟨(R u70 Z1984 70),(R (R Z5271 u15 15) u32 32),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2809,Z5676,Z2809,Z2809⟩,⟨Z3810,Z7119,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7226 u64 64),(R u65 Z25 65)⟩,⟨(R u70 Z1129 70),(R Z4784 u8 8),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2041,(R Z5299 u15 15),Z2041,Z2041⟩,⟨Z2837,(R (R Z5713 u32 32) u93 93),Z2837,Z2837⟩⟩,⟨⟨Z189,(R (R Z4204 u15 15) u90 90),(R Z7467 u64 64),Z189⟩,⟨Z1316,(R (R Z4902 u8 8) u124 124),Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R Z5400 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z5859,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z459,Z4408,Z7602,Z459⟩,⟨Z1583,(R Z5000 u12 12),Z1583,Z1583⟩,⟨Z2522,(R Z5506 u124 124),Z2522,Z2522⟩,⟨Z3252,Z6440,Z3252,Z3252⟩⟩,⟨⟨Z960,(R Z4566 u32 32),Z7778,Z960⟩,⟨Z1859,(R (R Z5219 u15 15) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2718 113),(R (R Z5608 u32 32) u90 90),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3595,(R Z6792 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3988 u8 8),(R Z7286 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1157,(R Z4814 u8 8),Z1157,Z1157⟩,⟨(R u48 Z2066 48),Z5320,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2868,(R (R Z5747 u93 93) u124 124),Z2868,Z2868⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4244 u15 15) u124 124),Z7496,(R u70 Z285 70)⟩,⟨(R Z1385 u28 28),(R (R Z4936 u12 12) u15 15),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2270 107),(R Z5428 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3139 109),Z6138,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4445 u90 90),(R (R Z7642 u64 64) u88 88),(R u107 Z551 107)⟩,⟨(R Z1621 u93 93),(R (R (R Z5018 u12 12) u32 32) u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2555 113),Z5524,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,Z6498,Z3325,Z3325⟩⟩,⟨⟨Z990,(R Z4638 u124 124),(R Z7796 u64 64),Z990⟩,⟨Z1885,(R (R Z5240 u15 15) u90 90),Z1885,Z1885⟩,⟨Z2756,(R Z5632 u90 90),Z2756,Z2756⟩,⟨Z3684,(R Z6825 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u8 8),Z7414,(R u65 Z117 65)⟩,⟨Z1191,(R (R Z4838 u8 8) u93 93),Z1191,Z1191⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5342 u32 32) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z5770 u32 32),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z329,Z4280,(R Z7521 u64 64),Z329⟩,⟨(R u92 Z1447 92),(R Z4964 u12 12),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2325 109),Z5448,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3193,Z6308,Z3193,Z3193⟩⟩,⟨⟨(R u109 Z659 109),Z4488,(R (R Z7677 u64 64) u88 88),(R u109 Z659 109)⟩,⟨Z1756,(R (R Z5039 u12 12) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z5547 u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R Z6626 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u92 Z1029 92),Z4716,(R Z7842 u64 64),(R u92 Z1029 92)⟩,⟨Z1943,(R (R (R Z5258 u15 15) u32 32) u93 93),Z1943,Z1943⟩,⟨Z2781,(R Z5659 u93 93),Z2781,Z2781⟩,⟨Z3761,(R Z6882 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z172,(R Z4092 u12 12),Z7435,Z172⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z4861 u8 8) u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2205,(R Z5366 u93 93),Z2205,Z2205⟩,⟨Z2965,Z5803,Z2965,Z2965⟩⟩,⟨⟨Z349,(R Z4326 u93 93),(R Z7570 u88 88),Z349⟩,⟨Z1524,(R (R Z4982 u12 12) u90 90),Z1524,Z1524⟩,⟨(R u49 Z2505 49),(R Z5466 u32 32),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3210,Z6386,Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4530 u93 93),Z7706,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),(R Z5196 u15 15),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2670,(R (R Z5588 u32 32) u90 90),Z2670,Z2670⟩,⟨Z3533,Z6735,Z3533,Z3533⟩⟩,⟨⟨(R Z1093 u93 93),(R (R Z4745 u8 8) u12 12),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u70 Z1989 70),(R (R Z5276 u15 15) u32 32),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2817,Z5687,Z2817,Z2817⟩,⟨Z3818,(R Z7144 u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7236 u88 88),(R u65 Z29 65)⟩,⟨(R u70 Z1140 70),(R (R Z4789 u8 8) u32 32),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2047,(R (R Z5307 u15 15) u124 124),Z2047,Z2047⟩,⟨Z2841,(R Z5718 u93 93),Z2841,Z2841⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4212 u15 15) u93 93),Z7479,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1326,(R (R Z4923 u12 12) u15 15),Z1326,Z1326⟩,⟨(R u107 Z2237 107),Z5406,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z5869 u124 124),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z500,Z4416,Z7609,Z500⟩,⟨Z1603,(R (R Z5004 u12 12) u93 93),Z1603,Z1603⟩,⟨(R u49 Z2526 49),(R (R Z5510 u90 90) u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3261,(R Z6458 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z970,(R Z4576 u32 32),Z7783,Z970⟩,⟨Z1867,(R Z5223 u15 15),Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R (R Z5613 u32 32) u90 90),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3633,Z6798,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4002 u8 8),Z7398,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1161,(R Z4825 u8 8),Z1161,Z1161⟩,⟨Z2081,Z5325,Z2081,Z2081⟩,⟨Z2874,(R Z5753 u32 32),Z2874,Z2874⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z4254,(R Z7504 u88 88),(R (R u70 Z294 70) u78 78)⟩,⟨(R u92 Z1390 92),(R Z4946 u12 12),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2311 45),(R (R Z5432 u90 90) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3158,Z6174,Z3158,Z3158⟩⟩,⟨⟨(R u107 Z558 107),(R Z4456 u90 90),(R Z7655 u88 88),(R u107 Z558 107)⟩,⟨(R u92 Z1658 92),(R Z5025 u12 12),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨Z2574,Z5530,Z2574,Z2574⟩,⟨Z3353,Z6569,Z3353,Z3353⟩⟩,⟨⟨Z996,Z4648,(R Z7814 u64 64),Z996⟩,⟨Z1889,(R (R Z5245 u15 15) u90 90),Z1889,Z1889⟩,⟨Z2764,(R Z5639 u90 90),Z2764,Z2764⟩,⟨Z3710,(R Z6838 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4062 u12 12),Z7419,(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R (R Z4846 u8 8) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5348 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R (R Z5776 u32 32) u124 124),Z2942,Z2942⟩⟩,⟨⟨Z333,Z4298,Z7534,Z333⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R Z4968 u12 12) u93 93),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u109 Z2360 109),Z5453,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3198,Z6332,Z3198,Z3198⟩⟩,⟨⟨Z764,Z4500,(R Z7682 u88 88),Z764⟩,⟨Z1771,(R (R Z5044 u12 12) u124 124),Z1771,Z1771⟩,⟨Z2633,(R Z5563 u124 124),Z2633,Z2633⟩,⟨Z3496,(R Z6652 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1038 u88 88),Z4732,(R Z7848 u64 64),(R Z1038 u88 88)⟩,⟨(R (R Z1965 u6 6) u46 46),(R (R Z5262 u15 15) u93 93),(R (R Z1965 u6 6) u46 46),(R (R Z1965 u6 6) u46 46)⟩,⟨Z2785,(R Z5663 u32 32),Z2785,Z2785⟩,⟨Z3769,(R Z7081 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z176,(R Z4108 u12 12),(R Z7443 u64 64),Z176⟩,⟨Z1255,(R (R Z4866 u8 8) u32 32),Z1255,Z1255⟩,⟨(R u43 Z2213 43),(R Z5371 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2994 u90 90) u124 124),Z5816,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u70 Z380 70),Z4340,(R Z7576 u88 88),(R u70 Z380 70)⟩,⟨Z1528,(R (R Z4987 u12 12) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2509 113),(R Z5471 u32 32),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6402 u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z908,(R (R Z4542 u93 93) u124 124),(R Z7717 u64 64),Z908⟩,⟨(R u107 Z1818 107),(R Z5200 u15 15),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2677,(R (R Z5595 u90 90) u124 124),Z2677,Z2677⟩,⟨Z3550,Z6749,Z3550,Z3550⟩⟩,⟨⟨Z1097,(R (R Z4750 u8 8) u12 12),Z1097,Z1097⟩,⟨Z2006,(R (R Z5282 u15 15) u124 124),Z2006,Z2006⟩,⟨Z2821,(R Z5695 u124 124),Z2821,Z2821⟩,⟨Z3829,Z7191,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7201 u64 64),(R u1 Z18 1)⟩,⟨Z1106,(R (R (R Z4773 u8 8) u15 15) u93 93),Z1106,Z1106⟩,⟨(R Z2022 u47 47),(R (R Z5289 u15 15) u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2829,Z5704,Z2829,Z2829⟩⟩,⟨⟨Z182,(R Z4120 u12 12),Z7457,Z182⟩,⟨(R Z1304 u90 90),(R Z4887 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),(R (R Z5379 u32 32) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,Z5839,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),(R Z4370 u90 90),Z7586,(R u65 Z434 65)⟩,⟨(R u14 Z1539 14),(R (R Z4992 u12 12) u32 32),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2514 113),Z5480,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3239,Z6416,Z3239,Z3239⟩⟩,⟨⟨Z932,(R Z4552 u93 93),(R Z7732 u64 64),Z932⟩,⟨Z1833,(R Z5206 u15 15),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z5600 u90 90) u93 93),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3572,(R Z6781 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7247 u64 64),Z35⟩,⟨Z1150,(R (R Z4800 u8 8) u90 90),Z1150,Z1150⟩,⟨Z2052,(R Z5312 u15 15),Z2052,Z2052⟩,⟨Z2850,(R Z5732 u93 93),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z232 65),(R Z4220 u15 15),(R Z7485 u64 64),(R u65 Z232 65)⟩,⟨Z1360,(R (R Z4928 u12 12) u15 15),Z1360,Z1360⟩,⟨Z2242,(R Z5415 u124 124),Z2242,Z2242⟩,⟨Z3105,(R Z5984 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4426 u90 90) u93 93),Z7628,(R (R Z510 u78 78) u90 90)⟩,⟨Z1608,(R (R Z5010 u12 12) u93 93),Z1608,Z1608⟩,⟨(R u49 Z2532 49),(R Z5515 u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3299,(R Z6476 u88 88),Z3299,Z3299⟩⟩,⟨⟨Z981,(R Z4586 u32 32),Z7788,Z981⟩,⟨Z1877,(R Z5233 u15 15),Z1877,Z1877⟩,⟨Z2746,(R Z5621 u90 90),Z2746,Z2746⟩,⟨Z3654,(R Z6806 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4012 u8 8) u32 32),Z7405,(R u65 Z71 65)⟩,⟨Z1168,(R (R Z4830 u8 8) u90 90),Z1168,Z1168⟩,⟨Z2091,(R Z5330 u32 32),Z2091,Z2091⟩,⟨(R Z2888 u88 88),(R Z5760 u32 32),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R Z4264 u90 90),(R (R Z7511 u64 64) u88 88),(R (R u70 Z299 70) u78 78)⟩,⟨Z1397,(R Z4954 u12 12),Z1397,Z1397⟩,⟨(R u109 Z2316 109),(R Z5437 u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u46 46),Z6218,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4466 u90 90),(R Z7663 u88 88),(R u92 Z611 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5030 u12 12),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z5539 u93 93) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3388,Z6596,Z3388,Z3388⟩⟩,⟨⟨Z1008,Z4668,(R Z7831 u64 64),Z1008⟩,⟨(R u45 Z1904 45),(R Z5250 u15 15),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2773,(R Z5648 u90 90),Z2773,Z2773⟩,⟨Z3735,Z6853,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4072 u12 12) u90 90),(R Z7426 u88 88),Z157⟩,⟨Z1202,(R (R Z4853 u8 8) u93 93),Z1202,Z1202⟩,⟨(R Z2178 u46 46),Z5357,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2953,(R Z5785 u32 32),Z2953,Z2953⟩⟩,⟨⟨Z341,Z4306,Z7541,Z341⟩,⟨Z1477,(R Z4975 u12 12),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5458 u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3203,(R Z6346 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z776,(R (R Z4514 u32 32) u93 93),(R (R Z7687 u64 64) u88 88),Z776⟩,⟨Z1779,(R Z5053 u12 12),Z1779,Z1779⟩,⟨Z2650,Z5575,Z2650,Z2650⟩,⟨Z3506,(R Z6688 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1063,(R (R (R Z4738 u8 8) u12 12) u90 90),Z1063,Z1063⟩,⟨(R u70 Z1979 70),(R (R Z5268 u15 15) u32 32),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2797,(R (R Z5669 u32 32) u124 124),Z2797,Z2797⟩,⟨Z3795,(R Z7106 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7218,(R u65 Z22 65)⟩,⟨(R Z1119 u6 6),(R (R (R Z4781 u8 8) u15 15) u124 124),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2034,(R Z5294 u15 15),Z2034,Z2034⟩,⟨Z2834,(R (R Z5709 u32 32) u93 93),Z2834,Z2834⟩⟩,⟨⟨Z186,(R (R Z4201 u15 15) u90 90),Z7462,Z186⟩,⟨Z1313,(R Z4899 u8 8),Z1313,Z1313⟩,⟨(R u107 Z2228 107),Z5393,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z5850 u124 124),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4380 u93 93),Z7599,(R u65 Z446 65)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z4996 u12 12),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2518 113),Z5497,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3246,Z6430,Z3246,Z3246⟩⟩,⟨⟨Z941,(R Z4560 u32 32),(R Z7775 u64 64),Z941⟩,⟨Z1853,(R (R Z5211 u15 15) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R (R (R Z5605 u90 90) u93 93) u124 124),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3589,Z6789,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3974 u8 8) u12 12),(R Z7271 u64 64),(R u1 Z43 1)⟩,⟨Z1154,(R Z4811 u8 8),Z1154,Z1154⟩,⟨(R u48 Z2060 48),(R Z5316 u93 93),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2859,(R (R Z5740 u93 93) u124 124),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z276 70),(R Z4232 u15 15),Z7490,(R u70 Z276 70)⟩,⟨(R Z1382 u28 28),(R (R Z4933 u12 12) u15 15),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z5419,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R u45 Z3121 45),Z6118,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4438 u90 90),(R Z7635 u88 88),(R u107 Z545 107)⟩,⟨Z1618,(R (R Z5014 u12 12) u32 32),Z1618,Z1618⟩,⟨(R u113 Z2552 113),(R Z5520 u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3315 u112 112) u124 124),(R Z6486 u88 88),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨Z986,Z4616,Z7792,Z986⟩,⟨Z1882,(R (R (R Z5237 u15 15) u32 32) u90 90),Z1882,Z1882⟩,⟨Z2751,(R Z5628 u90 90),Z2751,Z2751⟩,⟨Z3679,(R Z6820 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4040 u8 8) u124 124),(R Z7410 u64 64),(R u1 Z100 1)⟩,⟨Z1188,(R (R (R Z4835 u8 8) u90 90) u124 124),Z1188,Z1188⟩,⟨(R Z2099 u112 112),Z5339,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2892 u88 88),(R (R Z5765 u32 32) u124 124),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R Z4272 u93 93),Z7517,(R (R Z324 u8 8) u15 15)⟩,⟨Z1412,(R Z4960 u12 12),Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R Z5442 u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3188,(R Z6302 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4476 u32 32),(R Z7673 u88 88),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1744,(R Z5035 u12 12),Z1744,Z1744⟩,⟨(R u113 Z2612 113),(R Z5543 u32 32),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3455,Z6612,Z3455,Z3455⟩⟩,⟨⟨(R u92 Z1023 92),Z4688,Z7837,(R u92 Z1023 92)⟩,⟨(R u109 Z1930 109),(R (R Z5255 u15 15) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,(R (R Z5653 u32 32) u93 93),Z2777,Z2777⟩,⟨Z3758,(R Z6862 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4080 u12 12) u93 93),(R Z7431 u88 88),(R Z165 u12 12)⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R Z4858 u8 8) u93 93),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨Z2202,(R (R Z5363 u32 32) u93 93),Z2202,Z2202⟩,⟨Z2959,Z5792,Z2959,Z2959⟩⟩,⟨⟨Z346,(R Z4320 u90 90),(R Z7566 u64 64),Z346⟩,⟨Z1489,(R (R Z4979 u12 12) u90 90),Z1489,Z1489⟩,⟨(R u49 Z2490 49),(R Z5463 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3207,(R Z6356 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4522 u93 93),Z7702,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R Z5193 u15 15),Z1784,Z1784⟩,⟨Z2664,(R Z5585 u124 124),Z2664,Z2664⟩,⟨Z3524,(R Z6709 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R Z1089 u93 93),(R (R Z4742 u8 8) u12 12),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R u70 Z1985 70),(R (R Z5273 u15 15) u32 32),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2810,(R Z5677 u124 124),Z2810,Z2810⟩,⟨Z3811,Z7140,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7227 u88 88),(R u65 Z26 65)⟩,⟨(R u70 Z1131 70),(R (R Z4786 u8 8) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2043,(R (R Z5300 u15 15) u124 124),Z2043,Z2043⟩,⟨Z2838,(R (R (R Z5714 u32 32) u93 93) u124 124),Z2838,Z2838⟩⟩,⟨⟨Z190,(R Z4206 u15 15),(R Z7473 u64 64),Z190⟩,⟨Z1317,(R Z4903 u8 8),Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z5402,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R Z5860 u124 124),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4410 u124 124),Z7603,(R u14 Z466 14)⟩,⟨Z1585,(R Z5001 u12 12),Z1585,Z1585⟩,⟨(R u49 Z2523 49),(R Z5507 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3255,Z6442,Z3255,Z3255⟩⟩,⟨⟨Z967,(R Z4568 u32 32),Z7779,Z967⟩,⟨Z1863,(R Z5220 u15 15),Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z5609 u32 32) u90 90),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3596,Z6793,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u8 8),(R Z7289 u64 64),(R u65 Z63 65)⟩,⟨Z1158,(R (R Z4815 u8 8) u93 93),Z1158,Z1158⟩,⟨Z2076,Z5321,Z2076,Z2076⟩,⟨Z2869,(R Z5748 u93 93),Z2869,Z2869⟩⟩,⟨⟨(R u70 Z286 70),(R Z4246 u15 15),(R Z7500 u64 64),(R u70 Z286 70)⟩,⟨(R u92 Z1387 92),(R Z4937 u12 12),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2272 107),Z5429,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),Z6160,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4447 u90 90),(R Z7652 u88 88),(R u107 Z554 107)⟩,⟨(R Z1622 u93 93),(R (R Z5019 u12 12) u32 32),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2556 113),Z5526,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,Z6500,Z3328,Z3328⟩⟩,⟨⟨Z992,(R Z4640 u124 124),Z7797,Z992⟩,⟨Z1886,(R (R Z5241 u15 15) u90 90),Z1886,Z1886⟩,⟨Z2757,(R Z5634 u90 90),Z2757,Z2757⟩,⟨Z3686,(R Z6826 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u8 8),Z7415,(R u65 Z118 65)⟩,⟨Z1192,(R (R Z4839 u8 8) u32 32),Z1192,Z1192⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5343 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R (R Z5771 u32 32) u124 124),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z330,Z4282,Z7531,Z330⟩,⟨(R u92 Z1456 92),(R Z4965 u12 12),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 Z2326 109),Z5450,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,Z6314,Z3195,Z3195⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4490,(R Z7678 u88 88),(R (R Z665 u78 78) u93 93)⟩,⟨Z1768,(R Z5040 u12 12),Z1768,Z1768⟩,⟨(R u113 Z2617 113),(R (R Z5548 u32 32) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R Z6628 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u92 Z1030 92),Z4720,Z7843,(R u92 Z1030 92)⟩,⟨Z1946,(R (R Z5259 u15 15) u93 93),Z1946,Z1946⟩,⟨Z2782,(R (R Z5660 u93 93) u124 124),Z2782,Z2782⟩,⟨Z3762,(R Z6883 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z173,(R Z4096 u12 12),Z7439,Z173⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R Z4862 u8 8) u32 32),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2206,(R Z5367 u93 93),Z2206,Z2206⟩,⟨Z2978,(R Z5804 u124 124),Z2978,Z2978⟩⟩,⟨⟨Z350,(R Z4328 u93 93),(R Z7572 u88 88),Z350⟩,⟨(R u14 Z1525 14),(R (R Z4983 u12 12) u90 90),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2506 113),(R Z5467 u32 32),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,Z6394,Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z4532 u93 93),Z7708,Z883⟩,⟨(R u43 Z1801 43),(R (R Z5197 u15 15) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2673,(R Z5591 u90 90),Z2673,Z2673⟩,⟨Z3545,(R Z6736 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z1094 u93 93),(R (R Z4747 u8 8) u12 12),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1990,(R Z5277 u15 15),Z1990,Z1990⟩,⟨Z2818,Z5689,Z2818,Z2818⟩,⟨Z3824,Z7188,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R (R Z7237 u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R u70 Z1141 70),(R Z4790 u8 8),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2048,(R Z5308 u15 15),Z2048,Z2048⟩,⟨Z2843,(R Z5719 u93 93),Z2843,Z2843⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4213 u15 15) u32 32),Z7480,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1327,(R (R (R Z4924 u12 12) u15 15) u90 90),Z1327,Z1327⟩,⟨(R u107 Z2238 107),Z5407,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z5872 u124 124),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4418,(R Z7611 u64 64),(R (R Z506 u78 78) u90 90)⟩,⟨Z1604,(R (R Z5005 u12 12) u93 93),Z1604,Z1604⟩,⟨(R u49 Z2528 49),(R (R Z5511 u32 32) u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3262,(R Z6460 u88 88),Z3262,Z3262⟩⟩,⟨⟨Z971,(R (R Z4577 u32 32) u124 124),Z7784,Z971⟩,⟨Z1869,(R (R Z5224 u15 15) u93 93),Z1869,Z1869⟩,⟨Z2731,(R (R (R Z5614 u32 32) u90 90) u124 124),Z2731,Z2731⟩,⟨Z3635,Z6800,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4004 u8 8),(R Z7399 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1162,(R (R Z4826 u8 8) u90 90),Z1162,Z1162⟩,⟨Z2082,Z5326,Z2082,Z2082⟩,⟨Z2877,(R Z5754 u32 32),Z2877,Z2877⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z4256,(R Z7506 u88 88),(R (R u70 Z295 70) u78 78)⟩,⟨(R u92 Z1391 92),(R (R Z4949 u12 12) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R Z5433 u32 32) u90 90),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3176,Z6176,Z3176,Z3176⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4458 u90 90) u124 124),(R Z7656 u88 88),(R u92 Z594 92)⟩,⟨(R u92 Z1664 92),(R (R Z5026 u12 12) u124 124),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨Z2575,Z5531,Z2575,Z2575⟩,⟨Z3357,Z6572,Z3357,Z3357⟩⟩,⟨⟨Z999,Z4652,(R Z7816 u64 64),Z999⟩,⟨Z1890,(R (R Z5246 u15 15) u90 90),Z1890,Z1890⟩,⟨Z2768,(R (R Z5640 u90 90) u124 124),Z2768,Z2768⟩,⟨Z3713,Z6849,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u12 12),Z7421,(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R Z4847 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2155,(R (R Z5349 u90 90) u124 124),Z2155,Z2155⟩,⟨Z2946,(R Z5777 u32 32),Z2946,Z2946⟩⟩,⟨⟨Z334,Z4299,Z7535,Z334⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R Z4969 u12 12) u32 32),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u109 Z2361 109),(R (R Z5454 u32 32) u93 93),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3199,Z6334,Z3199,Z3199⟩⟩,⟨⟨(R Z772 u80 80),(R Z4502 u124 124),(R Z7683 u88 88),(R Z772 u80 80)⟩,⟨Z1772,(R Z5045 u12 12),Z1772,Z1772⟩,⟨Z2645,Z5565,Z2645,Z2645⟩,⟨Z3498,(R Z6672 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1042,(R (R (R Z4734 u8 8) u12 12) u15 15),(R Z7850 u64 64),Z1042⟩,⟨(R (R Z1967 u6 6) u46 46),(R (R Z5264 u15 15) u93 93),(R (R Z1967 u6 6) u46 46),(R (R Z1967 u6 6) u46 46)⟩,⟨Z2786,(R Z5664 u32 32),Z2786,Z2786⟩,⟨Z3773,Z7086,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4112 u12 12) u124 124),Z7453,Z177⟩,⟨Z1266,(R (R Z4867 u8 8) u32 32),Z1266,Z1266⟩,⟨(R u43 Z2216 43),(R Z5372 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2995 u90 90) u124 124),Z5819,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u70 Z383 70),Z4356,(R (R Z7577 u64 64) u88 88),(R u70 Z383 70)⟩,⟨(R u14 Z1529 14),(R (R (R Z4988 u12 12) u90 90) u124 124),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u113 Z2510 113),(R Z5472 u32 32),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6404 u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z922,(R (R Z4544 u93 93) u124 124),(R Z7722 u64 64),Z922⟩,⟨(R u107 Z1819 107),(R Z5201 u15 15),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2678 u124 124),(R Z5596 u90 90),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3564,Z6762,Z3564,Z3564⟩⟩,⟨⟨Z1099,(R (R Z4768 u8 8) u15 15),Z1099,Z1099⟩,⟨(R Z2017 u47 47),(R Z5283 u15 15),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2822,Z5696,Z2822,Z2822⟩,⟨Z3830,Z7193,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37545 ok37545)
