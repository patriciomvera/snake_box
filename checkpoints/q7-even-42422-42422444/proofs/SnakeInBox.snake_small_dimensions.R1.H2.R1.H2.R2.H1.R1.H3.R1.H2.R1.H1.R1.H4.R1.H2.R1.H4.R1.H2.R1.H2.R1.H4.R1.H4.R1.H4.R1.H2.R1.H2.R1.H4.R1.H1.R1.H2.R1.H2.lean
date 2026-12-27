import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s33821 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3350935) (lf 7231925411090868355114) (lf 1597579)) (node (lf 59926403964941) (lf 6641539514444890226704) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661570228418) (lf 7600959373956556062766) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832853197) (lf 6567788564747913576460) (lf 14832853197) (lf 14832853197))) (node (node (lf 96217938911371) (lf 3522875) (lf 1071954575231877170) (lf 96217938911371)) (node (lf 16174686377) (lf 9298113855443775946768) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 725157614459142152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860231) (lf 7453286324582622838798) (lf 860231) (lf 860231))) (node (node (lf 48932092846101) (lf 3277173) (lf 1071967769371410506) (lf 48932092846101)) (node (lf 12416639129) (lf 8043564128240474112028) (lf 12416639129) (lf 12416639129)) (node (lf 133605361361107) (lf 891797393312587802) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856946281) (lf 9076599806370551054356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960966121102983182) (lf 878300894926897196) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228341815) (lf 7600977379558972555294) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 945864784204152902) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 9076743924857162055706) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 109962438312073) (lf 3375377) (lf 891806191687614506) (lf 109962438312073)) (node (lf 8707709976289488486540) (lf 9150341744470226436112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 8855392017465150701620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6375989279) (lf 8781451896792614846476) (lf 6375989279) (lf 6375989279))) (node (node (lf 82209907429036952849072140) (lf 3424585) (lf 9076689904751377694788) (lf 82209907429036952849072140)) (node (lf 11363716799950966136882) (lf 6346391613663047041048) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 131405666967755) (lf 801729253753634828) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 9076689875064563744782) (lf 16846266603) (lf 16846266603))) (node (node (lf 50031738724379) (lf 3375485) (lf 9224480037820018114642) (lf 50031738724379)) (node (lf 32439015923739) (lf 8855419025868775440412) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307530437) (lf 765703206922960934) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 8781596016378737475604) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319069) (lf 954870335869190202) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 6641602578033813061672) (lf 516153) (lf 516153)) (node (lf 9150562459341049888920) (lf 115459526295634) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980598971) (lf 9224137740059081523238) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 42334217805837) (lf 3490077) (lf 9224434979833511772202) (lf 42334217805837)) (node (lf 131403384971431) (lf 7527055287578597376016) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 8043681238323460374586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 761937) (lf 945832894541742092) (lf 761937) (lf 761937))) (node (node (lf 221205) (lf 3457359) (lf 9003074065242245660740) (lf 221205)) (node (lf 16443154581) (lf 7527109335172172431384) (lf 16443154581) (lf 16443154581)) (node (lf 8781650092566125297806) (lf 882783596853862414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441600868396) (lf 6567734525950431543316) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 981886983952629915) (lf 878288798956634136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610987) (lf 7379481342685233922078) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002018649834406036) (lf 891806189405683745) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675407238955171892) (lf 8781397861293667696666) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100617059377319) (lf 1135023667417153620) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 7379508371979579588652) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 6567788562548890320904) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 9076680881059448520742) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 918828892453707914) (lf 3260715) (lf 9002902918560800620594) (lf 918828892453707914)) (node (lf 3288719377) (lf 7600896307069098344464) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 9150666026733141884986) (lf 121509793849541) (lf 121509793849541)) (node (lf 999920078052524192) (lf 6125012664882062114830) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 117110136348821) (lf 3473761) (lf 9224317901636362715206) (lf 117110136348821)) (node (lf 12819292327) (lf 7822131141761518780444) (lf 12819292327) (lf 12819292327)) (node (lf 16174948559) (lf 891794094777704468) (lf 16174948559) (lf 16174948559)) (node (lf 9298226494919463764140) (lf 9002758786880050085908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 103914386186381) (lf 878304192388087836) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074909) (lf 7822239229252087496734) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 945853789087875122) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040562678857908) (lf 7748515301152875118618) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 828759099802173576) (lf 6420169578360718196752) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 117111747322053) (lf 9150422824656682041388) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956933029675162) (lf 945830695518486536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846348527) (lf 8781596026274342125606) (lf 16846348527) (lf 16846348527))))) (node (node (node (node (lf 40133852274697) (lf 3547567) (lf 801734199140040746) (lf 40133852274697)) (node (lf 11879686315) (lf 7526983229984559317008) (lf 11879686315) (lf 11879686315)) (node (lf 57729259986953) (lf 8043618184630142189620) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980353237) (lf 747674510937079820) (lf 16980353237) (lf 16980353237))) (node (node (lf 927828394321764490) (lf 3440961) (lf 8781713126461723738162) (lf 927828394321764490)) (node (lf 3959857203) (lf 9150666003643397701648) (lf 3959857203) (lf 3959857203)) (node (lf 61028197556295) (lf 801729253485199368) (lf 61028197556295) (lf 61028197556295)) (node (lf 909351) (lf 8781451897892126474254) (lf 909351) (lf 909351))) (node (node (lf 10268876937) (lf 3277175) (lf 9076861044835752968266) (lf 10268876937)) (node (lf 16711622837) (lf 7527109337371195686940) (lf 16711622837) (lf 16711622837)) (node (lf 1089988771796639938) (lf 909815645750247450) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 111225898279995991999184976) (lf 9002893894868871446548) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10671579279) (lf 900827139535339566) (lf 10671579279) (lf 10671579279)) (node (lf 4228309023) (lf 8855364983772758523934) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 1062958370958917665) (lf 5973286937) (lf 5973286937)) (node (lf 136905708437720) (lf 1107970178648178714) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13624254603) (lf 3490065) (lf 9076689890457726533674) (lf 13624254603)) (node (lf 61026049810471) (lf 6862963493724590800912) (lf 61026049810471) (lf 61026049810471)) (node (lf 972891882211803272) (lf 9298239976024551850036) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 14967070879) (lf 882782499758440460) (lf 14967070879) (lf 14967070879))) (node (node (lf 97316511015053) (lf 3162443) (lf 9002920942854914785348) (lf 97316511015053)) (node (lf 12416622771) (lf 7526983234382605828120) (lf 12416622771) (lf 12416622771)) (node (lf 122609439695047) (lf 891801246301208588) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040943819) (lf 8781596013080202592270) (lf 16040943819) (lf 16040943819))) (node (node (lf 6107389979) (lf 3473789) (lf 1126029657402867816) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 6420241643651337650206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470319301) (lf 909818389160312865) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1107966880113295380) (lf 16577880243) (lf 16577880243))) (node (node (lf 15369347241) (lf 954873085252239432) (lf 15369347241) (lf 15369347241)) (node (lf 499745) (lf 8855274917277769089064) (lf 499745) (lf 499745)) (node (lf 52232909905995) (lf 1098993768604794962) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067032763) (lf 7748434242956652068902) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 95117487743115) (lf 3473695) (lf 7453367409167124955186) (lf 95117487743115)) (node (lf 131404458746023) (lf 6715425569931664982032) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 9150503897146556252218) (lf 59928551710789) (lf 59928551710789)) (node (lf 663585) (lf 9076743917160580661260) (lf 663585) (lf 663585))) (node (node (lf 679963) (lf 3391829) (lf 7748542346939895201862) (lf 679963)) (node (lf 11437260579666835947558) (lf 8043699234030272217112) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5436465229) (lf 909815644944941070) (lf 5436465229) (lf 5436465229)) (node (lf 130307900154029) (lf 693635713455046676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944730714125) (lf 900827138058944536) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109979) (lf 8855220868584682405918) (lf 138001260109979) (lf 138001260109979)) (node (lf 1761367) (lf 945849391041364010) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 7748398207562563272730) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12215238823) (lf 5756068777307456864272) (lf 12215238823) (lf 12215238823)) (node (lf 1450145) (lf 7896017206044386557996) (lf 1450145) (lf 1450145)) (node (lf 138003542139035) (lf 7453286321284087955464) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 8707755006783841157158) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 43432789811215) (lf 3506477) (lf 909824988243640370) (lf 43432789811215)) (node (lf 7583703085) (lf 9150422809263519252496) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 8855392028460266979400) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990891) (lf 7231871352502177021966) (lf 1990891) (lf 1990891))) (node (node (lf 116560313385109) (lf 3178861) (lf 1107994367903989830) (lf 116560313385109)) (node (lf 9076653869361651925158) (lf 9150296715071022415900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432081) (lf 945844442366623764) (lf 14027432081) (lf 14027432081)) (node (lf 62129856700463) (lf 7748398204264028389396) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 121506572181645) (lf 963877533110681628) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 9297978755151535980574) (lf 8389107741) (lf 8389107741)) (node (lf 14430134471) (lf 1071954578654478386) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 7748524308352129875994) (lf 16712130803) (lf 16712130803))) (node (node (lf 163830319906859) (lf 7379400270195359711248) (lf 163830319906859) (lf 163830319906859)) (node (lf 954875284611965122) (lf 9150485875051465343020) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810525) (lf 6124958620587021942796) (lf 1810525) (lf 1810525)) (node (lf 16846282943) (lf 1062940778773151782) (lf 16846282943) (lf 16846282943))))) (node (node (node (node (lf 1188989886728896521) (lf 3326217) (lf 9224173771055123808298) (lf 1188989886728896521)) (node (lf 15906218155) (lf 8043492064049366286352) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877768) (lf 9298059832039456702516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980353181) (lf 7748398199865981878284) (lf 16980353181) (lf 16980353181))) (node (node (lf 1187857) (lf 3547567) (lf 9076870038840868192306) (lf 1187857)) (node (lf 133603213631667) (lf 6420169582758764707864) (lf 133603213631667) (lf 133603213631667)) (node (lf 52232104501263) (lf 1107974028146950152) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121098345) (lf 7305793436785970806798) (lf 8121098345) (lf 8121098345))) (node (node (lf 101715094446217) (lf 3473785) (lf 1098993765584797778) (lf 101715094446217)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 64327135158341) (lf 88521021653018) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 891794097059708948) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095695) (lf 878304193998700596) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 9298113863140357341214) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 945866977925742625) (lf 16711885015) (lf 16711885015)) (node (lf 136905573990584) (lf 6567806593440074252326) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 11476885643) (lf 3424537) (lf 945849387216158762) (lf 11476885643)) (node (lf 97318524510375) (lf 7822194185559232315408) (lf 97318524510375) (lf 97318524510375)) (node (lf 181425459003467) (lf 9150503894947532996662) (lf 181425459003467) (lf 181425459003467)) (node (lf 1827023) (lf 7748524300655548481548) (lf 1827023) (lf 1827023))) (node (node (lf 97316510998665) (lf 3293515) (lf 9002956971651933814852) (lf 97316510998665)) (node (lf 12148170901) (lf 8855148807692109463576) (lf 12148170901) (lf 12148170901)) (node (lf 131405532717199) (lf 88520082128908) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 1071934784022577166) (lf 15772246187) (lf 15772246187))) (node (node (lf 102814874558603) (lf 878285499884830736) (lf 1126034055449444456) (lf 102814874558603)) (node (lf 138001394393267) (lf 7527046288075924013086) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311307415701) (lf 1062940782329954342) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 6272640667264605274138) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125356406571176) (lf 954875284275494988) (lf 125356406571176) (lf 125356406571176)) (node (lf 401441) (lf 8855392010868080934952) (lf 401441) (lf 401441)) (node (lf 67626072694859) (lf 130852689133672) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 9002812839971183280166) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 112711552835723) (lf 3408169) (lf 8781532982476628590642) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 7822230214356251344912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 8043735281518988918842) (lf 59928551661581) (lf 59928551661581)) (node (lf 1827025) (lf 1125976880844701708) (lf 1827025) (lf 1827025))) (node (node (lf 5704491029) (lf 3424599) (lf 9002920943954426413126) (lf 5704491029)) (node (lf 12416639143) (lf 6198817663272125448220) (lf 12416639143) (lf 12416639143)) (node (lf 5436448841) (lf 1071945231530573838) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 6272640663966070390804) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 51129237069837) (lf 963877532842246168) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 7527082316872943042590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12617996333166656897094) (lf 1107978974740693025) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 139104664461525) (lf 7453286331179692605466) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10920940896786848227336) (lf 6862873421732043227152) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 138003676356811) (lf 9002812823478508863496) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067049149) (lf 9224263840848648126502) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1216014782356914191) (lf 3473717) (lf 9076707909254282559538) (lf 1216014782356914191)) (node (lf 11879702701) (lf 7822320286348798918672) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 9150539936938691559502) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443613413) (lf 747675610448707598) (lf 16443613413) (lf 16443613413))) (node (node (lf 14429905049) (lf 3285391) (lf 9076897071433748742214) (lf 14429905049)) (node (lf 8120639543) (lf 6715389547731715719196) (lf 8120639543) (lf 8120639543)) (node (lf 8855378520966094717072) (lf 1098959680723755028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194287) (lf 7231925398996240449556) (lf 16175194287) (lf 16175194287))) (node (node (lf 8117288054694580748428) (lf 878297595452440606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 7822257243650597011486) (lf 16980091067) (lf 16980091067)) (node (lf 16577716439) (lf 945863679390810145) (lf 16577716439) (lf 16577716439)) (node (lf 136905775308983) (lf 9224263834251578359834) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102816082649227) (lf 7895909104260166680592) (lf 102816082649227) (lf 102816082649227)) (node (lf 1630279) (lf 8043708252224643252268) (lf 1630279) (lf 1630279)) (node (lf 6241869853) (lf 7231790286609372577804) (lf 6241869853) (lf 6241869853)) (node (lf 137455464202430) (lf 1125991174495862822) (lf 137455464202430) (lf 137455464202430))))) (node (node (node (node (lf 110512261243017) (lf 3293453) (lf 9002893906963499352106) (lf 110512261243017)) (node (lf 15906250925) (lf 6346436645261274316816) (lf 15906250925) (lf 15906250925)) (node (lf 110514274869385) (lf 7822347327737772490804) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376087631) (lf 7453286323483111211020) (lf 6376087631) (lf 6376087631))) (node (node (lf 44531361898505) (lf 3293509) (lf 891820485338775620) (lf 44531361898505)) (node (lf 133053390684339) (lf 7600761203478323494936) (lf 133053390684339) (lf 133053390684339)) (node (lf 100948774286038799349235726) (lf 693631310643806220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528037642281) (lf 7748524301755060109326) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 32437673631771) (lf 3219847) (lf 9003074072938827055186) (lf 32437673631771)) (node (lf 67624193450035) (lf 7822338307344378200092) (lf 67624193450035) (lf 67624193450035)) (node (lf 102762974726248130400632900) (lf 1098966830100152346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124760752) (lf 909808495569223700) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 270365) (lf 1116999922052169780) (lf 270365) (lf 270365)) (node (lf 1564855) (lf 9298140884738121613342) (lf 1564855) (lf 1564855)) (node (lf 14564368537) (lf 1098989370558283850) (lf 14564368537) (lf 14564368537)) (node (lf 207815952777274) (lf 765703203097755686) (lf 207815952777274) (lf 207815952777274)))) (node (node (node (lf 1155085) (lf 3375389) (lf 1098971775352242218) (lf 1155085)) (node (lf 131403519221927) (lf 9150359758868735950864) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410282221707) (lf 9150539923744552026166) (lf 120410282221707) (lf 120410282221707)) (node (lf 778329) (lf 9076689873965052117004) (lf 778329) (lf 778329))) (node (node (lf 7674566190327676371080) (lf 3490125) (lf 1071964470836527172) (lf 7674566190327676371080)) (node (lf 16443187381) (lf 7527046284777389129752) (lf 16443187381) (lf 16443187381)) (node (lf 131406606491791) (lf 725160913396727822) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727060930605) (lf 9076870019049658892302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 120409073901723) (lf 963877532305375248) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 8043555122140730982430) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705007206549) (lf 801734195516096545) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305913909) (lf 7453232287984164061210) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368103) (lf 963886881576763476) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 7600842279266732589100) (lf 1564857) (lf 1564857)) (node (lf 104575551798932480008470554) (lf 6567707497755597504520) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084797) (lf 7748515307749944885286) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 112711552966797) (lf 3522857) (lf 7748524321546269409330) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 7600878292670588829712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 8855401027962940342330) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1810593) (lf 6567707501054132387854) (lf 1810593) (lf 1810593))) (node (node (lf 46732801187861) (lf 3318163) (lf 8707809067571555745862) (lf 46732801187861)) (node (lf 135802505322675) (lf 6862900449926877265948) (lf 135802505322675) (lf 135802505322675)) (node (lf 5436416017) (lf 747686058761961492) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368016167116) (lf 7748380189865518874644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85837127663781805736230924) (lf 878288799225069596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 8855247890182446678046) (lf 1548349) (lf 1548349)) (node (lf 14564384979) (lf 891810587452260385) (lf 14564384979) (lf 14564384979)) (node (lf 9298276040563618513076) (lf 8781451904489196240922) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 97318121824393) (lf 9150269686876188377104) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459212463857270853) (lf 7527109346167288709164) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003407855771) (lf 7748524298456525225992) (lf 138003407855771) (lf 138003407855771)) (node (lf 1139548161054703804) (lf 9076707902657212792870) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 113809185431691) (lf 3522871) (lf 9002956961756329164850) (lf 113809185431691)) (node (lf 11879686313) (lf 9298077826646756917264) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629901) (lf 9298239993616737894484) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007269) (lf 9076545759876487626766) (lf 2007269) (lf 2007269))) (node (node (lf 117659959279768) (lf 3482023) (lf 8781596046065551425610) (lf 117659959279768)) (node (lf 3825541145) (lf 9297933718055750565916) (lf 3825541145) (lf 3825541145)) (node (lf 6107619411) (lf 765700457674129434) (lf 6107619411) (lf 6107619411)) (node (lf 131407411798191) (lf 801722104512135188) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1302559) (lf 981891931754414110) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 9297996769550045495326) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 1098986069003108385) (lf 5973401685) (lf 5973401685)) (node (lf 1117028513516011702) (lf 945840591123136538) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1053944578930204810) (lf 9297861653864642740240) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 118211393167559) (lf 9150666019036560490540) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369933) (lf 9224038646573628030988) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 9224434977634488516646) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 1589386) (lf 3449251) (lf 7305712387385840779306) (lf 1589386)) (node (lf 59927477723149) (lf 6715326490739862650896) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 8043708253324154880046) (lf 1646665) (lf 1646665)) (node (lf 16980353243) (lf 7231871351402665394188) (lf 16980353243) (lf 16980353243))) (node (node (lf 113810124955787) (lf 3350935) (lf 1098976173398753330) (lf 113810124955787)) (node (lf 16174686353) (lf 8043744265628499492880) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 666607520298729480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860199) (lf 7748434229762512535566) (lf 860199) (lf 860199))) (node (node (lf 10330573028833030774804) (lf 3211639) (lf 1098989367538286666) (lf 10330573028833030774804)) (node (lf 16711622839) (lf 6862999529118679597084) (lf 16711622839) (lf 16711622839)) (node (lf 133605361377491) (lf 891801247240732698) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946257) (lf 7748515297854340235284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613844549658) (lf 954870334929666092) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228341807) (lf 8043699237328807100446) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 108858631045153) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 9224317877447106904090) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9597722763) (lf 3408145) (lf 8707755008982864412714) (lf 9597722763)) (node (lf 1433647) (lf 6420241635954756255760) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 9298113875234985246772) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 14967070935) (lf 9002812825677532119052) (lf 14967070935) (lf 14967070935))) (node (node (lf 82209907429036952849072136) (lf 3457353) (lf 9224263857341322543172) (lf 82209907429036952849072136)) (node (lf 93091568025198314593337364) (lf 6420178589958019465240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858300559) (lf 882782497342234636) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 7748542316153569624078) (lf 15906726091) (lf 15906726091))) (node (node (lf 3959676955) (lf 3391869) (lf 1071986461069115496) (lf 3959676955)) (node (lf 67623924949035) (lf 9150566931048665137180) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311307530389) (lf 801732003941990438) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 9002956945263654748180) (lf 16443662515) (lf 16443662515))) (node (node (lf 1319065) (lf 1080971125435793466) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 8855211866882985787432) (lf 516145) (lf 516145)) (node (lf 1794139) (lf 1062964968028782625) (lf 1794139) (lf 1794139)) (node (lf 139105067229403) (lf 7231925408891845099558) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 1207006484530069517) (lf 3522845) (lf 9076897056040585953322) (lf 1207006484530069517)) (node (lf 105015105904783) (lf 7600842263873569800208) (lf 105015105904783) (lf 105015105904783)) (node (lf 8634058123378647646346) (lf 8855337977568157040698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 761889) (lf 8707809035685718540300) (lf 761889) (lf 761889))) (node (node (lf 417813) (lf 3162451) (lf 9076861041537218084932) (lf 417813)) (node (lf 9002857885867424759956) (lf 8043618169236979400728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8781650092566125265038) (lf 882794047180668942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639371844329504812) (lf 7231817312605183361044) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 981886983818403978) (lf 878296495538143256) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 138001528610971) (lf 7600842271570151194654) (lf 138001528610971) (lf 138001528610971)) (node (lf 9002984002601856041108) (lf 891806195512819754) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 9076545766473557393434) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100067236446375) (lf 1135024766928781398) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548449) (lf 7527082324569524437036) (lf 1548449) (lf 1548449)) (node (lf 121510733439131) (lf 7748380183268449107976) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 7453376409769309945894) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 918828892453732493) (lf 3309867) (lf 9076689894855773044786) (lf 918828892453732493)) (node (lf 7583703087) (lf 7822257235954015617040) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 9298239979323086733370) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925349) (lf 7748326143371455447054) (lf 1925349) (lf 1925349))) (node (node (lf 98966516727957) (lf 3490145) (lf 1062958370959196230) (lf 98966516727957)) (node (lf 135802505322663) (lf 7895918118056491204636) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027448465) (lf 891801246838079508) (lf 14027448465) (lf 14027448465)) (node (lf 9298240007367613317292) (lf 9076545763175022510100) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 121506572230797) (lf 900827138327379996) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107765) (lf 8043600158137004769310) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 97863514603553) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 882790196339834906) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 6641530507245635469328) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 7896107278036934131756) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224371956933029609626) (lf 9076743914961557405704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846348511) (lf 9002956955159259398182) (lf 16846348511) (lf 16846348511))))) (node (node (node (node (lf 40134926016521) (lf 3178761) (lf 8781451913285289263146) (lf 40134926016521)) (node (lf 97318390292621) (lf 7600770206279531741200) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 8855274923874838855732) (lf 44535120437257) (lf 44535120437257)) (node (lf 14832803997) (lf 8707610877302113878028) (lf 14832803997) (lf 14832803997))) (node (node (lf 927837190414786698) (lf 3473729) (lf 9003074055346641010738) (lf 927837190414786698)) (node (lf 3959873587) (lf 9298275985030361579536) (lf 3959873587) (lf 3959873587)) (node (lf 43435743043599) (lf 882794046778015752) (lf 43435743043599) (lf 43435743043599)) (node (lf 974919) (lf 9002812826777043746830) (lf 974919) (lf 974919))) (node (node (lf 12416393365) (lf 3408249) (lf 9076870052035007725642) (lf 12416393365)) (node (lf 12416524441) (lf 7600896313666168111132) (lf 12416524441) (lf 12416524441)) (node (lf 1089990970819895490) (lf 909811795781828634) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 111225898279995991998988336) (lf 9076680871163843870740) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12819095707) (lf 927848737299611694) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 9150512888952648220702) (lf 4228243487) (lf 4228243487)) (node (lf 8120901657) (lf 1071965573770756166) (lf 8120901657) (lf 8120901657)) (node (lf 136905708437688) (lf 1125984577426096154) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 10403045515) (lf 3522833) (lf 7748542331546732412970) (lf 10403045515)) (node (lf 34637770743823) (lf 7379472327789397770256) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 9298276004821570879540) (lf 1663051) (lf 1663051)) (node (lf 14967038159) (lf 8707745985290935238668) (lf 14967038159) (lf 14967038159))) (node (node (lf 114908697059469) (lf 3195211) (lf 945863680867319876) (lf 114908697059469)) (node (lf 101716973740181) (lf 7600770210677578252312) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405532717255) (lf 909815644810723340) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 9002956941965119864846) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421711769739) (lf 3506557) (lf 1099009158747635816) (lf 87421711769739)) (node (lf 94905178124558541550600218) (lf 6641602572536254922782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 117112149942421) (lf 909818394999078950) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 1125981278891212820) (lf 16846315731) (lf 16846315731))) (node (node (lf 15369412777) (lf 1080973874818842696) (lf 15369412777) (lf 15369412777)) (node (lf 466993) (lf 7527172394363048755240) (lf 466993) (lf 466993)) (node (lf 67626341195859) (lf 1108000967859552338) (lf 67626341195859) (lf 67626341195859)) (node (lf 16846315739) (lf 801732000116785190) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 112709673787531) (lf 3490079) (lf 7748515314347014651954) (lf 112709673787531)) (node (lf 131403384938639) (lf 6862999522521609830416) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 8043708259921224646714) (lf 42336231399437) (lf 42336231399437)) (node (lf 106390194915959185433296928) (lf 1071933684510949388) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 679987) (lf 3424597) (lf 909835983359918150) (lf 679987)) (node (lf 11437512784544570728486) (lf 9298077831044803428376) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5436465225) (lf 945844441963970574) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091621) (lf 8707556838504631844884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 33537051025429) (lf 918841536568459288) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260044443) (lf 9150368773764572102686) (lf 138001260044443) (lf 138001260044443)) (node (lf 65426781003847) (lf 93465468026913) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 765696606027989018) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1384489) (lf 5829855753602429288464) (lf 1384489) (lf 1384489)) (node (lf 855787295642878112) (lf 8043591158634331406380) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 122610245066955) (lf 7748434226463977652232) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245757) (lf 8781541983078813581350) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 43433863553039) (lf 3375413) (lf 8707773027779420438578) (lf 43433863553039)) (node (lf 3288670225) (lf 9297996761853464100880) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 9150539933640156676168) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925315) (lf 7305658328797149446158) (lf 1925315) (lf 1925315))) (node (node (lf 116560313417877) (lf 3244397) (lf 1126008766681907270) (lf 116560313417877)) (node (lf 3825655861) (lf 9297870667660967264284) (lf 3825655861) (lf 3825655861)) (node (lf 16174948553) (lf 81370840047636) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 765693307493105684) (lf 16175194347) (lf 16175194347))) (node (node (lf 121508719730837) (lf 981891931620196380) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685107381) (lf 7379535385880762466334) (lf 12685107381) (lf 12685107381)) (node (lf 16577650899) (lf 1107983375673507890) (lf 16577650899) (lf 16577650899)) (node (lf 136905775538359) (lf 891797395594592282) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 163831125213227) (lf 7526974222785304559632) (lf 163831125213227) (lf 163831125213227)) (node (lf 1026932878649893058) (lf 7822338316140471222316) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6241869909) (lf 5682263784414951669772) (lf 6241869909) (lf 6241869909)) (node (lf 16846151871) (lf 1071947978162110502) (lf 16846151871) (lf 16846151871))))) (node (node (node (node (lf 92919001391241) (lf 3178765) (lf 7305793452179133595690) (lf 92919001391241)) (node (lf 103915460059277) (lf 8855148803294062952464) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754527527676485861384) (lf 7822338320538517733428) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9298154428528259072156) (lf 9076563773175485513740) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9346855575561) (lf 3178821) (lf 9224471013028577312818) (lf 9346855575561)) (node (lf 102266796671155) (lf 6862891440528599253016) (lf 102266796671155) (lf 102266796671155)) (node (lf 61028197523471) (lf 639588115115261964) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161865) (lf 7748515294555805351950) (lf 7584161865) (lf 7584161865))) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 1108000964973756498) (lf 7969822190145161560200)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 46734814781461) (lf 1062934181702803482) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107185) (lf 8781541973183208931348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140627843104910) (lf 927848737702264884) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564859) (lf 8043744273325080887326) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 1062960569982205985) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 7231889380094826070054) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13624369291) (lf 3473689) (lf 9002956957358282653738) (lf 13624369291)) (node (lf 97318524510351) (lf 7895981161854204739600) (lf 97318524510351) (lf 97318524510351)) (node (lf 181425459019851) (lf 8855364996966898057270) (lf 181425459019851) (lf 181425459019851)) (node (lf 14966972575) (lf 891789699013197836) (lf 14966972575) (lf 14966972575))) (node (node (lf 114908697043081) (lf 3342667) (lf 9076743947946906239044) (lf 114908697043081)) (node (lf 16443154611) (lf 9150296712871999160344) (lf 16443154611) (lf 16443154611)) (node (lf 131406606491847) (lf 1071945231396356108) (lf 131406606491847) (lf 131406606491847)) (node (lf 9224444023324234301610) (lf 1098956382189453326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 120407060603019) (lf 878288798419763216) (lf 1126035154961088616) (lf 120407060603019)) (node (lf 103916399583387) (lf 7600833264370896437278) (lf 103916399583387) (lf 103916399583387)) (node (lf 134704738771093) (lf 1071947981584711718) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 6567788572444494970906) (lf 2007157) (lf 2007157))) (node (node (lf 15302230184) (lf 981896882039767116) (lf 15302230184) (lf 15302230184)) (node (lf 1056817) (lf 9150539916047970631720) (lf 1056817) (lf 1056817)) (node (lf 50033349713947) (lf 135250735710312) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 9076599816266155704358) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 95118293082253) (lf 3424553) (lf 9076680887656518287410) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 8855247882485865283600) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 8855392020763685584954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1826977) (lf 9076870017950147264524) (lf 1826977) (lf 1826977))) (node (node (lf 29139004497941) (lf 3359067) (lf 9076707920249398837318) (lf 29139004497941)) (node (lf 135802102669479) (lf 6346391615862070296604) (lf 135802102669479) (lf 135802102669479)) (node (lf 7583965261) (lf 1107974028549603342) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590605) (lf 6567788569145960087572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 85835946946058649289785356) (lf 981891931351760920) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 7600869293167915466782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12618104422856315822162) (lf 1107978977626996778) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104664461493) (lf 7748434236359582302234) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11879653543) (lf 7526956208386795044880) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 7600878308063751618604) (lf 1728707) (lf 1728707)) (node (lf 138003676356763) (lf 9076599799773481287688) (lf 138003676356763) (lf 138003676356763)) (node (lf 139104664527037) (lf 7748542329347709157414) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1216014783430656015) (lf 3506485) (lf 945853785262669874) (lf 1216014783430656015)) (node (lf 11879702697) (lf 9298059812248247402512) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629957) (lf 9298113889528636407886) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676933) (lf 8707610878401625505806) (lf 15906676933) (lf 15906676933))) (node (node (lf 14429905055) (lf 3375473) (lf 9224480031222948347974) (lf 14429905055)) (node (lf 3825639465) (lf 6862963500321660567580) (lf 3825639465) (lf 3825639465)) (node (lf 1728595) (lf 1107974028952256532) (lf 1728595) (lf 1728595)) (node (lf 132507191861423) (lf 7305712375291212873748) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8117414157133615939732) (lf 878304192522305566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 8043618172535514284062) (lf 12685058221) (lf 12685058221)) (node (lf 16577650887) (lf 107762944901188) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 7748542322750639390746) (lf 16577880279) (lf 16577880279))) (node (node (lf 837765199746654346) (lf 8043483056850111528976) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 47834058006599) (lf 9150539918246993887276) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820749) (lf 7453151215494289850380) (lf 6241820749) (lf 6241820749)) (node (lf 137455464071358) (lf 8781713119864653971494) (lf 137455464071358) (lf 137455464071358))))) (node (node (node (node (lf 92369178460297) (lf 3326221) (lf 9076680883258471776298) (lf 92369178460297)) (node (lf 12684992653) (lf 6641584550441164013584) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 8855364995867386429492) (lf 114912455614601) (lf 114912455614601)) (node (lf 6376087583) (lf 7748434228663000907788) (lf 6376087583) (lf 6376087583))) (node (node (lf 26939175837705) (lf 3342661) (lf 8707755023276515573828) (lf 26939175837705)) (node (lf 133053390700723) (lf 7895909108658213191704) (lf 133053390700723) (lf 133053390700723)) (node (lf 100949364644900102929465358) (lf 725164211797442572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129453998121) (lf 891790798524825614) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 50029859676187) (lf 3277179) (lf 9076861049233799479378) (lf 50029859676187)) (node (lf 34638576050203) (lf 8043699236229295472668) (lf 34638576050203) (lf 34638576050203)) (node (lf 102762089264516544363790356) (lf 1107974029354909722) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506990543024) (lf 9002920916466635718676) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 270361) (lf 1135014320561684532) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 9150666011339979096094) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 1107996569813041226) (lf 16711885001) (lf 16711885001)) (node (lf 16980599027) (lf 8707628905994274553894) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 24740957921293) (lf 3391773) (lf 1107978974741200938) (lf 24740957921293)) (node (lf 131403519221903) (lf 9297933711458680799248) (lf 131403519221903) (lf 131403519221903)) (node (lf 120410416439435) (lf 9298113876334496874550) (lf 120410416439435) (lf 120410416439435)) (node (lf 778321) (lf 7748542315054057996300) (lf 778321) (lf 778321))) (node (node (lf 7674638256168252850316) (lf 3539277) (lf 1098986069003403332) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 7822194189957278826520) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092566125297862) (lf 725164211931660302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 9076897040647423164430) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 120409073868939) (lf 981891930814890000) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911276699) (lf 9297933719155262193694) (lf 105015911276699) (lf 105015911276699)) (node (lf 134704470204565) (lf 801734202965245994) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 7748380193164053757978) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30239724216359) (lf 981901280086278228) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 9297942734051098345516) (lf 1564849) (lf 1564849)) (node (lf 104576584825608357357961242) (lf 7748299118475156291592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 882796793409601574) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 774704907479523466) (lf 3162411) (lf 891810589734125618) (lf 774704907479523466)) (node (lf 1450033) (lf 9150404794865009737744) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 8855419042361449857082) (lf 114912724082885) (lf 114912724082885)) (node (lf 1777873) (lf 7748299121773691174926) (lf 1777873) (lf 1777873))) (node (node (lf 99516339658901) (lf 3375457) (lf 8781596043866528170054) (lf 99516339658901)) (node (lf 12282388647) (lf 7379409283991684235292) (lf 12282388647) (lf 12282388647)) (node (lf 7583965201) (lf 765693303332282388) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007368016167084) (lf 747678908983590932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86322065875085) (lf 878296495806578716) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 9150395795362336374814) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415303) (lf 891810593559330866) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618382004) (lf 9002812833374113513498) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 101716168335497) (lf 9297843639466133225488) (lf 101716168335497) (lf 101716168335497)) (node (lf 178125984563269) (lf 7600896322462261133356) (lf 178125984563269) (lf 178125984563269)) (node (lf 138003407790235) (lf 891787499989942280) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054572732) (lf 9224281855247157641254) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 96217938927759) (lf 3359035) (lf 9076743938051301589042) (lf 96217938927759)) (node (lf 11879686289) (lf 8043708236831480463376) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 9298276037806919712880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1876165) (lf 9224119712466432475150) (lf 1876165) (lf 1876165))) (node (node (lf 14362787992) (lf 3506545) (lf 9076743951245441122378) (lf 14362787992)) (node (lf 8120639513) (lf 6862972507520915324956) (lf 8120639513) (lf 8120639513)) (node (lf 1522266157846528083) (lf 801729254693158938) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16040714415) (lf 8707664924895688933396) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636696870927) (lf 1080971123556745246) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 7527172388865490616350) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 1107993271278157892) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 8707809043382299934746) (lf 2039929) (lf 2039929))) (node (node (lf 1053944579064422538) (lf 6198817656675055681552) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 963883583378350274) (lf 9298276000423524368428) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6241755165) (lf 693631315408535564) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 9076870032243798425638) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 1122313) (lf 3482023) (lf 7453286339975785627690) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 6862900443329807499280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832853149) (lf 7305658327697637818380) (lf 14832853149) (lf 14832853149))) (node (node (lf 113811198697611) (lf 3375425) (lf 1107983372787712050) (lf 113811198697611)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 725164211529007112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974959) (lf 801718805977251854) (lf 974959) (lf 974959))) (node (node (lf 10330573028833030774792) (lf 3228023) (lf 1107996566927245386) (lf 10330573028833030774792)) (node (lf 12416622761) (lf 8043591149838238384156) (lf 12416622761) (lf 12416622761)) (node (lf 8929206034056162730178) (lf 891797397272313882) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856946225) (lf 882786897804951572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86441664369572614550798350) (lf 963877534184423468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 8855355976573503766558) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 108862456528966) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 1071941381092343834) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10403029131) (lf 3440913) (lf 8781541985277836836906) (lf 10403029131)) (node (lf 26941189349391) (lf 6641602564839673528336) (lf 26941189349391) (lf 26941189349391)) (node (lf 972888033719779464) (lf 9298122882434240004148) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 14967070927) (lf 9076599801972504543244) (lf 14967070927) (lf 14967070927))) (node (node (lf 82209907429036952849055752) (lf 3490121) (lf 7748542345840383574084) (lf 82209907429036952849055752)) (node (lf 11363716799950764785684) (lf 6641539518842936737816) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 131405666967751) (lf 882794047046451212) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 945833994053369870) (lf 15906726059) (lf 15906726059))) (node (node (lf 6107160603) (lf 3416479) (lf 1099008059235991656) (lf 6107160603)) (node (lf 67623924949019) (lf 9298140883638609985564) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510330785989) (lf 882796790993436705) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846348531) (lf 9076743921558627172372) (lf 16846348531) (lf 16846348531))) (node (node (lf 1319057) (lf 1135014320964337722) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 7600842277067709333544) (lf 1056831) (lf 1056831)) (node (lf 51133398278219) (lf 1071972170840522834) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067229371) (lf 7305712385186817523750) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 1207006484530167821) (lf 3359007) (lf 9224480015829785559082) (lf 1207006484530167821)) (node (lf 131404458746027) (lf 8043564121643404345360) (lf 131404458746027) (lf 131404458746027)) (node (lf 8634058124478159274122) (lf 8043699252721969889338) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 729169) (lf 8781596011980690964492) (lf 729169) (lf 729169))) (node (node (lf 679957) (lf 3227987) (lf 9076870048736472842308) (lf 679957)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 8781650092016033906830) (lf 891801246435426318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639378441399271468) (lf 7305604288900155785236) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 981886983952621706) (lf 878297595049787416) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 102816351084699) (lf 7822203200455068467230) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003002017000365523092) (lf 909820594022334506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 9224119719063502241818) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11678318759) (lf 1135039060579942512) (lf 11678318759) (lf 11678318759)) (node (lf 1515697) (lf 7600869300864496861228) (lf 1515697) (lf 1515697)) (node (lf 138003542139083) (lf 7231925392399170682888) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 7748524314949199642662) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1171471) (lf 3326251) (lf 9224263847445717893170) (lf 1171471)) (node (lf 3288703017) (lf 8043618164838932889616) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 9298276008120105762874) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990885) (lf 693632414920163342) (lf 1990885) (lf 1990885))) (node (node (lf 116558702772373) (lf 3514795) (lf 1071965570348154950) (lf 116558702772373)) (node (lf 16577454263) (lf 8043492070646436053020) (lf 16577454263) (lf 16577454263)) (node (lf 14027432137) (lf 909815645347594260) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 6567806583544469602324) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730843) (lf 927848736091652124) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094009373) (lf 8855256897381701435422) (lf 4094009373) (lf 4094009373)) (node (lf 14967038163) (lf 97867340251186) (lf 14967038163) (lf 14967038163)) (node (lf 66528440148023) (lf 9076680874462378754074) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32438747504683) (lf 6715317483540607893520) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377247941) (lf 8043681230626878980140) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224362949183415074970) (lf 1071931485487693832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16846348479) (lf 9076743931454231822374) (lf 16846348479) (lf 16846348479))))) (node (node (node (node (lf 40134926082057) (lf 3211529) (lf 9002812842170206535722) (lf 40134926082057)) (node (lf 12684992683) (lf 7822131135164449013776) (lf 12684992683) (lf 12684992683)) (node (lf 57729259970569) (lf 9297996781644673400884) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980353229) (lf 9076545758776975998988) (lf 16980353229) (lf 16980353229))) (node (node (lf 927837191354318991) (lf 3506497) (lf 9076861031641613434930) (lf 927837191354318991)) (node (lf 102816619602099) (lf 5829873772398985314328) (lf 102816619602099) (lf 102816619602099)) (node (lf 52232104534031) (lf 891801246032773128) (lf 52232104534031) (lf 52232104534031)) (node (lf 974887) (lf 9076599803072016171022) (lf 974887) (lf 974887))) (node (node (lf 14563877013) (lf 3424633) (lf 1062964968028962898) (lf 14563877013)) (node (lf 16711622825) (lf 8043618171436002656284) (lf 16711622825) (lf 16711622825)) (node (lf 1089990970954113218) (lf 945844442769276954) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111225898279995991730552880) (lf 7453376399873705295892) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14966579355) (lf 954870335063883822) (lf 14966579355) (lf 14966579355)) (node (lf 12819325111) (lf 9298086841542593069086) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 1107994370789785670) (lf 14564384981) (lf 14564384981)) (node (lf 1121531563521802424) (lf 9076861018447473901594) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11476787339) (lf 3375385) (lf 909820590197129258) (lf 11476787339)) (node (lf 61026049810447) (lf 7527046280379342618640) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033081294923) (lf 8043618185729653817398) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827031) (lf 9076680866765797359628) (lf 1827031) (lf 1827031))) (node (node (lf 97316511015049) (lf 3244363) (lf 8707809066472044118084) (lf 97316511015049)) (node (lf 12685058227) (lf 7822131139562495524888) (lf 12685058227) (lf 12685058227)) (node (lf 113813078204559) (lf 945832893064945676) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 9076743918260092289038) (lf 16846250187) (lf 16846250187))) (node (node (lf 102815008792731) (lf 3539325) (lf 1108016358136594536) (lf 102815008792731)) (node (lf 103916399648939) (lf 6862963501421172195358) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704470319253) (lf 945847192018108454) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 15369412781) (lf 1117002671837872200) (lf 15369412781) (lf 15369412781)) (node (lf 466977) (lf 7822320299542938452008) (lf 466977) (lf 466977)) (node (lf 67626341195851) (lf 1126015363751493665) (lf 67626341195851) (lf 67626341195851)) (node (lf 16846250203) (lf 8707664934791293583398) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 95118293049483) (lf 3522847) (lf 882803390479368242) (lf 95118293049483)) (node (lf 131404458745999) (lf 7379508356586416799760) (lf 131404458745999) (lf 131404458745999)) (node (lf 59929625469003) (lf 8855364999165921312826) (lf 59929625469003) (lf 59929625469003)) (node (lf 1827037) (lf 1098955282677825548) (lf 1827037) (lf 1827037))) (node (node (lf 1220629) (lf 3490133) (lf 8707773038774536716358) (lf 1220629)) (node (lf 101717107957927) (lf 9150548914451132366872) (lf 101717107957927) (lf 101717107957927)) (node (lf 7583965263) (lf 88520216346638) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091597) (lf 9002704743684521541652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 51129237069845) (lf 927848735823216664) (lf 51129237069845) (lf 51129237069845)) (node (lf 7010609527555859234970) (lf 9297942726354516951070) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 65427317907527) (lf 1071950180607967274) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641205941) (lf 7231925402294775332890) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10920724719606218145800) (lf 6346364587667236257808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1614019) (lf 8855247897879028072492) (lf 1614019) (lf 1614019)) (node (lf 138003676356819) (lf 801715507442368520) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067180253) (lf 9002902911963730853926) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 43433863667727) (lf 3391797) (lf 8781560004074392862770) (lf 43433863667727)) (node (lf 7583703081) (lf 7527172381168909221904) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 1990851) (lf 7453232281387094294542) (lf 1990851) (lf 1990851))) (node (node (lf 12282224793) (lf 3309933) (lf 9076861042636729712710) (lf 12282224793)) (node (lf 3825655849) (lf 6346436651858344083484) (lf 3825655849) (lf 3825655849)) (node (lf 14027399313) (lf 1062930883167920148) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090831) (lf 9002776801278559600660) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107373) (lf 7527109338470707314718) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 891820489163980868) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 8781541976481743814682) (lf 16712130775) (lf 16712130775))) (node (node (lf 163831125229611) (lf 7600761199080276983824) (lf 163831125229611) (lf 163831125229611)) (node (lf 1026937276696404162) (lf 8043699245025388494892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6241869901) (lf 6124985642184786214924) (lf 6241869901) (lf 6241869901)) (node (lf 16577847519) (lf 1098969576328986662) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 110511187435657) (lf 3195149) (lf 7748515309948968140842) (lf 110511187435657)) (node (lf 130303739125901) (lf 9150296708473952649232) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 9150503893848021368884) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826911) (lf 7231925394598193938444) (lf 1826911) (lf 1826911))) (node (node (lf 26939175854093) (lf 3227973) (lf 9224480020227832070194) (lf 26939175854093)) (node (lf 1089973376620331187) (lf 7379400274593406222360) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61029271330831) (lf 725157614727577612) (lf 61029271330831) (lf 61029271330831)) (node (lf 8121032777) (lf 882783599270068238) (lf 8121032777) (lf 8121032777))) (node (node (lf 1269787) (lf 3539321) (lf 1126015363751673938) (lf 1269787)) (node (lf 67624059232283) (lf 8043681221830785957916) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327135158293) (lf 1062938033081122842) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507124990128) (lf 9076689878363098628116) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1318945) (lf 954870335466537012) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 8855419026968287068190) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 1062960573539254346) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 7305676356389798494246) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 13624500363) (lf 3490073) (lf 9076743933653255077930) (lf 13624500363)) (node (lf 131403519221931) (lf 8043555114444149587984) (lf 131403519221931) (lf 131403519221931)) (node (lf 120410416455883) (lf 9150512902146787754038) (lf 120410416455883) (lf 120410416455883)) (node (lf 1826975) (lf 8707754992490189996044) (lf 1826975) (lf 1826975))) (node (node (lf 114910844559497) (lf 3391821) (lf 9224317900536851087428) (lf 114910844559497)) (node (lf 134702322573461) (lf 9297870665461944008728) (lf 134702322573461) (lf 134702322573461)) (node (lf 122609439662223) (lf 1107974028415385612) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 1107963581578412046) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776331) (lf 878297594512916496) (lf 9076897092324469669996) (lf 102815008776331)) (node (lf 138001394393259) (lf 7822194193255813709854) (lf 138001394393259) (lf 138001394393259)) (node (lf 134705007206597) (lf 1107976778603741222) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 7231871359099246788634) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15302295720) (lf 954876383787122766) (lf 15302295720) (lf 15302295720)) (node (lf 96718788214909369626001440) (lf 6641611587432091074604) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 1099008059235991585) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 9224173768856100552742) (lf 2072701) (lf 2072701)))) (node (node (node (lf 112710479126669) (lf 3457321) (lf 9224254840246463135794) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 9150395787665754980368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 9150539925943575281722) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1810649) (lf 9076897039547911536652) (lf 1810649) (lf 1810649))) (node (node (lf 46731190542357) (lf 3391835) (lf 9224281872839343685702) (lf 46731190542357)) (node (lf 105015642841255) (lf 6420178592157042720796) (lf 105015642841255) (lf 105015642841255)) (node (lf 5436448785) (lf 725164212334313492) (lf 5436448785) (lf 5436448785)) (node (lf 139104127590573) (lf 7231871355800711905300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85837127663781805736280084) (lf 1116999920173121560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224218816401005428890) (lf 7822230222052832739358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12618104422856315822150) (lf 1125993373518610465) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139104664330421) (lf 801725403047018522) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416524455) (lf 7822104113566684741648) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 138003407855819) (lf 7748515291257270468616) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 909818391173873702) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 87420906365067) (lf 3359031) (lf 8707809056576439468082) (lf 87420906365067)) (node (lf 11879702673) (lf 7600977371862391160848) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 9298276019115222040654) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941733) (lf 8781397854696597929998) (lf 1941733) (lf 1941733))) (node (node (lf 12215107736) (lf 3441009) (lf 945866979402203210) (lf 12215107736)) (node (lf 3825639449) (lf 7379472334386467536924) (lf 3825639449) (lf 3825639449)) (node (lf 50033618231379) (lf 747686059164614682) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 7453286327881157722132) (lf 16040943823) (lf 16040943823))) (node (node (lf 8117414157133615939724) (lf 918841536971112478) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 8855274911780210950174) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 1062957271447273505) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 909811794104107034) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1053944579064430763) (lf 8855139796094808195088) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5839069255) (lf 9298113870836938735660) (lf 5839069255) (lf 5839069255)) (node (lf 8389369941) (lf 7748299120674179547148) (lf 8389369941) (lf 8389369941)) (node (lf 137454927200446) (lf 9003074048749571244070) (lf 137454927200446) (lf 137454927200446))))) (node (node (node (node (lf 109961364504713) (lf 3162383) (lf 7453376411968333201450) (lf 109961364504713)) (node (lf 15906349229) (lf 7379454313390888255504) (lf 15906349229) (lf 15906349229)) (node (lf 119310502125705) (lf 9150512901047276126260) (lf 119310502125705) (lf 119310502125705)) (node (lf 6376054863) (lf 801717706465624076) (lf 6376054863) (lf 6376054863))) (node (node (lf 44531361882121) (lf 3162439) (lf 8781541999571487998020) (lf 44531361882121)) (node (lf 1482805) (lf 8043483061248158040088) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 747686058225090572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500509225) (lf 8781541969884674048014) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3959660571) (lf 3309947) (lf 9076870056433054236754) (lf 3959660571)) (node (lf 67624193450027) (lf 9298077833243826683932) (lf 67624193450027) (lf 67624193450027)) (node (lf 102762974726248130400632852) (lf 1125988427864424474) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 945837292588253204) (lf 16577896691) (lf 16577896691))) (node (node (lf 270353) (lf 954870335600754742) (lf 270353) (lf 270353)) (node (lf 1564847) (lf 9298239963929923944478) (lf 1564847) (lf 1564847)) (node (lf 14564270233) (lf 1126010968322555978) (lf 14564270233) (lf 14564270233)) (node (lf 16980599019) (lf 8781415882289246978086) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 42333143965709) (lf 3440925) (lf 1125993373519118378) (lf 42333143965709)) (node (lf 105015105904807) (lf 6715398548333900709904) (lf 105015105904807) (lf 105015105904807)) (node (lf 8634058124478226456770) (lf 9150666024534118629430) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1056863) (lf 909804097522712588) (lf 1056863) (lf 1056863))) (node (node (lf 7674638256168252850312) (lf 3359055) (lf 1107993268392362052) (lf 7674638256168252850312)) (node (lf 12685058197) (lf 7600842268271616311320) (lf 12685058197) (lf 12685058197)) (node (lf 8191291231262545068174) (lf 747686058359308302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 6125012668180596998164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 837756402579759242) (lf 1135014318145765392) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 138001528610995) (lf 6641611579735509680158) (lf 138001528610995) (lf 138001528610995)) (node (lf 9003002018649834406084) (lf 882798990016725025) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407239156768852) (lf 747682207518474266) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 3154452519) (lf 1080980471888609364) (lf 3154452519) (lf 3154452519)) (node (lf 1564833) (lf 6715425585324827770924) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357895706) (lf 7305604282303086018568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 8781532975879558823974) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 918820095555379338) (lf 3195179) (lf 8707755013380910923826) (lf 918820095555379338)) (node (lf 3288719405) (lf 7379535378184181071888) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 9150566947541339553850) (lf 130306155323595) (lf 130306155323595)) (node (lf 1777825) (lf 8781316789903305113614) (lf 1777825) (lf 1777825))) (node (node (lf 117108525703317) (lf 3408225) (lf 9002956972751445442630) (lf 117108525703317)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027448525) (lf 801729254290505748) (lf 14027448525) (lf 14027448525)) (node (lf 8855504637150434525356) (lf 8707610881700160389140) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 103914386186389) (lf 878300893853155356) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 9297969747952281223198) (lf 4094124061) (lf 4094124061)) (node (lf 14564384967) (lf 909824986230177825) (lf 14564384967) (lf 14564384967)) (node (lf 9150688575524852891828) (lf 9076599809669085937690) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11879653513) (lf 5829873768000938803216) (lf 11879653513) (lf 11879653513)) (node (lf 178126521434181) (lf 8043618180232095678508) (lf 178126521434181) (lf 178126521434181)) (node (lf 9224371956933029675210) (lf 9076689871766028861448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548160517701820) (lf 945847188192903206) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 113810124972175) (lf 3391803) (lf 9224317890641246437426) (lf 113810124972175)) (node (lf 16174686381) (lf 9298086833846011674640) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 88520082333708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909417) (lf 7231925395697705566222) (lf 909417) (lf 909417))) (node (node (lf 14362787998) (lf 3539313) (lf 9224317903835385970762) (lf 14362787998)) (node (lf 12416639157) (lf 7527055294175667142684) (lf 12416639157) (lf 12416639157)) (node (lf 120410953392339) (lf 882790193923629082) (lf 120410953392339) (lf 120410953392339)) (node (lf 1080995317913600174) (lf 8781451901190661357588) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091037) (lf 7600959365160463040542) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 909835981346619425) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 8781596019677272358938) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1417261) (lf 6346391609265000529936) (lf 1417261) (lf 1417261)) (node (lf 113263121064130) (lf 8043618181331607306286) (lf 113263121064130) (lf 113263121064130)) (node (lf 8389369885) (lf 9002704739286475030540) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 9076897053841562697766) (lf 1056881) (lf 1056881)))))) (node (node (node (node (node (lf 22541666230281) (lf 3514795) (lf 7748434245155675324458) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 7379409277394614468624) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832804045) (lf 7748380185467472363532) (lf 14832804045) (lf 14832804045))) (node (node (lf 783713206245908618) (lf 3408193) (lf 1125997771565629490) (lf 783713206245908618)) (node (lf 32439284441139) (lf 9298140877041540218896) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 765700456466169864) (lf 1695823) (lf 1695823)) (node (lf 909383) (lf 8707664921597154050062) (lf 909383) (lf 909383))) (node (node (lf 84628054252200188107194376) (lf 3252619) (lf 1126010965705162826) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 9297969746852769595420) (lf 12416622745) (lf 12416622745)) (node (lf 981902380739748034) (lf 909811792090505242) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 62129722695729) (lf 8707745989688981749780) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613844549646) (lf 1135014320024813612) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309039) (lf 8043708244528061857822) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 108860309045318) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 1098962979259219994) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11476770955) (lf 3457297) (lf 9002902914162754109482) (lf 11476770955)) (node (lf 25841409253391) (lf 6715389541134645952528) (lf 25841409253391) (lf 25841409253391)) (node (lf 972891882211819656) (lf 9150666023434607001652) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827035) (lf 7748515293456293724172) (lf 1827035) (lf 1827035))) (node (node (lf 79724190736521) (lf 3539273) (lf 909834883848290372) (lf 79724190736521)) (node (lf 11363716799950966136852) (lf 6862900447727854010392) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 114912858267791) (lf 882782501436162060) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 8707809036785230168078) (lf 16846282987) (lf 16846282987))) (node (node (lf 50031738740763) (lf 3441021) (lf 1108015258624950376) (lf 50031738740763)) (node (lf 67623924883483) (lf 8043537107742221467678) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510330785941) (lf 891803996489564198) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 1071938082557460500) (lf 16577880275) (lf 16577880275))) (node (node (lf 12148121769) (lf 927851487487967304) (lf 12148121769) (lf 12148121769)) (node (lf 499761) (lf 8043618178033072422952) (lf 499761) (lf 499761)) (node (lf 67626206978075) (lf 1098993765584617505) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163867) (lf 7453286337776762372134) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 86321394720907) (lf 3408159) (lf 7305793456577180106802) (lf 86321394720907)) (node (lf 105015105872015) (lf 8855220860888101011472) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 8855355991966666555450) (lf 1679437) (lf 1679437)) (node (lf 729121) (lf 9002956940865608237068) (lf 729121) (lf 729121))) (node (node (lf 417819) (lf 3277139) (lf 9076897070334237114436) (lf 417819)) (node (lf 65424633258023) (lf 7527172385566955733016) (lf 65424633258023) (lf 65424633258023)) (node (lf 1712209) (lf 909805195020738574) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 7748326146669990330388) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1286173) (lf 878304192119652376) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 8043564129339985739806) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003002018649834291348) (lf 945849385739436065) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028053) (lf 6567806586843004485658) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12215189671) (lf 1135043458626453624) (lf 12215189671) (lf 12215189671)) (node (lf 1515681) (lf 7822230229749414133804) (lf 1515681) (lf 1515681)) (node (lf 121510733373595) (lf 7305712368694143107080) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 891803992664358950) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 25840603766799) (lf 3391789) (lf 7748542335944778924082) (lf 25840603766799)) (node (lf 3288702993) (lf 8855274904083629555728) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629963) (lf 7600977402648716738632) (lf 130306960629963) (lf 130306960629963)) (node (lf 1876163) (lf 6567788565847425204238) (lf 1876163) (lf 1876163))) (node (node (lf 954862087519273109) (lf 3539297) (lf 1098987168515031110) (lf 954862087519273109)) (node (lf 16577388711) (lf 8855148809891132719132) (lf 16577388711) (lf 16577388711)) (node (lf 16174948557) (lf 945837291111456788) (lf 16174948557) (lf 16174948557)) (node (lf 7584211023) (lf 7231889370199221420052) (lf 7584211023) (lf 7584211023))) (node (node (lf 103914386137229) (lf 954870333855924252) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 9150404802561591132190) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 1062947379399721010) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684412239320891446) (lf 7453376403172240179226) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1342104577880981547) (lf 6862891436130552741904) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8412670172896167502018) (lf 8855337969871575646252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224371956382669815962) (lf 1107960283043528712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846282975) (lf 9224317884044176670758) (lf 16846282975) (lf 16846282975))))) (node (node (node (node (lf 1188989885655154697) (lf 3227913) (lf 9076599818465178959914) (lf 1188989885655154697)) (node (lf 11611234445) (lf 7895918111459421437968) (lf 11611234445) (lf 11611234445)) (node (lf 99135164195684672269221896) (lf 8855337974269622157364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14832738461) (lf 6567806579146423091212) (lf 14832738461) (lf 14832738461))) (node (node (lf 927837191354310794) (lf 3522881) (lf 9224434984231558283314) (lf 927837191354310794)) (node (lf 133602945179827) (lf 6346382606463792283672) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197556239) (lf 88519813693448) (lf 61028197556239) (lf 61028197556239)) (node (lf 581671) (lf 9224173755661961019406) (lf 581671) (lf 581671))) (node (node (lf 14563877001) (lf 3449251) (lf 1071972167417921618) (lf 14563877001)) (node (lf 16711622809) (lf 8855274910680699322396) (lf 16711622809) (lf 16711622809)) (node (lf 1744981) (lf 84669374930970) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 7748524305053594992660) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 105014032031887) (lf 981891932828155950) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 8043735266125826129950) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 1126008766681628705) (lf 14564384969) (lf 14564384969)) (node (lf 136905708208312) (lf 9076870025646728658970) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 13624270987) (lf 3408153) (lf 9076707904856236048426) (lf 13624270987)) (node (lf 61026049777679) (lf 7600833256674315042832) (lf 61026049777679) (lf 61026049777679)) (node (lf 181424653697099) (lf 8855274924974350483510) (lf 181424653697099) (lf 181424653697099)) (node (lf 14967038111) (lf 7453376395475658784780) (lf 14967038111) (lf 14967038111))) (node (node (lf 114908697059465) (lf 3260747) (lf 8781596042767016542276) (lf 114908697059465)) (node (lf 103915996995733) (lf 8043492068447412797464) (lf 103915996995733) (lf 103915996995733)) (node (lf 131406606491851) (lf 945844441829752844) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846250155) (lf 9224317870850037137422) (lf 16846250155) (lf 16846250155))) (node (node (lf 120407194837147) (lf 3383707) (lf 1108019656671527016) (lf 120407194837147)) (node (lf 103916399648923) (lf 7379472335485979164702) (lf 103916399648923) (lf 103916399648923)) (node (lf 134704738771141) (lf 91270270484518) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 9076897043945958047764) (lf 16309182643) (lf 16309182643))) (node (node (lf 12081004712) (lf 1135017070347386952) (lf 12081004712) (lf 12081004712)) (node (lf 1056825) (lf 9298077839840896450600) (lf 1056825) (lf 1056825)) (node (lf 67626341195803) (lf 129753177489512) (lf 67626341195803) (lf 67626341195803)) (node (lf 16846250171) (lf 8781451911086266007590) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 112710479093899) (lf 3211559) (lf 8707746006181656166450) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 7527082309176361648144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710733) (lf 9150512904345811009594) (lf 59928551710733) (lf 59928551710733)) (node (lf 1827033) (lf 1107962482066784268) (lf 1827033) (lf 1827033))) (node (node (lf 1946361877) (lf 3359063) (lf 8781560015069509140550) (lf 1946361877)) (node (lf 12416639155) (lf 9150566928849641881624) (lf 12416639155) (lf 12416639155)) (node (lf 5436465169) (lf 1062927584633036814) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091565) (lf 9076491719979493965844) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 33537051025421) (lf 954870333587488792) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 6862999530218191224862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038939215151174) (lf 1098971775351734305) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641074869) (lf 7305712378589747757082) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 89464347826477860678582280) (lf 6420151563962208682000) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630403) (lf 9150395803058917769260) (lf 1630403) (lf 1630403)) (node (lf 122610245066907) (lf 8781451894593591590920) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067180221) (lf 9076689888258703278118) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1215997190170869775) (lf 3424565) (lf 9002920932959310135346) (lf 1215997190170869775)) (node (lf 7583703057) (lf 7600959357463881646096) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 9298140910026889052236) (lf 114912724033677) (lf 114912724033677)) (node (lf 133056612303042) (lf 7748380186566983991310) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 14429708441) (lf 3342701) (lf 9076870049835984470086) (lf 14429708441)) (node (lf 3825655833) (lf 6641602571436743295004) (lf 3825655833) (lf 3825655833)) (node (lf 16174948497) (lf 1071945231933227028) (lf 16174948497) (lf 16174948497)) (node (lf 16175194319) (lf 9076563777573532024852) (lf 16175194319) (lf 16175194319))) (node (node (lf 6936696433977169445004) (lf 878296495940796446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 7600896314765679738910) (lf 12685107357) (lf 12685107357)) (node (lf 14967038151) (lf 909834881834975265) (lf 14967038151) (lf 14967038151)) (node (lf 16712130743) (lf 9076689881661633511450) (lf 16712130743) (lf 16712130743))) (node (node (lf 102816082665643) (lf 7822122127965194256400) (lf 102816082665643) (lf 102816082665643)) (node (lf 1026937276964839618) (lf 9298077842039919706156) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8389369947) (lf 6567707499954620760076) (lf 8389369947) (lf 8389369947)) (node (lf 16577847487) (lf 1107976775717945382) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 110512261177481) (lf 3244301) (lf 882798992432857130) (lf 110512261177481)) (node (lf 11879686285) (lf 9297870661063897497616) (lf 11879686285) (lf 11879686285)) (node (lf 119310502125765) (lf 9298077846437966217268) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376087639) (lf 7305712370893166362636) (lf 6376087639) (lf 6376087639))) (node (node (lf 44531361898509) (lf 3260741) (lf 7748524331441874059332) (lf 44531361898509)) (node (lf 133053122248883) (lf 7526974227183351070744) (lf 133053122248883) (lf 133053122248883)) (node (lf 100949364644900102929465414) (lf 666609719321985036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528037642313) (lf 9002893891570336563214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080612379) (lf 3187075) (lf 8781713144053909782610) (lf 2080612379)) (node (lf 34638576115755) (lf 7600977378459460927516) (lf 34638576115755) (lf 34638576115755)) (node (lf 64327135043605) (lf 1071945232335880218) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 7748542319452104507412) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 270367) (lf 1080971125033140276) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 9150566932148176764958) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 1071967772794011722) (lf 16711885013) (lf 16711885013)) (node (lf 1702428837122097210) (lf 7748398214159633039398) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 7453250302387237781643) (lf 3522841) (lf 1071950177185366058) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 8855211853688846254096) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813212455051) (lf 9298086854736732602422) (lf 113813212455051) (lf 113813212455051)) (node (lf 778333) (lf 8781541968785162420236) (lf 778333) (lf 778333))) (node (node (lf 6493974569610265067656) (lf 3457357) (lf 1062957271447568452) (lf 6493974569610265067656)) (node (lf 12416622741) (lf 6641602569237720039448) (lf 12416622741) (lf 12416622741)) (node (lf 131405532684431) (lf 1125988426924900364) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 1125977980356329486) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 120407194820747) (lf 918841536031588368) (lf 9224480056511715786868) (lf 120407194820747)) (node (lf 138001394393243) (lf 7895981169550786134046) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510330671253) (lf 1125991177113255974) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 7305658335394219212826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15302295724) (lf 1135020368882270286) (lf 15302295724) (lf 15302295724)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 67626072629275) (lf 1126034055449444385) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084845) (lf 7305793449980110340134) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 112711552868493) (lf 3506473) (lf 7453376416366379712562) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 9297969740255699828752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 9298113878533520130106) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1810641) (lf 6124985643284297842702) (lf 1810641) (lf 1810641))) (node (node (lf 46732801155093) (lf 3539291) (lf 945864780378947654) (lf 46732801155093)) (node (lf 12819292339) (lf 6641539521041959993372) (lf 12819292339) (lf 12819292339)) (node (lf 7583965257) (lf 693635715132768276) (lf 7583965257) (lf 7583965257)) (node (lf 139104127393965) (lf 7305658332095684329492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663781805736280076) (lf 1135014318682636312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 8043591150937750011934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441748167) (lf 882803394304573490) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513108) (lf 8707664928194223816730) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11342766217) (lf 7895891089861657165840) (lf 11342766217) (lf 11342766217)) (node (lf 46734412161093) (lf 7379535393577343860780) (lf 46734412161093) (lf 46734412161093)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054703836) (lf 8781559997477323096102) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 96216999387275) (lf 3424567) (lf 8781596032871411892274) (lf 96216999387275)) (node (lf 16174686383) (lf 8043699229632225706000) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 9150666041026793046100) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547845) (lf 9002758783581515202574) (lf 16443547845) (lf 16443547845))) (node (node (lf 14362591384) (lf 3457393) (lf 8707809069770579001418) (lf 14362591384)) (node (lf 8120639541) (lf 7527046286976412385308) (lf 8120639541) (lf 8120639541)) (node (lf 6107603027) (lf 765696601867165722) (lf 6107603027) (lf 6107603027)) (node (lf 16040943791) (lf 7748434233061047418900) (lf 16040943791) (lf 16040943791))) (node (node (lf 8117414157133615890572) (lf 954870333990141982) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091061) (lf 9150422816960100646942) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 1062957275004371012) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 9076707896060143026202) (lf 16577650871) (lf 16577650871))) (node (node (lf 1053937981860438154) (lf 9150287701274697891856) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1468220762757857351) (lf 8855419034664868462636) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6241820701) (lf 8707529812508821061644) (lf 6241820701) (lf 6241820701)) (node (lf 135255903944894) (lf 9076861025044543668262) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 109962438246537) (lf 3211535) (lf 7748524317148222898218) (lf 109962438246537)) (node (lf 15906218125) (lf 7822176171160722800656) (lf 15906218125) (lf 15906218125)) (node (lf 972891882211819716) (lf 9298086853637220974644) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 6376054815) (lf 8707664920497642422284) (lf 6376054815) (lf 6376054815))) (node (node (lf 82209907356971112272592904) (lf 3211591) (lf 9002902928456405270596) (lf 82209907356971112272592904)) (node (lf 11363464596172608782356) (lf 9297861658262689251352) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912858300615) (lf 765700456734605324) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960235) (lf 9002902898769591320590) (lf 16040960235) (lf 16040960235))) (node (node (lf 6107144219) (lf 3342715) (lf 9076897078030818508882) (lf 6107144219)) (node (lf 67624193450011) (lf 9298113862040845713436) (lf 67624193450011) (lf 67624193450011)) (node (lf 102762974726248130400518164) (lf 765703198936973345) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846332147) (lf 8707809040083765051412) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319071) (lf 1135014320695902262) (lf 1319071) (lf 1319071)) (node (lf 1564831) (lf 9298275992726942973982) (lf 1564831) (lf 1564831)) (node (lf 16711884953) (lf 115455700910113) (lf 16711884953) (lf 16711884953)) (node (lf 16980599003) (lf 9076563787469136674854) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 42334217707533) (lf 3473693) (lf 9076861027243566923818) (lf 42334217707533)) (node (lf 96218744414351) (lf 7379481334988652527632) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043708269824413548682) (lf 9298276005921082507318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 778273) (lf 8707773006888699510796) (lf 778273) (lf 778273))) (node (node (lf 7674638256168252833928) (lf 3440975) (lf 1126007667170279492) (lf 7674638256168252833928)) (node (lf 16443220149) (lf 9297969744653746339864) (lf 16443220149) (lf 16443220149)) (node (lf 8781587041621250719886) (lf 801729253887852558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1639378441600868428) (lf 6272586620770541846548) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 981871590655615114) (lf 878287699444989976) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015911211163) (lf 6862972508620426952734) (lf 105015911211163) (lf 105015911211163)) (node (lf 8117540287063797563540) (lf 882798996258062378) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675405039931916340) (lf 8707610884998695272474) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1324087980348211239) (lf 1117009268907638868) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548473) (lf 6862999537914772619308) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 693629116385280008) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 9002893904764476096550) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 918828891648401546) (lf 3244331) (lf 8781541989675883348018) (lf 918828891648401546)) (node (lf 3288719401) (lf 7527109330774125920272) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 9298140900131284402234) (lf 114912724082829) (lf 114912724082829)) (node (lf 1712289) (lf 9002677718788222386190) (lf 1712289) (lf 1712289))) (node (node (lf 117110136316053) (lf 3440993) (lf 9076743949046417866822) (lf 117110136316053)) (node (lf 16577388723) (lf 7600770212876601507868) (lf 16577388723) (lf 16577388723)) (node (lf 14027448521) (lf 882786895388745748) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007368015970476) (lf 8781397857995132813332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 121506572230805) (lf 878301993364799516) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107771) (lf 7527091324072197799966) (lf 8389107771) (lf 8389107771)) (node (lf 16577667287) (lf 909824992068845618) (lf 16577667287) (lf 16577667287)) (node (lf 9298262528114529304756) (lf 9224173762259030786074) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12416524425) (lf 6346382602065745772560) (lf 12416524425) (lf 12416524425)) (node (lf 178126521466949) (lf 8855274919476792344620) (lf 178126521466949) (lf 178126521466949)) (node (lf 8191345281055680184474) (lf 7748542312855034740744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139544861982818492) (lf 8707809049979369701414) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 113811198713999) (lf 3506491) (lf 1062947375842918450) (lf 113811198713999)) (node (lf 11879653521) (lf 9150539902853831098384) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 88521021857818) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974953) (lf 7305712371992677990414) (lf 974953) (lf 974953))) (node (node (lf 1253401) (lf 3178869) (lf 1062960569982451786) (lf 1253401)) (node (lf 12416639145) (lf 7600842270470639566876) (lf 12416639145) (lf 12416639145)) (node (lf 133605092925651) (lf 882794047985975322) (lf 133605092925651) (lf 133605092925651)) (node (lf 1974385) (lf 9002812830075578630164) (lf 1974385) (lf 1974385))) (node (node (lf 52231030431771) (lf 1135014319756378152) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298010295745849426076) (lf 8043681222930297585694) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973401625) (lf 909835987185123398) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393785) (lf 9002956948562189631514) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 59926672416811) (lf 6420178585559972954128) (lf 59926672416811) (lf 59926672416811)) (node (lf 117661167575234) (lf 8855274920576303972398) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832853205) (lf 6272640659568023879692) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 9224480013630762303526) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p33821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a5b3cb6700d2296a484c8f11211246e478891a923f062407e486590ca1e64441891ea563062404752af890e10ca956cbd915e600f4514516d880a0f6a53ad16d03d529065208a7500da2822522d2ab142201b452252ab80d201ac5a34a6f968229ba937c19901aa0be40834837820e10449378836a5531d0c3a8866ea54f09ec05d52a58c4e1fda951c62d0ae94a8608880e8884b13bc14180bc8847108c32d8424a3a313748e8529f89ca1804330470d8ffa1c3294ec4ed01754a6e3aa92998c121f6a0bbc1a102ed07be0f791e2a52f09ec11052958e521432949c3690f854a46422882ca51f19cc1f5528d8c9a1944240528b8b1e18ac944c4df0cc14a1e1eb84d108b148fe325923f030d48ee0cc835d02420552426c1830b7648ec42652318dae48c2942c57f02054a0e0ce803d0bf60562940c19906ca00ec0ac527f87860f042748055017d49f63fc85f50e761f1293dc72107a614b4285482785f6162c3258827020549e6014843ea4ef0ac407543ed87d20fb43398480a4eb08fc0fd527381020722938c46500520172937c891114d49b606a85f7245d49ae47d882991ca20a2934c26f09b60282082c19b020946062f691809147135c34b8587114545ae33c916aa48717f492192610f89499e2b480f6a4cb0f3c20c83eaa4c717f41b487c502aa4986495884191ca210292fc71d0cdd497633b866ea4a319dc928513f879e1c8489f48099012213292dc6710db5496619381eaa4af106400e52538332494a92ac58303320bec06a9253820e20ec0aa52518ce21212927c67b07d9493639b82f7054d491e46f924690ab073441988f910a948be0cd922ea497032c28e4889876a04144448831921e20c2924c8890769219e43389251045491e2fc864a919b066c08380a510f320c44878824900f201c46642cb922a0b2c404887890eb24bc43a519fa33e055a41ac8e5106949160178002a4870da40ac52178e6e485a920c64b01422014470523f908a236a91ec64b104f20c448788de900b2014413523b9012235a422c92f108948e609b8002a427484c465523780f2000a91ac3cd246148ce0268002a46319cc1f7522f820e20ec0ac49039232240a916c1d7244d48ae16d829690df21bc151521f879a487a914c2c1244f19e40da52258c961e1440188dea43f14ec90f482b901220aa911c2a710da20ba41dc83b124a20ba47bc80511ed1b8e02480028dbf1b8c33186de91471e1420989110ec323e4451475b8ec219943ad5221804e000a42cc80910b1487e33b83eea43b013c001521b8052000a90cc051000522761ee88931139485e1b187c492472494491521591b22262437c86f2427243c4935211901220da907c02d000548360eb81c6a41700c400152098e5a0d2414d52078cca0a6a902c02b0289480e1a4813ca403062409f515588964552405c917101547fe2b48400a3fb00ac00151fb8c6219828fcc605026605d28fbc391026a064a8fac5f10c2e47c28f9c57d0ff60bc41c38765076a1e0c401888888030f3c20051f1a33e0562098c131000547be012805ea3db068430291dea3d706841b791e9871a0f2a8f3cc010bbd479638f866ea3c709c411051e1804a000a8efc6250cc147762ca8540a3b70f3426f862523a6473433084350b2a0fba8ecc4eb0e35329665283caa3af194c1e551d587c2181c23e51d38bfe18041f751d1886a12f2443c8870769473626f91cd0cc1300628385090e56178a5bec43509012d065be806b00d22d025becb7d00ce30028e7c3cd07d9473620b84bca3970f3c00151c98e520a628e3c66d00054716012805aa38715f48cf490d9012239a401c8031219467e325883b124a23720a9d19f02a547064928866853f0e0414f51bf8342183c02c81749193249446448e3900e238c32548b991ca22e214fc35b05d60a1c1da91bf053d21b6492886ca37f21b44928886a37b195421451bb867a1cb416a8294a3731a8437051b7867a0b54396829aa36b2ad439b8ab2a3671a8436e51b1854e20f48d7c90f10dd46b6392866ea3571abc33751a986e609e41e551a78cea19ec23d51a589ca468e1f08428a3431a84337519f90820ed4403888ca33b33641e5519b9a420f2a8ccc38d0699465e15b81d5036945ee1e6917aa32b0ac40715193885e454c0f5519185aa0f2a8c7c72d0cdd46363038546903f207c48c88aaa317236448e51898d5619ba8c3c3d10d6211128c2c6af230921ee497887aa30b0d1c0fd51838d4e19ba8c0c42d08a90fee1e783faa2ff249441d517d8ffa1c341da88f711f2222a360c7f90ffa1b028bdc52b0a1545e632588d3125e236a8bbc027041e016a8bac6790cdd45ce394866e919f24bc467517191e622f649788bca2df216c474c91711d145b68a984308fff216c3ff88e90d8945ae16081b6a2d3089c0f6516782120392400c80110c9459643283db1002226a8b1c43322c3454c0f6515f9232207a8aec56901f9456e395866e915b241c45648c39126230a463c8f1118d204e48b8812a2b3029c8abc023011545562189149a2920f6a8a9c86322a32364458514f88924536218914b87be45264548893922e224a8a3c149008945160118002a28711241ef489f9232227a42fc90710bd45063358669227f15a4286484f9232213a89ec51707bd44ee26b826d0d361c3289cc3f9083d) (ReplayFast.packedGroup 6 0x218c90a915107b64b6c21753438e56142a9a0c5c10b9a198299fc68b0cfe3f1a99ec7df076e1fda99dc68d0cfe3faa99cc3211f554cde346867f1f754cd633b83eaa6671a34998c67f1fb94cbe7dc82271d254cb6395850c89ef13dc1ef532b8152016a994c16102794c9e09f81a102c61982986c0cb26194c9606480cb1e9d4c8e0658e16a6430f6c021931f9036226a98ec40107fe4c6e243840322914c6640081e8a62f0bec4475315882a0ff2989c22d03d14c4634586851f954c3e42583b490ff212c43f530d818a37ba985c0cb1c014c260648f34a60f032c7d1530581963e92981c44907b64b7c44a5301844e07a277ec0c51df94bfe1fe840324e94bf633f86c09b7b10346de52fb83ae06ba39fc77d0e7d4ba60d1819f01ed48b691681d7057e07140e3839507951b0636092e8a5e300ac976c189010d4b9e19882988f770cdc3dd52e38e3e1a9c3d987e90f960f2a96cc2b903aa489a969c67b036d1b0697a868b0d823614065905b25ce482493782cd05aa0ab41e552c589d202f23ddc34307951b06360820101961eec0648f55018a1cb416d92c51d911eee1e7924d0f754b4615e81b692131e6c33749058cca06da442c61106fa05da360d2f50d820b140e481c7044609240ea81e910c6206406480cb110a3d5468883cb06624b5a442c1c703ae0724125920925d91eee65892f11c391b0696c83cf0d4e032c36080c91eaa1cb416d866f038e06ac14b46c1a5920f3c97a86a7022a4b4497192df112a241436083fd0806476437e89090446092c0f4886310b6206447486c50e6a0f64969867b083219bc39692ec8d831e4c243842f232622a4459831111d2200496b86c10d861b140f48d6304c61eec1c1832910f61d9c3bf8884a5c7113c97152f9862207aa97ac23925df074c0e252d9a5de152420084b709664bd496c52f78cf611d623a83eea5eb08041e7924d19624bc4979c0cb1c394bc6353872d241249bc16682d50cde0ab40d583cb04720712977c549080212dc25992ef25b3032406592d8a5df1524200848725de454497852ef8a92100425b848710c607a411181c9038a075c97788a925e313e421952ef85b6204c06592eda5c63734742844f25d7024c0215285a50a0ff2486c42f121a1b0a974c0cb21024b3c0648f84a5cf03247b552e59032218a971d24d259e3872970c24b03894b7e42f88ad11ce07a421786c30446243296ec37b0fbd4b6e201848707f91f2638f87c90f65242637e822303d21d9c4848860a5b33d548db82db032603f296bc72d05b60a6a96ac4492293452421752d3a59e4132968d083259f0b6c90452cd804a4b2e1e68002a4bb0f3438f925ca5931a9c1e79262a58f0db411052c585620a5a957c0c91e6d4a4e33d83eea50f080422786c4a50b121c217526f8e5a0d2414c526d818a3b6a90bc67f01963eac39680c51db60ac414c8349242d498e38f9174a4ab00940ad8142a49b0f3c8f05243889e10ba918c6fd0dfe1b0a90bc0c91e7947d62d192aea3e31cb414c51a982b603aa600c8f711bd20de2c48836909b065c426492f833247c20a9c19902a524960cc91f487db0f341f648278336209a48cc1992485245e1e98c0091471fec451490f8b0a49b2483c5f724a924060cc926291ff161493748f9879a48c21b1c363249923c60cd928491cb17cc94348d98ff24a4a452c7fb242d224618291a88f0b1fec3c247838ff61e0a0abc19902ad05560cc815482b306640ac409f833a027a3c0c7fb0f011efe3fc87be814b067405240a1833a0282384c7fd0e111c3e3fe870e820f066c08341038336040a3e0c7f90f811f163fc87c48f7b1fe43de47c38ff21f0a385c7fd0e152206448888090872244421488391ca2292425c8e51095206e441881a9023220c408481991b22062460c8f9118122de47c88b691a3243c46848cb921e232a450c90f114121de487887691ab249446a48b5924a22d243ec92510f9234e49788d291d723c448048e7920e23aa40bc907102d203648c880c91c3245c47f464b91ce192a46fc8e10c95237646f864a91b72374325488d91b6192a1dac88d0769222e44583b4a5870f348a24181832e06020c1c197030506160cb8184814706740514187832e061a8e8c62523a14a9e0d292a6a53b069494e529587a64a52947c3cd251d49e61e8927883df0db40f7527d86c649f2934c19d24d148ee2f8923aa3a70f348e951f9834247e28fbc19f23ed475627291d4817f069405f40b9834a02e205bc1a5016d02f60d280bc82e706840b943eb879a0faa05dc1a5017505c60d0817082df06840b74175834205d2220c3d108810fa61e683e887df0f341f7450987a61422283c3d30a0d14161e98504a2771ff489d43e7879a0f9a1ffc3cf07fd0ff61e783fc8a170f4c285443d87a210f2222c3d10889044e0d18112887f0f4421f444387a2110a0c9c19f03254af601392bc884b069421251bf86f246fa8c3c035230d214e4878852921b1bfc24386fc911f0ed4325890d111d221644283b4a5830ed4448888ea57f062404452b1896e1002262c023014e017a25fc02b256109662628651097d094e12983bb04b149d622483daa31700b493a450d87a61432458d18b11614af6352821503f14aee11f81c8a57303d43ba80f6a56f062490252b5812601ca959c72905be0a6a44cc8d91132)) (q (ReplayFast.packedGroup 6 0x17ac74d809704de1864600870c83ff3e1c224809b242e358c0ff840b10c6454421885a326a9102e34583d30d4e1cac33786b5085607a40f681fd0622102c9738299240e0aa41ca86fb0ece4bd41e586c119611d9e8ff933e8d83196432f81a1034a1b02205c40b1c663874190934d1bf5102e9d193690892102c45493488817224c20546c188f6018a205c6fb25fd07fe7c384490d4e07fc48681fd0d8107fe04d921707a61a9c395866f1ac607b418881ff053206ac0e2933f0ece47fa0ffcd6303da07a40ff868b01364d4c9d18e331c3a0c5c20553539ac607b4345935326b64da682d83211ed54d6e6b181ed03d207fc205535386360c5c7aa4f878136485c34590991ac63e1c100844f03d24ce6431915126913e1e04d92171f764bd46b98e2927464ce41248f87209a4b9c1e582cd83aa0b340e353398136485c7dd83d30d4e1cac33781c503521b026b1c67f1ac547d60618ed69ac71a346b151bb84f2088289ec44926a53e1e0638f629ac7088c6b181fd04021b0604d83d30d4e1cac337868b0d824cfc6c28e3325ea07140ea93a303563dac06391bb20b51b061e986a70e5619bc90b81e30d8206ac0e28e0927463cf47c382b101823b6a360c6a70e560f4c35a842b035e1b0425b84a5227a0a641a492e7052e0cf400182ff006e1d9c97a81d7017a47ac1e580630cb211ea3b3c767266d44f635a86a70d8212943958f8703ae15a428483ff0b2a10a27c3ce091f564e8c0638f3c8d831bf436083fc8ecf11246978487094a10bc9b488a90a1e1d9a6b1c09b07a61a9c395866f0d16485c111939f1ac64cfc84c90e7038a11240d592df121a22540f583df0622143c28b82991e22416c07583210006142c0998f6a9ac71a9c04d921704464e7c1e9872b0cde358c0d581c5266e3fb422492df112a3e1c158913d1db53e1e35382230136485c1e9872b0cde358c0d581c5266e112448681eb1f0e4e726b1c09b242e088c3538d6303d6243422784491f7635cc71492f5038a07549d18f63018e41348ddd1bb25ce0f2a486c85b11d2218c8a8890c9ac7026c1e986a70e5619bc111831107060a647c3939d038a075c0d491ff096e12943778d6304b6098413180bd146d3e1e111838300ca08946b1c09b07a610ac0f1840b007215a4001932d0bb200da205c09b0816071499c93a31c11102e04d9217273e1cac1e98f87269a4ce49d092f5039207540eb8321058a37348268d651ac647fc2b4840b26b647d29a6c5d926994e867b193a108924d229d1c3d323c14e8679e8f631a1e344497a81c903aa075c162840b1b7d3e1e8418e4d064247847c3539f8d4e0f4c931539d9ce24ce49b7c3d323f9485e1e986a70e5619ec337409ba42e026c942536b86e609c41e552d79e1e030c82c422b889e4dba04dc09b242e08ac345867f26d6435c85583cf08924b6c0f481ed04020c447208003004a3de419092d6a2e308040f4409b8cf6026c0fe8201036645c40db52659a1a0f2a8b8c3050cf60f3435392170cfe4dac3378da125ea1fa439683cb273e41ca04dc67b079a1a9c90b822b03d2218c42d881922a223a4345867f26d619bc86b8da125ea1cb493290731bc24e740ea87e907964e7c2279371086210bc36184cf0126026c30c849d22e21c329cfc67b1c82086c0db82bd01863c729ced2f50cf606cc0da81c5038e0dcc12482fd07951d5638f87550f65485e3469216a5ef19ec97b828107d64e6e273871aa73315d407b5397819603147795395818a3bc29c9c44f08923852770c5111dc1380e22784491c054bf61ca829aa5cf1cb415692e6a42f1ad497e9216a723030c781538f8b2615d29c6c0cb1cfd4e2e08480e8a713122c7525179a2f216ea9c3c48b085d4e16084801ca707101c6df53818196416a9bfc0cb1d094df60638f60a6f713841fe5379860a07829bbc2b3052d4bde33d91d9050209f40d946c185024762115c6b50d1619fc11592f70d82435a97bc22b24eb1a3499f4d9f818a3b5a481c2b703690ae615c92268eff22a43b3c893228508ae33f82230d6a08ac9b581c503a61b048878ea50d4e12dc3b3422b8cfe088c35a822504564bdc9b581c50392074c0ea81d7058a1b0488790ab1b42367c6f086a725921124888840b085e121c3b3c3fd23b21bf2205c4490cfe22ac4548903112623a493a91430806102c1ff85490fd21d9c1e587350efe0d648be86bea6eb145c8a153738196031476953718402010a97bc67b00ca0f3c33f86b526d607140e981d503ae4bf48878da11bc21a9c9b3866f0e3602f439686fd20e6121c25987e907964bdc9b8842f1152204c0638f7923c24dbc72053719b4219ec2158447089e0fac72091cd0436182c03152f7890e3684032842b2526493c22391cd085e4bdc4548e4110264dbe10092eaa6db0ba407a536b8cfe1a3490b8fdca6334c644595339a6723cf29b4c72b0a1614242ab9340a6cf129498a53658d164d8e33f90e4a6c31ecc1cc92a4a6bf0ddc3ef535d86061e329adc487094a0fe421984290b46165428252858cfe443a932d2650832111c94252d7a5ae41ca9acc0c31be94d5e0638f78a6ab48549aa53538862168c9a953558e564d4e28593518a1e0f7a9a7c529239d47d61fd91f52659213630d884ca69b15a4996534b8bb2142a9a4c42f090e47fa9a3c56907fd4d16293850aa5b7) (ReplayFast.packedGroup 6 0x19ec0da54cfa99e534618081c6a99f006c94e93ce9b0f361c3ef54cd88520ffaa65c39f0c6a064aa64c6030fb9531e27180bea37b13948de8484a98b4bec17e920ca98708f41e554c1841e07dc0fc941b294152fe13a807f017552f631387b10fe552ee2cd8597249d51ee1ce947aa973223446985b8a96f0e4c3f954b58c4619842c7858d249d52ce945862b249e163433052898cf64a4c22183eb0b2a18942ff9288a9631ac4a419187295f0ff420094738c4651caa56c44b07b552ae2d88fb4a95318bc8c854a1841e4f44a4994a1036d529e01881f8a94b4ea43e054a186d65282a51c6ab03ed528613983caa93f183c0bb549d8c1605daa4dc1b7060a06caa4cc1df0365206e40d88eea92f077c0da5495881a0f6aa49c20f27a20c140db401181260042a48c4eb0e31523e0eb9486a91b092c0e4548ba0b6101c82654898c0e1982a12c2bd2849521e0d98373036952162b980faa90700d4220548186d606da241c4dd098111fe241865708fd51fe0098112a49318c43fa489b9022226a405c80b103921de43b9248a8fb101c1ed547b8c624cfaa3cc30b01e951b60ed81c2a31751b48c5547786f60f2aa3ac7b1285951ce2c7929e8ed7123c219430386064cf43c8876b278551c6300847ca8d70714a3581faa8df118420b8660a8db0714a35c1f7071a51a617f9462a8cf07eca3181f6a8cb18cc12c84c109be03cc1ff53dd8d624f72a31c27906da0f2aa30c2ff079551760d281a328b94fa60cf81a327d1517e0cf81a1068a04f2a2ec1d70035516e0d2819f28b146560d081a32329516611f8086a8af0d3c09e54558e5e1422a29c3770d9a4a6c94954518db61b741bb860d0fb5513ea2684e10e3212ec12c82830c66021aa26c4e10de609dc38c544b89ce1c62a24c2410391511e3158660902b010c008880d10295116224842ea8870acc14a54418e5a0a5aa1fc023014e131402e837902e550f601786ad08854d763b8935ca85f1ae4a17543b8b221e3aa1cc56b0e4e1422a1bc30d0f2150d61c082eb110d50ce2fe892322fe47043e18157064e0812a18c2f70e6e1e02a17c2690e1550b631683990eee1fca9a4c463269150ae1bd86d70fb92bd62cf830f022527a64f4803d008228aa4f4caf5007e27a2a14c58f0b3a03eaa13c86d12460a8c19287c0a84b059c071483b9076040aa11c62f23ed4b96100937125ca07a2a10c59f0f21507e3a283770cde1a9c3ee53438baa4d0aa0ec47707d5506e01381f7071e07e21abc06100ba09ec05e435586aa0edc1ab5419a7f6055aa0bc035276950569f98b989627046c58954138d5219baa08c3d12435503e397850ca3571c948d54c4596362e0c08c8c44a81b176409f540b97b22bdc08c8b30a8132b4c59c81211659501e27e85dea80b01a40339318a807029c00e54018d5e0d2c0fc53ed8d6e1ae45e14c21a7da30829ffc15727fb49a49fdc805107d4fe617d858b0f061c3447b8910a7ef1cbc14c52bf80564afa9d0c6af27414fd62b982e8a7e7317c08c8b24a7e300c40a253ef8cce47829f6c6b9178d4fae47488a8a7d30b6c07a53e7804e472a9f2c80311b94f8e012815b00c14f8647386c2a7bf00cc2eb8442a7bb00d40fc53db806a07ea9ecc66724894f5e014846508814f5600488cca7a700cc9da519d818a46729e8c20f03654f3e0eb8020a79b055c9e5c839279321140c153c7864607b28b0d161085d4f160eb81b298d31a6463453c38ce219ba9e0c69f0cdd4c6698c842ea77f1cbc14d53bd83e2000a9ddc6a527554ee62eb93b78ad214329dac3d10005219643281eca767246c43053b18a2213ea9d7c3cf241d4eb63528215004e07da9d5c6750cdd4ea649188daa74f19c43ac53a5a6aa10029d0c031069607ea9cfc57308014e762b983fea6d307141745365868a07ea9b0c3cf26b710dc001535581e602329a9c68f23354d360eb81c4a69704ec00153498d46110299fc6fb0fed4cf6181878ea67709d48f080baa673067446f88dd100a20c405183ab020d02e605d80b904fe0082981c17102ea0dd407452ff8c160dbc0ba52df8bfe178a90bd245032507fe39681fea40f0de411051918736064a7c3c0190616044a6f2c5950b1a0fea6d8c72b2695360e33380029ac722b42174c01831e091c047490d81ea1d9e2c981128d830d7c3e08923110d08ae342809a83ff0ac414c409b8cfe07fc11590b9089236c404d86b50ec64cec9b28767121a4204360822325b607b2360c1c503920754360490da6ca112499c81eb0402243472547679b621cac1e983111b0619bc600908125ce0a6414d91b705521b043b38d630795360e188872b0cc619e46c18f85064242049038299236e4d849af8d878c9a1fda6c1c72b0bb21ecc285932d0c5a182499e422b81360f4c395867b0cde07fc6d8936504560f4c2b491ff2282000c1ff808523b5358e13881b28ecf0714360c1d30d8108ae0ff8db101364cec9b281c5039207540eb81d31bca1b048408d6310c620643b3936f27463ac41158e4a9ac70f4c395867b0cde2434725820103d630061908f850bb24502486d3a30ecf031c7c246c1a5ce46420ffc67f03fd0f6634b83d88817176499641ff8d1a3e1c22486a71ac61a2c0ff820103d24c0c96f92db10c6216c4868895267e360c6c3881922a223a41ef824b26e210bc21886c30b02))) (q (q (ReplayFast.packedGroup 6 0x52e0a78129029505ee3f0865d0ca60f0c32c85750e561ecc0bd850a862b197c1e486ef0e2d053e0a5819f0342053c08f8ad882fb244c3c2417ba5521f7a0a7c1250297169c32f83c90e92068c2d38ac3062a31742c582fb164a068458681a514ca067c5b9819504de136c0bd817d06c20d940a5814f18122f744668007034e2e9a0bdc1a315860694532819f16e605ec1c5838910f22ff46168005000e53cc5d3417d82fa136c137888f076a05340bfc835020505f6137817f02fa0ed4414883512290c5659285a703462b0c18a82ef27e52c962d3865f07921ff43a4c71b18b50c562d395790e922c940d18ac303422c340d28a65033e2dcc18a865d078e06541da8887106a248cabb8ba7000e23fc6288b970f2155de2d395790e922c9418a9576aaf3067c5b9838927e72c3c61647498342169c586819f16e60f0c32c836106d230243a493f2aaef068c56181a1161a067c5b9865d032a0ed44438835124650dc5cb8c510b0a035408145af906a20a42c485ae972f1ccc3a393f30bfa1f02592c1a514ca09bcab78c5a964719741e38b138eda1e3a588c19f07022c3c5b147498e921f7a587c65d078e1dbc3c74b0b8ca60f1c1de87f305d21cb43d948fd8d5e1eca3dcc65f07921bc438b45af8012136408381490149169e08e819f0342048e0918ae4874b0a6c3bb9294862b194c0cf83bd03461e4c3f983150ede1db407c43158cb20f0c3c987dd033e068418a83a5024e04843ca8aea874b1e4c32983bd0fe61d8c3fa81a503422c441d285a71646046c4f384db099e2c3c3778b0a8b4f23f42c582fb0cb20f0c3c987dd16261fe42d785a7034a06540d0865f0792238c489871b0f021ee44478b250236279c1378b0e964b06940cf8a0504de2dd21d2c65907861e4c3ee8b1311fa194c1de87f50dca1fcc3b18b2507492c460cf81a116ee046c5884b13833e06845894b25834a0684591811b0716279c57d84db0de22c3a591c1a5033e281426d84cf16ea1bbc5b748fd833e06840d18a9302362a9a1d2c3a307420e942d785a7033e06540d0865f0792162c471891311f61c6c3c087b70e162dd408d8b0e862b1e4c32983bd0fea1b943f987630cb20f0c3ee81a5033e065432f83c903461c6c591831516e6299462f8ac318ba316c3fc836905f6162c13784db11fa20ac90892c102f62456934814902050c560d2819f032a0c5418f957102322e5c5cc8a11122a2e52591c1a5032a06840d18b0d164a2c8c4f98a9d16420c5418f89158ff20bec2c5826f09b64b0447ec91511fa1e043db870aaaeb2c8c08c8b96aae704642fe8b98aae3067c0d081a3155e046454e53e58ff60bec2c593e50f0555be32f83c90e354c3e177930f030d2c4e5898b78aadb194c32f802d006a1302ab5cd091936113c68a556985ba1ca414d5567a9de19823e4c6010f9155961978298aac70cb414c50e58d121a3c34190e4a99b5544a664adb833206740cb89dd002a2b6aab0c30701be557e2cc8112aabb1aac37e555b8c0a05d2aacc57b0c3a192aa41c6b12905555e02c949e8e9f0c243a78790aaab09ec05f452f8a5e14d4330555385ce5232aa8c3ff09be10029e1c71d2785227644e83f6aa9f110c26e8444aa9b1a8438f87c70f65552e3008480aa9308042278a74a8a7087c33a950f08ee1b74a2986e0aa8f19ec29583eeaa8b10641ff5461868a00c41588293053219a4332936503f206d41388395041a5182aa1c50f01d5550631a87f2aa7f180492784e5296954f615987230ebd54ee14c82fd053551a61c681b728d2489aa9cc417239d54de29185590a0d54d63548444a49f0f3492742d9867a0b6414d5349a6921894221487f870a0cac43f81849b6734d43418db2aa67197c32c847b2a5d54c61288086aa5f06940d0805caa5b1a246c553f5878e067c1de81a301ea4fd407b4d2f8d021a3c697552b8566489a9d8c1a503460072461c51111864ec2a94c19f03460b9c07a5527834a067c0445525834a067c2568088aa47340c2038c84aa430f1c1e183c9077a4d4e9a98d42a4cf067c0d19266a7974f2c0aa551f86d21f02a8ec28d01e9546e41d8158aa3306fc16280f48f5f1ebc3fa55178d1e32a2a8ac1a3033e03d2646c40d080a3232a5fc4e3297d544e18282fd038d5446332866906e60ddc370550f843e06daa03c5ff0c46501aa86c23f048e0d32a85c02b03124adca84c13d2a0f18140bb55058036008427692a6a643112c9905503878a0efc17e9501836a06bc33a8220a9ff008400d858f09da1982a7ec26f09b61c32a7dc3cf07a21bbc27084ba90f30bec2c5810510f2028aa7cc3cd079e53de32f865d083d53d62c78574a9e70bfc13981c103c153c639794f305360e440c9856529e153ce397839701e6064ca78c6290a1953be2ca858d07fd53b63268657098153ae10e8219079553a610b821b0795230e46183dca9cf129c25a94b30cc2105c1ff529b86ee4a6aa72c3cf08c61a8c1f5929327561b6436e8417082a18243a1821d0cc21f6c25487a30879538e01784ad088152ce1e783f929660fac303924ea9c3100437e86a728594deea48937b0e31537e8ec937b0e3553761fe84010b1e10a2a6dc277289a52441fe48f991f21d6aa6cc6a9096211023c4c5910f11535e17081c8a9ab4bd405b54cf83ae4f149a692f5036a0924a67936aa9a7) (ReplayFast.packedGroup 6 0x2fbc5d781a90cdd1d4e1b2819f034205040a58d150f6e45d468c432b8296067c0d08141063a1ac41b28915078619640d1832b12ea1d4c5608ac912961e744e9cd1d0d5e23f493187de92eb06940d081a313d6033c4e9432b8296067c0d08141063a06943588915029e0cac3a989eb14be29dc2f8835d070a186c9e5432b8d62067c0d0814102960c7448a81e3029e068c5608ac9152e0e142f8879d06ba0554195887b10711e761e1865903461e4c3ca87dd15951d4e0e581a50346001c00d8c848d63068432f8659063a12040d2917686cb067c0d0814102960c7448a8d091a2a0f1c0d283c30cbe19641e483bd0d621c9438e87270fba347468c92650f6e16c41b28c6e8d63067c0d0814102960f1c1e183c9077a1ac43a7c72d0e561d3a358c653077a1fca1b2d17709010c7656186b127b6461c0cf81a10282052c25582410633340c3478cf4829f0c641b2814f0f3a19641e187df07a2498a0a7c14f033e06840a0814b1a2a1d240cf81a10282052c0a78319063a33e43a98915834a06848bb956a8ea7067c0d0814102960c643f08d1b029e0d9418e8cf90f3a1d4c01381fb04821a3467a47538f3a19641e187df033e197c240897524c50c7668a8d09063a1ae637285a78fc2026c68d43658b4e0d941ae8319029e067c0d081410296345432981a5077a1d4c68b87f70e4a1ecc35686af1a1233e435c89150d6e25ec65d8ae50046549c243887926312b960cf83c30cbe19641e4848104422cc24bdc48f045a4c6248ac653034a067c1e1865f07922e6450b8b3b0be2088401c93ff00ca123c2608b8c8d730d740d2819f07920ef435c81e504022e6450b8b4d0be24ffc03282548ea70c640cf81a10282052c35387b30e5a1cac1de83c3078e0f243a7d265019633ea1b2c319033e06840a0814b0cba0f1c3a787e10d4e346c3a987b30e3e1e3468c836516ed1d4e3a983190e9e1a9c3f0819f034a28140a785a7029606840a0865d078e0f0c32c87df1a221e3c5bb869716d625ec64d803d122a2db24bdc65d034a068432f802924e21114255841e922b197c32c803924ba12123a9c3190e9e067c0d08141029634541e186591a121d4c3ef897b122a2db24bdc6a70892497467f49158d4e197c32c925d08f51d4e0a5819f0342050468483190e9e1a9c3f0814f034a281426d85a716e617c40d18aa71a2a31fc32e83c7032a0f0c32f865907920ef45bc87b306d21adc395871f16da49943c684810b522ddc01c858b233d1d3e0cf814f034205040a5831d8e92345218cc653077a1fd40cf81a10282052c68e8d1506321edc68c8653077a1d3c3a98973063a2cfa3a9c653033e0ef43ca8979168e0c763f986f706391d3e0cf81a10282052c68e8d1506321edc68c8653034a0ef43a9879512f2284411287f30e9e2e1a3a9c19f034205040a58d1d1a2a0c643db8d190ca606941de8973140a08945b787f30e9f1bd418ec71d22e90c660cf81a10282052c68e865907861f740a785a718fe194c1e383c9077a2e645bc85f106ba1fd43f986e50ea61d3c1c1838106320c745a68b6919f633e437d8777252a461c3dcd2650b6234223a7c19f034a285c26d826f03462ad432e819522fa0ed4420815501aa034c5c88b5d0e9e1a445cf47538346067c55a82ef05f62da45878b9e844b088c0d2819f090e1d4a0a7c3c90cbe067c32c83c3029e1f740a581a10282347438d8b75172a1e545ce414f833e06840a0814b044a053c3dc8b890df623320a7c225033e053c5a183151691053e11285a70296067c0d08141078619640d18ac30d4e2454ab78ab112f62e740a787de922b1a9c3f0819f0342050463f865d078e06940ca83c303461ed42fe83690f661cb438f878d1a322b943778b6f1556282c5c5838304c20bec39b83b5122a2d4a572c3690bfa0f1c0d2819f032a0f0c0d18ab116ea284c5cd838304c20bec39b83b516b2245642089149587052c0cf81a10282233668b867d1a2108962d3814b033e06840a082250cbe0f2438d819f173a1e744668d108ea702343a948cd8cb20f0c0cf8b9d0fbe25ec0d18ab1034219f468b814f829e4aa45ac80e701a63352112c4870296067c0d081410ca6197c32c83c9077a1ed411287171a2e1fdc5ca87250f661ab4684842d091e2e1465d84810046549a112c7b5090e1e4c0a5819f0342050432e83c7034a1f843538d1b0f661cb438f8cfb0f1a089465d808d0f72092c67a8b0b058e2d92112c19f034205040a58d190b4e31fc0d288cd044a28145ba806b0f722cfa466c1a5033e28445ca87b9255508961b485fd078e067c0ca83c30346186411288cd099e2b943dc8aa31696162c39b88db15862cf2572c3690bfa0f1c0cf81950786068c5588b9b0b161cdc46d8b59158745fc48ac2c3019a0552466c1a5033e27fc3dc8a12844b0da41e381a5033e06541e181a3070601ac50a89cb05f61cdc50082c3019a48ec41c884110f60ed4112832a8b4f067c0d0865f0792169c38d8ae690f3088c04345a7833e06840a0814b1a2a169c3a4cd170e0234422d3c1a1033e052c0a085a70e922baa3a9c06b19751d2632c83c30fba1a9c3ef81a1033e25640d18a8d029e4aa456b8ae101ce035c66a45a7833e06845728ad90282052c32e83c70f6a1e5468e87e10d4e1ecc68d871f0f1a346457483658efa34420a7c753283d)) (q (ReplayFast.packedGroup 6 0xf1c1e1865907920ef43f084ab1a36340c0bd926315061f7c2a587b30e564992189c10103ce025c0288043033e06840a0814b1a2a33e46848431116620040f48313063b169c68b4313844606940cf897b010e32ea080c097008600e404a819f034205040a58cf9029e04040d281a113ce1e4c68a81eb10b623a418983690d890c4e0d281a113ce17c40d189d10c36197432c81571072234c2dd84f3019633ec8ca8cd501a603545258a6305661502080c14f0c36025c01c8095029606840d281a3070a0c4c08089c88627053c30d879303ce025c0288039012a052c0cf81a1028206941898d090d5a49c42228cff062a0c742f8835d02ae16f44698838863b0e1430d8793034a06844fa831d0b7a235c4048182863b34540d281a1078619642f785eb13f21b144f787df11da1d1c90a89f707b23442189c04307860f2404a814b033e06840a08cf9078e069432f8659077a10ac23d831906260c742f785eb0b4a27e44f792650a521f7a189c1a503420f0c32c831306be0d6c67d89f913c60acc3ef431d8632053c30d814f070a02540a5819f034205040218cf91a2a31fc32981a5032a197c1e483bd063a211421087171a2e27d44bd87030e0a4c3c44689e50fee15fc3bb89f08843067c0d081410296345402186b919f10c760a58183029d0c660a783850c36025c01c814b0201079e04b8039012a052c0d0814f034a28a451a89df070a186c080c5f101330d749e64097812a052c0cf81a10282010c67c8d15034a0f0c32f86590792326c1108201012e1204ab58a2c812f067c0d081410296025402183c90786088468a8cf9193608040d28a29146a025c3c989df06ba17c40a7861b070a068c4e683c708561ab42de88d71102210c1948155050a033406980d5144a28c43aa82c2812f06941e186590fba34743ca8a3a812b052c0cf81a1028234540d281a3012a026468481e70052040464d8c8508a2025c67f41e7888e0ef4221843f0d5a1aa49244101805200bc64d8093197502662238d15089233fc33d83eb01323444080867f1a35040632e865f084e03462b992e8812b067c0d08141029634540218cf9029e069432f8659034602540fe82011936018c02d8023005232ec68491a700ce01a40d9842f1156213c0688d1101ea19fc1738d1a81a3072c0cf81a32a3233d204cc1a50346025ea2e9257063102560a5819f034205040218cf9029e345432f8659012a025c6848481280a00e465d802319f2501465d81a5033e026421888b3100221e40f4409999f20344a02861b01321b0a068c8ed11de4544400842f044a07a204cd269104221140c04097812a067c0d08141029634540218cf9029e31fc0d2819507860f242158101044200e4028927119fe025c64280d10c36079c65d8067013207a4431885b242a23a41ef83db09ee1b142fa85812971079e2158065063a5494681947d112a217c47381e70d8a1b0c10192691056235a068c14b033e06840a08097190a34540d2804307920f0c080822124e233fc04a8051007233e40a7865d0cbe034465d95251a06548c210947d162a225447386c50d8617f49ff835d188103460d081a300ce07a4431921507be0f6c287800901ca2a740688cd4812f067c0d081410296345402183c907860404110809500a200e467c814f077a0014a2e8cf50ea632ec12780672602216c47486c50d8609bc26d80a5012e2c045fe835f0bfa506204bc19f034205040a58d15008633e41e483c302020884a2e8cf5012a01443a98cbb2602216c47486c5000a00e40a780970e9d1d4e0d081a524e2197432f81a32a4a107ca01474f99ea33e40d083c9077a32ec127806722d22bec42d85f111d21b14361836904de136c0ab832ba7f60292080c3d1012a067c0d081410296053c195810106ca32ec034935b17b51ac60048bd686570cac1b2c02f27690cae1e88cbb00d24d6c5f84101829e186c1c2842b033e06840a0814b1a2a010c67c81011976061442388d504060c743ff81e8863b00bc0d2819f10f1080e2f787950b7904060a5819f034205040218cf9029e345403381e910b623a436280978f2a025c3568d1c812f067c0d081411a3a0f1c1e183c9077a1ed43a787b2812b052c0cf81a10282010c67c814f18fe06541e183c90346080c64d822115ee2ae45f68bd90be2186c1c2835d063a34241958793287a16f465d88d711aa025404b88432582236c080815486570f0c32c87dd1a3a1e545f7431da80a0614423917f019e0552101ccf92a5e008c0148cbb280a3422021c0430d62067c0d0814102960c7448a81a5078619640fe806319360cac01d8b1b1612080c3c987950fba2c72101c14f0d62067c0d0814102960c7448a81a503fa018c64d832b00762c6c30d8b091a2a080c0f18d1d10fe1abc03481f903ea2c5c37d956c8657067c0d0814102961ac40d2831d122a297c53b832b034a0f0c32c87930f2a1f7453c432b833e06840a0814b063a245435881a5126e0d941e1865913a5010e1b2819f034205040a58d15063a342448a814f034a45dc64d832b1a3a23f43da86c511da20648a8842f0086121c0d2819f00d232ec01680888657067c0d0814102961ac418e89151a12194c1e383c307920ef43c987f50d560cac1e989b30b624992195c19f034205040a5831d122a0d94358832b0cb20f0c3c987dd0ea6) (q (ReplayFast.packedGroup 6 0x195c32d84df07d60fa433b854082f7136c050926b02f511ae2f3864d0bc9113611c81c888430b9c0e443a18e520b7c14b435d8b0e1a5c3c1431f8c061f6a18dc271049d0bbe2cb8790844b066c17a8886840b087c0d941e784c61c320a8c6e90e19053e13983950382093a0a6c7b10c4e1fd2094c3c30cb21e843ee412585f61e0a021c14f008604a4021814f023e053c021819f0342049456c4123a47a041208bc58b05f62222021c1a100862c340a7819f0245010e0a780430d6a067c08b957102320544112814d07420c7c58881e70b160814210957311b2249c4188105029e045c08c819f034a2844ab88151044a05341c18b47070211ac5b14205829e045cab8811902a208940a68b1103ce162c0cf81a107062d1c1c08b6306360694508835d00861ad432981950cbe0bbc22684db040a502436b86d5170600f42fd849511f620a445c88e30142115c246806508562e1c37d84c0892b06940cf8a1109b625e432983c9077a1c3c0bd86990dca2c9c3fa87f7038246ac128420589b600ec102886910520294235c005000e53cc59342ef833e25e40d28a110ca606841de86cd0d961bc43678b8300c61fd43fb803d2356327a112c1a5033e053c08b81191422010c0d087fd0ff211345cc86cd0d9e2e0c031803d18f905460d2819f029e045c08c8a110086194c0d083bd04ce09841379409168e113436386cf0de21fd43fb87250f6505360cf814f022e0464ab8814d0afe162c5c98b2303cd05360cf814f022e0464ab8814d05de0bec5b18b0f03cd05360d2819f029e045c08c8a1106ba55c432e81950342197c4458887076a22dc47b88350b5e2dfc2358151044a223c2fd814d0bee31140838b8f000a468a112c14f022e04640cf81a51422010c35a865f07920894385844d0e321bbc37892ab170d089631b8065033e053c08b811912f2069450880430d6a194c32f83bd0dca12545c384c108561a8c3fa87f70e4a1ecc1128b83007a115a0a8c195022e0d74443846b258224b444588f7100a06940cf814f0232284402186b50ca606841de8151014218dc01d803d2812311436b86d1084211343e1817b0f261b943fa446b834a067c0a78117023228441ae80430d6a068426a84db188a113436686d10842502401d943282a3222c447880502a2028208bc14f033e045c5b9444d833e06845908119172910fe34f93c283cf053c0f38c5c8843053c0cf81a128290f6608c8b0483cf067c0d09574829f067c0d08141029e0f640cf81a10282079a1ecc7e11199089635086d31211079e68d867f1a21053e0cf81a10282053c67c822507b209040f3431d8e4e15ac2864313834a067c5c38a7b00ce300a112c19f034205040a78cf900861a9410881f4829f067c0d081410626053c18e8653077a08943f9431d834a067c0008979131e24ec0438420844b0f640cf81a10282053c68e8313087e067c0d08141034a0c7467d832316e61e645328067123a089465d9151189612c42198d08863b0c74021443f833e06840a080430d3e2ff41918cfb0e524eaa0a7c3d9033e06840a08d1d0ca60ef43f9819f034205040a780430d3e4eac0cf81a3257110860338cba87b3194c1de87f4874b12c4a9a431d8e520c6634f93aa8627088c0cf81a1028234740f180430ca60f241de81a30fea1fcc37b8313049e55a467d832310ca053c95c93aa8627194c1de87f5033e06840a0824b03cf33d43418d10829706940cf814a82f709bc385414f878e0f0c1e483bd07a20f4c3dc414b80020222080c58b262d02661e886a32755025e351802908d6110a04ac0c319a9010e0d081a5012e02640fe806303ce197c0d08097034a02640fe819f0282052c68a804319f2016c0148d090046194c0808319034202640fe8097034a067c0a0814b008633e402d80291a12018c223842f1156457c0118cbb012a29840f280728203067c0d081410296025c04c81fd034a34540218cf900b6008c65d80291a12123c18e4099812e00e404a814f033e06840a0814b1a2a069408084472a5e00a4684844d013227cc532817b06ba0e141d2815714f620e431093c881330404223804307860f240a5819f0342050468a80972a5e00a4684844919fe4a4c33d8001012a33e432983c7034a19641de842d01321e4c2d887dd24ca14a43fa87f31a320c4c3db866f0dea29f204cc14b033e06840a080970202111ca9780291a1210b468a844d007202540a781a51a3a0e944f6809914c10e96021814b033e06840a081011a2a025c223952f005234240118cf90ca6197c18cc6b9098102661c2861b0131040604a81a1034a040452f8a77063227aa080c10103cf0c540bd814b033e06840a08d1d0cb20f0c3ee8095008633e468a8653077a1fd43f9831303cd0c5632f865907a20f3423d4313834a1ca438e8cfb1a320c8c3db8a6a83cf02540a5819f034205040218cf91a2a19740d286590346079c68c87b713f229ac4ed832319f646541d28cd50a82035454041e7878e0f0c32f865907920ef433c866f0d52342423d85b124ca14a43ab8b230a0905ee0a5819f0342050468e865907861f7404a804319f234540d28a65150e0c8c3db8cfb1a321c8c33c82b328862c3c3ac410183ce025c0288101062602540d2819f034205040a58d150d5a111418a8a850e921ab404a81a51276052c0cf81a10282) (ReplayFast.packedGroup 6 0x1e660178798a3731f1c8dc51878d5a461a5fec6ad17f950760da81b703aa53a2a0cc5b1089229d2a0ac6a924bd500e344868d21dd500635186a90e2d4ffe86786891f854feea5f801e90cf219c10353f384fe02f2221c6a308852dce25b92b1291a092c5b983fd0b1e2c9421453f1844e3aa29f2c39f0fed4f863e9875aa7b71f1c3af53cda692465c1e553c98d5a498a9e1c44b1c154dde2ef80428b8f292c1614443893e12a433084670b8e110a9b2c6890cfa3b6a531c3bd0cb20f0c1a88a629fb716cc7ed535d8d0a3eba9adc67d1fb93e3e7c786890d0a3d0a7c7cf8f0d1a3d029aac7b50f2d4d2610692d0a6235174988491d84821aac48e533f890e4e7a993c20f036d4c7e3969182a62f1a3488945a58b4a1d628c7c6ad231d4c46a47934d03ae4f140e381b504e20e54a8983caa61f1394a6e52e9aa264daa971c6af24c54b1635594c0a5770e4c3fb52ab896e092ca70948ca52b0afc0db5289861250ea222c6ad08892b0e3548ac2a4e3112498e515b8d5a456a916d3c5269a09c4916526b8ae64ac2932c7fb022d492633285730ef12cfe1688b3ea47b02c41e55217a2de1b0a23cc47108f11dfe3bf9444a357145c77451a3896a129c33040978bb6025a8cfc56d231712cc20051878bb6110a8c0d1810d121a0c88051819faa19f47eb4f6d9ed619f47b6500ba01619f4804517788a2052468c83de9037206c0225175a2ea1a0c33e8f40a2eb3e143448f3c9d373a6c341867d1f5d3a6e84086891f552e6e74d867d1d3911a65cd83de888b11142e885c508d12dce95884b7049652349709355002e0ff2222c44516e6110a20ec55b083a0ffa8a3d0370d123e62560c395049d1e663cc8ac0a23319f43418fca9f0f156c1ff4ac1a9c612b45604f27832e238a24dc88d117a126a791c68f0d023fb2789c6811fd13bb641881069d2b19d474a4eb98cf2440a74ac679224939e633a90fe9ceb08040f54d1d8cf240ca68dc6791e45346698f80449a2b19ec7834d118cf6413267fc201228d327e1119170990b183c0b84c7f86f207e263ec01b253a0082622c513188931be28985111e59317613e871a98a319d433d90b6989719ec74a4c458a223bb2620c241084130b60f081ae98132ebc97d82bd0795300e3438681221d2ff62ed844497db1a3c3438fea97b71a3c3408fba97b319ec85d4bd7814e016a5d7c1df056e06ba5d3c6811f5508fe11f918b25752e7e28b9118868f0d1c0fc4b9d8c9a195c25d4b9ba7c222525ccc27507952e5e788867d1e252e5634386811e4d2e4e2c6853e97231994ab14b8f80b6017c3078172971b082c0fc447988f2198256ccb8b0d1a2b625c5ce710cfe39e25c4c15b01c911a601484690cc2127c2204b878cae181c1ab4b8594ca39ba5c1c6650cc60ce414d839503f52dfe196837303f12dce254846896df016c962806096db06840d2805a94970dd41b98a4b07820dd41b980bd00b52dae2c68546950f1edc3cb4a7994f22a1c7354b63872a4daa5abc68f1d3105a623c816900c12d3e32d847b06ad292e03084e900b511a622f846893eb27d45254b03871a2d2a1ecc66516c5049e581812715ae04845ab4127824e0f62581cb031812046c5a74b6586de05ca5b1c55729de14225a9c4452a9e511a5a6c2d128f2071a5a5c38f03912d260128142968f193432785469687195c32d8546967f076c0e34b3d8cca142a59dc6650a112c562848b150a192c9e59386850cfe3ac2593ceb50cfa3ae2592c4a50e225382591c1a30342038a590ce850cfe3a3258dc2e7038d2c5e13a80bc962b17fc2a34b118c061f5a587cb0f1d4219fc74d4b0f8d161a0475a4b0d8d0e1a2c75c4b0b9d0a19f47444b098b6610c2582c4210df64e7a580c2dd052d2bee57d8e750cfa39c257dc6890d063ac257bc53d0b32038a572c5ff0c0e110a56cc6831d692b2e2ac850895931a2c73c4ac389561104560d4af08892ae62ff8660950f1a0c74d4545868a0a622a1c5450caa150a542c6831d492a0e3db86c494fb1a047594a798d1e1a047384a778b62453a535c4ab273d29960658e6688d311a43304a638bc2010a525ce5b0a2e3aaa4fcc59307f527d628885131cbd27ce105823503ed04060cd810093e319eca73435f86be509a08bc19b022d27ae33d94e493cf0f4490b49e5804a4c9a41bc19b106d179e33a85e693c7066c9f249df899655624e9c9d329a9276e1e6953e93a75174a6749b38cf251a24c7c67b296525e61ad943492eb0f34a5a493b871e528249bc41528dd2476a3581c892334a24220491580864b8a413c7fb104d24261b48918892b137424a417b84de05ea0a8c26302a1240617f950291df118c9a448d98d4e46b246bc7f912012336264918091570c3417741258b160492445c5fd2a3d222633c953c910319dc29d91ce90ff00b4a2d4879805a5162432c34527e11ffe01893648f730e7499f47a18d1a4c42102c675040905361c9814c8f3b0de4aab4799805e54923aac63129f51d4e33a950e8e9f0e7caa047498062517a385c59b286d1c1618794208e070f34a5d46d78b224d7236ac67328391b4e01894008da30e4ca5e46cf8c1a50aa363c59d1f0d1ae633d83ea8bd71c8c9bb45e7842206da2f2c40d07b916be0e381c903aa074ca6145a789c602ea2d2c37b0c121f72282c3cf0cdd13dea898296892b))))) (q (q (q (ReplayFast.packedGroup 6 0x14546bc4aad8a22144c6784905833206740cb8a0d15c202ec1e0816e8a9719e42a58199032e24145568b8d12b2000c0cc819715c22b7456d83d7033a27741e08035004e00b455a8d6f194602ec1b98377089e13bc36f8d74971b2ab41ba837d0ebe1d6c38e8acf8b3e4cf2566d1c70ebd2ad60cc819d032e27740099226956719ac5c64aad832a0c044ec8aa587320f2a54fc027041e07ca4ecc20913af07740d949058a9606640ce8197120a009c001895900aa24ca482d4170332065c23f86a5027613a423e860f0c1a256490792a7297a1b6a09dc199033a065c49989dd0006183c09d454b879a19dc8e783ef08062b6c3078003009e04ee0188170809b01346a389050a9604ec391804d1a8e066c0cb80c50192336c67b82b501c60a6409689410261275639182b3297104461bc83cb04f2044236bc279240d152e6a7804d1a8e06542a5850f0a2a144466d8d3d021203a407283cd05fa0dd46a586d71aa20b941e5867b03ba006c13d81b28daf04240cd819d032e1d8c3c5877d156627640798003159a011c8fc84f5159d152e0268d470276152c36b80c50562336a482c109153d152e0268199033a065c2a5810901da043c4ee89051419152e09d82df1aa201346a3819b033206740cb801d1392272c4ea859501e6182c29e89d724ae152c6a046d78276013436b4a9f818a336a482c60b0a811b5e16b82cf05be06640ca8197063e0f2c97386d7120a0424076801315c2534c2a14905833606640cb874f15191b5e8f58379120904ee026813b1a8d0c7e13d827f035d0abe096836f233104ee0658d38822309ec00d404d822234e4157831f0276044469c83d3021203a407185270a5a353c0018a9f0dae0e5c5528175228a011c026819300362ebc0ee91d6954b0f041bc8c0925de347a36bc0e301d2066c0ce8197139603dc02386d72a3e0df45564a9f87a6066c0cb813102560a24553431f8276044469c83d30336065c0618cdb018e33dc08480e3154a04ac001413b822234e409d82af8186336a09dc3d3033606640cb813b02120abc0708a8d000603cc09a813708162a4c54e8d5525361e5454f42af827604246d880e51aaa0dd40728db102b6057c1e9819b032e000c098812b23f22a9c557927b0f2a1f6c55a413b822234e40638cf6822304ec18f811105560abc8da810923d20384aad9502a3d3066c0cc8195033a065c54689c9072e53c405683caa36b0f4c0cd8199032e4514a7891b502122a328dac3d3033606740cb80db13962b5e0238002822304ec9c5813b063e46d49fb838d0332065c2968d4f15ae503c36b8aad06e24d2c0cd8197022203748f48aa4822306640ca819d032e038c4ee811124792b5e9fb94e315ae148c0cd8195033a065c1b780dd06a6272c059934095af06640cb8ad6a9c7065c0cc93f726974bfc56bd1e915ad46d69fb872f07a603cca788509228a4bfc08480e2863f04ec39783d3063e4fdcab2926f269649eca079503268a353c36b87db01e62ab60cc8197155a037456b8aeb0e6e2ba2556c19b032e46d4552431f82761cbc1e9819b032e0abc15a8d4f29c6176418f92392a7a038406d8509155a2ad436b8735156554f60cd8199032e2a3406f942d0a11538e146940f2a060384079814082770f4c66d813b051a030467b91e12a7a503ca719502aa7b0b5c16f85cf0bb21fcaa92c37502ed538e079814106ea527209dccdb0276030467b413ba7ee0f4c0cd8199032e000c098813502762a34078940ea5df1a0c6a551e9853a538c1d082db1aa21a3468f518585fa47a25c8c69f0e2651425b1c23725dd0d1e17e834716c646125bfc663004e2dfc5c855238492535a90bd21703d1547e07180e90c1605d2a8cc7230531543ea7193f7036a06dc16782d728c509162ff86270cc108d61228234a8cb5194319919103913f6eab384c29e8b3d147f38f3b0b6e3f4a7a2cf450b6a16c479c4f459fb63d12a81c72f0a152d4e5728b52a9f7180421a85e2a9cf19d436d54e58ad60b7c07e4c7f806231fc09e4fbf9dc23ee47df85151da93b86a728ee11db1539628b85131fc5533e10682ad299e07e2a5dc1d32975538e3978296a9ab0ab4a6a4905920a0a62a6ac32d0525533e3348298a987183c0ba54c181b605caa5ec283017552ee11881c4a97326cc14c54b5872a09dc1e554b38aba044c07a52998dba1b641bd929896a716345a954a18bfe16343118660a8df51bc8e754898d023e62a3cc44b08610e461a78391027d51be1f794730a1551ae31584c0a8d3473c1f5858d2911226644c88eca8bf04f43148142a8b7057c072545981963e42a23c227045a3f828d5c511235551161389444a07319e481c543782b62dba604d45d1811110e0198442a45b19e491652c5837250da8adc3d122b5463e1e8918e972f009c9624b95972a2e5a4edc9db252524263fc8908a8071a3ca0151198d0244625f6c68117d92e360138b8c868f1abc1a34151899a05424f9c02713e523be35188eea30f00cc8c34bfd80662ff266cc1a30342039466c5445828a0e6c12b49f98b3a27e2a21c15b027950f61e79144a55700a45614235846a0f2a5b9d2ab25c22dcc14094de90ff1c7c35086710a0908fe43f802d047d479633891e4a86f1a0c8a35435842245aaa19c67d1f3950ae2558400a84f009ca605421805a07e2a0fc4ad0801) (ReplayFast.packedGroup 6 0x2c48f583cb072a47844b981e512e124560128ad690df080c0ce819700a624cc8f04203833a065c4378203155e24544b780a7010e27f4111827106f22b324b7c02d03c6080c557891515ba065c0b7837912dd2b760cb80db12de2ac41bc805300264a5c33a81b4955f080c437819b032e07f45578ab506ea036ca60816f0c1e1312558c19d032e2ac2557c915040606740cb8ab103fa2aae00981ae922b080c0cb819b1569080e437802d033606540ce81970046080c48a89cb015a01dc55181e5154e0dbc8c2813a922b080c0fe886f004624540098109155e05ba4bbcb7103ca2d1248ac86f004606740cb89151412183c0848170922b065c0ce886f040600b4011891506de28140f289ff010a282c017810901e205c4507860b0c0a283456e8a1109ea10b46c84915875a0ea40ce819702de05d406680db01ba183c3088a01141a282450b86bd0e7649f449391af054d080e4378023005a066c0ce8197122a272c4fe8379237e080c504491590de008c01681e3032a02b448a837912022a9248ac86f00f202bc056802f0046066c0cb8aa1060200548f589150c1e05c423e80dd07d924560cb8b2d165e2ccc0cd8aa110de00bc011802d166224541908327021203c40b78b3707f60dd41f98d5923e2363a4a8c67b0365245664c8d070896113c67e928f1a2521be4a8810910dd0136274804d078202ea437c951122a21bc0168aab008e02c44bb830123d6065c56b81e512e6000a56bc19712dd25de48a8aab0162011c4a88acd06ea25da4b7c96f000525de48a8aab12a2011c0588977159b0c040ca819707960e54566497792a224545558055008e00541be816d12ed2b364b8800292ef25dc2cc8d8300060fac1e9853e92ef065c1f48acd15d62ab44bb8002959b360c5664aab82de05c41e08657017524564378951060200b40f1819d032e27f45558b8d01e205bc0b88a0f076e0f041b7837d06ea182c3028a05142e28045068add1422079439d84f50f2a27fc6d68da7122a0952555c19d032e2aac504804f156324cc0014aab833a065c4378951060200b40f18ab1140a0e341b7834d23d60a345c680f116ca2aac30589ff15ae06ba5c6c10912a12b5e0ce8197141a111c00c81d9140e0fa41eb8cc1044e3492558c86f12a200b40848197033a078c4fe81e513fe053c18080f115562abe1ba81ae9557065c0ce8a0f088e27f40ca94b502e6284c30586050c221aec506850714222aa636f84f51b4521be4a8802d033a065c0fe8379237e2aa44998a092466080e0f18643075a0ea40ce819702de556c0ba80cd01b6037450886111402283450b873b040628141c68353069a1e4c142886f0f81080e39d86470c860eb41d4863f033a1e543e08921124e234c8d788cb0546147c19083d719324c841014951833606740cb89cb12a22aa61bc80531146195c0ba4951833a065c0cd89cb005a078c0ca8aa112a22a9c0f28aa3072a09d412794c507960dd497d4951832e066c0ce89cb128200b40f1838d06de0d341468ad70275228e02992a68a970794551413b981205ba026c055298500b60cd819d032e013409d854b006a00c4013802d114625444e58aa909c6169c05c83c102ea193425e83f901ed2aa60cb819b033a272c5708ab115562abc05c865709d205d4554837906fa2a8436f86bb199e364c24583fd1b112abe0cb819b033a272c5708ab1002e4a74a8283c11542556c0ba8aaf0c1e184455486df085a1aec6c94951809a152c01680312995228e026854b005a00c409d819b0332065ca658a8c8a9706640cd813b0a9624fc001454b9146328c5c68397027601340ca89510a960dbc0b781752a3e19348c280ad032525465c688a301e6328c1cb813b0336029c02a8193000618a431983d107a6252c4a88953129a10b427c8d909147328c5c6813b009a0654096854b00a607e433580028a970e5c451827500f64a7400180210cd60bfc2a54ca38276066c0ce8c859262000a63fc01b05fe0442604d2ff01d12ebe308813102e92e360cd813b032e2ad64a08002890313a402a860f09011f7e30887de914707ec0f9866304f60de41e582fd292d04ee02681090275152e0fd81f904ea0de41e5413b81da0c040cc81970276152c00988a312b22b6c568920f000600c40138ae115ce1a6c55a4ae189de52f255acceb0182343a482cce101823402451c60b1146009c0588053000647ac33581f8914705c40bb803106de000c3358c7e8a9706640ce819712662774001860b0062009c0b8413b833206740cb854b027628345708977002a24140018035006200b456e88a2920b065c09d8977244104ee2a5813b004e4b2c5758aac827724142a58ab500622bac55691cf07de005409d4aeb87a6000a55ac9050a962ad455683d3241e06740cb819915ba277457583d301e2141ca0b862723cd2bae00980f128aa0c0432b80bb28720eec13a936895bb03c40b886050a0d2ad68e783ef0806321456d49058a9603c40ce81970cca199c90785091b0600d401880271146100c00a8adb141a05bc0b8837506de0df43028a01140a23f450b8a110e761e546db48a3833206740cb88a30cae05c44ee8ae109d20fa455648a3875a06640cb8005120a2ab41ea83e907da1c1409d860f0c1a52f456d8ae915d62b9c39a88a2955b2ab46b88ce70a2e369a556caad19be)) (q (ReplayFast.packedGroup 6 0x7822f6c1d5038d16f6a6981b703a651da2a5c7030f1d127619881c907360f2a1fac44b229903e62cc80f88753534ca3181b68663071c13981c8863f164c2cc8508855f1ca458042a38b1e44e2101c27f017d07962c686090cc1074601280290bc5073e1cb80fa837b0ddc3ed41958ef21fca09dc2eb050e0a8a09ac53f266a1502098c4dd08fa11fc30686da815f0cc48f84081810243842db8f68810316cc2d88f70809710b42f688db11aa16f2016c04b01da04c40408199033a065c4ee8959005a02b603b8002805b06640408197009606744ee801315a204c405780ad15b62564032802d0c92191c1d883ad0c7e001456a81bd15ce074445f813b039e065409a41cf92b2019420888a710b2073c114849d026904ee180813b03ca1c645718adf0dca0fcc24e41d1832e06640408005009604c456d819d13ba004c56886490c8e0eb440188a104062b7c0e887630ede2ba434e8782840706640cb8959033a48dc4ee41e592b21a740f241d1832a104434e8acf15d106f60cc819715aa25640ce89dd0c92191c1d883ad0d3607440e782290e1a000c03c81bd15bd074634d895910a623d40a88135a46e2b7a098c04b010200b432483b1033206740cb8005026204d44ee8adb00262b845688ae70d36080c56f85a7297e09ec56a8ad303a2214c47a913b0e1e08b41008c9283a30ec41d681d084071a6c0ce8197033227740f186490c8e0e640de815122762b54372827504a906f647d8883082206561f981948263012c0768131009602040cc819d032e27744ac8adb002602cc0588ad1037a1a6c34e8ae703cb2ba438c871b0b3e1bb418141bd833202040cb804b033a27740098ad101622b6c0f2802d03c6001410181b9158206f456a42038332065c56886490c8e0ec41d681cf10ae220c1fa8410826304c40f2c199032e020402580ed032b03c4571413b8d3a2ba43b8943a82631524098804b010206640cb813515b62b7c1f9804b0102065c0cc895902124784482413581da012a098c04b01020fec20180ed15b504ae33a81b28097020409581990336065c54680f315360e5c0ce89c9127e000c0258a8f04f6012405d85a7253a19442748a9907f62a540c98a9707e600cc09b8d7d085a2a72025c19b0332020449f8197151a00b40958003033a27240f1813109da012c05d83c104ea2a440f28a93026a4664146831e809706640cd819d010227240988017127e065c546802d0256000c1cb81e301624784025802903262a5c3148633153a2a642168cc71a0e04ec548824f05b6031c6ae413b8446089c0e28d288263066c0cc8081127e065c546802d025603cc54d8003033a27240f18a95004209fc0a78a9103ca2a4c8fb86510c5218cc05d8a9d15320fec025802907e62a5c2168d7c825706640cd8081033a27240cb8a8d127e044603a800281030ea41018131072e00b40f1819b032a020417e8375079604ac088827b015a152c0c9864d02e904461d4813106ea066c0ce802d03c604ac1cb819505fa0f2c4a18111114504ae14682ae81030ea4098802d03360674437813b06de04ac040812b02760dbc3ce412b82760dbc1e0886f0752080c0988397005a078c0cd819d122a053c09549158752080c63e40819262228c04080028f3b21bc1d48131005a066c03d8075122904ae45180bb0ca2064c0958914827704c44a0886f0752080c1cb802d0336065409d89330796152e095854b0f3a09d44a1c273003525061d4820302620f141df82ff18fa0624499d51f02dd04ee096813a922b152c3cec79d0005228e4e789cd03ca2742437c3a9040604c41cb802d03c606544808110875303b40984203826203b40cd819d0406029c0118c84840704c41cb81950406014c02380b100aa0ea41e5816106fa064c6c186290c6649e4001819b0cd6252c4a9894312ae253437086bd085a364a1d4c02d03c604c410180b10752011c02983970336152c001879d05a2093a3cec94303ca25122a5c94700050ea615782cf23d5080e0988397005a078c0cd8195033a31fc00d89cd029e273c0f289d1025a532a098c19b0752065c0988203004a2ad2098c19b032e0ea401681e3120206744e58131154209ec0ca8379154904c60cb819b07522504101802d03c621bc0988aa70f3a152a437c1fd005a078c480819d032e066c1d489cb1282080c0ca81af06ea190c55181e502622a9a3cec14f026648121d4c1090751190e1ca8b9887530ea4009886f005a078c321831f035e06d433a92068c87190c1d48015002621bc0788301040600b40f183752a4a527ca8386570c160fa428381950f3a4a5c45194eb071a542a3cec197166a06cc33c8aac8c870ea400a801310de03c4101802d032e07f432183752a4a527ca8386570c160fa428381b30cce19e48fe8131155a4cec4bb464383fa2aac1d4c86f01e20c04101802d033a065c1d489ff0c860de41ba8197033a24cc0f191fd029e06ba099c13300051ade27a85ba8c870e540cb819d141e06540bb949f2a0e52d41e5860b0c2228245088a1304e228342838a170d6e2aa21d4c86f040600b40cb819d01e2283c49981150c860ea431f8131140a079455889fd006604cc1bc879d142205dc504860b0c2228342838a1709ea1e546568d910b76113c46989210f8521be10180251562080c180886f122a05840168195032e) (ReplayFast.packedGroup 6 0x1b24451868119990146000865d0cb2151c27f86b900a219ba1fbc65d0cbe109c66288a3117e35b433d91cf0a56030c67141ad87ee08bc0d68d4324ce032c6a441ad844607f40f483c9077a0954117819f034654540a780f70e7e215c1e383c3035a0b0c244871f0e422742244c00109111cfe42d88e1000206840d189051646039414e81ad0a1e032c39f84ff09111cfe6d58da90e7e368242bc1b529a619d44ff809487ef088c08f945d03fa067c0d180f70a921a2c6cd8c911aa6334c24581e926322174223889f07ee100c20386b91af508be6b5867f1ac9047e117811f00020f1c0cf83c307920ef40d180f501ee0ba42b592b912de25dc4e845b38d1a36ca244c4890cdd08be1179195078e0f0c1e483bd0b66467469645b3845e46542d9868f1b020314671479d85be03d237ccce30182340a364c8bf1ae6102464543219a563484698809b1a6901461e183c900a21b24110422f823e1cbc11783210913000432983c30cb20f2418c86a7044207460e88856864316cc4a08d330d0e349a117c72f232a047c000865d0cb219bc33d8679035a151c58a8299052e51d4285411f8b66197432981a5033e068c117811f010e549c37c832101ea03dc16f857507a61222190c22f034a067c08f80872a4e1be42438223064216cc1e381a107860f241de89330f3a254c09e813f0622168c8b19352926727244e689d08f3b0f4c395876a89131cbc3b5411f823e0c8669585b30d1e35fa08fc4890b66194c32f84bd077a0c6c08f8321088e54bc64a844b2596330a190c5b3077a0c6c329865f097a122408f81fd1266168c53a8311126a32ec190879d197d24d60cf81a1027924ce0cf81a1027e010c1e183bd069a32ec3ced195018232e208fc1fd034a1e742458d27044e047c49a8002823f4c044319151044e122c0cf81a100d22b5408f8431088e00f4a978ca8823f168c0cf81a1023e04fc681479d83fa067c0d0893312e625ec8c993190622089c08e879c92f725cc223952f007a32a43408cb092e7067c0d08aff00ce2b7a499c1a51486089c6978d268f3b04f467a44898b665482117c5b32a4224cc10f86530cbe16cc25d952707920ef412881fd034a0684117879d0912362c6998cd11966122c113897a89131e741e483bd04a206940d0848912e632f464a822912f72bfc01e8a4292e70f241de8251034a06844b98aff148600f4a8b8c9c845f194c32f84bb1afe34ac6cb8cc9092608bc4c580029267194c32f85b30976549c1e481fd034a06841e1822100ba111ca90879d1afe1a3c695479d8f3a33144bd8d8a8b6706940cf83c307920ef449982210b66008c4e795308b6728244e48a110e5a16cc0fe89cb039606a40d38a13052e35346998cd1058a4c04113885d109e06fa4e5ca11232a28244e485b31396283c509c3cf263d272e4998a112a56068c0d2801b142628244e4872d232a07f432e865f0cb219ec0d68547299a10a414b91f107fa0c44243877728ea142c51f89cb2326112469886831b5d28fe69f8d7b045635da509ca091422465467280c11a11284650489c9079e254c3958a110d4e19bc0d68b230129284650485b3142124ce50489c9079e24cc4a9872b12e128466b480c71a2d24ce5048932941f33bc0608d169393194c1e18659077a2722504d3f5232a16cc0cf83c30792068c93380f5249a08845048cef018a3692504c675079e194c32c931f06321774148804293ff0f0c1e48221004a54ca4e8c653078619641de834f0bba010a4e7c1a5033e12dc04445b38b664fd24a9c653078619641de8952939b067c0d083c3077a5034a2b49c986a6178c02145b3939216cc01583c90786008c4998220939735240648cf892670f3c329819f078619641de81a324ce03d42ef8043052225c41a945b38b66465449949c98b6646541e483bd0dca09440d2819f010e24ce65c9267126525de11089718d424eaa4b7c6530cb200944b7476b87860f249d5866f044219eca9945b38ca6197c372806509820f241de8251033e068c93380f527ea1dac4b88977062616cc1a486891a5634b42d88d368b671a246958d2d0b6633d24bbc6530cb2177c1a485dc92e3194c32c804323e217723b5c97303fa06940d181a7003625c40f4886322a20a3434480431a56168c3b54973878e0f0c1e483bd12e525c6329865f0dca019426083c9077a09441e383c31a8a321c8cd848f045e25c24b9c22d045e466a4b8c1a503462af4521800717490c4e0d2819f148a0c4a244c489091e33124b7c5df10b12566329819f0342196409f813d069617724a9c34d26ed253632e8653033e068c1e783d301ea03dc1738574928b33540628d0c928703246b049418d1e54b2499c0c5199524c61e886530cb24eac8c7872f0bc1228e0d2819f114524562588250920b0b04591485780861974329819f0786197c1de8856812b24140638094920b33740608cfa862b0c5400148f58cba068432c81a316460394160853c917f323464784071b09228e5a088a3147e01b450348a3834a067c537486f8ca606940cf865f010e022412584ba90b31974329819f0786197c1de804313ca0d3242bc9e506a51e763ce8cd1197a08a424493188f3b122c4bd9319044e34ca299c10d0a66039223ac77108ea54e433047718a6214dc33042cb85961e0a381c729052d1bb6186864984f2))) (q (q (ReplayFast.packedGroup 6 0x47c1e383c307920784a80411f80d6010c1de83c3276a00cc1a986ad025210f4244819f034603dc08f83d10ca6197c9d883f9098608bc98f412980d6010c1de83c3276a00cc1a98489033e068c07a8029052203dc0a583d10cba194c32f8129276213fc2ba841f07c2540a27fc1a50cbe19640d1925712e21212094d3b5086e01ac02183bd078600cc1a98489033e068c07a828d164600a4148814b27d2067c0d180f7008619741e3878f09fe04a43e393a68253197c32c84850cee04a43ac44ff878e0f240f094d30cba194c32f86590a8e10a428584b187fa15d2244c06b0086067c0d083c3077a0d34437813e823f01ac02181a5033e06841e183c9077a00bc0438089096209449f4813f2a1901ae0d2819f07920ef424493e909fe01ac0178087122a0222035c48927d201ac0cf94e524ce047c374406b89fe0f4490d889d00d5227e66580c51971227627f83c307920884351867509124f4c498479d818a032466a406b89120f241de93e9049e13fc1e893d3000610e421d806b1996032465d406b808232bc0648c9a808306940cf81a1008229040358bb700762bf2035c06700d62e0227fc48927d2168c329819f034219641e483bd0346014427f85df0bba480c904802b004a0b7c07b824f0a921e7444f850f11461a346d58cd3196a227445788c709f522762d1889c91470f241de824f1a5a32f464e84fb118a22b444e489f8b6634b40628cd8913b10c4219848700811e766cd868d1a5513fe933819f091253949f484ff023e349a27fd267033e539434784fe8dd3349c27fc68d1b1912260cf81a30912034606880f68913001c27f84890dd2355c1e68d5f00a234ec2d181a5033e068432f81a31ac2274433d91fd036e4714650889f086222bc463879d2a962274927850f09f6152407b489d8d420f1c0d083c303460f84072925d05851e7633d83cd034a22746b382010f3a28b244fc67b079a111c2278d67113b1a8437087a32755215e33986e08f3b168c21888b3100207a44548813034a067c0d18cbf25d65014644806b1662495c8e88b328913175c2ed84888dd3001c0cf81a301ee1ba4068c00724ce15ac0688d5a8dd30f546b088f5018a337227fc00719f6250c0e8c00724ce356c0cf81a301ee15ac068c68b1ad5001e0d1819f01a203dc003926703a219fc6c2400781a2001c0cf81a1034603dc2b584fd01ca1ba21fbc6eb0fe9047e345868f1a69001e068885724ce197432f841f27620f0c0218285077a001c1a6941701a2499c42b83f70cbe197420f83c300860a141de8007069a0d44996856b023e0f4c32984bd277a228c3458cd2823f0a141e381a5033e0ef40d1887926d9001e0cf81a101a204fc0d281a324ce215c14280f729ee00742a480310f3a143c01980510cbe194c32e89e5005613fc32c865f08fa194c25e83f7023e330c6408cc9192a112c003411f8cb2197c23e83c7034a06841e183c9077a047c4f48ca51956122c44e44ff833e0684068813f034a068c933885701ea53dc00e80310066194c32f802b097a053c27f486f87860ef401980350699215e068876b0346067c07b856b0dd11f760cf81a1006204fa3cec3c3077a010c285872b069d1dae0d081a30a560392374c0c30d1633ca117c65d0cbe19ec20f40d181a20fc40d6952901a20fc4065822e835b1974329819f03464e62068c0cb1b0203440d644898912067c0d083c3077a27441a78033027912263298a62845f34b43478d8083a3499c2b58d8c8297067c0d1879c80db19641e187dd00a235146958d951b323674655822704021edc5dd4041834a067c0a581d1045e01044fe806d144508be0d2819f0342278403689dc83a3067c0d0803f00d200f4569414b829600f44b9414b834a0684517804113d9047e0d2819f14da2dec0348c6680a3047c329814b00a20f0c32c83c90cc6199433386750ed608843f081d0823f052c028811f045e2724374814b00a2215c39384890005215e4e4814b00a2194c0cf81a10cb227442ee8729091204fa374c653033e068432c800107a6177409f422f929a23620a5c3c9077a194c32f822f0976052c12a811f28ba1ba442b87f48dd3197c1e487190cba109c1e683f7134e26244d588a30dd2334242bc11f00a208bc329865f0976052c1e483bd04aa072416e81c5035221bc00183c907860004337897104421eb442c414b80a206940cf83c3079202240a5802b00462724110873f8e4a25c2117c22f113e014442b886f079e0f0c1e4831904424e8c3f089c8845f194c32f811f00a2227c2b384010982215c437945d0cba5334117873f1391227e028885710de0f3c1e183c913a2254c4b88221259a27fa437c7270e4a2742117c67b10ae194c32f936f139a12242604051823e014411789c900564fa4499422f845e1cac1e9805107860f24437802312ed21be117872b023e014439f886e845f014442b8953005608ba42bd3e9023d001e0d281a317562b1c0038a6c8e7f0f0c1e483cf228a25da364c653033e068432c89c90bba00ac09f4051823e4fa402843f78d9222fc6b6405180a208be08f894d000501461178051019606b66d5867f1b41014608f81ad045e517432e86530cbe499c25e842707ee014433c934f09fd014632e945d0cbe499c21384ff0cf6473c295867b239e068c0cf805101ed13fe32e865f084e) (ReplayFast.packedGroup 6 0x66c30b800d124a192c01c8843017e48ec3588a28801b001432d80ff0ffa2f7c5fc8be70242165c006800901ce2e8c51b8cd71692080a4b7c577033625bc30b89750c961ff41d78bdf0242494a4bac843242248ec08382f5177d25be2bb864f03362f745e58be517ee0bd43fe9253020e045408c88332422502440289df03262fc4032807d146a20de13780a28a9b15dc0cd87fb05f625bc08388351062244c46e861717ca2fdc34b835d0a9a20da4b7c7fb0ef615242bb865b000a24c401c892f124a187c30e8b3912e62fc403e80bc9263001405f893112de25cc2f8861712ea209c0698bc1001228924bacbe9001228e24b9cbe5001228d24b7c96f17ce136c515496f8012135c51b493197c60024519484d87820f1416146f98a5624c218bc3d30e4e0b9c2b580fd24721432145c0012305053e07b80fd0b32053a09cc18901ed02bea72856b256604e4a07405180a23f7c06580c51f5a3b744bd86f90e463fd2028c44b015e51e44548813112601447fa83df0a1e145c76e898f01d6051c02281fd036e19942848fe922da19fc7e485671fed0146390805113123b72028c0af0896030c7d68f131f9215a40289454815f168c0578ff50e420c5a057c5a30072112c4268edd131e0a2c08a85b7018e3fe47d69441015e4cb4078951e909b030c7d6872f281e15ac4ba8ff68517112c4b983df112e23ac44a885f0b4610ac1ea803908fe263c14581eb03fa06dc33283178a1a3fa434085691f910a2e79f84f3062225bc9fb879308163eb4144828b062e1d0460285ef01e621345a849738b46143c4b9498f9dba0f4c22582b11f5a031c79f91fd1ce6263c2d189730a1e0f7c44a88ad085e121c24591ff1f9125cea1c85071fee15a44b9498f889651e48a688a90a1e224ca1c83db1fee100c34593471f91262637c8fdf089614b493d85090b4615a4a3c8fc91152224c8b68fe88df3032c7d6897b1fea0ad414b86f92a3125ee0648f3f01963eb422582ef0b623fe44bbc34903fd25d628b914d0b464edc4b9c68b1f9125be7fc85a306220c8c7d6940f285a4efa4acc6290c5e503a4a9c3450535253608480f68c2318441be8172928b18ac1f584dd1231250e1df83052a3d25062c685749277032c7a649319262142249bc5c5062924d614d829716060dac18942a38cca0a8c9db4007800e543a499c00713a924c6003946e923b001c9744643800e190a11ac0070469246600394688ee3001c3b845bd800e16f20f2c00703c911d60038474922b001c5a94347800e0d1a122c0070489241600394a091eb001c8c243a9800e0ea2477c0071fb51276003849c91c3001ca0e48c5800e4f3223cc00708f122fe003891c8887001c22148a3800e48b244fc007172d227600394269123001c8d14445800e111243cc007255521be0038ac28a5f001c2974867800e52ba2d7c0070b5d216600389f09023001ca3047dd800e53a23ddc00729d51e7600394fe8ed7001ca394749800e276a37cc00713651ba6003898e8d93001c4f54661800e519a32fc00728c5197600389748cb3001c49d4653800e24da2d9c007296113fe00389188913001c9b543cb800e4d021e4c0070f750f1e003929e8787001c94543bd800e476a1d2c00723f50d3600388908643001c8e64315800e1982189c00707950bbe288914c854715a400384010c4a554428483d915710a4617381c70ef20c343a582ee851b118c91a422f805e0e920e8c0572aa906b610c828112a1069601788ee8347001c2ff853f0ace55448ef84008343062448f819f81ee053e1808112829710649a3413f8aca173c286412b8d4246b2094c7272311047e40888b2823716c421840d190ce029204ac6a922e501b633891b880d700bca6c40518a1e4532021c67127810106108812a800f001c8ca8043000e01043a486f9000e01049338749128a010400392670e9203043ce8ce88087001c9f48d2e800f0104a0b8041000e06940d080431942009c5b6805d042a0c52021c0070082067c0d1804319f600c406889588087010c3298659022a07442ef4043800e01043ee8cfb0086499c4a140438346067c00380511a4606940208879197e03d417387dd19f6357c329865f1ab606b425e848b0086024c64480950ed653dc9d84051800e06e40944043834a067c0d089ed1416046c53d4041823e01ac02180070cba06940cf81a10786197c32c83bd029e01049f4945d069a357c42c8c891aae328409f802b08fa112c65f8093085235942068a6c8083053c08f805100d6010c32e81a5033e068432f865907920ef40d1829101ea4ec407b82a329f208bc20f8003232a052c1469267036e469c33a867900c60c840328037049e0d24189804100da32dc2d88cae864306940cf83c9077a227c04686c904a21b942d983208523067c0d0806b052204fc2444291823e01440358043078e067c1e481a300020a4407a828d1859122608f8051078e0f2461683c300d6010c1de834d033e068ca8e4291823e01ac02180070ca606941e1865f07920ef469d834d1abe216469193f5191247f465084bd1ab632fc127848b044e024c521414f823e014433d81b703660f340358043000e067c1e183bd034603d4146834d1aca47f40a7822f084219fc6b5422f800e348c094d3f50d1e356a08fc48927d201ac021819f034603d414693b50052)) (q (ReplayFast.packedGroup 6 0x1cec0688c4702fe238c46d892b119249f428f86b507aa12140d1c65109ba064c626806916e905fe30a8315032613745ba86211899034622386bd07ae1b7c1f48e2a809b0de41b78bdf06fa318c1ac83b7009a311c36f86bd02fe1914068865109be13b46268a6704ce00fc2a988230142019403482a116ea316c0c9816103450a86032806916ea04bc0c9422f877e2c4a0d1cc4d188e168c2168e3f087a1ab435487f481a30dbc0bf822f18b2013432280d10aee18b40b6417f86de0df4631837917be013462386bd06ea302c1ac81a30542313426f817f062a05b430580050936314c562927d05ea035c776892682ff0d642ce859b0b2a2b146308c5305ea035c39b817f054d05b61b7837d18c60de45ef8c470d7a1b7c1ba8c0b077e0f0418a816d02d6182c05f811318a6299c562803f01ae37da150c1a306de0df4631837917be013462386bd0bf21fe41ba8c0b077e0d6426480d105420b1c93e87c5114a314c3998c610b2a1e422b1c0dd15890b1e264892912562014471861d0c42186462c8b7518b6163c302812f062a532c276806514ce099c01f80a085430dbc1df83c1033a066c5338ac509da02fc2ce81670225068e1b7837d009a311c0d1864f06de0df4631837917be013462386bd0bf20dd460583bf06b21f1445287330f2231820d1cc630ff217e4495864f0c2a194432683a50c6a31345ba84c91e4d01361b7837d18c61fe41bc8bdf06ea302c1df860f09ca1fc43a586150c9e189c62d85ef009a158c62981a30ed620bc1d28635189a2dd40cb8a6d11b61c2c2678ba914ce0bcc93f8005002a25d456241a386de1d2c117862d18b101363a5860f06de318402685830afa162c6298c59158a0f842b280dd172501361b78c6106de0a8462983e106fa318c3a5862718b617bc32787f109ca183c1ac91a5083e00140d18ac5058e249c02687c4858f0dbc1ba8c0b05ee25ea150c36f06ea302c17b837d18c61d2c3138c5b0bde193c3f884e506f22f7c1df8359076e1dac485882f10a21e043b18a45158a298c49391af06c60a8406682850d8e044c5d4800504ca07340dc82c705d230ba531c36f06fa318c2f7837518160d6493e804d8f821ad40264a4581ae041c153800510e610a440383d50a3d1dae2f7864f0c2a183c3fc8923119249f435a83a50c6a18b46268b7518b229b427a848507aa14623a5c4e50c1e0dbc1be8c6306ea302c18a85770b3a166c2ca8ac518c2314c17a80d706c605fe0bf88728e171394385878f0e3a49443af45638b2a158c3b58a448ac70de430783bf0b2a0f8427283150ac61d2c1ba81b68ac714f42b1878c8fe31394307836f06fa318c1ba8c0b077e1ccc39b873b18c2314c2cb878d07c2298c18a853d0ac71c9c2b1850c81a30dbc1ba835906f22f7c623837d18c600140688a67002e06ba3f6d1fd02e1034635e826701a1154e8e082068937001400c80151752299c13284d501a108be1bc836f17be0df463183bf06b215dc32285790af615fc6298c43158a03740898019002a00145d48a6704ca08bc62386bd01a300fc068422f8af2314c2bf8ac501ba182c2bd8c430aee15244d1822f09ca14fc2a383150e42000c286804f0b964752026c36f0f260de45ef860f0bde1fe42d183bf076e194430a864f0c5a18d4318804d18b22dd462687f1093629b42bc857b0afe08bc6298c43158a068c20f449b86de18c4626863516ea18b462c86150ca20dd4605860f07824a34242822f0936133c2658a6718860d9494e449b8ec6065c2f787f911c622344898845119e50c4630876f185e0e240c185b50aa508be2bc857b18a60f84621404d8c6a2dd40cb8631189a18b462c864f0c2a1b943f6878f18c215f4536928d085654d41178033009a299c03484cf093529b60cb803900aa299c1338069099e4902522ca431489068e1be8375077e037429f854705461c8489f875903461e3a531c60f09ca0c541f085470a7a059c2e5847c948b0f842728401083d290e26e91ec948339bca238f96947f07241cd9513038e03d407e8593056228de0eb8112946b0dac1c78312946706dc0da82931696197a517c729278128b606580c91ea128a6a7081c8944707140e394d312a2284e1ca891c942300c445f4a0f819603247ad4a098a420c523cac201250e1e540f549ff89be109a27fc6a908ca13fa4f8c4e3040523be1e083b703f207cc3558256895b553c2b4886f095a12a42838ae511dd27b60c480f493d70e240c149e98b2203ea4f2c56f062927866dc80c51b9510262048dc51b8e10146e64409a9161024206904693bb22dc49449db8ade10024ead0630196437a4e8c6812075273e0868314939b1a3c81449cb894a0c523e1c4d50bf202843e189231045073e0e781928e9f15ac3a749c9a4c205524d9c6831df126ae0648ebe934f0314803498fa356405428a8ee69313311480c497b906204124bac0d7020d25ce7838c6f1e3d25be9798e40926349844454925831204f2358c0050209012e30c84c90095156e32d87b90df6156c261454d817a153403e807f16511536599807b177100362bb865b0336152400680d301aa2f2c5df8bc7179a185c09085970ffa192c5e7884324220bec0ab803912620412006c5770cb615344b78005001a2fdc4b987fd017a02fc01c892f0c3e187459c807d17e1003600285770cb6) (q (ReplayFast.packedGroup 6 0x318c1bc8bdf009a310c305804706c62b1408180bb13460442081c2f503361fe41ac83c1098e13a41328103188e24ac0c085f916ea192c90886b1016e01ec5ff8387034630ba1b1c36f0142299c1bc8375077e03742cc8aab0225060649581970ff20d641e082f5076a0e241c58c2f17fe52fc62684cb034602fc002818083470efc1ac86510cb613a462385f90d7a10d43e28c610e661dbc3c64181878202ec0d1806518b204141f9882d108a233c0c080c90aa10a860cb804706de0284533837d18c6268c1ba8c0b078220d413280bb017e0014150874b15890a8630580dd0fd909963fc84c709d2126c47141a38b1a18b418a41038ff2131c274849b111d034642588350206060c066811502e1011e305836f0142299c0268c4306fa318c3fc837917be268c1ba8c0b077e15dc31c86470af6162462c8ac501ba03c408980ef185e004c5ba83891752000c1328047105e05c44258115030502861b7804d18860df463187f906f22f7c1ba8c0b033a099c0508039007e311c30780d10c7216042bd858918a6316456280dd01e220bc0b880ef185e212c08a89eb16e903461b7837917be028401f8c470072013462184d904ce06741be8c630ff20dd460583bf076e034462983630986068c15085ef11be201405183e50c6231321f2c0690c6a2dd2150c64f188e136462d8623148618a462c8c4d16ea0fcc03480a31042209445e88a10ac5068e1df836f009a310c0688c5309860edc1ba8c0b06fa318c050803906f22f7c01f8c4706c6183c13381a309f2313463083e50e6e316c150869489870024261859915891a5617b84d90146209440194310cfe1e1227cc3b706de0de41be83751816013462180a100722f7c01f8c470c1e03446298c6306c6068c626826707ca316c15084d9077e165c26180a31042209445e88a109f231641f985638932453420744f986de03446298597045d130e004856309850f9626c819d0ff217bc325921107ca10d463084f9045e316227cc7f9033a13642f7888d119e237c46088e312560efc1ac83b707e61a543e087330f1a1d8c27c854e8d2b1e4c3f987f50ec61b942a785b1092d10d63fc88e31256244c1ac83b70e6e50c43e087630f261fca1f2c76b18a5068e26c819d18c61fe426e83150b322b1417a80090346316c2f781228347137418a81a3086a11f41f285210db61a842ee43638c1e185431b82c7189a137418a85970b1a1e046308c59124e229430b86b50346316a163c6150c3a188430c864518b22dd462d89e7280d0a9662c861f16e903461ac836f06fa318c0ce804d188613641bc8bdf014200fc623860f06ea302c39d8695158a0b1c066815d01a217d43fc8363054a31842cf874f0f82249c465924a8e9f13640ce87930e9e236c464924a8e9f183c30a874f062a137462640d18bea1fe443991af100e238c49380d10a391a5639d82f50012035c9118106858f0dbc1bc8bdf014200fc623860f007205c41be8c630bea013462184d9033a1fe416388e30c2a19140bf8c4d18b213742c98314858f0dbc1be8c6306ea302c39d85f506f22f7c050803f188e00e40268c4309b2099c0ce87f906b224ac93e86b5058e1ee462c42c78c1e05c408a819d02fe236c32588c911aa20241638c5b09ea16e428c842b07aa11fa163c60f02e204540978b750fe2068e26e8b7c82ff187c30b82c681430dbc0268c4309b20de45ef8267033a0df463187f906ea302c1ac80a11046209441488051246200c417817f18a617d439d927d11be1f0435e86150f26311c307874f189a137418a81a3158a167c63082f70d2a1e120d1c0d703451d3e30a861d0c4218643228c5916ea316c3a785e0905f0d642bd858918b22b143dcc0f101de30bc5ba82eb07120ed20bfc0a1104a20c41b7804d18860dd4605876b06de05fc1be8c6306b20de41ba8c0b009a310c0508825100a208c8e087b90bde316c0978b750bf2311c31b81151042211452187f1989a01a40c047b98c1613645ef8267033a318c3fc88df0c2a19146268781062a137462386bd040d1e06418876b8b322b14004874b85ea0412322c6210c320b1e5ba812f18b505fe305817f0142208c8e0836f06f22f7c133837d18c60d640b882070d7a0b1a2a9cc59280e316a163c2c7188d130e002800902262b1224dc5f9188d0b1e4d1921c834713640d1417f81420dbc0268c4309b20de45ef826706fa318c1ba8c0b06b203340ae816b02fe314c06e8ac50b12068e17a93d482ff208c4648923100a13640ce87f90b0217d439d851d11be03463e084f30c2a1e4c2d585e118b502861b7804d188613641bc8bdf04ce0df463180a500122b14050816701ba068c62980d1188d02861b7837518160df4631817f18c21cdc0268c4309b20de45ef8267014a00245628005014201941df83b70226196c32785930b323164629875b058e2dd40c98161025e316c28384f51c8d0b1e032806900ce31345ff87b90df64e7426141a38c1e0dbc1ba8c0b06fa318c0bf8c610e6e0bdc0268c430b0e13641bc8bdf04ce02940048ac5014206743fc83b7019a057406e8c530bea068c4e7861511c6236c48988c90f0a103428f41a380ca068a0bfc36f009a310c26c837917be099c0528009158a00140508065033a0df463187f906ea302c1db859f15ea03340ae816702d6037462985810bea) (ReplayFast.packedGroup 6 0x48e5df8aef015a494c0aa857f10722f244228126815b04640908b2b0c522f2a03cc37b06ee0f0408280bf002e2e84002929d04d60c544c082c7156e0df41df80ad02fa151c1f0841917861e445e787fb0b160a740d281230992134c5e28bcd00f212e4a27412397420be430a8aef0332048a14ec4f30c2a0df41bd837715de06641b88bbf07821f5c38d87930b9a2f345e584d3024245e20bec37706e209ac1be837b15de2efc1df83590e8e1d0c14e8bce815b0be413583150c2a0dec1bb83c10a7e47741f087330fa61d1c5e1871b179e2f343fd86990b16134c056817c820b09ac18a837706f626041638ab700720d8c0028017014e2e8417c91e106f60ddc1ac837d15de0dc45df83b7040e055c41c883d108a20c41c38b2b0c5e2f242bf8104870f18541bd837106ee2efc0c1c38503050d8e1bb837b078202f401189810005049e30a8bbf0c5e188c595812705e70e140c242c78782005405f9145017909ae1be837b06ee2bbc1b88bbf077e0d641e083b70c9a195430687d10c12180c5e18bcb02420b1c41e883f22fe20c4402826b05e600541b142f395de2f1c55b82f3017e02f4011806085e7001400b88ff174109ae5778bc305e62efc5e58121178e06640318a25007a135413580e7156e37ac6fc8c970b0a236c2d585ad0fea37d46f986a927bd09ae135836381d6044a187c5690a0d09ae0028019014a09ac5d042f3819a028c08986c7000a00545d08a25007a135413580a4858f055c0aa803d019a028c512801502250a862ca859d014508be1bd837106ee2efc1c2837d15de04641db86510cb608bc2fd85f117862f2c1e384e909ce13745e08a25179a2f1434b8069030a212447b94fd0dca1e7c3fa422f898e0dec1b88377177e0df457781190ff6066415081bb108a22342c38bc109ca08bc5e142a18ff606645e3858305410a9636687168543223442281ba853b0c5431a8b2b02320e143188bc5053a1594122850c853b0c5430a829d0be209145e5429d8306211c8bf88450ff606649e58157019a14fc14e888d0b0e162c5e08ab707c2044c5e18015007a289214ec4cb09922f041f08bc284cb1d1c3c6422f86f60dc41bb8bbf070a060c423917f1012211432d84c70cae0df4577819906b217ec9e58157019a00f451284ef09da138c5e68bc1178a1ff44ef888d1792161c2c48bcf156e1d1c06882258ad61502103c11902422cac5e581d18c52064a0e6cbcd0d9a4e6a0ddcbbf070a04640c141a389a2236c8bf8157007200f405d8a248147028c55b80d5178d028e06c80d31575019e03382610145066e09e8141006617720c0c197099e01a40c0418782260c54180862b01f90606310923e82ff0a743bd850f0e721d6c1eb80d91e1105b6303811189ca0c52081c4e903a103462cf830f0f1902b60cd858b11c5028648285ff09fa139c2f085dd026e110203fc3f30aa901563b6943a809b136c41b404786fa0dd41bc836f0782302c6318bdf009a310c0508a67008e314c02a807f0d6a1af462384e909020d9405d407f86de0dd4605837d18c60de45ef804d18860284533804718a601542fa85810ff2268c1ac83c124fa249c495892d1246214c03f84e924fe02ec05680d1189a132c471862102222dd2068d4bf00fa2ffc5ba838b04ba4b0411282f3158a004c5d440ad800a065c0cd83ad076200b45ba8ac5185e01ec0098bff175206ec0e6407f98c6314c93e8929116e249c465892b17be310c02a873b0bea16043fc8c470dbe13441eb84530a3e146406680d7158a01fc4718db51aea19dc1f3407f8b52316c30281710c8a05fc6268c5909c6164c8f640558072015462386bd11ca277493e404786de0284533804d18860de45ef837d18c60dd460583590c16011c08183b104ba2ffc056803900aa059c62386bd09a203445ba816d0c2a188430f8c4d18b2138c03f855b074905b62fc87f911c6236c49588b50f8a229422c873318c20f542cb854681a30dbc0508a67015a0de45ef8161020609745ff807b299502b61b7837917be040c12e8bff07560ec402380a114ce0134621837d18c61fe41e083b706c652fc5628c4d09960b1c0568b7500f602ec05b84e90d62311c4189246815b0edc1b780a114ce0de45ef810304ba2ffca5f8c4d058e0ec4023837d18c6268c1ba8c0b0782034462c858d02da02b405d416d89d20994623892b0bf21af4452822f18c103461db836f0c160284533837917be040c12e8bff297e3134163804d1886132c1b18ac507560e8c1d8804706fa318c3fc837518160efc1ac83c107e60344495816d0cb613a462385f90d7a22343e288a5119e1ccc63085550ec61e320b6c0bb017e0194002818725220412081c60b06de028453383c1076e040c30a816d058e313427185a7062a01f42c682a482db040c31d863706de0284533837917be0df463183590072058402a8c470d7a060445c8457085605b45ba861f0c36154a0b6c36f0142299c02a81610c2a0de41db8193098a02ac03e816d189a163430e8c588207011c1b780a114ce0134621837d18c61fe41bc8bdf06b2040c01c816100aa059c62386df0bf21af4268818111c633b40608d128303311c35e8869040d040e023860b06de0284533804d18860de45ef837d18c60dd46058363158a040c5ba82a10301040e1e0836f0142299c1ba8c0b06fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c0068651098e195c1db807f09d2139426e8a2517822f1413785870d2e02743eb86b508ba1c3c2ee88f309e613f44678bc907e618742a787630fe502761bd800d00fe13a4328865706fa1f4c04e85dd0bc614a48e2847e813b1d441bd8377001a19444c083b7015901fe1bd837700ce0034328865706fa2bbc4c083b7178617ec03f87430ea2027427e80ad0bb904060778b2a815b1fd4a0a87f2813b0dec1bb8bcf0ffa003432884c706e22efc4c08359076e2f243fa81950fe6497c37a86f7178a2ed430e838304c608bc0808b2b01da2ada03fc00d0cae0edc3eb86ff00fe19d494c407f8ca21a7c3fa4067801a196c1df806680f313745e240678e8e1e42006c37b06ee0df4577800d0be22f2c2fd8bc30bee2f1c1e082450b2a165c2cc8bc1179e2adc0e682fb076e0dec1bb837d15de17c45e586270f3e1fd43f987630dca17dc5e3864113021a5c1ae93f91222098c47b8bb50e121bdc35a92a9162100361be837b06ee2bbc1b88bbf077e0d641db8067178201e4056807f179a003418a87d10c121f5430187f50f222f2c3728bcf0d2e05f404e8bc4801b0dec1bb8067178201fc5e684d700f20df4577837113020d641e083b70caa048c2c8859f17922adc006879f0fea1fcc3b4878706321f5a091c37b06ee049c5e3857700ce2f0403f8bcd09ae01e4056837d15de06641db8bcf0d2e048c471864b111a244c47d884311a604945e481830fea1fcc37287630e1a0eac3c1418386fa0dec1bb8aef06e22efc3c9879f1796048435b412586fa0dec1bb8aef06e22efc1ac83b70b262adc05180e7247604940acc79f1795048e1bd837700f20edc0ac86e50fea1fdc3cf812282b30dec1bb8067178201fc5e68bcf0d2e049c03c80ad06fa2bbc1b88bbf06b20f041db81831792164c55b80a301ce04943cf8bcb0c320562092c7f3285a3cac3b18773024a0a544858ef922fe0c940aa418386f60ddc5e08bcf0d2e0df4577819906b20edc2a486170c3a187c2d08bcb178a2cac3cf87f50df62ed413191f301da2ef2093c37b06ee019c5e0807f179a135c03c83b703ca165c093859917922f3c3cf8ab70d2e1fd43f986e50ec64fe44f182630c3a2ed437d8bc482472f2c30b812282fb1b941bd837700ce2f0403f8bcd09ae01e41be8aef06e22efc1df83150c1a18245e18bc707ae160437d8bb503ce23ec42088832476104c06680a3000a044a0accbc70aee2efc5778bcb02422f045e684d703322adc051800d24762f2441f917f0b2223dc46d8bcf29fa079c30d8907144a00142a6412786f60ddc0338bc100fe2f3426b807906fa2bbc1b8835907820edc0f28bc90b32003455b409d978e160426b819902421864471864b11f6210c89d94fd2476055c5d08a25014600e4009820280ff01e41bd806706e20f0409386eb0de21bbc0fa807f0e360dec1bb8bc7178a2f041b88bbf13020edc3e786cd0d961fcc5e183e70cde45cc1eb877317920fec1f9904721460c8c809407f86f60ddc0338bc100f2049c3778bc5099602745e78587015a0df4577819907820edc0f28bc90e3618743e788dd0fe623443b1807e824f0f041db87f50f9e1c5a091c55f179102761bd837713020272056c37706f626043fe87fb179a2f3c04ec3c1013a0efc38c871b0d3e1f4c33787690f150276365871a80f30dec1bb806717820df45778371177e0d641e0864d0c9e02b403c8bc3024602743fe8bcd0c6a0e943138bc5179605042168d0b280210f204ec4d1015a18540cc81a30c960194404815880f30ddc1bd8371177e0df457780ad0c9e185432680671782066403c8a250c6a2cac04e8123024e192c26581a4824f0ddc1bd8371177e0df457780ad0c9e19345e083a50c4e18b45e2814117920fcc1fd8d0482470dec1bb857b0c5a2f2204ec3590782210c404815705e600e403280ba80f30d641be837b06ee2bbc1b8806717820efc03c8615078218d459581bb013a049c424409d8c9e19341034079977e2bbc056864f0c2a00140048ab7022603340be815480cf0df41bd837715de0dc45df83bf06b209ac03c8a25013a0c54056818302aa055c0668039007a2f0c03380050226028c1f08b470fa61212033c35906ee0dec1b88bbf06fa2bbc1358079144a027418a80ad0306055c01e8bc3024618541e08635074a2cac5e28385030a133c4248805009a019c5e68bb50de20a9212fcab70e8e1c12091c3150246081e03481a5874a2f120c1cbbf15de0c54056861502fb20e4422863503062caa0acc2f3024718d4595409d86ee0dec03c8a2506fa2bbc1b88bbf06b20f041db85770b3616741508bcf156e0bec0918065013a48bc083803d10662f0c093c805009a2f34366871a8247041408bc83b02a9041608a8206813b0ddc1bd859d156e166c5e782fb0b1e2f241be8aef0542193c1b88bbf06b2041401e809d1786045c0aa923b022a2f2c413861d178a1e7ca7d41058b3a2adc2cd8bcf05f60a842bb951a80f30df41bd837715de0dc45df898106b20f041db82c7156e01e42bb859b0b1e0a845e78bc905f6041400280bf0072056408bc83d106223c2082c2fb0ff6494c9178115023200e41038b2b017e01ec00b8bb517420e0c12f811680f30ddc1bd8981058e2adc135837d15de0dc41ac83c1062a041494e80bf00ca001400b8ba105f2048c06680790145) (ReplayFast.packedGroup 6 0x26fa035c73b0e6a2662026c7210a5a1422025c2812921003617b878480130dec1bb837d077e2bbc0cc800d098e196c0258bc70bee027c0048a2509de13b427184e9179a2f045e28bc30ffa0f5c02680cd0146044c05280050026237c5d087610d36104a026c37b06ee00340048a2509da2f040258bc709d22f0c1eb84ef179a1ff427183b706b20efc1b88bbf06fa2bbc04f85f70ca2131c32b8199009a192c46e88431196055491d851b022a04640828bcb09e62cac03a85df0bc21e9c220404d86f60ddc0068009144a138c5e284ed178213bc5e6837d15de012c5e385f70ca2131c0cc8371177e0efc1ac83b70c3a18643108bc917962cac3cf8055285a1fd43f98bcf177a1b943b182f10d2e0e041ae917d1216098c8bf8bb502aa01ec0824009809600341bb837b06fa2bbc1b88bbf077e0d641db807f001218f40268bc109ca137c2758bc3178a2f3401e92830c3a1864137883f17922f2c402879f00aa49a4a168bcf00ca2ef417881050702054a026c3b706b20efc1be837706f60dc45df800d009601fc0048aef013e2f1c2fb84c70cae01340828155107a20fc40188cb116e01ac5e68079178a13745e1803d07ae239428d851f08aa1ad439985a902b21f5a03cc00d0ca20ddc1bd83bf076e187430c862117922f2c595879f00aa03cc3f98bcf177a1d8c178835c80d70d641be837b06ee2bbc0258bc70bee0dc4006807f076e2efc026810502aa20fc45b883d11960efc004809f09c2139c5e28bc30c3200f41eb8bcb11ca147c3cf86b50e662c42026c3b706b20efc1be837706f60dc45df800d009601fc004863d0ca2131c32b8aef033201940268bc50c3a18645e48bcb0f3e0154a1687f5179e2ef437282f10702019c5e684e70de22f0c0358bb5007a178c130811502a5019e137869722f9013626e84e117862f3401e93fd25050026577809f178e17dc32884c70cae06644c0800901ce01345e687fd125e2234325803d117a210c5e181552476139408a8119020a2f2c5e08b2b00ca03bc8f38bc9085601e41f98498809b02445778bc70bee131c27584e717822f0c03183d7007a24bc1f48ca680132bbc04f8bc70bee196c0268113156e019c3fe8c83179a00242758bc080cf196c2638199125e192c01e88431786055427281051782019404e9338809b2bbc5e385f7098e066400280a1179a1ff446f864b100a210c026806702a902860488bc715de13ac2738bc107d22f0c03183d7007a37c203fc091076e0d641df8bbf15de027c5e385f70cb6131c0cc80cd0146044c00280a1179a13ac27084e717820fa45e28bc300c60f5c052803d194e01fc32540a181460efc32d80cd022600141db8359177e027c5e385f7098e06643fe80a1007a2f0c27284dd17822f14052888d11be2114467876103762cac0778bc907e6103c2898550814b187431081011791028613787fd178e17dc32884c70cae06644c0807f014a192c411917f02ae045408c8121020a2cac5e580ef1792479c30e84a31789027e5e385830af22f3c02a8bc8809700341bd837700962f342758bc1013e161c2c4825f179d027e1be837b06ee2bbc006804b179a139c5e185fb09c22f142778a2509d62f0432884c703320d641db809f019a4a0c41f8843100a02b432589df0c3218845e48bcb16561e7c1fb80a0815b0df41bd837715de00340258bcd09ce2f0c2778a25007a13ac5e084c70ff60ecc5e780a50e8e22ac0058ba0813f0df41bd837715de00340258bcd09ce2f0c2fd84ef144a00f42708bc509d62f0432d84c70cae0dc45df83bf06b20edc04e807f1176027c45383d5081e23341f98bcb179213f409a409f876e0d641bb837b06e22efc1be8aef001a131c0258bcd09de28942738bc3007a17ec1df865b09d62f0404e807f09c22f1432b8199168614fc3a38bcf0ff6192c4ef8619179213f45e5407f908620ac0ab809f00cf0194082404b801a196c263837d06f60ddc577819906e22efc1df87fd00fe2f2c2f8804b09d2139426e8a2517822f1430c80671792277c2bd83f31086237491d88a1019a0274207841107aa1a5c5a18747179d0276002800902262ada033c37b06ee01fc5e5800d009613745e2861909ca2f042748a2506e22efc1be8aef024217c43fe865b0ca2131c32b8199076e019c91d80cd013a2f3c2c3869711c6223447d88d329fa1b943fa87930f9602b42dd409d86f60dc41bb8bbf06fa2bbc03f8bcb00ce48ec066800d0cb6195c1df8747044a0992033c37b06ee01fc5e5800d009613745e2861909ca2f041be8aef0be21ff42638199077e45fc46d858700aa2f3a025c37b06e20ddc5df837d15de01fc5e581210be2003426383591786012c30b86190c362f245e28b2b09c6137c5128bc1007a09bc0ab883f100a03bc0528009156d012e1bd837717860dc45df837d15de01fc5e581210be21ff400684c703320d640338bcf045e2cac0258a25007a048c0ab91c31791012e1db837706f60dc45df837d15de003426386510cb61ff403f8bcb045e2cac04e81210be2195c0cc898109da138c5e08bc50b0e1a5c21688e3111a012c47d88d30f2605442dc87f5176a13cc37b92a90a81048e3fe8199007a055c8bf88db01de162c55b409d8be20664066923b22fe236c2be858b013902b62798540813b2adc0778bc880ff1e7c1bd837700ce)) (q (ReplayFast.packedGroup 6 0x10821b1c0cb018e1a0c33f86810cfa3cec7c08f691efa15ccaa9919f05150d1e1f081e4867b0fac8e784dd0ee10cae1fe83ff09ba1ba217dd511036d0bce1ff894d01ee0434214428b85ce10848c880fc84d71b7437087d3024d097e9ce8157a6364e7a04dd4292999014606580c70cf2014404d8157054601440638f6b0d1e1a2c79e82611f11081e3458ece8357535c170839b01e9068e0d184052705068e6de8f6a8137026c7bc41858d163d0a0abc0510cf2032c063809a816b008400d84ed083d026e33286830cfe1a0404d8f691e760a447c0409b85463cdc1308f6e80a3030c05a80bb01360144151815680a3026c05a80bb0cca09ac08481a30ad60bcc285850f00a239e433f820680a3097c35a828b08a2199c13591e107aa02d405d847f034604242b2866505e64d143ce80030062026c02882a30cf20f7c44a889711ce23ac0c290d1203a1d0410081a903564fb436142f38cce13f40dd41a38cca068c286428b8cce478404d80b5054602ec0c28e2e84d709ac05a828b013602ec11282a301760a5633f90ca8517026c02880b5054602ec12f86790cca102c284850f04d643446eb90d505161edc3a088eb112e1794865428b8cea4332135c0b501360612103c6752211068e3338003032b04dc4a6409b84be02d404d81a3040e218c145868b0d02199c9f78003052a00ac0188eb5032a122c10081eb0efe0c8c2878db12265068e347868b0d02199c332866327563fa41309126813702d4151825f27de026c0d186831c65068e341844b05461a3487486650ad609aca1c409b816a0a8c33386650cc6026c9d58fc921c609840d142a59e2a19fc788409ba7de02d4151825f0516026c71c825f016a081c476886305160a8c33386650cc6000c0188195040207ac943831106461ed413285d90f65026e12f80b5040e218c15193ef0cce19fc3428e33000600c40ca820103d6026c19190ea840f199490a8206854349d47e7429d8d0643a2145c6650ad60a2ca1c4051816a014414e82a327de38cc341867f1c0a098471c429d80a202d49f782958d021a2c3478e4f062e3822145c44904d7143c28682318b464532028c051016a0a8c05d823121961a0c33f8fc304c2434a118c051016a061605d86810d161a3c88283171fa9014614480b504be19e433386650cc6030c06580c7045e06140ca820127560144340868b0d1e08c489340518546438c341867f00a209848764231862e01420cac1950d021a2c347903b062e3e620cac2a320421a0c33f8f9504c240a20c2c44b030a112c15186670cca065428783df229a22542d18817115a239c2868045085e15ac1b085f10c3247f40aa883911a616ec33386650cc64eac587848b20462a0c81341958896199c33286630a1636c42d1914d086222a44578813112623a448d804507b60d842fb858102aa20f4465851d0e761b143cb93ab208106163328a7503d6168c431850b242a4d420bec03103f207dc19f8333046105662039148816b056412f80cb016a43d40be90d70cce199433193ab221a11248fe8ea5091610bc345868f1152444c7ee889305ce51f40e381d71bc105f606580b5030a097c225817c830b4934720417d819602d412f86670cca198c9d5910d000600c498e92db206215cc100911303d608ac1919114816b19d40ca868104be032c05a8449089643649268e42816b097c0ca86810516030c0658185016a05f49f78e3082fb49340be931c830b43640c2931c816b198c05a83db112a217c45688e7248610c433f8683090e09ac9cf911d1fca4bd450894df206a327c37e426ba1b6437c6c187e1006243843ca901e816b100c05a822f203e4e7433f9034816b00e414a826b0d063f1478781d701690a562068403273a4b6c8b8867f0d06088c6f1934d1fc90656340828b02b2097c33386650cc6030c0658f17219243e49d5924d1b0647f487b8e3b006211448158201032a0f6c201840d07fa377c252801d821202e400e41958196225442f819503d60c8c87e428b81960a2c33e868721ad0a2e0ac825f01960a2a148c57305ce03ec38287788517199c33e868521ea444c8f085731c82112c98e426b880a10346ec41958cfa19fc87c87e121f502ee33285d7032a143205ac1c50cce04248fe801b18fa02d405d4265a1d619fc87941cd8d020732130c6650ad60a44a1c425f819619ec12f90ab0d02425c33e90af0cfe1a0c8598b051f71097e33d82a304be426433f868321420c5c7db425f8d021a2c5ed8317217908c61188312845f00c46c142258ad615a48694207a2a244f20f3c68b1f11079698180e4839b1a2c79441bb826603920d2d42d2891068e33f90ec832b199433185d70066245428541858ae6060e33f911a82fb15cc0b9c67f1c9105660198d8282af3c643408f0c82a702bca7894e482a30a64a9d8488826b1cb40189209068e1512093c28105fe0c4a08bc0d50bee045a092d28100760caa091c7f9070a1b02090c3b701ba05dc8f08172801b1ce400641198b1e0fe44ff4105867a0e6414d41018bfa0da40ab40f3876e0f0412a40e7a3c609c41db8254817709d405d40ad8c4a1302052c39d0fe5028629280a107dd028e1dd87f28143149459e409f967a0f9a04ec43d0cc60fba048c28b10dd01fe1e983cd15ee03aa03cc7fd0ff2271203ac9330bd501ae03589950e6e) (ReplayFast.packedGroup 6 0x15e6034817a89eb1144972405f88e2017a268c3752981115e2c784ed062911567ac8425819241da1f5c5890a2a145c82543af8d0644ba1c9c0cb1cdd0dce2cc80fa86cf032c6f0435b86f60c4a194c681225905ee01f86bb02f504ee1ad838102760a1c435887b06510a0e1c0845684ef222c2fe89c8825b089c1168fea824b11b41f541018ba60c52045ce8501963a9201dc62d257500b62688de0801718ec2bc800b0e3e19c43e3875706120f441e9802d0076022a06ac6550cb611f2045c6a10f66189c2ef86550cae18043c786d90fc209f438c403b8e3e1f1c2bc86710eae002c18483930f7500b62bc800b034e1c7c33887c70eae15e4184800b06e61a8401686d9000248a43dd8205293e0e4c1cf813c805b09f418987e90fca1c6432d878e80171c7c33887c70eae15e418486a10d6a1ccc3c9806d0db6139c31d83d100020f3c1e683d30c8e19643aa8635073e002c3d987c908fa0c542ef80390aee167c2cd8787022a04e409780fb254a016c3898425062600140168359007604044d789c1136e270c4ab890f0bee187426580d5075e24ba01dc96712da25a44b189650ff217d43de861d09964ea2005c65900da18ec1e9839f0c6a1a8433887c70db61d5438f875709ce0f3c32383cd000215e418486b50e661e4c1b587b106261c4c1408277050618f49f2808b003e1e1c3b78193062a03ec08a812d0bd22bd4066803b001625ac4b3895b12da258c27a858106ce1152005c8d7135e26dc4c3897f127a133c0058124807726144e18939007625a232cc71f0ce21f1c3ab863b079e0f4c32380fd01ee167c3b7933c8c8f16443b692a28c8b180431183148c830004047808904ea28d231ec59b083d00ee01d89088c771a848f245cf8c520c520fcc5cf062905360a692b282a300c41a287ff02a207e222cc3cf0e524acc22c866e8a4f170c293850685a70b8c16983128bab1ab42ea843c8c7300bc43746378e4e143230fc3ef07d6137c3b841dd86261f740ee81ae8c3719d495e86592759186622582ee86830d041894617858203aa30ad243089e024c454881326e118461a282928407040c10184ed07d518366c181b68c130b6c1988a3f0625180e0ad91c48bf312a424f8771067a194c1f743df8f8e496a1b0c3d30e4e4f02135c67104d501164098893008a0f7c0a3954285eb0bd41b080d3236205522f8c43d088200cc2f045ef833a066455689ee8b9b17342f785f50bee2c722f7c5cd163217f463645cd8be617e42fd8b1e80fb0f3c1e8807d097916ee0648ec88b73032c85545b38002517a2d6c3cd079e10222d5c63501f916a60e780f68b4f0e5c18945a1931e262481945899dee3bfc2888ef08aff1c1407d457d8f525322080c9310201156e39782db0ab60a5a22dc45b062915e638f867127b5158e0ff82b1085a51022afc43d120a100224cc7270931156e2a693be8aab127c98a4553858245ac91486ed0eb915361b58b03066215322a8c15b01c514962b085250629153e33d82b1085a0a5a092c26702491536a8983128a8b19943bc874d052d14a639586f88a470ac4003451f9676473a28ed19705b60ac451944ff805213fa28dc4b313951016aa2840507f91466303831489f30ad41d044f385624722277c2b10741138633284db838e06d40e28a130365136615882ae89af091ca6b44d5856248aa269c38d072e04f2268c0cb1b99132603186e123de1842212c425017a13a436e44c380464caa252c72b07a6460a251c2a90911126e314919085570b3c15582928477008c0c4823b06260f24994423b804608ec05480868933159c242c50d0903142420095510c4a17fca77831488b3100431883930dea1eba22bc35b050e25e443e832887db16742cc865b0caa0fb423e44558f82484c28e438f871e197a222c0290889114e1b588f4889b189426e8314858f13b4163443584e60f141dd86af0cc110b61c681b7036a0bfc32f44138cf64c42208c3b70782093a207c45104021b12202c62b06790fee2918aca87ef1c8c33b875f079a54640758371175d0fce228947c87cb09cc12783b903c10f5e25585b2876b0b5c19c829287634d240da81b704f20c4a1d6c27f016d0e9601886a5042201040fc81f7036e526c1398a3487170ff4200841713c90e1e18581e0870b526c11a94a2801f19f4340867f0d060d8c02880c30196003c7e290df1e1e436ca91955305ce108474c844d2892088c80f9311232e4f4c6ec831321920af40db88e10f7638c486c818d8126113c97240ffa32e127415e815d01c5003e33e867f0d060d8c065800f031a15bc07e8401096603fa007c3cf0cfa19fc341836300a2030c065800f0ae63c947f2911d1422548c8f090351c92047c75691cb006643ec988919725ea378c1898093057a05740db80e30f7603c488d81c9089e088c972411f879e47f2007c00f123e4ac407fcfe105ce4472007d5510802003c9e984c0801f100424383ff08060f3ca1583851fa63b64737800f1f720e8c8f08e06801f100caa884752a8a105c3b883ef1c0e370c1c58447012603fc217811f001d0e16a158401090e0ffc2019551079e0e1487d8f251d5a47847248387074642cc20b877107150e8e225914887175544a2d8314870f100424383ff0806554407f810d02120c54a668de30a6e024c1f7800f088e358c40743858df6))) (q (q (ReplayFast.packedGroup 6 0x4240698c110d2e019c8be8a5704d20eb43718bd081a70f1caa3842280d70704139839d06260d643cf92a50496301c178807f0f6230341c085830de230a400486670c4e51ec035810d01a203f42668b5d0962219c1638c1714ae17cc0c040d1a472126a03fc0f5157e126c0978b07022a045a035cc0703721b1c1fe8c11099a1a5c07782450eca3092004c39d254a092c3d686270f3e07043378505079a0f4c266849b025e1724004873300fe150c03c806b01a2266a03cc0790f19034603589c10e72271a03cc0d113d100261ce92a50496070431387ad0a0a19bc1e984cd093617240978115079a1ec43cf8793001225844c889a504ee033406c80d31342251c2cc853e80130e74952824b0382189c3d685050cde0f4c266849b0b9204bc08a83cd0f3e1e4c1398313001215dc95180fb00f2123429f899b0486257203cc57707a60f443af84910f1a1b1c03c85810b0626b203cc9a90af626e2004c273073a0c4c3cf81c10c4e1eb4282866f07a61334952824b0de20f44372879328f60664246875f092200249518a3701f50026139839d0626189c1e883d309221ec43cf92a50496126c097837f022a1e4c0e09429001203ec2c8807912be259c49f80d7027501e61398313079a0f44470821d08fe173417a894f12aa25240bf894a80130704a14865b04e60e7418987b10f3e4a94125849b025e0dfc2e4811502f21bc403c83d3079a0f4412094410f2651ec077810f017a17bc470821d08fe173426780090b4203647968f2f04563c6a004c9b5137a26744dc80090505133e4b1895f050e16b2266c0f5271e03f2248c0eb02d605742ef448d87a60f341e885ff1282177c07d80fd022a04bc2cc853f019a04ec4cf827712bd066603c83d3079a0f444c98489132e266c0cc85ff1282177c07d80fd022a04bc2cc895d0a7e090e06682768333266c1e983cd07a20d643af8995048617d43e0892911ee50bc4c0837912ba03ac0cc89f5294a124424690d089971ff43fc87fb18f5122626684cb099e303c00b8a5281f3163407c43ab8756306460e8735183d0eae24483ab18e1122639c873b18e90eae39b8c7286b7024c40a43318c6a198412591908487427c854848b1d2d08ce1198243091228d4a10429187560d6a13ad55d0c621fca131c2631c1a1a2c70242638d1e1a3471c415582aa09d4338833104c601441a686710cca1a0c1488e0082ab0cc402881550cfe38920aac33102aa0eae33f86831c190dee2e585bf1412515213ac33104ea0dea131c3ab04c61a042bf83ab00a2385c27b8e388aff0eac33f826380a2098a1fbc0e129390ece20886fc87570cc434186811c090e3e084934d03ae01da1bdc6831c1509d60aa80511c3d01de010801b00ee09d494e435f856a0fda05dc8850285025605d809486bb032c72042cba85615a4165435b9c121a3472743319d2a01443998e1d066238cc0aa8e090d1a393c1a6c2df0afd0cc60288e1d0d1e055470442cb90de390401980c91bf509b601985db0289098e0aa8e1c848b0bc4165415585b60cc20a8c6650cc600c45c18150801b1a6414b40098012167c3138314801309bc1368269099a0ecc0cc861d11ba200c37d830b04b605544fe8a39073618a418983150b3216745188a2b0d2e161c0068735001228ea0aac26f04da09a426683b30332187446e88030df60c2c325884311b60e9c1d5825b071e09145348a15073618a43768313062a29541bd8599151629fc06c873b06be0552122c26f04da09a426683b30c3a237440186fb0616236c491825b0c4e0c542cc859d06b60e6c3768313048a0dec1a6826286b709bc1d5825b140e28342c3835d0e6a1d941ad434d84de16642ce8a7114e60034383927c84c72934500859d0b9d091612d830b06260dec37683b311ba200c131826f07561a5c2c3835d0eca09141a680ed1401091600687371502166412246fb93f628641cd86290dda0c5450d85990b3e167450f8a21143a1a5c00646458b2619122c3c3ab0766161c34b92248def0c1451a46f58426009c477435b9406285c1ca835a869b28f45018a4907360d32376c3070911023e015808e8dd70094a2146e9881a0042366c201242d13de16e83318662199427b89348d9714ec07446c18f9e1b6a14dc72d05361ecc14c837705fa0c4a35ec4170aae0ffa257c4af06291aee35d86bd17e61cec5fd46bd8e721cdc5fa46bb97a22f3c39a8bc68d6f105c7c346b186165342357d0770cfa41ca2bfc5730afe49221bec37d0fbd1ab62df83148b2f1d643af85972679073e2b9939f129a042431981ce855f0abc16e86998a9a0a6a34ad4b301f9099e133803f0f8509c61388275171d16f617380fc8b0b0a642168702892b125498a4123832e048a164c38105910fae39983ea822f161408b451d8cf616f21b4c51d25a509de1b48276880b106420241058e5a04121fbc53b07ed0ea633d83a88c7b19ec31e407d8c6601f21d2c675074902561e880948afb0cb4a6744b7896e0ff21b8c3710af91136300844c82db16540b646618c6a4f9232fc6ab13e51966a5d88c48c8f18b43bc463d8daa11dc10f82050ea6012c8d9851c802f13b400b93f28c77536c0e2451d92a219ec91a86b925361b7c370869f0095135628e866509a917f612982752836095a2fbcdd11d16024c71142c9850e0b222f4c68f2041) (ReplayFast.packedGroup 6 0xff44378a6b0ade21e41eb81490066405485690b51c4e3d84100832703d6216c4748180832f12ac23384010aba04420c1c46708ba0c520c0c0a5246105263168652812302943f986fd07764e6a004c6a907a2498c004406b93563ba201ec0c9018a3b0a004c4ab07fa50ac2c786a9007a00242aa83e3087a1f9c49b400989560ff4a15858f001201ac9a1918d0ba901ae255803d0cca0f444b887e107ae21e40048bfd00d602440a4911b01923e320a4c1490cfe44320a4c0c501923b2a048c3fd0806052404880c50cfe16ea0b8cd1907b505260a480c9018a3b3a0a4d0351c9242cc7928f810292447a048c09102e205ce33f90aa82e30f6c44a881702e2347468d8cff1efd05c633f8f1d20623de40a4c517040245da048c67f1c8101ae01e866507a225c425583fd2856163c2a4840310f200245fe86a90c72111c21e85a30ba2171422b8171062a106c3f0878900d60b2c0b9867f1c5a230c72a406b80d61144048845102923c2c0608f64829319fc0648f62812337548588f6121663a4c8558f0302921df404989f680d701ac04883dd112e231c27d81832219024668a80c5215901ae4b9806b215a1454860406b8a262e7a01ec4ab07fa50ac2c786a901221eac21e803d08ce044201ec4ab07fa1aa404887ab087a00f43f38652807b0f5c25583fd10f21aa431c84e5237a00f462e806b26220eca01ec03d036d05b606280df8196032476040d3a2ca45c201ed18f01220f5c25583fd00121aa431c884d23b21bf43f487ab0302093c21e81b303ae4c3a004c009056212ac06994830c721aa422083fd087a17142e8942b0b1e0c5427587e90dfa002420a85d50fc22ff4a5487b107a21eac337879f03021b7c0cb824f078a096c014841123f2106c1f292890a92115c20185a3019a1e4c17480f501be1734931803d02da06740288fa8833b230c984416d833a230c028816c833b1a34028907a8333014483941238d0640c201ec03d1bfa031c711403d807a048c89283632115048e1008051201900f60cc92ad024600f4a05827717dd048e51c89fd144e28ec178812283332bcc5788ad315f22bb41768122832f08e45a682bd0625060648e831a82ff400473e82271f4503e634190aa81a7034c25583fd080215bc2ae84e50ca610a206bc0c91275034e25583fd2856163c27280d70fce0c543079166801312ac06983b707820efc07c80e901d627e41bc836f02d64f74004811187fa10042b78110801312ac4fc86a90c7210f42e883fd28560c5427587e10dfa03c412787ab0012071a07cc4ab0d520f446f283fd2856035c2ea843d0abe17fc20a80f8827704ec0bdd04b02db03247a6413b81964df2097c0c91eb9045e065901481a7034c25586a907fa045c2aa83e10abd045e06984ab1bca50ac35483d101ae175421e85ff01f3498c29e40d9818e3d2206bc3fd0c5a05b2069c4ab17fa1aa407480eb13f211140ba955b0c1e10f2068c62d285501fe0638f8280f3121c95a406ba3c6088413e86fc80d3074c0ea831280cf074c0ea867911c2015615f8312808f0ad4a8c403f810a10dc01b400980f201ac0048667073a4a9412580d101b201e40348009073a4a94378824b0dca1ec4313879f038251043c9827306260d64a3d81b901ea03f4266805507e20ff4433875b0d8e0064066874901d606a4a6e849102ce131c2158047007e01fc0338c1e80ff01fc3e087bf0bea308203fc921125222f447b80f9178a50bc60d403f96ba2d645008b5116564fb401f8154808f132c1ac807f05ee0a9c435887110da46bc45e887511ee249c06980d7008e045c1648b6916be2d842f987c0822f2de45ba942f1659011e1ac80f9022e0b241c4804704de221a08bcbd3186e50bc61940d781ae03e452c82c914c103e6310849681af28141648a0281a7065c0ce863f092e282a03fc0d3142a065c03f40d38bee034c1438c3517aa30c45b3817b1879034e5bb8047189e31242bc8be080ff28e452d8a69151209a414f407980120e74952824b0c4e070403c80d7099a4b2403f40698012199c1ce92a50496189c0e0873300d201e4068807f8bfe03f407c84cd120a4d9c29e40798bb213f419880fc80d3070439980790012199c1ce92a50de2092c3d886270f3e09cc189835928f606e4035806900fe005c06940d98382189ca3d839d254a092c00b83fd099a002406bc66701a101fe26580d701b21cec62a8c3918ee01fc53f40d9899630fc63d8c65151601fe175807e81af1ce439b82f71502315c61d8c7900ff0b240ce826f070221da034c06b28f607040048667073a4a94125862700d201fc36380d387fa0344266407f873a4a9412581c10cce034407a406981d20704399807928f61e7c1d5806700d60024333839d254a1bc412586e50c4e1e4c139831306b2043406880fd099a12c443382c703521aec034873516b6309c52a8579182901a65aa8c2114a2304c034826680d700241ce92a50de2092c12087b10c4e1e7c139831328f607042ec85090ab24d0c1518331079603d451b810901a601ac27883ad02ce03aa035c66700d600dc001406b82ce48641bf4067873a4a9412586f109121e7c26580090dca1ec4313827306260d640e08c23185230ac6068c0705e20e0403f806b0bb20c7c1988b5d032e035c363947f1822019c52b40d78546199c139831306b2)) (q (ReplayFast.packedGroup 6 0x30477c45f7879e4f022fad26b1d3517ce341904c8bdf1a0c34690bc8bd71a0c80b45e78d06429a2f0c68d0d064412258c68f0961162606580c31e1d0fae2c483eb0a2641e22efcefd20ed17560628db88ba3014446c45cf818636ea16bc2d71e2e030c83342d7818a032c77a423ba41249bc17e82d7047500ee01d87b28b9b011442d45cb8c0211ea2e2c8d90a4916ee2dd8e408b8300c48e545bba49a435a2dac3c90b5b062c37545a18d0638f22cfc0cb1c4d165e344868f213916460628ef88b1b1a0c34690848b0f112c96d442fa29610ba2c1c03106964e84a2286d28b0300ecaa6457f8d1a1a24848457ba1ae42ac20c8de08af31a2483645778d1a434a2b3c6831e2115860608ef2892b1cac24a434d8d0641a216fc5210d060d3416f93168abf1a0c88644058e4a11721ebc40507ad15663468e488aaf1a3487d434d869a4c5a2a4c6831e39151634190f48a7f1a3483d453381863ba2048c0910a4b1a0c344910e8a431a0c86b451f9e9e00247ac45198196417a28bc0cb200514563418f548a131a0c3448f8489fb121c03944fb8772064a16cc72d05b113de1e8914489d71a2c84244cfa06a19fc81844cd8bfa07da265c68d0d121a0c896429d8d1a0a72263c68320e51316063905e89631a3486f44af818e4162255c2cf052d002e29d800a89433d6433e8f5486c711dc26240e981960d8a027c677110214ec96580e907de13942138655021a14cc0f28167009d12462488f6e85170f3c173828a893f3db434086871f0909862b58260892f014433744958b824d12248c68b0cfe3daa246c1eb09134ecc543448588ee48d222cc2df0699115e295943887cf16c4543427d84fa11641f38457069a120222bc3e705be1202222c51114ed09f61f3848104fa1264222436386c63de213ec4570ace09f222cc68308350b7e2b982df0a8a1162240c68f0d063daa0a6c56b02990f8e1f18f4288cf030c764426f85060f342b4826f23fd10f6346843c8833551420c894507f911761e6867323410076910801c88b7032c7af4441a85210a21e1c56907850f9e1f3844088af1a0c7bc44459ef20d8c7a944419e8610f63418f888837032c7aa43f98e560eb21f3c68d07c719fc79e43c781ea52a407d429f8c7a1a7ca29428b83924e7c2b9829f00060214319828a86570cac35c43ab858245ac29d88f885bb0f8c1d58a2d078e0b7439483c70d321c0a157c729055d0f8e7bb867f1ee90f86160888100321b2a1ecc7290a9e13ca074c677079a0424001853b07de459c0748375009d0f5e20c83ff092a15b448c43c7878e3ce21a6c573069a11621d8c67b08090dbe15883b50761011e1e68677056a011c29d80eb06de0fbc0278002839f073c8e543ab87560f5c7b983d904c31c9c1e9943904c218dc33786270f5a4b7a1b8c2db24190bc63978679056617ac9fb8597071a0dc43d487d30bce0d4a0a6d40f28aa0534a7287e105e10f6e314894c87573ddc1d5868b1ecd0f667b983ab1ece15ac3458f7687af3ce41d5868f1ecd0eae7b98f750cfe0eaa1e5d2e706250f1e3418f7487871c84240913e87671cbc1d6c56909090eae24c8f76839f15cc9cf81cf010625321c4c2b7292d0e0618a851b08360ff20bac4dd0a31013e307804f02e9076605881d900350cc67e786871ff50c6e1b5834e85ef3dbc87985b521bd0bd60658fe483a33ea40648f32826f0e5c09b81d085e3256496f42ed84220da2175c569033d0b2e089830122b90b2633991b306d10b1e3518856854f202c039429f8ae603f2146c4a1095d06060c0852b07860fa2143c6b92526104c2ca8426850715a40c0c52b16760fba06fc18101bd09f6397848484d31934327854084b716fc05042318cd21bf20a7c14f0c6647fa0c0c521082e0f641f340df84b6155411881810952037a12dc09d0cd214241ff841504b614320cfc19f01f907e613484e507c2105c0fc850684ef14ac28f426f848a14ac300862523cd09a630086070a0d099e2748b1684b714840c0424fa1c20c9c7b442458a56141a121c50d0a0e1c845a3409f89ca107a04ec09d0ac2155c0a4849f07f214940c0809e813b4c542b08557029214940c0809c846315540c0843c845709e4963419da20e43fc3db9102830711bc35c414988c2116a06fc0a10629029610892d2814750e42b5850f046218da01ec7270df10026255803d14d6029400484010ade028a01ec4ab080215742b783fd14d60294275831510de00cc04886a908ce10f42af8605051a10a48b3803d095610042ae856f07fa29ac05284eb062a1aa4233843d0c0a157c146842922ce168c43780330122152420188c3018a037c03a80c91d990246255814907fa50ac2c786a9087a0024535856f030602420cbc68d206905260a4819707aa0024255886f00660ff4a1586230b1e178432b86050bfe067433a8429262229ac8b3822b26660304792422b9e761a347c041a981823bda0cec0092856188c0ce8a6b0147028ca6f40d388a2034a0ceca6b014903463418e40814b002425586a90dfa034405241498292065e25591fe8303172c3564149801212ac3548149088210f401983fd2856163c31185f10cae18142ff8181051a10a47b0916701823c0a0c0c14914d612ac354843d2856188c1fe8009014a1fcc37e83bb23b105262558401032e111c00484ab0d52) (q (ReplayFast.packedGroup 6 0x2e2329c09d214a3f4c71d93110b024d3433a84030446034c87b464b819602742e0902a8b7f16fc02884188b7f032c2df427d858209f22e8c3cf0e7d16fe325809d0ca616fc0e783cf00061ab42e880d108961a0c7bc911500560c8c75282270d1a458499f91128ba30f3c04e80030ba21a0c7bc802b1d4a089c225809d079e1a3496d911322e21cfc88645d1879e02743468e490d12174472246ad813a1a661e791e101d1192e06586990b82192c04e90308d33027407446538b7e1a0c065809d2155192e34185bf8b7e032c04e8fdd013a003a324c67f1dc518fe0618ed88c3b032c79d45c38cfa19fc72945bf80a24c422c0c58107f900669ce8b1b05ce0064a424581a69a075c9fd457f862608f611e94d68af319ec20c45698a4a4d6a2afc7010d9914fe20180d28a273804769851307e9141e2838fbd0cfa3eea293c55f1fbd148e7cf867f1f31141e34486832171126633a8753036e084401b41cf818e126406481ce887f3ec421f8fac839f02747d48507022a027406081cf1ded141e04e853e8933031c06481150516027417443b3a666444c3418fe4875b031c7d442eba0fe19fc84642e98c3a41ca0ecc1ab03b20c4a0d0c1a10d0a19f488942cba0a619fc826417382e642ca137c3ad0d0a19f4842414b8296032c0d0d2852239052e342867d0273032c889409d876615a404e941f0272052c16582dc827309bc2b4809d027210041ff9551096a16740d083148597027424c814b0ad24ac4165426f829602741e791fd05d20b7404e826f029615a495882e90c96031c2bc42e98ad2507c04e414b813a15a424c814b2562132a0a5c09d0ad24ac424c814b05460f5421582e904df0f3c001856907fe100404e8083010a03dc00c81c48297052c215809d079e141c9b7800304de15a404e84010d7a020c1754507829610ac17441a18a4e0682151c2a30c7d0ba62b4809d08020ffca6684b50caa53bc2ce8139122d052e0a5849905d2141c85e42e9829615a404e92b109320ba433e90c48a0f15a404e814b25620ba21bdce0327850c162db82f1864e5522174c6850cfe42e2151c6850b863faa01dc72b081617646d886a116d61f3401d429d8d461e6206fc67d1b9902869a681d700ee000a04ec0a101be1cbc04e8649093215a4151829d276e03dca2a852305e216fc17440df8142037c24c83050a0e02840048f8f053b175c019914105390c1624c85070142002406383050afe3eca182c507018e0284004868d26b908961fb8242815b102c2ec85808143028424c837b015904de3a98305040902b60568653026e12647ec4137815a194c1e783f1044a04da33bc67d220919c606382dc87970b341e54653815a0fe4283c3cf0ad204de15183ff2aa24c4421494290b2a167428380f7026e000a2aac6850ca50dee05685e0813b155404e837b281d037e06f809d26c21002329c67f2201192e0638fa68c931cbc9dc94f0806b00d48e5463f9fde19f47fd45478d0642fa27dc67f20d10fe633f8fd487871c9c33743ada12219fc84042cb818e41b43429070830710540c140a18596028218fc68d0d0644ca187c7210a5a0a0a165c56923160b2a180c48708060e8a174c31f0a8d061e0da8649036d02860a585692aa24d1c8ff82cb0d7a0284a76863304de061c07b427d81d6090e0da86d7036d02b61fc80ac829f0f3c8c440ad87660f0c24c8243029e06e4215827d079e15a415183ad2aa24d1c8ff8669015a1304a76830f0c66457407b830105d20edc1dd87db26f61b6436d921923a909f613e858d029d09f60a7842b0ad2462c16591ff090e4d1c20183cf03721a3434190bd0746393c06391e104f90ebe34683ae8487126427d814f037210ac1e785692aa247fc05684c1061e193c319915d01ee0c04174838d0242050432982eb0296090a27dc499029e10ac2b4934723fe462c20184870c7e0b2e8ff93470ad2052c35e80a10b5209bc16584fb022518fe3468683224e4b5485e4637868a00c440888650afa54221e5d2f50795053e1d9814e8b8719f433f8ffa829f170c21586370ad20a8c9a391ff029e18fc32580f70b3a194c98882ea8ca715a413782f28c9751943199523032518fe8ff8487268e100c24c842b0142493433f9053074638920a7c5c323fe121c9a384030c6e0a8c2b4842b029e4c4482694cd0c9e16742d483a3249a387231bc5c3268e15a4028842b2622053ca66859d285253bc07b830f026e472a2e1c4990b8618c63188faa8b8710ac2e180c3018e01442b4934723fe0ef405082451d79170e31b80c70b8518e699b8fc08b8747fc2439347080619fc7a18fc10b86452231bc0c71e7a49347048569085610041ff8487080602841d18fba8c6319fc7d946218cfe374a0a7c2a3262247fc9a385690d7a288c05083bd03aa09bc1878113029e16a2182c3052a220b0a305c7b7089e1afa2e1c44b27460a42179d55105e50fae1ea83ea829f15a40a7429b820a0a6a2c2c025286d09c61e08270895b1ca42c244618616250a14ec4ad23fd04863058120829b1a3c14e40af815e05321f0c3e124510b1e23182c684b7118412d43df8d420f7a1fbc37507ed154e13986f680fb138c03e4321861a1c2a141c6790aa507e601892ca814315a40a586bd03f20a0c17586330642170c05044a7894e4c52074c0c701d1187633f907a8bfb) (ReplayFast.packedGroup 6 0x204415894d3264e11841b7414f8d061a3c86b407f829e132c1e6826300fe2d5c8fe91450d1e43247b4901f060a38c203fceaf20fa47f403f4263829e132c1ec84b0829f132c1e6814f0d1e4e348fe9324829f053c26581b9079a0f643be91fd228a1a34347877f04c60bdc7b782f121a51df61ec868d0d1e3a820a7c3cd0efa1e1c0a7477d89960f643be44cb8372132c54283b324d61492265c1b90d6a166c1e684cb23fa45143c786830bea1e4c3c885e124d646023c9c68d0d064b14935903a8f2316c419180c72a9237ea2fac1b90bea16323c7c3cd0f0f47f422d44cb83721ad42cd81cf8d064dfa0a7c0cb1d1d02460e7814d039e024433d81b90d061a3426584192076053c1c387310cf6204415894d3264e118420c81868b3719ec20c8786870f45ac914859b04f20e1a3c6c78d20111e1e33d82b1036e534c0c3827905fe0c2c1dc83bf04420a4c2a88352839f073c3c3478d819640c23c4c6830d1e43aa3c3c3d90b75145e28b901e8f0b14940658e9a8f031a0c81e41cf8f021e141ec81cf098d1e1606583d90d0603240fc8f548f071a0c88a47818122048c1ec843f819610fa3bfc68d13990e1611a86ab00620e140fd81bf84120cfc1894091837e02442f0c5e1099600240a6477d8d1a1a3c8794091837e0f6404885bb87ae15ee341868f07cf032c86b43d78d061a3c82d409187ae1a0c065809121e90f5e0dc86831d36002483442c58192147a0dfc68f037206fc162858d075f032c1d942c5837e089c33d83d5058a1a0c839857b01d206342dd42c5844e19ec06586830836416c1eb924d1b9a063470e41bf844e19ec0dc83d9056201d40db94d303fa072c0f4885d10c2213c48d81bf058a0a4c188831f075e0f9c1d9437b87aa0dea324c6490e810d7e32d835e8e971d2c5cd46cb80563002151c4cb0545166e16086ca87af02741eb40a188560282190c59b0641133601384cc8ef714448a74489891245a23bcd16f250d1dde8b8916f081d1dce11393c68edf1cac22e47118e221bcca6e476d8d0244ca3b5c0c51e151da6a1484268ecb3ab433f8ea4868f428433f9098821318a42ee401d879a04241a3801c8ec71a2c3b0c68121791d7e34586811c9d17f62fe8f548ebb4e5482547598916490a0d4c1a91ea51d5e0658c028eab401c288900c8b231644839415782ae10ca3a8c68b0d02444a3a7c04511511d361e894128df3198c33486f88e971a1c3408eb08e93504405c47478d0a3a723a1c42105ce0f1a3a0d0290cfe4082264c01709911cee2ce84268ac315847a7473980122c2a04dc2e71d19006600c809a8abf11442af4737a11219f483f47358cfe3be228dc4730a6e48d21c5c51b07151cce33e90ce8abf08b42af4721a35216642a8446388c6461a38cca1104dd1c5e065909683b3042459f81d8806b00d405c470f89364dbc13046498d162742194c3290c911c36812867d20411bde0638f6e8cef19dc37b42958e1a0a54869470d8d161a0488246f78dee418a33bc68b0d0a417a2aac55522161a1433b441b8192106a385d0df0cfe435a384d0630cfe416a275c68109d51926324936321dd1c1e3408687206d1c0e340868722010ca634383288df71a0434390808def1a1c848445b8192116a2cac2e101f908fe20383a283b7092c0c486f6816b19ac11f40218d62544c0ed80212542165405a46f78056023c04389f10389192634386488ddb032c80846e38c02177236fc0c51e291b5e06180c71d8d0ca634583288d9b032c0618f208a33146486d46bda72e4b5a324c6850cfa43a231dc6570cb615022f9c6750f761b722dfcf1d0b03032c77c45798c760a049bd4569a9de05d229fc2e70a7d1576358855d05a203ea29fc5bd01f61ac424e45158c9e18ac319819e815b195432785dc807702b401d449b87a64912226c56b08420c7424d85bc86bf13a422692be808f14ec02382b523520d7a289c189121a247a27dc0c905b91286173948481374e742b982e701350e063248eda86034e74180939e869b15a47f041cf813a07e40744157903e01ca05cc0b90b7e02841a640b98b7e02847d385bf014202e400c9070817316fc27d80a18af202842df83cf00060e042f981cf23c200ac20e868308961a3406290851df2055c05c443f8d0640220e7c0a10b7e073c28a441d8d0638721c0c09d098d02862bc853f0b7e073c1e7800309421af436691e1005602847d58e011d3610fc1e791e10cfe3ecc20e919f07021f847da85b114ee144c287815f22cd10fe22583cf1f5a19d433f8fb3087e2364a5582ee81430f3c2df9311269a160405086750446100c36b86df01a645542d8908f0fc20baa36fc0c5021237ba36bc6530896034c8a48e87091e4222366cf551e6619fc00c8f5c8d7b0f3c7a68fa3209a4784988934d03ae385433a8223038e413c9c982012632121c33f84010eee414a250c3cf000614fc2df81cf0d7a1b34988934d094219e41208f47201240348f085111c1e0fd42d8867f20221f8480746cd9e6600c47c844a1879e000c250803120151af67a6803120011aee712867f1c39194e710864b8cfa387229fc5bf039e02741e78f531f52412c988934d0cea360c11191e120ea00c470d85810a7e401a2dfc579019616fc04e85450c9502e6084938501720ff2325c5bf039e0b741e791e10c96032c32940b989c6))))) (q (q (q (ReplayFast.packedGroup 6 0x112473192db0ee5065e0c6807320ce1a3c29490c8831b05ec0398079031a065c06586832105065e2d88197043e1a0c20d93e3088e0bba0cbc0cb0b621dec347905d249a132a0c6c68f00e6032c82b817f819211920bdc073087a045c83e843d0d1e4384063924d1f05045e341843d0be9036603c80d90b8a05ec0cb807305621d4c08b85b10d1a40fc3bd904282f705fc06cc43f200e01cc34780d9203d05562d180f8823f10f437640f982b600941c8925481a30af410d81b680f301cc00e868300f21d4c15880f880f30344347868d02f601e4039801d023e0ac42e281b72166430c86390a103fa16c42468327249a3d9208fc683003a03e685580cb20990346341801d087a42fa03cc01d0bd501ce21e801d00e601e407c818d07d2047c0aa80d1033a16c43bd86831c9906763418e50823f19d421e81b9033a1e0c341868f0a4e444486b87b7060a1ddc7bc8227023e3a920cec19d0b62046c8aa82ef0d061a3c34488b308064494873912b100212dc10093011d65067621e86830f1244c48948511019208048a18f8b112a047c42f93011d6d06362d085450cea10f43418eb91cf2067428884511132103a07cc01d087a01cc03c817b01f200740c686831c51063621e801d0a8e1a0c85d8c51089e1edc08d93eb250d05ee00e85e680f317ac091807907d21e042d882ef0d0640e203cc683205901ce03985c500f205ec0c682290ab20ac40db81fd0b8a112c18f830087bb0c9c2db8a74863f011442d925926021a343478f811d5a047c86f418d831a01cc2e281b905210636114807900e60ac40db81fd089606342e28301887a0c7a114c0730b8a17820bdc0730b8a065c0bd807900e61714114868d1c2508a615881b703fa112c0bf818d8b621d3ca3c417f8b8a10f4346904482f701cc2e281178d1a40ba03cc073003a17142f74073887a01e408b868f00e6424c830907920de388c2d880b9089651e46e888a91126525484140738d1e10f408b807902f601cc70d905920ce1a34180907a80e71444039841d0a2210f422583f5085e16c424390650d1a4e7c84a40739c32415c0398e81023e28b2039c785044e024c3469071273e4e74243840300e60f74449881c82f740448028755200e383c0abc5b107e9045e06580d100f21a3c08b80cb02ae05ec290811f01d105ee21e844b037205ec191852101724b6c17893c70ee607ac753822903fa06dc0d98b9126f105ee870868d060244820abc43d21fa432471d83230172377c06382dd023e3a8c113868d22d2024c87d885d273e457c27e411781963844815901f0d1a0c0481a4079803a1a3c03c90471c2a412405c8117023e05ea08bc01d1b8a10f482a904b0b620f3c80081b91cfa05fc0498689031a055c828904f090e0c649cf873080f31a3c03c801d0196425c08f937c80f31a3c00e81170b3e10f400e81b9019642d49978e93212e4f1c34680b910ba42cc6ea915f00f24e7a2bdc4510af5163620686e9113652b22bdc2010b9a39d2296c44b014509e613c8221077e078221ec43d013a43943f0814c8a1314b430b443d8a1210f40dc84ef0765142621e857b098d10f62bd858d056249bc28480c90fc210f22a7c6830a9d16360dc8e9b0fc216323c2c0b91b911be618983c9031f063c375461b803a186a322d0490012414230dc6830d1e42622e2c2b1095916d60638f808af715ec06585b503720eca2dac051079e171206cd24d01b114a60638465a49a0b7222bc0c727a63df21f4c449089605521f0c18b01f90ed63ee81b2871311840f042ed819642ca126c24d0322021a131c6a70fd21e6c3dd86da822f045c00ec01d04c619ec294426385da0074131867b079a06e42c688d91d350e16298953885db0bb40dc83ae835b19ec23b821f040a526c8d981ad03c10bde0c187e308e90bb61e6801d0cf623640658524845308a49f84217842e16d43ee40e181c2005c0314277883641ca131c72d0555060612d86f908ca06049eb40a58a56027439d8277239e0fa4332864522f5007600e809d029a115c00e407f80a2416a00ec1b9039e098c1e6920f00fe098c0dc801d05ee149a00ec67b0082146c35283a5014a186c10882ed08da1184a2881ad003a078217bc07f05ee06e4131867b113e0e141f0807f03f2132a1c2c2630cf64d2403f89d907120c4c1c284cb05620ed2284c0c90a111ade06484808d6b032c834459b89163a12258c6b7233e4d9c18a426389621ad4131859a8eff1a0c34790ca8aef1a3c2bb477d8ce61b3e28d838a896301fc25845e98d0617a22fac0cb210d166e2dd83d902990eae0638f7c86430a7c28d853b22d62204914921f05820eac36783208963098c2cd826309621a3c065905c8b371a3c86c44b184c60f641d8c68d0d1e43b217bc6830d12448a155c2b105ed098e33d81b9079a4b2c1d884b10a360a7c1c582ab23fa098c15885f5018e45d22a7c0c91e950aae0dc82ab0f09098e33d826287174d9c1c594ef2a710aae33d82b129a6061c18582cf055603d4a1180fa896306e42cd84b08997032c0648f56896306e429386830123032c83f407f879a024403f924503720e1c03f43e18cf62044158826384c6534a1c3ca7900122bea17bc54f05310bc61918e74839f0f841c3407f80fe0bc40e7426388c2061a0e7ca8500fe098c0e782f1879a483a131c67b00fe) (ReplayFast.packedGroup 6 0x19a40d48b8f04fe0c4c19c92fd153d0bc61a289532a76169a172d56102260fb41f742dfa9ea25048e74297806a0a5a140c68d0d1e40d422c901e812b0b7c140809485bf025401a82c5818a0a5e347856685070aa4a4b428188b200d406282358d1a1a0c794422988e60da204ac68f012a0b7a113d2d30456534a0fdc67b04860dd40f041f3a3a617720f0d49d293e0fba0d6c6750359047608e8e74837f0aa418941ad86261eec4eb41a9804a05441a2857d2926254c54f8197072a0c4a0cec1ad053d06669f98062832b0c4c3ee89d6812b1a3c341809d006a05348728f11032a02540608480832b0274057814c80ff030c03f417b818e3b12099c0cb272101fe099807e82db11cc29a83ee82ab19840a0414f829e03140b691fd1cb1053e03f91fd1d0504ce8fe8e5a825f032c2e7412981964d62084c0cb0ba903660b6807f8dae06a2026c04d134e3b92026c0cb0a6500d601a809d009a0ac41d0814c809b013401a809d00fd01360268035013a10f40a690e502121aa406c410987a6000c18e856b032a0c74a1c856b07b64b7a06cc3d30785013601a809d003a1a0c347804d213101ce3bc82f0809b1a3c3418035013a416c026803507a6014406c8109228a0274347868d07a647f403983610ded042601a809d07a61a8c33787270299036601a804d01b20f4c8a291fd02121a3c04e83b11c6a14b486641098d1e1a3404e86710892031c0518f6e81b30d9402640d7863a50e431392de809b00d404e804d00ff1a0c347807e809b00d40268091813a0f4c0a6812921c901e638a825909e1013601a809d087a007403c868d0d1e165c8098e912146411c8508323009a0d8484f909b02120c72026c041009901e601a809d00f20f5a026d16b24f6013428483790c46556c30294110bc501e603c8035013a031c2404079806a02741eb8035087a06e4048807901f2175c2d1830f013a1a0c347877f0f12053487290e720420c8c113836121c5024601a93d3013a1a0c347877f029a14b47194073813a06e4344868f27fe500c2968e3680830f4c93d81330a1100d600e8073006a077434180350d1e435c03988110d6d00d601a8683008201446884041806a1a0c0cc85bb006a1a0c0dc843d0cea19e40658e9b210641fc84380090a2229dc834403580e600d43478683275e055486b4035808201cc01a80d680830244341801d21560244341907301221a240398041113e06fc1d540418122035c1e7807326921a24346843d003a06e4a0b8003006201040bd812f029e03640ce85b4829f447488b857324e104be87c90fb033a036206bc14f01230244039803502a9024600e8091025e035a020c3cf0006505c9f38040825f01cc01891cb0c350246039843d037205541e793e7282e000c018809100830844352943500821264a28828107110246346843d0372032c0f08091025d078627d845b0996111450741dd85620634408817f0cca0a6414b832d2a3e03c407682f282ff0ac40c6817e837f009c10793e30c06161413f82670366198c0fb411f806208d408f419da73e4e7417284df0881065e10481b304e607ca0c6d327041e009c5bf86630cca06bca0d81f7052e0bfc0ee94f282ff20441b7817b856e11840da41698062083419988ee82ab1a3c3419380823f07ec0df81f6822f042ca8f40d9846a1aac1a88313041207d2039c0d900e610ac27785e081b30364039868f0d12045c82c800920ed045e34786890d06435c00484568213168c24440d98d121a3c03980cb27a60b12048c2c1245245ac33c80d880f30f041df82bd043630b2039c07300ea02443419073003a10f403980910d0642ac084916b00f2087c33c80d103fa06e429390f5222a112419180c714ea05547bc410982460246039916b00f2087c33c80d103fa0b0421e801d0d061a343478109019641a4843904d20fe1124a0c83dd062202447aa4109a2d6087c16092290cf210f40dc9021207602e406cc71d030e0a0c18685a4812346a407c86eb0a72042203cc073245245ac33c80790d1e1a0c0dc83b30a4a435c38e80b90bee09e203cc07900e645ac0fe82c10cf2007406c8683022e16c408f809125e5047e3478683037217bc283904d1c52426438e83232a9217dc85b40d980f201cc8b581fd0582007408f85b1019640047078091a8f2112c3a740798a8a1a0c35a4073887a00740dc807300f2199404882b1052e0a641c693ef06a60f041df821b02ce50940d792770b32078429e80130c0e018a048c07901221a0c0cc4091887a01e433a816901b21a0c2fa809100a2420a048c5b10ef6024206cc16901b210f403c8073003a1a0c3478bd918a242fc82690990b620c8ca1e8489189505a603986830efe1a6483440d980e6048c2f4924d0a9d01e6039843d00f203640b482b10b8a06dc3a981fd02f6155c346868f2242446c86f844907ba49347c0417b887a0ac43a981b703fa17140bd817f0d1a1a3c89b90f1226a50f42248ebb0236454c980417f85621d4c2e2868d060216c43bd83b1019249347c6417b8b8a05fc2bb416980e606340b490790d1e4374063924d1efd05a60c684c700f203640cb818d02f601cc068843d033a087c114802501f205a431385dc845306343419356833b1a3c19180d1087a031c0ce80f90b46089c92690d8844f112454388b1086106767b48f7b287a)) (q (ReplayFast.packedGroup 6 0x19ac44e800122b20224128839b04a703440ca412d85920f3c1679119079e0f4416782590592199c335889d04a600d414f83ff025a262a167c2cf07a6199c00083d10fde1f740ca83e1036e0dd41c386270dc601821f0c6670fba52040ca4387859e00d41e982c90cce00041e887ef06021f740ca81b7057a0dd41f0416387a600041e8846b0bba058c09e42cf8fc20b3c16486670cd622741c3412d825a3e62167c66725ce0b3a1c3c3d1006a0a7c1e7825904a6106c1ff80cb070d106e1e783d11f223e9c7d2848b1f5e08b44c543e187c2050c7a243998732106c07e810f2545106e1cf839901e909c61e783d104b2029c5ce8001010e18cc25d84dd25da50fa128c2c90002029c8ac80890736094495f827087ff0ffc7e1848f1f950ffe249848b1fad0ff69b9863f1f510f861e983cd1f7e150c4dd413382661d721d3c4491fbd0c361ba830c872700041ca8397010d0e1e1e983cf07a20964520898a85f31a2c7cf42c98cce4c42083c2f9245e041c1d388548423002405c417d8cea084435281b102f9053e17083e080cf0b240a78067089a2c32164c14f00ce1a1c1c3414f8592053c0338019164d08e611c81c6861f0f2c241862b0c9e5332164c14f061e0e4a088ca2303aa0cac20a84170cea4c441fe86c703561eec16484730222145418a43fd81c20a3c27e83b705c216bc01b430f850a027418784fd01d10e4e0338b27055e2c2a1c5c49d0d290c0e0ea86a10cea01a43dd86c0847319d40e2839504aa08640d9414f829e08e41578e7e8473032c2268e98829f3a843a38067829e10840338b0e829f08e40ea867504921eec0db823903aa09243dd86750d3e01a41bb86f10db501fe03f814e8473071ca9182050cea07141208239290e2404189428f8cea465c3dd841b036509ae34081bda71a3a62033c2fb0d3e19d4282809d072606f43a9806703920a3c13580190e6109ae0de952308ad06f6004869f0cea141404e83cf07260fa41c581c9164a5374259826b037a03542b48303299a1dd416d84890e620afc9f0426b842210720dec38b0d3e0e4c0e486750a0a071437081bd07fe1dd41fe952304d50ff604e82db0e6106f61c581c9164a1a7c33a850507260fa42148655036e1d140de438b87d21a7c33a838b07fa1c4436e43fd80120f2c379813087974c3c1fe41b183aa544c0d8438b843a122217dc3cf0cea0e2c23982fa80cf081410f87530d3e19d428283e9049201a4033951128a211c4a2694dc8727131c1e584c90ba22c840658764870f3aa406580c51d12135472e429f897e39bc53284b71cd20e1c73684f9053e0e4c73d84fb14f10e4e2838e57094612fc73785090726399c25f8e6f070e39b425b8e691ce6148414f80c91cc21dec2d889771cf514861c98e6709f312fc73780c509f2395a283c4bf018a39ba25bc521097e39bc532850707b212da283c50708b22e2a290c4bf0a1239ba1c9c4bf072513ee25f8e6f0a22055c6f4924d097e13ec73744f989f22b62284c0c51cad141e25f8b8489f703247304485857a122223bcd8326210a7e01a84fb1ced038614f8753040a1b5423b821f01c2121227ec32b082e288c0ea84150836146c0c582e1062a15bc07e44fb94fa3a7c04e8eab019613ec745444d862e113227dc0c509aa397a278c31704c1131e04e84c709931f8458744c7813a1d2a25fce71006a02743408e6a896f2b2473544ab83ae06d2251c6750ac5126633a95230912106ca4342fb8cea122418c821d05f50eae06483aa822f0efc08b432d81ea03f43b383070659122697a952306260b4424442a98e5a041415487ba881f0b442074489aa4601a40e3445b8056116c13d92ec89030f2418982e1031603d409e80fd0b26044c06d81b6865f0b6c1978465855a0a4a20dc67508351186183830b0369116e25f94c725d911062208f3e88af19e496c8067076911169918e30888303247ef4341866a0d0221fc0c51f8910f60658fc4886b032c6ec43cba36e0f2a20ec901081d106e03487bb25a1103e17087ba87d319d498843dd818a3b420b6c67302da0cac9b38417062a0f6e316918a87af032c7d341ef83de25442a992d287874b749af92d28763030479b43ab81823b621c8c0c31f510e3601a83899daa03147dc436fa55e3f120e8c1d1018e18721b1cfc506a71a047ee4351a2322fb47e343318f420cc219cc53d17110c0604a86790fba4a540ca42ff8d020c0215cc7dd13ae0942104c34b256e160a0dfc209086a06ca04ac1df057100d604a80cb006a06fc17f809d0a91025601a809505fe26ca196c30b03610bfe062868305fe02540619072853f19ec102821f053e11dc36a86a10991067610f836303390c7e3339144861f16241e7807f819601fa186c02317ad0c1606180cb1e490c060658f1c852f1a841e9872b275506fe14b868f037d0a5e17f809d052d0bfe3478683012a030c04e905a837f00d40df42f380e638ca0bdc561018605ea039c7b700e50a0e18987130be506b633a828325ce04140d642a9855212aa16cc67505064b9c16c81ac830f19ec96994d3030e0efc8dd42cf820a0652162c0c51e0906fe34182c521ad06a60d481be83ef16c430c41bf868a529a0d4c7ff04120e6c18984a3059e18420a8c20f004e15f40d4866302a22e0c0fb818d04e206fa0d4c0270afa083c44e949327a2) (q (ReplayFast.packedGroup 6 0x4e433f809d06ce027406590f51c82112c0498a4f0512297a09cc09d001e04e2119c09d0b7219fc1764217876e19d48d984890af104de33a83cf12e221fc02f86a1026e08540d886e123661f3c44287a50f4605042bc81270505085610e83e9081e071c0ea838a836b06d40bb415587ee05520f0c733219506d60f0821d043206d4147820b0fd20ca2105c2d3038e1f9403441e18cea06d41478343031e06dc35081e10cde1e8c0c581ab01b605020f0d197278a0eec1db8001090106d633a803b0b11041608287b282cb037435081050dc21b6c0c781430fce0354273831302ca0c5201dc0dd07a61294095803a831f0eec33a86a10dc2063ca73419188ae0f7c0c7c7e9289501b602f805700da1a8433a87530dc2526c3e782c282ef0a5c21e412580ae47d2083c3f124ea064206ec76f006a017c06e81070d0204920adc6b9249e11b43b8410781ba00d40838fc500be4c12083c15b0a36041c3398385062a03742e887e70545056e06e803500be0ff2092cfdd0203032c7d540dd8ce6037402f83cd0256548c17d828f0202162438441018ea2032c27540dd8ce618f4231845d09c207540e983c901ba11b4239944b06060edc093812503c20504080865d07da03da092c45d09c2074c06e944b060611b4092867326220fc40ad91cf0e7606aa0adc46d0fd61dc206ec45d09c2074c0ea83c9024a19cc38f83f10d420fbc35c8287009618ec18186d9024e1e8c0a080dd0355056631d8286824b19cc31e81250656288c20b8415009607540e9810106060f241db8127028213f40f041318b86392c3428e4e824f0edc1cb849c824b19cc1e6812b00be146434289d480bf1cb422e834903fe19d402f410b80562492082c6e10db6139ca38405f820a042c02f410586924acc973926f24120bf49e992cf020a0aa41898127024a0a8a093c2730365049618986a105061c4c098805c82174b9c3509209040a087c08281270f3e539a02fc6a124de482417e872d06921ecc082829b0f9a1f3c33a87bb021605dc0128205028a049c139827f00be4acc31a93d30e5a19842fb805d047612f2085c349028605040008635263e4acc3fb41078ce610540924103813a3b649b98459070103e604e8196817b1a0476d40a9813a084a053d4030661017635386fc80af056c01280bd240203e405e810700ae193431486250dd601749f191a7036e526c320914480bb015c31486eb0c46174c05e820b014e056c012821b069e134c48f40578b4603e405e8057287a00d49d180a702064f8c10f821b00ba17242ff8b8923524a4c18382c123fa09640c487dd062219045818487010e063421988af1236085404380cb1f723f146e1801302b1017608193e3017a0174054810701f24e8c2ee83150e420adc1e4818f0fb9040e05e805d0152041c07c8057274618048d381030bba0344a4d86f880bb041c07c815b004a471402e821f0c0208cc23d4107817a056c01280ab06be017207cc4f7017b082c9d180a702b6009408580bd238a017410d80f9020e1804328845f0bb9041e012815b017a017410580a70216471410d80f90c02087c966941108f502f6a0880bd0216029c10581b50c0213a4966847b040a041c9f940bd8216082c9d180a727c6093410d80f9020e02f432b865128221772085c1070216085c301825327e64fbc0d9410b82160adc2a84233804a056c1198771062a04345c4423388de017427686b8842b3eb45438fb484174b341054213a1ca0d42105c02504ba082c1388d830cb1082e12e810728224e8c0ad802517121544119820b0426085418982fd057627b45c38b4f0a7908ce2a88b89020e504430193e304a6181c23d93ad0d4a099c11982fd13d909c612e815b021609c419983130416197c30184c3099a19ac8f04271821609740ad8025124a1bd41898ab32441097619f85ac84b3093408393a302b60094375892503160d5c18986570cb6042c15d8338812302741e9809123120d42129c60309d24f8a002c005000509360ad802500ba09ec9f141b5804a06d407c40438a463e64043844b049a00e41e7871d018a3b44021867922d6171491480a104f1010e021943284a30c449aa424d831a19f42918f9d0012021c17785b10fc23e820efcf37018e3e920dac3bf076e1f7415e860c8203474c0804195a4ea06520cbcba71f4906567e781918d023fba0c6cf231f9a02747f180cb1f6211647fe867f1fd9054633d8031068a18dc0cb82f0819f0544158818c81134f4c79d4087810e02247e94087810e0f5c22c80ce825b1edc62f4107800a4782067c3f91fb1029e012815b05624fbc0da8551036e0c2c3ee833b09a60a4a044c09d010f3f0c3408fd480af00148a2405380a62ecc5d886971759014e0298c770d3631aa029c69d18d1004e1d38fd2800b00e40028667079a0f4c16480350026077c230890329320254a4b801b00a6015c2a18fbf0612259c4a789b112fa26fc2fd858b019e041a009c6670cd6227401a83d305920f340008005010e029c18083b50fba06541f08089036e0d6415e841106ea1e2c2a18fbf00b626344d08983137e004c1c1825d24ca253a053c39f010e0f4c1e78398810f000409680a7010e0934044c6670fba065418681b6810f04b4053866700020224128808704e206441294251873a199c335889d05920ae2044c0a70cce) (ReplayFast.packedGroup 6 0x27401380050002029c5088006814f027403c80c3000a2e5203cc027000a000403c80a7013a1c6406c40a78002001401380790cee2844275817a80f300040138005282e3104278817d0cfa1642013c00105b653542d7400782f61a0405d4005800252ec0038027000a083c05a8b6f02ce01e415b857e80f3083c0009327035e198ca0d8068800f000403c80b5000d01e626a8000800f000403c822f000202bc00394bb282e029c08b811f076e08349a4828f22d64bec969860d026a3104145842105ce1d0c02f81f1021a1c1432380cf062a1f440b5837e826b04d4074826e826b198c00094bb048207d41a094b704ea194438d411f815e045c00094bb0afd033e32387f4816b02d490740af800252ec15b82bd0afd029e000866500f308f432c4007813a00041e9920f089a001c194405f88fe02dc2118078800f00041e9920f089a1aac1208489041a4d240fa8665066a1b440d2850c8003000409a807500bd0006000800706a5017e003805f06a6000202fc05f000203240ce405f80be0f340578039241e05a4053811f019e04d60658ba70001033e1e28144814f0004a0b8087031a017c1e683a5241e0a7c24580c507e2033c0a385b10866032c457891b026a2a1c34380a706223b7c2798fae826b3b744088fac819f000402f83cd241e19ec01883f1274206fc12b87e5014d017e06280cb00be3b544088fa280bf505c04380af031a000400386190d16168c2d88147041204d402f40af818a045400080678d02019a048c44906f6015c76e4067815e3b6a02fc7e1031d011e9988fe4800300041e78007008e017c09c8ed903ba482c0e8405f8002011c1e7800700be3b64064920b1d79017e33d817f000e07e40e84047818a03341e780070756482c79d4001800e3f146cf80670122011c7db9417010e015c702844b00be45ac0fe804511520002048c05f000e3f1415a9304808f001c7e2805f008e4c12033c00706dd017e0038fc5255e078ca0b8087000e3f140c6805f1c0a019c0fc813680cf14440334007813a0244003805f1c09001e01c80cf012202740da872f0cf60aac0038ed7055a05441d841b5819e024404e8fa5018e07e479b40d7813a035c3f08212819f033c2d1831d013a0652067c09d01223edc0678e05282e021c1fa850f28720652067c091013a017e067805e815f382402b8f3c81230274a0b8091015e0652048c09d032a1a043938fab00a202420d8cfc500120d320d4c0c91e863e3c34580091e6d06763408f3c832303149b28ede826f04dc7db412b82563fa20c7c2f51f65055670380571db1051e0a38fd1013a055208fc6ab023d05f636685de82ef08d41c041078d1e041a093c3b9024d002e0058320812b02544514165806a021a0aacfe71fa2032c7da84591ffe19fc7f841478d023fc20a2c63705e219a40d44139813a04e42e081d082730774081c0c5020504de7c9809d1f724c1c0ee809d071104ae33e8ff2824b288c0e9822708a6153208dc1a7038e284c0e2410584aa039c0e9895081bb0f141df822129350356319862f080102ee2fe80c708cd019e0ab8066812f003c7d240679fa2084c3f082a08003021c225800100ce3f1408d8fd10e4a0a82033c0010e4e0a82000c0870896000404b80671f8a02ec33786ab0146029a05dcfc9089600040338fc5227a225c475889511ce10c42d1850b0a1e19e40c68fc706a249d47e787e11fa21edc30586910e79025e043844b00024eea033c4310b462c2408d8f371fa200c41a588fd02864b8c1be40018862168c000866d07a63f14584811b1e6e3f4403386d306963f240fe88fd02861ed40a3881b0d8901b60ce80e080bf077c0928fa4807701b41f8803b00be00d42e881390c6101b601d805f006a019c0be8ba680cf017c0bb8fa4807700ec33a80d500ce465c14783c9073e09b2033c03b0cea03541e8873f230e2ff421b80970bb6063c05d8144807719d401d806d043a122406e83288077041401d821d01ba0354095831329ae019c02f824904dd04ae8cb8214820b03540c7406d81aa063c01dc0dd00da00ec2528136807704ac01d810501961224601413782aa06da095c05f01ba00ec275810580be03740dc86a10272041436e87090af2548c0d88282820b06e409c805f026e1c2201dc05f01ba06e435087cf0dc204dc01d81b50e1100ee02f86a10f9e1b8406e803b09d5037606a806d01ba1a84095872504160f4408241458d421ecc03681450cc212241df821d04c605943778bfc831f0f240a7c2d10bd9041610e87cf066e041206ac21903a606ca01dc67501ba01b406a83f100760a3c0db87e5031e1f3423e87e90ca2053c0aacdb10bb205520a7c575029d00ee33a803b01860bfa036c67500be015c012821f040a1d4c9e2806d2936074c1e48191058605844928a4a832308140e9821f032105f602880cb02721a1c3408feb1fba0d8408341398d4206d41e781390e4a125a09cc1b500ce02741d7406780ce04de33a83e901ba1a841e58137078208743e786db0dde512a09bc0dd079e478409b83e9079605f4a4f81390066176c14e80090886050c11c855d03a60f2209cc3cb09ba0f3c06a94cd091247f4a35413787d20f3c001828f006600ac1db8489061d019e1e789710ba20fa406e9187026e015c001828f00560eec1a184e100ce02dc10b81a70466)))) (q (q (ReplayFast.packedGroup 6 0x394147810503de089446c802d0d5217c2016c02b259619ec0f98037028205e404286810116035c037802c81af00ac4b740858056021406b844500df024c008880b00dd03961ce842081b70b9c03340cf80ce0b9c015807300ce1ae4927853102920074000804f0cf6056c11285370786111c21092cb03de00dc06780db03361f943f0810481b703bc07f40d7805606f2067c02b00ce1084111801d0002013c26c806d0a7e0af41bf81fd019e09ac045c02b0115033e01580cf0d0200b406b81e910c620648a892eb270e38f206bc02b0f19033e01580850a2e00ac0f4886310324bac2224085805610d46e3407380ce0b9c2b885aa80db019c027801d0002472c0368073010a00dc067856d01aa16f2067c0850656105433d838501524e7a042c3cd23fa0a2a039c0671446074c19584150cf6472c03980cf096a216404287710c3e072430780eb057a0012067c02b00e601b4033832b082a19ec1c291cb009e00740008037015212cc0d080cb09aa09ba054c4c1062a1dc40af848501d501ce03680670656105433d83851446472c027801d000210044ed83150ee2146c8e99293024a183c07580e5057a03bc034814100e501b619584150cf60e142fc84010ade1dc40a4929280cf019c33d80a9001217e49cf82a280cf02a400e804f000219ec03383d905620a8c367818680cf00740368067017b032c318406781520074043804f00da032c70080671d3637043be8fad273e49ac2438615053d02a600e806d015202ee1ec80b480cf007400083d500ce3e42057d3d31e6502a6065819680db00ac00e83b31fba00ac00e83d9001e3ea202fc02b06c5013e33d83cd009e02a402f88d905ee084a02fc0a907b2007402781cf031a01b433d80d100ae051c3ec805f09fe00a48e5821280bf00ac000835508d63d1402f80af1e623e6c192812c815f00ac19180cb18be1edc7ef405f80563d14235800100be3e42054c02b003a013c0e7818d00da19ec02b8001016a148c1d982a3287a10640c1800908ea193425983c30fce051c2358f450196017c15882ab29a619a497b83e50df9017e000835500be317c3db8fac81030324601404f80d64b0c07084130cf6034402b801d00020f342449411009e0ca458d853f0e8601a42b887e5015211bc94986b9024213b403181fd01021c1c386408181021c0c0f040818056127c0648c0321ba43841278081091a4362054c73b123101ae33d80d11446060c0348475024e15bc2ca4067819a019c00e83d909aa148a033c42b00861a3c346901308b2406a021c0431dce13547c9404380d6019c02180911da1010e02b84d5291237fc0218f9480d700ac774806b1f2e1364267406b8056048a033c02b00d6019a04ec4d501233bac33f82af1ddd019e015806705023e5a033c0c900cd01ae26a806a80cf00d4798405f86460c9c799402b813a00ac03380b48057017c0a9802b006a019c07c405f80ce0d949b7805e80cf024403340a7804a07540e980690fba05845b740678ab60274033802b0e11019e2ad8066814b189425d40a388a208041f98407112a05c442f811c81231c3c226407389ae00da033c02b09d5017e04e80d70169010603483b4807b08dc1238312805700ac02f804100a2019c01e810680cf017c01a80a3008202ec0b283d3005647f414f80a7028e122c02b80c3014a01cc191809100ce080478940a7813a102c2b581948123464c0488bda814b01e47c980af1bfd01ce028805f008202a41b0810680bf010404e80a3017600ac1e991fd062e014498880a50d16015c14a87610d023ad47278de7091608fa020c0a30056014404e8073062e465c020849906510106028802b00e64c4405180a50082027418b80570176017c05380bd09120af40ae81b701d607f428780cf064607ac14a8863242a036c87182f321cd036e33f90a10bca3772067c079013a1d0205ec05f00f21acc1e9866f09c2074c05e81b7057a01a4002818b0356153407e80db0a06050205ec3d323fa015c03c81a70456481c07380e301d6072407685010281017e98880a507a647f402b809d0e561254252813f07f60c5402f81d309b501ce051802b0082015c05d803500a201e404e81651f8e38140c68f95017a3f2433e80731f9612947e840bd806a02747e380510cfa3f2c1b081948057028c01a80c3013a00ac76b936f089a0a92015c035018602f40618aeb014600ac22681cc8177028c0198aea8147045c34080bb0146033caa3818104b614ac96581e5249e10e42ce82450aca0522067c0c71ec6028c028915b018e3e2c03c828506aa028c1e98003005e504408b803500a2031c04e8f3d1e9637ec7329311064636fc21181a30d0e024c52e89d31f0902ee142811f0175028e08b80350186031c16e80a31d7a098410340a3822e014406380cf006a028c01e8184814700d479a80a30e4e0612051c03507a61a1c7a083191e7e11240518184819f033c08b80c703ce047e3408117806a031c04e8f370922033e130849b089902d60a6819480cf030c0638066815f01e422580a305f1029e01a8147013a0c5c0538264814b02741e995470a56493c2728427014a06eca9b40a7862e1a2c3b64079806a0002018c0c30b21009e229842c800f046c3ad400585a20b841894001800a00040138079000e036401888bf0d9a1a1c8e586bc800f) (ReplayFast.packedGroup 6 0x28bc1d940998056000401a8ed908563f7c00987b726ea225444b88e711d61afc39e86911fb9011e015803505660e84023404d80f20132033c37101710136015804d00ce013c80340678056013401a8f97055e133a003ca230656026436381d5082a019c0d5854b00d20afc969851d000e14bc06a856f01ed0266035800a812f288c0ea81d31606009c2a683a881230b6c232404d806a00041ee802b0002013400080c50121021600080c502ed017e00e8041806a010402f80011dad017e0158035087e0106042805f012e0314020409780be0abc000867f0dbd010626a8f10801b199c336804105aa003202fc02b009e017c1579058811b08143a981d50b8d022e96180e080830b3447082ad0081021601580010d7902063dd84050451019e9ce8b1b0d8e128202fc02b003a1c2a027c0c3001f00ac00080cb001e3c7201cc035007101161e893c880730004065802b0c7d00b6015830480433c94061907a803b0074340868f000249b400e86810d1600040108f29055e1602010c0c5003b00ac00086811e3a1a3c1f8805f0ea20abc0184001805a008401c868b0d02022c0008dcd09b2379a000c02b005a00e4027800109b203243a84001803a022c01c86810d0e013c022802d0372000484090091c3a548c051828f20fd00760158039009e045400e8085027500e6015804f0072020403384ae8117031c02740818192013e015804f001e00ac040803907ce013a040c02b0d0202040458f7927a643d2045c0cb009d0206015808b0d020084040804f012e0d9c0158681080e032c9c483a28117013c045808c812f00ac022868106ba013a046c02b0ead022e015802d0042011402781db01d1020602780810056007401c8716810300ac027801d0d0216e2027c01d009e0204340904d010b00b400e84d90ec5020601c802d003a411c26c8346809f01140108039005a013c0338e171e9e371c040905b0cfa417c9e995531636415c73f81cb0b19020601c870880cf1354016404f805a1a2c340804f0d0201140108039005a007426a93d3081213ac83486fb1c3a0e8caa9859a809f3d5426c8f88808b00ac02b8021005a007402283b7284a0af406881670436115c086831f01d606bc29e86570c0e0662022c02d09aa00e4244849f018e03240404043a28a00f41c981c8804300e4016801d269a4834010839500861f7497d82bd03b1010e016838f08ed00e60158039005a1354021896f005619fc0168043003a135401c8019001e3892021c6ad0056010c33f8057003a00b426a80450192006483d404589aa00647ae4043805600b402b84d50d5a09da01cc02b005a06e400080cd007202743c6867f005a06e400080cd003a00e404e80430032403a021c02b001d00e601c802d0372000400e8043008a075c1b89311269a48341f480b9042202849ec822301e62404321801f08061cdc069904d0cfa1912022c02d003a006401c804300ce00b40dc8001239602140048037003a135416584892a460af40ae804f051e038ca7782eb299a080422880f1008a072442d8c9e810b00b426a804304de00b400e8018810300ac3574067805a00745b984d5003209ba021c02b005a007402180190295013e15e815d01d5010e015802d003a2dcc01c828504224bd405b8009019601440078de121ea3a948cb84892156112c0498499057a4b6c23f910d149e0a2473a402d806a00ac03c801d019a013c7cb802d00865162016c079009e00b40048f9d0cfa451a027c02b00ce033402781d100ae4c2c0aa404f8056013c0408087089600b4033825f017a0eca040c02b00ce02047d480c9015d0206065802b018e0222039c72d0e46051c0fb818c80cf00b422c802b00ce0a441d9805701920f8a033c02d00ce021c004806d00e64f4c0d44073805a019c04380090562013c39484f3013204ac188857a80db00ac1a64067805601d40c682b1009e019c33a84a3095a051c0fb83b280cf00ac02782b100ce49bc0ff83110af61102033c02b00ea0634158804f028e07dc7ef857b062213cc1d9404f803a00d431c8035003a013c7d184590059013e00e80cb005600d47dc402d809e1a0c347802d20b6032c02786830d1e00ac86b404f80be013c340802d0201013e0158067005b13bc05a401d8056013c0168413003a19ec20c80bb00cf025c7e3404f805a104c00e83f10d02017c05d8100805b00ac033867b232e013c00e800100da00b4324832900e6122424c92cb057a521c969822704864bdc0fe80eb01c614dc2988085039203b404580370102066c0a0805d077a0cf2045c74d051a08c2042c02b0cf60ca42449487161e088c0e081e910c6216c40c915111d202149e992a3299603f2042c02b0cf60ca4244948703960a5404082df01fa05e4042808b08061ae4223808d1bb64bac719408d8cfe1a4c36190ec8117022c33f8e3900de3772045cddb00de38ca042c75f0d161a043ac912681031944946828680e701b4016832900ce013c5b192e10496523433d9197003a00040028499057a4b4c12180e3040603ac2cc80ed011a12e40ba861e805b00ac036804f00ce002c1e684d9005a47f4aa9849f010200ac262867d0192435a005c67b003a000429d800b04f900b6015807300ce1364036867b009e007400083cd019e100c06d8b1b084250a40e58223084e195c27284df2526)) (q (ReplayFast.packedGroup 6 0x1e401580050cf60f3400480dd001e1ae49498403285218ecaaf800c801f00ac007924f0c76181c008400f80f219ec00480dd000a0f34201942909ca044c006c42701ea071c0e48097094205e424e81cb04460244015807f001e01bc09486ba801300140048215001a11b423980110ed2493a008c02b000a19ec13491dd0a8224641b9400d8056056494940098cf64b4ca4d800906ee0152004c0790cf6526c002832d25a64b2c16382e501f618bc939803700760da4239846d062a163c48c4005803a010419580090cf64c4451181c116c60f348a284a7017e4e9408c92cb0106105c44884b5000a067c15e816b0ee203aa004c2db00020024173803d005900260048e850cfe026a004c04d00f200ac02f80091446070419580172396004c372822d0096003401b8015002241a470c8093148e0b5c38084fd20d50046026801500be004c006822d0dca288c0e5832b0806123c3298093054e004200ac0130cf64c4406f400d879a4784035800c802700ac1e6801323c2115402f832b144601ac36381d30116537c1e691e1038219ec9888a29096604642d440138026005400c805f0012288c0e5832b080619ec988801f2112373c836844f06b5007e03c805f1446074ca6f91cb001200dc0e081cb0656105420b84030cf6025c9888a29090e0ef425980a903f605040bc82e7003e024c008880b00e1007e3108dcc802b01e4015805f2396002401b8a2303aa074c33d803b003e00549bd816d0e6212c41718080803301e402f91cb001200dc51181d30656105420b81fd003200ec1b48473062a007c1ed944a803f017c00481112395006603c804d0056017c8e58009006e288c0e081d30656105420b94df0026080483a90891452031425980a91df5004e17386ba8013013451181cb0656100c8e5867b26220fc400480330052012c36487390026007c10080191c41007e01584cb20e9006602682010c95004e02680132626217440680df0022192a009c02b084a147a007c02b025e2782001c0130006007c000801905b600ac0078ef6803f0b6c00c80c305ce00ba00cc2db018a000406582e70e6a3c02006c02b0045000e006805d0026000400181c703960754018805f03921a5406a8019044605e41cd8193014e00e4010801f02121034037930c8043008401ec67f003d008601580208073013c59040318002000c0e381d500be1a5406a8127093a0cbc0c940278d02007e01580310b7d00562fb8578801b0134009805d002a5234006814f0002000c02f81c916c6088c01e8027055e24d415682930cd20c443cc81ed0aaa161c00f40278056144c06c4015801a053c0018001002a009c15f803d007200ac03c82bf0566036417084890312542c04792f1063614542718045097500e60158015004e0acc0328001079e01fa013c2db002a053c00082c306d6009a017c02b05d1009e1ba810b0056036200ac02b05ce0b6c00a800d0002000c06c81db036e014413740158056000400a802385b6036200fc01d00ae04c200ac01506da0de40854015801a053c001803d08b60b6c015800101b1003618f800d09ae2382006c02b228a00340a7800101b2451408d8b63001a0c7ca08801f004e0054017803b008e049c01c86ca803f008c2a681c9007a0dd402d807b0279005618f811b03662d8c01194110382009c00a91570d9602ac034837500c2172c0a14015863e451408d81b3004600541ba805b00fa04f200ad43d282201a402181272a4602ac05292048007000c1b2806700bd000e0eb8b1b005601e400080950a860dc41f482c90006075c00a934d241a01dc1ca80f1021e017caa88401017200249e984a9087600fc0798d8702de184c18a401b86e2523c16184aa802b00ac04a800106e20fa42a182c90006075c3a48015279e007c38280b3009202c438d93c500a20fac0298590802b0b248f0801b0166005420f864f0b1e16a200dc2c923c2075c00d859d083e027c32b934d241a1ac41ca87dd25f61344031406d88c201dca36405d800200ac009813300560abc0b982c5055e19fc3b5405796e6010202ac6090585011e96c8054807348143128162805f00ac33a821f29364f1402b80250ea600ec04682c323fa0dac1ba814300c216cc05684788027004c000802b0719004e0238001002600d400e81030081004e01a8147005e00ac0268035010e017c1e7800100723b647d492e70e5a25c47ef801300da381c23f820100ba0acc8f892db25f10176026807900563f7c703820100023b842a1842f08d22fac24386ff0dce478c02e8fe080db00ac01a80c1249a3cea017c035028e017c03c804d005600d4a088e0700da370c00493b5005e00cc14f8a411e76024c06384f501323ea2036c02b006a01b4a088e0680db00ac01a8089005600d41d6802b006a01b47f280730d16010204ccfdf09460eaa039c04d005600d41b2829f00123f847ee855f035a3f7a036c04d005600d41b2829f05b23f7c7ee855f0d023f840048040808f01b40158035008e059400e81b080db00040238165003a010400480350321011e01a804700da00040628ded003a0104064924d1d7901b62d88001006a03140fb815728f2003c769818d0a1e22bc03982b31112246c1288298808f00ac00080351db20e4401580350002011c7df802b006a011c0c680990cea007402083cf00da) (q (ReplayFast.packedGroup 2 0x260158003000a0ecc0028084800f00ac1fe4005800a00240038040801300240028075004d0026002921f0a7645ac160800b00b203aa002c0012596002400692c30826001401281c703920f1c363955f249d003600281d5038601e41df83c507724b0c24482548013001433d80092596075c036801a8013) (ReplayFast.packedGroup 0 0x3a010400080350012000c0028459000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33821 : (runProg 6 (evenMask 217) (s33821,get4 s33821 0) p33821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h75 h82 h116 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s33821 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3328,Z7633,(R u65 Z30 65)⟩,⟨Z1105,Z4771,Z1105,Z1105⟩,⟨(R (R Z1817 u67 67) u115 115),Z5543,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2376 112),Z6960,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z340,Z3596,(R Z7719 u116 116),Z340⟩,⟨(R u96 Z1245 96),Z4887,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z5958,Z1974,Z1974⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7120,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z581,Z3847,(R Z7804 u116 116),Z581⟩,⟨(R u96 Z1445 96),Z5110,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2115,Z6313,Z2115,Z2115⟩,⟨Z2841,Z7246,Z2841,Z2841⟩⟩,⟨⟨(R Z746 u11 11),Z4320,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1573 32),Z5277,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z6574,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,Z7472,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3392,(R Z7654 u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨Z1145,Z4796,Z1145,Z1145⟩,⟨Z1866,Z5634,Z1866,Z1866⟩,⟨(R u48 Z2410 48),Z6988,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z377,Z3654,Z7739,Z377⟩,⟨(R Z1329 u18 18),Z4922,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2006,Z6058,Z2006,Z2006⟩,⟨(R u113 Z2712 113),Z7143,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z628,Z3873,Z7832,Z628⟩,⟨Z1483,Z5183,Z1483,Z1483⟩,⟨Z2164,Z6402,Z2164,Z2164⟩,⟨(R u113 Z2927 113),Z7274,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4528,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5314,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2292,(R Z6630 u116 116),Z2292,Z2292⟩,⟨(R u127 Z3135 127),Z7577,(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩⟩,⟨⟨⟨Z267,Z3456,Z7681,Z267⟩,⟨Z1187,Z4817,Z1187,Z1187⟩,⟨Z1920,Z5712,Z1920,Z1920⟩,⟨(R u48 Z2462 48),(R Z7016 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3684,Z7760,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u82 Z1353 82),Z5003,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2027,Z6129,Z2027,Z2027⟩,⟨(R (R Z2756 u50 50) u53 53),Z7191,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z667 u73 73),Z4056,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1507,Z5225,Z1507,Z1507⟩,⟨Z2185,Z6457,Z2185,Z2185⟩,⟨(R (R Z2971 u50 50) u57 57),Z7419,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z967,Z4668,Z967,Z967⟩,⟨(R u96 Z1649 96),Z5433,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,Z6807,Z2327,Z2327⟩,⟨Z3181,Z7595,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3522,Z7702,(R Z298 u66 66)⟩,⟨(R u32 Z1209 32),Z4851,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z5747,Z1955,Z1955⟩,⟨(R (R u112 Z2487 112) u128 128),Z7069,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨Z504,Z3761,Z7781,Z504⟩,⟨(R u75 Z1403 75),Z5066,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2064 112),Z6197,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2785,Z7224,Z2785,Z2785⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨(R u32 Z1531 32),Z5251,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,Z6506,Z2226,Z2226⟩,⟨Z2998,Z7446,Z2998,Z2998⟩⟩,⟨⟨(R Z1040 u116 116),Z4754,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1749,Z5461,Z1749,Z1749⟩,⟨Z2344,(R Z6863 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z7614,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3339,(R Z7637 u116 116),Z159⟩,⟨(R u82 Z1122 82),Z4775,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u112 Z2386 112),(R Z6965 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3616,Z7723,(R Z348 u67 67)⟩,⟨(R u9 Z1260 9),Z4898,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1989,Z5986,Z1989,Z1989⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7124,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R u75 Z593 75),Z3855,Z7810,(R u75 Z593 75)⟩,⟨(R u96 Z1452 96),Z5139,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2133 u73 73),Z6318,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2861,Z7254,Z2861,Z2861⟩⟩,⟨⟨(R u75 Z761 75),Z4384,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1578 32),Z5288,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2260 48),Z6581,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7477 u116 116),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3397,Z7658,(R u65 Z227 65)⟩,⟨Z1161,Z4802,Z1161,Z1161⟩,⟨(R Z1870 u116 116),Z5648,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2431 112),(R Z6995 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z382,Z3661,Z7745,Z382⟩,⟨(R u82 Z1335 82),Z4928,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2014,Z6066,Z2014,Z2014⟩,⟨(R u113 Z2719 113),Z7154,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u9 Z637 9),Z3877,(R Z7836 u116 116),(R u9 Z637 9)⟩,⟨Z1489,Z5208,Z1489,Z1489⟩,⟨Z2170,Z6417,Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R Z7281 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u82 Z922 82),Z4564,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u32 Z1634 32),Z5369,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2306,Z6642,Z2306,Z2306⟩,⟨Z3141,Z7581,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z276,Z3464,Z7689,Z276⟩,⟨Z1192,Z4826,Z1192,Z1192⟩,⟨Z1930,Z5722,Z1930,Z1930⟩,⟨(R u48 Z2469 48),Z7020,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3708,Z7769,(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1381 u11 11),Z5024,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2032 48),Z6138,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2770,(R Z7196 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z676,Z4084,Z676,Z676⟩,⟨Z1511,Z5231,Z1511,Z1511⟩,⟨Z2189,Z6466,Z2189,Z2189⟩,⟨Z2985,Z7427,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4733,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5437,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2331,Z6831,Z2331,Z2331⟩,⟨Z3190,Z7600,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z309,Z3533,(R Z7706 u116 116),Z309⟩,⟨(R u32 Z1216 32),Z4856,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z5770,Z1959,Z1959⟩,⟨(R u113 Z2515 113),Z7097,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3810,(R Z7785 u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨Z1408,Z5070,Z1408,Z1408⟩,⟨(R u112 Z2071 112),Z6206,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2797,Z7231,Z2797,Z2797⟩⟩,⟨⟨Z715,Z4168,Z715,Z715⟩,⟨(R u32 Z1535 32),Z5256,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2230 75),Z6518,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u127 Z3026 127),Z7454,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4758,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1760 u66 66),Z5470,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2348,Z6888,Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7618 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3359,Z7642,(R (R Z164 u2 2) u3 3)⟩,⟨(R u82 Z1128 82),Z4779,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1843,Z5615,Z1843,Z1843⟩,⟨(R u112 Z2390 112),Z6975,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z353,Z3620,Z7728,Z353⟩,⟨Z1293,Z4907,Z1293,Z1293⟩,⟨Z1995,Z6022,Z1995,Z1995⟩,⟨(R u51 Z2633 51),Z7128,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z605,Z3862,(R Z7820 u116 116),Z605⟩,⟨Z1466,Z5145,Z1466,Z1466⟩,⟨Z2144,(R Z6326 u116 116),Z2144,Z2144⟩,⟨Z2869,(R Z7259 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u75 Z767 75),Z4428,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1601 96),Z5296,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),Z6601,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3104 u116 116) u128 128),Z7567,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3434,(R Z7667 u116 116),(R u65 Z237 65)⟩,⟨Z1175,Z4806,Z1175,Z1175⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5677,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7002,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨Z391,Z3668,Z7751,Z391⟩,⟨(R u82 Z1341 82),Z4933,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2019,(R Z6078 u116 116),Z2019,Z2019⟩,⟨(R u113 Z2726 113),(R Z7159 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z652,Z3976,(R Z7841 u116 116),Z652⟩,⟨Z1499,Z5213,Z1499,Z1499⟩,⟨Z2177,Z6430,Z2177,Z2177⟩,⟨Z2942,Z7411,Z2942,Z2942⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4596,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u32 Z1639 32),Z5399,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2312,(R Z6658 u116 116),Z2312,Z2312⟩,⟨(R u127 Z3147 127),Z7585,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩⟩,⟨⟨⟨Z283,Z3509,Z7693,Z283⟩,⟨Z1196,Z4831,Z1196,Z1196⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨(R u112 Z2474 112),(R Z7026 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u9 Z466 9),Z3719,Z7773,(R u9 Z466 9)⟩,⟨(R u75 Z1394 75),Z5057,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2041 48),Z6154,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2776,Z7215,Z2776,Z2776⟩⟩,⟨⟨Z680,Z4100,Z680,Z680⟩,⟨Z1515,Z5238,Z1515,Z1515⟩,⟨(R Z2211 u11 11),Z6485,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2989,Z7436,Z2989,Z2989⟩⟩,⟨⟨(R Z1015 u18 18),Z4740,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2335,Z6836,Z2335,Z2335⟩,⟨Z3194,Z7604,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3568,Z7710,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z4861,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1966,Z5820,Z1966,Z1966⟩,⟨(R u113 Z2553 113),(R Z7101 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3823,Z7794,(R u75 Z548 75)⟩,⟨(R u32 Z1420 32),Z5090,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2079,Z6221,Z2079,Z2079⟩,⟨(R u127 Z2822 127),Z7238,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z719,Z4200,Z719,Z719⟩,⟨(R u96 Z1549 96),Z5261,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2234 75),Z6541,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3035,Z7460,Z3035,Z3035⟩⟩,⟨⟨Z1082,Z4762,Z1082,Z1082⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨(R u48 Z2352 48),Z6907,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R u127 Z3259 127) u128 128),(R Z7622 u116 116),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3378,Z7649,Z187⟩,⟨(R u82 Z1134 82),Z4784,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1848,Z5625,Z1848,Z1848⟩,⟨(R u48 Z2403 48),Z6984,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z360,Z3639,(R Z7735 u116 116),Z360⟩,⟨(R (R Z1305 u73 73) u81 81),Z4913,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1999,Z6041,Z1999,Z1999⟩,⟨Z2646,Z7138,Z2646,Z2646⟩⟩,⟨⟨Z621,Z3868,Z7824,Z621⟩,⟨Z1479,Z5158,Z1479,Z1479⟩,⟨Z2157,Z6338,Z2157,Z2157⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z7266 u116 116),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4460,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5305,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2281 112),Z6618,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R Z7572 u116 116),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩⟩,⟨⟨⟨Z247,Z3451,(R Z7675 u116 116),Z247⟩,⟨Z1181,Z4810,Z1181,Z1181⟩,⟨Z1906,Z5690,Z1906,Z1906⟩,⟨(R u48 Z2457 48),Z7007,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z401,Z3677,(R Z7755 u116 116),Z401⟩,⟨(R u82 Z1348 82),Z4957,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2023,Z6102,Z2023,Z2023⟩,⟨Z2749,Z7168,Z2749,Z2749⟩⟩,⟨⟨Z660,Z4028,Z660,Z660⟩,⟨Z1503,Z5217,Z1503,Z1503⟩,⟨Z2181,Z6449,Z2181,Z2181⟩,⟨Z2962,Z7415,Z2962,Z2962⟩⟩,⟨⟨Z936,Z4652,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5423,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2317,Z6753,Z2317,Z2317⟩,⟨Z3165,Z7590,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z293,Z3515,Z7698,Z293⟩,⟨Z1200,Z4841,Z1200,Z1200⟩,⟨Z1950,Z5739,Z1950,Z1950⟩,⟨(R u112 Z2480 112),Z7042,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z478,Z3756,Z7777,Z478⟩,⟨Z1399,Z5062,Z1399,Z1399⟩,⟨(R u48 Z2048 48),Z6182,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2781,Z7220,Z2781,Z2781⟩⟩,⟨⟨Z697,Z4124,Z697,Z697⟩,⟨Z1519,Z5243,Z1519,Z1519⟩,⟨(R u75 Z2219 75),Z6497,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2994,Z7440,Z2994,Z2994⟩⟩,⟨⟨Z1021,Z4748,Z1021,Z1021⟩,⟨(R (R Z1733 u33 33) u50 50),Z5455,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2340,Z6849,Z2340,Z2340⟩,⟨(R Z3206 u128 128),Z7610,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z330,Z3579,Z7715,Z330⟩,⟨(R u96 Z1238 96),Z4874,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1970,Z5848,Z1970,Z1970⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7105,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3830,Z7799,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5100,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u9 Z2096 9),Z6302,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2829,(R Z7242 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨(R u96 Z1559 96),Z5266,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),Z6557,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3049 u115 115),(R Z7468 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z1093 u81 81),Z4766,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1796,Z5503,Z1796,Z1796⟩,⟨(R u48 Z2362 48),Z6916,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7626,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3333,Z7634,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1115,Z4772,Z1115,Z1115⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨(R u112 Z2377 112),Z6961,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z341,Z3613,(R Z7720 u116 116),Z341⟩,⟨(R u96 Z1247 96),Z4889,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1975,Z5963,Z1975,Z1975⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7121,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R Z588 u11 11),Z3852,(R Z7805 u116 116),(R Z588 u11 11)⟩,⟨(R u96 Z1446 96),Z5116,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2121,Z6314,Z2121,Z2121⟩,⟨Z2843,Z7250,Z2843,Z2843⟩⟩,⟨⟨(R Z747 u11 11),Z4344,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1574 32),Z5280,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),(R Z6577 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z7473,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3393,Z7655,(R u65 Z221 65)⟩,⟨Z1148,Z4799,Z1148,Z1148⟩,⟨(R Z1867 u116 116),Z5636,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2428 112),Z6989,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z378,Z3656,Z7740,Z378⟩,⟨Z1330,Z4923,Z1330,Z1330⟩,⟨Z2007,Z6061,Z2007,Z2007⟩,⟨(R u113 Z2713 113),Z7145,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u9 Z630 9),Z3874,(R Z7833 u116 116),(R u9 Z630 9)⟩,⟨Z1484,Z5184,Z1484,Z1484⟩,⟨Z2166,Z6406,Z2166,Z2166⟩,⟨(R u113 Z2928 113),Z7275,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4540,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5323,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2295,Z6633,Z2295,Z2295⟩,⟨Z3137,Z7578,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3458,Z7685,(R (R Z270 u2 2) u5 5)⟩,⟨Z1188,Z4818,Z1188,Z1188⟩,⟨Z1922,Z5713,Z1922,Z1922⟩,⟨(R u48 Z2464 48),Z7017,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3697,Z7761,(R u9 (R u1 Z414 1) 9)⟩,⟨Z1356,Z5007,Z1356,Z1356⟩,⟨Z2028,Z6130,Z2028,Z2028⟩,⟨(R (R Z2757 u50 50) u53 53),Z7192,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z669 u73 73),Z4064,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1508,Z5227,Z1508,Z1508⟩,⟨Z2186,Z6458,Z2186,Z2186⟩,⟨Z2978,Z7421,Z2978,Z2978⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4688,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5434,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2328,Z6811,Z2328,Z2328⟩,⟨Z3182,Z7597,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3524,Z7703,(R Z299 u66 66)⟩,⟨(R u32 Z1210 32),Z4852,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1956,Z5748,Z1956,Z1956⟩,⟨(R u113 Z2507 113),Z7075,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3762,(R Z7782 u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨(R u112 Z2065 112),Z6198,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2786,Z7225,Z2786,Z2786⟩⟩,⟨⟨Z706,Z4152,Z706,Z706⟩,⟨(R u32 Z1532 32),Z5253,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,(R Z6509 u116 116),Z2227,Z2227⟩,⟨Z2999,(R Z7447 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z1042,Z4755,Z1042,Z1042⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨Z2345,Z6867,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7615,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3351,Z7639,Z160⟩,⟨Z1124,Z4776,Z1124,Z1124⟩,⟨Z1831,Z5604,Z1831,Z1831⟩,⟨(R u112 Z2387 112),Z6966,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3617,Z7724,(R Z349 u67 67)⟩,⟨(R u9 Z1266 9),Z4901,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z1990,Z5990,Z1990,Z1990⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7125,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u75 Z594 75),Z3859,Z7813,(R u75 Z594 75)⟩,⟨(R u96 Z1456 96),Z5140,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2134 u73 73),Z6319,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2864,Z7255,Z2864,Z2864⟩⟩,⟨⟨(R u75 Z762 75),Z4392,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1580 32),Z5289,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2261 48),Z6586,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7478 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3399,Z7660,(R u65 Z231 65)⟩,⟨Z1162,Z4803,Z1162,Z1162⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u112 Z2432 112),Z6996,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z383,Z3663,(R Z7748 u116 116),Z383⟩,⟨Z1336,Z4929,Z1336,Z1336⟩,⟨Z2015,Z6070,Z2015,Z2015⟩,⟨(R u113 Z2720 113),Z7155,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z646,Z3878,(R Z7837 u116 116),Z646⟩,⟨Z1490,Z5209,Z1490,Z1490⟩,⟨Z2171,Z6418,Z2171,Z2171⟩,⟨(R u113 Z2936 113),(R Z7282 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u82 Z924 82),Z4576,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u32 Z1636 32),Z5373,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2307,Z6646,Z2307,Z2307⟩,⟨(R u127 Z3143 127),(R Z7582 u116 116),(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩⟩,⟨⟨⟨Z277,Z3465,Z7690,Z277⟩,⟨Z1193,Z4827,Z1193,Z1193⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨(R u48 Z2471 48),(R Z7023 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3710,(R Z7770 u116 116),(R u9 (R u1 Z426 1) 9)⟩,⟨(R Z1385 u11 11),Z5027,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2035 48),Z6142,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2771,Z7197,Z2771,Z2771⟩⟩,⟨⟨Z677,Z4088,Z677,Z677⟩,⟨Z1512,Z5232,Z1512,Z1512⟩,⟨Z2203,(R Z6469 u116 116),Z2203,Z2203⟩,⟨Z2986,(R Z7428 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z989,Z4734,Z989,Z989⟩,⟨(R (R u96 Z1658 96) u128 128),Z5438,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,⟨Z3191,Z7601,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z310,Z3563,Z7707,Z310⟩,⟨(R u32 Z1218 32),Z4857,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1960,Z5771,Z1960,Z1960⟩,⟨(R u113 Z2516 113),Z7098,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3813,(R Z7786 u116 116),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1414 32),Z5071,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2073 112),(R Z6209 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u127 Z2815 127),(R Z7232 u116 116),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z716,Z4172,Z716,Z716⟩,⟨(R u96 Z1546 96),Z5258,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2231 75),Z6526,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3029,(R Z7455 u116 116),Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4759,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1761 u66 66),Z5474,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2349 48),Z6902,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3253 127),(R Z7619 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3372,Z7643,Z184⟩,⟨Z1129,Z4780,Z1129,Z1129⟩,⟨Z1844,Z5618,Z1844,Z1844⟩,⟨Z2399,Z6980,Z2399,Z2399⟩⟩,⟨⟨Z354,Z3632,Z7731,Z354⟩,⟨(R (R Z1301 u73 73) u81 81),Z4910,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1996,Z6029,Z1996,Z1996⟩,⟨(R u51 Z2634 51),Z7130,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z617,Z3863,(R Z7821 u116 116),Z617⟩,⟨Z1471,Z5146,Z1471,Z1471⟩,⟨Z2145,Z6329,Z2145,Z2145⟩,⟨Z2870,Z7261,Z2870,Z2870⟩⟩,⟨⟨Z774,Z4440,Z774,Z774⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5298,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2275 112),Z6609,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,Z7568,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3436,Z7670,(R u65 Z238 65)⟩,⟨Z1177,Z4807,Z1177,Z1177⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5683,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2436 112),(R Z7003 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z392,Z3670,Z7752,Z392⟩,⟨(R u82 Z1342 82),Z4934,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2020,Z6086,Z2020,Z2020⟩,⟨Z2731,(R Z7160 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z653,Z3984,(R Z7842 u116 116),Z653⟩,⟨Z1500,Z5214,Z1500,Z1500⟩,⟨Z2178,Z6434,Z2178,Z2178⟩,⟨Z2946,Z7412,Z2946,Z2946⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4604,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u32 Z1640 32),Z5400,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2313,(R Z6666 u116 116),Z2313,Z2313⟩,⟨Z3156,Z7586,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z287,Z3510,Z7695,Z287⟩,⟨Z1197,Z4834,Z1197,Z1197⟩,⟨Z1945,Z5734,Z1945,Z1945⟩,⟨(R u112 Z2476 112),Z7032,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z471,Z3733,Z7774,Z471⟩,⟨Z1395,Z5058,Z1395,Z1395⟩,⟨(R u48 Z2044 48),Z6162,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2777,Z7216,Z2777,Z2777⟩⟩,⟨⟨Z692,Z4104,Z692,Z692⟩,⟨Z1516,Z5239,Z1516,Z1516⟩,⟨(R Z2212 u11 11),Z6486,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2990,Z7437,Z2990,Z2990⟩⟩,⟨⟨(R u82 Z1016 82),Z4742,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5446,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2337,Z6837,Z2337,Z2337⟩,⟨Z3202,Z7605,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3569,(R Z7712 u116 116),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z4866,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1967,Z5821,Z1967,Z1967⟩,⟨(R u113 Z2554 113),Z7102,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3826,Z7796,(R u75 Z557 75)⟩,⟨(R u32 Z1424 32),Z5091,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨Z2823,Z7239,Z2823,Z2823⟩⟩,⟨⟨Z720,Z4212,Z720,Z720⟩,⟨(R u96 Z1556 96),Z5263,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2235 75),(R Z6546 u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u127 Z3037 127),Z7461,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z1089 u81 81),Z4763,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1770,Z5491,Z1770,Z1770⟩,⟨(R u48 Z2359 48),Z6909,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R u127 Z3260 127) u128 128),Z7623,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3380,Z7650,(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1138 82),Z4786,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1851,Z5628,Z1851,Z1851⟩,⟨(R u48 Z2405 48),Z6985,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z365,Z3641,Z7736,Z365⟩,⟨(R (R Z1306 u73 73) u81 81),Z4915,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨Z2647,(R Z7139 u116 116),Z2647,Z2647⟩⟩,⟨⟨Z622,Z3870,Z7825,Z622⟩,⟨Z1480,Z5160,Z1480,Z1480⟩,⟨Z2158,Z6342,Z2158,Z2158⟩,⟨(R (R Z2892 u116 116) u128 128),Z7269,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4464,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5307,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),Z6622,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3132 127),Z7573,(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩⟩,⟨⟨⟨Z261,Z3452,(R Z7676 u116 116),Z261⟩,⟨Z1184,Z4811,Z1184,Z1184⟩,⟨Z1912,Z5691,Z1912,Z1912⟩,⟨(R u48 Z2458 48),Z7009,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z403,Z3679,(R Z7756 u116 116),Z403⟩,⟨Z1349,Z4959,Z1349,Z1349⟩,⟨Z2024,Z6110,Z2024,Z2024⟩,⟨Z2750,Z7170,Z2750,Z2750⟩⟩,⟨⟨Z664,Z4032,Z664,Z664⟩,⟨Z1504,Z5220,Z1504,Z1504⟩,⟨Z2182,Z6450,Z2182,Z2182⟩,⟨Z2965,Z7416,Z2965,Z2965⟩⟩,⟨⟨Z941,Z4656,Z941,Z941⟩,⟨(R u96 Z1645 96),Z5429,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2318,Z6757,Z2318,Z2318⟩,⟨Z3176,(R Z7591 u116 116),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3517,(R Z7699 u116 116),(R Z294 u66 66)⟩,⟨Z1201,Z4846,Z1201,Z1201⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨(R u112 Z2481 112),Z7046,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z497,Z3758,Z7778,Z497⟩,⟨(R u75 Z1400 75),Z5063,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u48 Z2050 48),Z6185,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2782,(R Z7221 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,⟨(R u32 Z1520 32),Z5244,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2223,Z6498,Z2223,Z2223⟩,⟨Z2995,Z7441,Z2995,Z2995⟩⟩,⟨⟨Z1023,Z4749,Z1023,Z1023⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5456,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2341,(R Z6850 u116 116),Z2341,Z2341⟩,⟨(R Z3207 u128 128),Z7611,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z334,Z3589,Z7716,Z334⟩,⟨(R u96 Z1241 96),Z4878,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1971,Z5869,Z1971,Z1971⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7106,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3831,Z7801,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5104,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6306,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u127 Z2833 127),Z7243,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z738,Z4240,Z738,Z738⟩,⟨(R u96 Z1560 96),Z5268,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),Z6562,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,Z7469,Z3052,Z3052⟩⟩,⟨⟨(R Z1094 u81 81),Z4768,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1812 u115 115),Z5506,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2363 48),(R Z6940 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7628,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3335,Z7635,Z141⟩,⟨Z1119,Z4773,Z1119,Z1119⟩,⟨Z1821,Z5589,Z1821,Z1821⟩,⟨(R u112 Z2378 112),Z6962,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z342,Z3614,(R Z7721 u116 116),Z342⟩,⟨Z1254,Z4894,Z1254,Z1254⟩,⟨Z1976,Z5970,Z1976,Z1976⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7122 u116 116),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R Z590 u11 11),Z3853,(R Z7806 u116 116),(R Z590 u11 11)⟩,⟨(R u96 Z1450 96),Z5122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2130,Z6315,Z2130,Z2130⟩,⟨Z2844,(R Z7251 u116 116),Z2844,Z2844⟩⟩,⟨⟨Z748,Z4348,Z748,Z748⟩,⟨(R u32 Z1575 32),Z5281,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),(R Z6578 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,(R Z7475 u116 116),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3394,Z7656,(R u65 Z225 65)⟩,⟨Z1151,Z4800,Z1151,Z1151⟩,⟨(R Z1868 u116 116),Z5641,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2429 112),Z6990,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z379,Z3658,Z7741,Z379⟩,⟨(R Z1332 u18 18),Z4924,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2009,Z6062,Z2009,Z2009⟩,⟨(R u113 Z2714 113),(R Z7152 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u9 Z631 9),Z3875,(R Z7834 u116 116),(R u9 Z631 9)⟩,⟨Z1485,Z5185,Z1485,Z1485⟩,⟨Z2167,Z6409,Z2167,Z2167⟩,⟨(R u113 Z2930 113),Z7276,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4548,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z5332,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2300,Z6638,Z2300,Z2300⟩,⟨Z3138,Z7579,Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3460,Z7687,(R (R Z272 u2 2) u5 5)⟩,⟨Z1189,Z4821,Z1189,Z1189⟩,⟨Z1923,Z5720,Z1923,Z1923⟩,⟨(R u48 Z2465 48),Z7018,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3701,Z7764,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1360,Z5008,Z1360,Z1360⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R (R Z2759 u50 50) u53 53),Z7193,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z670 u73 73),Z4068,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1509,Z5228,Z1509,Z1509⟩,⟨Z2187,Z6462,Z2187,Z2187⟩,⟨Z2979,Z7422,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4716,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5435,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2329,Z6829,Z2329,Z2329⟩,⟨Z3184,Z7598,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z300,Z3525,Z7704,Z300⟩,⟨(R u32 Z1212 32),Z4854,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨(R u113 Z2508 113),(R Z7076 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3763,(R Z7783 u116 116),(R (R Z507 u66 66) u73 73)⟩,⟨(R u75 Z1405 75),Z5068,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2067 112),Z6202,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2787,Z7227,Z2787,Z2787⟩⟩,⟨⟨Z707,Z4160,Z707,Z707⟩,⟨(R u32 Z1533 32),Z5254,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2228 75),(R Z6510 u116 116),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3009,Z7451,Z3009,Z3009⟩⟩,⟨⟨Z1044,Z4756,Z1044,Z1044⟩,⟨Z1755,Z5468,Z1755,Z1755⟩,⟨Z2346,(R Z6870 u116 116),Z2346,Z2346⟩,⟨(R u127 Z3250 127),Z7616,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3352,Z7640,Z161⟩,⟨(R u82 Z1126 82),Z4777,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1834,Z5606,Z1834,Z1834⟩,⟨(R u112 Z2388 112),Z6969,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3618,Z7725,(R Z351 u67 67)⟩,⟨Z1281,Z4904,Z1281,Z1281⟩,⟨Z1992,Z5994,Z1992,Z1992⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7126,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u75 Z595 75),Z3860,(R Z7818 u116 116),(R u75 Z595 75)⟩,⟨(R u96 Z1457 96),Z5143,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2135 u73 73),Z6322,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2865,Z7257,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z763 75),Z4396,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1599 96),Z5290,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),Z6594,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3101 u128 128),Z7481,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3432,(R Z7661 u116 116),(R u65 Z232 65)⟩,⟨Z1164,Z4804,Z1164,Z1164⟩,⟨Z1873,Z5658,Z1873,Z1873⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6999,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨Z385,Z3665,Z7749,Z385⟩,⟨(R u82 Z1338 82),Z4930,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2016,Z6073,Z2016,Z2016⟩,⟨(R u113 Z2724 113),Z7156,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z647,Z3879,(R Z7838 u116 116),Z647⟩,⟨Z1497,Z5211,Z1497,Z1497⟩,⟨Z2172,Z6422,Z2172,Z2172⟩,⟨(R u113 Z2937 113),Z7284,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u82 Z927 82),Z4580,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u32 Z1637 32),Z5375,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2309,Z6649,Z2309,Z2309⟩,⟨(R u127 Z3145 127),Z7583,(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩⟩,⟨⟨⟨Z281,Z3467,(R Z7691 u116 116),Z281⟩,⟨Z1194,Z4828,Z1194,Z1194⟩,⟨Z1932,Z5728,Z1932,Z1932⟩,⟨(R u112 Z2472 112),(R Z7024 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z459,Z3713,Z7771,Z459⟩,⟨Z1388,Z5044,Z1388,Z1388⟩,⟨(R u48 Z2038 48),(R Z6146 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2774,Z7199,Z2774,Z2774⟩⟩,⟨⟨Z678,Z4092,Z678,Z678⟩,⟨Z1513,Z5233,Z1513,Z1513⟩,⟨Z2206,Z6478,Z2206,Z2206⟩,⟨Z2987,Z7434,Z2987,Z2987⟩⟩,⟨⟨(R Z1010 u18 18),Z4736,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5439,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2333,(R Z6833 u116 116),Z2333,Z2333⟩,⟨Z3192,Z7602,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z320,Z3564,Z7708,Z320⟩,⟨(R u32 Z1219 32),Z4859,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1962,Z5800,Z1962,Z1962⟩,⟨(R u113 Z2518 113),Z7099,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u75 Z544 75),Z3816,Z7789,(R u75 Z544 75)⟩,⟨(R u32 Z1418 32),Z5073,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2074 112),Z6213,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2816,Z7235,Z2816,Z2816⟩⟩,⟨⟨Z717,Z4184,Z717,Z717⟩,⟨(R u96 Z1547 96),Z5259,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,⟨(R u127 Z3031 127),Z7457,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4760,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1762 u66 66),Z5476,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2350 48),Z6904,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3254 127),(R Z7620 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3373,Z7645,Z185⟩,⟨Z1131,Z4781,Z1131,Z1131⟩,⟨Z1845,Z5622,Z1845,Z1845⟩,⟨Z2401,Z6982,Z2401,Z2401⟩⟩,⟨⟨Z356,Z3635,Z7732,Z356⟩,⟨(R Z1302 u81 81),Z4911,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1997,Z6030,Z1997,Z1997⟩,⟨(R u51 Z2636 51),(R Z7131 u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z618,Z3864,(R Z7822 u116 116),Z618⟩,⟨Z1476,Z5152,Z1476,Z1476⟩,⟨Z2146,Z6330,Z2146,Z2146⟩,⟨(R (R Z2888 u116 116) u128 128),Z7263,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z777,Z4444,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5303,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),Z6610,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,Z7569,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3437,Z7671,(R u65 Z239 65)⟩,⟨Z1178,Z4808,Z1178,Z1178⟩,⟨Z1899,Z5684,Z1899,Z1899⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7004,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨Z398,Z3672,Z7753,Z398⟩,⟨Z1343,Z4935,Z1343,Z1343⟩,⟨Z2021,Z6094,Z2021,Z2021⟩,⟨Z2734,(R Z7161 u116 116),Z2734,Z2734⟩⟩,⟨⟨Z658,Z3996,Z7846,Z658⟩,⟨Z1501,Z5215,Z1501,Z1501⟩,⟨Z2179,Z6442,Z2179,Z2179⟩,⟨Z2958,Z7413,Z2958,Z2958⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4624,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u32 Z1642 32),Z5418,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,Z6677,Z2314,Z2314⟩,⟨Z3158,Z7587,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z288,Z3512,Z7696,Z288⟩,⟨Z1198,Z4835,Z1198,Z1198⟩,⟨Z1946,Z5735,Z1946,Z1946⟩,⟨(R u112 Z2477 112),Z7034,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z472,Z3735,Z7775,Z472⟩,⟨Z1397,Z5059,Z1397,Z1397⟩,⟨(R u48 Z2045 48),Z6174,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2778,Z7217,Z2778,Z2778⟩⟩,⟨⟨Z694,Z4112,Z694,Z694⟩,⟨Z1517,Z5240,Z1517,Z1517⟩,⟨(R Z2214 u11 11),Z6489,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2991,(R Z7438 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u82 Z1017 82),Z4744,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨Z2338,Z6841,Z2338,Z2338⟩,⟨Z3203,(R Z7606 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z328,Z3572,Z7713,Z328⟩,⟨(R u96 Z1235 96),Z4868,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨(R u113 (R u82 Z2555 82) 113),Z7103,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3828,(R Z7797 u116 116),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5092,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2084,Z6298,Z2084,Z2084⟩,⟨(R u127 Z2827 127),Z7240,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z721,Z4220,Z721,Z721⟩,⟨(R u96 Z1557 96),Z5264,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,Z6549,Z2236,Z2236⟩,⟨Z3041,(R Z7462 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z1090 u81 81),Z4764,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u51 Z1773 51),Z5492,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2360 48),Z6910,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R (R u127 Z3261 127) u128 128),Z7624,(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3382,Z7652,(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1139 82),Z4789,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1853,Z5629,Z1853,Z1853⟩,⟨(R u48 Z2406 48),(R Z6986 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z366,Z3642,Z7737,Z366⟩,⟨Z1307,Z4916,Z1307,Z1307⟩,⟨Z2002,Z6050,Z2002,Z2002⟩,⟨Z2648,Z7141,Z2648,Z2648⟩⟩,⟨⟨(R u9 Z624 9),Z3871,Z7828,(R u9 Z624 9)⟩,⟨Z1481,Z5163,Z1481,Z1481⟩,⟨Z2159,Z6346,Z2159,Z2159⟩,⟨(R u113 Z2921 113),(R Z7272 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4488,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5308,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2286 112),Z6626,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u127 Z3133 127),Z7574,(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩⟩,⟨⟨⟨Z262,Z3454,(R Z7677 u116 116),Z262⟩,⟨Z1185,Z4814,Z1185,Z1185⟩,⟨Z1918,Z5702,Z1918,Z1918⟩,⟨(R u48 Z2459 48),(R Z7010 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z404,Z3680,(R Z7757 u116 116),Z404⟩,⟨(R u82 Z1350 82),Z4971,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨Z2754,Z7189,Z2754,Z2754⟩⟩,⟨⟨(R Z665 u73 73),Z4044,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1505,Z5222,Z1505,Z1505⟩,⟨Z2183,Z6453,Z2183,Z2183⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7417 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u51 Z943 51),Z4660,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1646 96),Z5431,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2319,Z6784,Z2319,Z2319⟩,⟨Z3179,Z7593,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3519,Z7700,(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z4849,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1953,Z5744,Z1953,Z1953⟩,⟨(R u112 Z2483 112),Z7049,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z498,Z3759,Z7779,Z498⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨(R u112 Z2058 112),Z6190,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2783,Z7222,Z2783,Z2783⟩⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,⟨(R u32 Z1522 32),Z5245,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2224 75),Z6501,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2996,Z7442,Z2996,Z2996⟩⟩,⟨⟨(R u82 Z1027 82),Z4751,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5459,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2342,Z6854,Z2342,Z2342⟩,⟨(R Z3208 u128 128),(R Z7612 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z335,Z3591,Z7717,Z335⟩,⟨(R u96 Z1242 96),Z4881,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1972,Z5879,Z1972,Z1972⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7118,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3832,Z7802,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5106,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2110,Z6309,Z2110,Z2110⟩,⟨(R Z2836 u115 115),Z7244,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z739,Z4288,Z739,Z739⟩,⟨(R u96 Z1561 96),Z5269,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),Z6569,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,Z7470,Z3054,Z3054⟩⟩,⟨⟨Z1095,Z4769,Z1095,Z1095⟩,⟨(R (R Z1814 u67 67) u115 115),Z5537,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2364 48),Z6943,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7630,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3337,Z7636,Z158⟩,⟨(R Z1121 u18 18),Z4774,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨(R u112 Z2385 112),Z6964,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3615,(R Z7722 u116 116),(R Z347 u67 67)⟩,⟨Z1255,Z4896,Z1255,Z1255⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7123,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z591,Z3854,(R Z7807 u116 116),Z591⟩,⟨(R u96 Z1451 96),Z5125,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2131 u73 73),Z6317,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2853,Z7252,Z2853,Z2853⟩⟩,⟨⟨(R Z749 u11 11),Z4364,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1577 32),Z5287,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),(R Z6579 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,(R Z7476 u116 116),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3395,Z7657,(R u65 Z226 65)⟩,⟨Z1160,Z4801,Z1160,Z1160⟩,⟨(R Z1869 u116 116),Z5647,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6994,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨Z380,Z3660,(R Z7742 u116 116),Z380⟩,⟨(R Z1333 u18 18),Z4926,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2010,Z6063,Z2010,Z2010⟩,⟨(R u113 Z2718 113),Z7153,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z634,Z3876,(R Z7835 u116 116),Z634⟩,⟨Z1486,Z5203,Z1486,Z1486⟩,⟨Z2169,Z6414,Z2169,Z2169⟩,⟨(R u113 Z2933 113),(R Z7279 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u82 Z920 82),Z4560,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u32 Z1633 32),Z5368,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2305,Z6641,Z2305,Z2305⟩,⟨Z3139,Z7580,Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z275,Z3462,Z7688,Z275⟩,⟨Z1191,Z4822,Z1191,Z1191⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨(R u48 Z2467 48),Z7019,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3703,Z7766,(R u9 (R u1 Z423 1) 9)⟩,⟨Z1375,Z5012,Z1375,Z1375⟩,⟨Z2030,Z6137,Z2030,Z2030⟩,⟨Z2764,Z7195,Z2764,Z2764⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨Z1510,Z5230,Z1510,Z1510⟩,⟨Z2188,Z6465,Z2188,Z2188⟩,⟨Z2984,Z7423,Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4724,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5436,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2330,Z6830,Z2330,Z2330⟩,⟨Z3189,(R Z7599 u116 116),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z308,Z3528,Z7705,Z308⟩,⟨(R u32 Z1215 32),Z4855,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1958,Z5753,Z1958,Z1958⟩,⟨(R u113 Z2509 113),Z7096,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z508 u73 73),Z3764,(R Z7784 u116 116),(R Z508 u73 73)⟩,⟨(R u75 Z1406 75),Z5069,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2070 112),Z6205,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2793 51),Z7228,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z714,Z4164,Z714,Z714⟩,⟨(R u32 Z1534 32),Z5255,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,Z6514,Z2229,Z2229⟩,⟨(R (R Z3022 u57 57) u63 63),Z7453,(R (R Z3022 u57 57) u63 63),(R (R Z3022 u57 57) u63 63)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4757,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1759,Z5469,Z1759,Z1759⟩,⟨Z2347,(R Z6872 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z7617,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3353,Z7641,(R (R Z163 u2 2) u3 3)⟩,⟨(R u82 Z1127 82),Z4778,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1840,Z5613,Z1840,Z1840⟩,⟨(R u112 Z2389 112),Z6971,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3619,Z7726,(R Z352 u67 67)⟩,⟨Z1284,Z4906,Z1284,Z1284⟩,⟨Z1993,(R Z6006 u116 116),Z1993,Z1993⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7127,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u75 Z600 75),Z3861,(R Z7819 u116 116),(R u75 Z600 75)⟩,⟨(R u96 Z1458 96),Z5144,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2136,(R Z6325 u116 116),Z2136,Z2136⟩,⟨Z2866,Z7258,Z2866,Z2866⟩⟩,⟨⟨Z764,Z4404,Z764,Z764⟩,⟨(R u96 Z1600 96),Z5293,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),Z6597,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3103 u116 116) u128 128),Z7484,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3433,Z7665,(R u65 Z233 65)⟩,⟨Z1167,Z4805,Z1167,Z1167⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5659,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2434 112),Z7001,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z386,Z3666,Z7750,Z386⟩,⟨Z1339,Z4932,Z1339,Z1339⟩,⟨Z2017,Z6074,Z2017,Z2017⟩,⟨(R u113 Z2725 113),Z7157,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z648,Z3881,(R Z7840 u116 116),Z648⟩,⟨Z1498,Z5212,Z1498,Z1498⟩,⟨Z2176,(R Z6426 u116 116),Z2176,Z2176⟩,⟨(R u113 Z2939 113),Z7290,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4584,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u32 Z1638 32),Z5388,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2311,(R Z6654 u116 116),Z2311,Z2311⟩,⟨(R u127 Z3146 127),Z7584,(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩⟩,⟨⟨⟨Z282,Z3500,Z7692,Z282⟩,⟨Z1195,Z4829,Z1195,Z1195⟩,⟨Z1934,Z5729,Z1934,Z1934⟩,⟨(R u112 Z2473 112),(R Z7025 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u9 Z460 9),Z3716,Z7772,(R u9 Z460 9)⟩,⟨(R u75 Z1389 75),Z5048,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2039 48),Z6149,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2775,Z7200,Z2775,Z2775⟩⟩,⟨⟨Z679,Z4096,Z679,Z679⟩,⟨Z1514,Z5236,Z1514,Z1514⟩,⟨Z2210,Z6481,Z2210,Z2210⟩,⟨Z2988,Z7435,Z2988,Z2988⟩⟩,⟨⟨Z1014,Z4737,Z1014,Z1014⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2334,Z6835,Z2334,Z2334⟩,⟨Z3193,Z7603,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3566,Z7709,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z4860,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z5809,Z1963,Z1963⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7100,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R u75 Z545 75),Z3817,Z7792,(R u75 Z545 75)⟩,⟨(R u32 Z1419 32),Z5089,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2076 112),Z6218,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z2821 127),Z7236,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z718,Z4196,Z718,Z718⟩,⟨(R u96 Z1548 96),Z5260,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2233 75),Z6537,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u127 Z3032 127),Z7459,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z1070,Z4761,Z1070,Z1070⟩,⟨(R Z1763 u66 66),Z5479,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2351 48),Z6906,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3255 127),(R Z7621 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3375,(R Z7646 u116 116),Z186⟩,⟨(R u82 Z1133 82),Z4782,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1846,Z5623,Z1846,Z1846⟩,⟨(R u48 Z2402 48),Z6983,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z357,Z3637,Z7734,Z357⟩,⟨(R (R Z1304 u73 73) u81 81),Z4912,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1998,Z6035,Z1998,Z1998⟩,⟨Z2645,Z7134,Z2645,Z2645⟩⟩,⟨⟨(R u9 Z619 9),Z3866,Z7823,(R u9 Z619 9)⟩,⟨Z1477,Z5157,Z1477,Z1477⟩,⟨Z2156,Z6334,Z2156,Z2156⟩,⟨(R Z2890 u128 128),Z7265,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4456,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5304,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),Z6614,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7571,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z244,Z3439,(R Z7674 u116 116),Z244⟩,⟨Z1180,Z4809,Z1180,Z1180⟩,⟨Z1901,Z5685,Z1901,Z1901⟩,⟨(R u48 Z2456 48),Z7005,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z400,Z3675,(R Z7754 u116 116),Z400⟩,⟨(R u82 Z1347 82),Z4953,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2022,Z6098,Z2022,Z2022⟩,⟨Z2748,(R Z7162 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z659,Z4016,Z7852,Z659⟩,⟨Z1502,Z5216,Z1502,Z1502⟩,⟨Z2180,Z6446,Z2180,Z2180⟩,⟨Z2959,Z7414,Z2959,Z2959⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4644,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u96 Z1643 96),Z5422,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2315,Z6705,Z2315,Z2315⟩,⟨Z3163,Z7588,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z289,Z3514,Z7697,Z289⟩,⟨Z1199,Z4836,Z1199,Z1199⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨(R u112 Z2478 112),Z7040,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z475,Z3741,(R Z7776 u116 116),Z475⟩,⟨(R u75 Z1398 75),Z5060,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u48 Z2047 48),Z6175,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2780,Z7218,Z2780,Z2780⟩⟩,⟨⟨Z695,Z4116,Z695,Z695⟩,⟨Z1518,Z5242,Z1518,Z1518⟩,⟨Z2217,Z6494,Z2217,Z2217⟩,⟨Z2993,Z7439,Z2993,Z2993⟩⟩,⟨⟨(R u82 Z1018 82),Z4745,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,⟨(R Z3205 u128 128),Z7608,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z329,Z3575,Z7714,Z329⟩,⟨(R u96 Z1236 96),Z4871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1969,Z5847,Z1969,Z1969⟩,⟨(R u113 Z2556 113),Z7104,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3829,Z7798,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5093,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u9 Z2090 9),Z6301,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u127 Z2828 127),Z7241,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z723,Z4228,Z723,Z723⟩,⟨(R u96 Z1558 96),Z5265,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,Z6550,Z2242,Z2242⟩,⟨(R u127 Z3044 127),Z7466,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z1091 u81 81),Z4765,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5499,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2361 48),Z6912,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R u127 Z3262 127) u128 128),Z7625,(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3384,Z7653,(R (R Z190 u66 66) u67 67)⟩,⟨(R u82 Z1140 82),Z4792,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z1865 u116 116),Z5630,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2408 48),Z6987,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z375,Z3644,Z7738,Z375⟩,⟨(R Z1328 u18 18),Z4919,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2004,Z6054,Z2004,Z2004⟩,⟨(R u113 Z2708 113),Z7142,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u9 Z625 9),Z3872,Z7830,(R u9 Z625 9)⟩,⟨Z1482,Z5176,Z1482,Z1482⟩,⟨Z2162,Z6401,Z2162,Z2162⟩,⟨(R u113 Z2924 113),Z7273,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4508,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5310,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2287 112),(R Z6629 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u127 Z3134 127),Z7576,(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩⟩,⟨⟨⟨Z263,Z3455,Z7680,Z263⟩,⟨Z1186,Z4816,Z1186,Z1186⟩,⟨Z1919,Z5705,Z1919,Z1919⟩,⟨(R u48 Z2460 48),Z7011,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z405,Z3683,(R Z7758 u116 116),Z405⟩,⟨(R u82 Z1351 82),Z4989,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2026,Z6126,Z2026,Z2026⟩,⟨(R (R Z2755 u50 50) u53 53),Z7190,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z666 u73 73),Z4052,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1506,Z5224,Z1506,Z1506⟩,⟨Z2184,Z6454,Z2184,Z2184⟩,⟨(R (R Z2970 u50 50) u57 57),Z7418,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4664,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1648 96),Z5432,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,(R Z6787 u116 116),Z2326,Z2326⟩,⟨Z3180,Z7594,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3521,Z7701,(R Z296 u66 66)⟩,⟨(R u32 Z1206 32),Z4850,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u112 Z2485 112),Z7050,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z501,Z3760,Z7780,Z501⟩,⟨(R u75 Z1402 75),Z5065,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2061 112),Z6193,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2784,Z7223,Z2784,Z2784⟩⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,⟨(R u32 Z1523 32),Z5249,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2225 75),Z6502,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2997,Z7443,Z2997,Z2997⟩⟩,⟨⟨(R u82 Z1029 82),Z4753,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5460,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2343,Z6856,Z2343,Z2343⟩,⟨(R Z3210 u128 128),Z7613,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z336,Z3595,(R Z7718 u116 116),Z336⟩,⟨(R u96 Z1244 96),Z4886,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1973,Z5895,Z1973,Z1973⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7119,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z565,Z3842,(R Z7803 u116 116),Z565⟩,⟨(R u96 Z1444 96),Z5107,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2112,Z6310,Z2112,Z2112⟩,⟨Z2840,Z7245,Z2840,Z2840⟩⟩,⟨⟨Z740,Z4308,Z740,Z740⟩,⟨Z1570,Z5272,Z1570,Z1570⟩,⟨(R u48 Z2249 48),Z6570,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3056,Z7471,Z3056,Z3056⟩⟩,⟨⟨Z1099,Z4770,Z1099,Z1099⟩,⟨(R (R Z1815 u67 67) u115 115),Z5538,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2375 112),Z6959,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7632,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33821 ok33821)
