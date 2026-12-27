import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s13393 : Store4 := (node (node (node (node (node (lf 57349) (lf 16711622809) (lf 69827243663423) (lf 82472901722126)) (node (lf 5570453523) (lf 1679437) (lf 3457353) (lf 130852890460196)) (node (lf 3557138469) (lf 67626206978075) (lf 119857371365406) (lf 1099009158747635794)) (node (lf 11879686313) (lf 16913400012) (lf 8043744278822639026216) (lf 11879686313))) (node (node (lf 2617434119) (lf 8389107765) (lf 2105597) (lf 9224110709665224228886)) (node (lf 117659959279767) (lf 130855844044942) (lf 3318163) (lf 135251071254566)) (node (lf 22542605918217) (lf 8389369941) (lf 5829873768000938803216) (lf 22542605918217)) (node (lf 64324987412517) (lf 16175194289) (lf 17248321572) (lf 64324987412517))) (node (node (lf 5033385995) (lf 12819325087) (lf 3244303) (lf 82468338712598)) (node (lf 85231410240267290920763402) (lf 64327403610195) (lf 3252619) (lf 1071954575231598642)) (node (lf 1523886) (lf 14967070879) (lf 9297870667660967264284) (lf 1523886)) (node (lf 65424633159703) (lf 1684415537855774774) (lf 76974940848136) (lf 65424633159703))) (node (node (lf 113260302041231) (lf 1515697) (lf 3309863) (lf 671770)) (node (lf 999903581619609742) (lf 5973401685) (lf 3359103) (lf 15972810834)) (node (lf 16040468655) (lf 1777873) (lf 7527046288075924013086) (lf 16040468655)) (node (lf 9076653869361651925158) (lf 1702429936701104218) (lf 134149546344456) (lf 9076653869361651925158)))) (node (node (node (lf 155655) (lf 12685107379) (lf 140204578824383) (lf 91268994875406)) (node (lf 14228553880) (lf 120960239378572) (lf 3293515) (lf 90165457010724)) (node (lf 99517413531813) (lf 50033349713947) (lf 136350985551916) (lf 99517413531813)) (node (lf 8855234388183685070992) (lf 1648379043718479918) (lf 1071945231127920648) (lf 8855234388183685070992))) (node (node (lf 22541666230281) (lf 12685107373) (lf 3219847) (lf 9076545764274534137878)) (node (lf 10268893321) (lf 5436448785) (lf 3473761) (lf 91264968638502)) (node (lf 11879653543) (lf 14832853149) (lf 7526983229984559317008) (lf 11879653543)) (node (lf 134702859460787) (lf 66528305913909) (lf 11946696754) (lf 134702859460787))) (node (node (lf 42334217707533) (lf 17114325175) (lf 3408153) (lf 11006148634)) (node (lf 1286173) (lf 1761367) (lf 3424633) (lf 1125997771565449266)) (node (lf 11611185293) (lf 17114587343) (lf 8043555121041219354652) (lf 11611185293)) (node (lf 101717107859607) (lf 139654554370230) (lf 639585919380340744) (lf 101717107859607))) (node (node (lf 79724190736521) (lf 47834057990151) (lf 3277107) (lf 16778215450)) (node (lf 270365) (lf 8120901657) (lf 94568200896536) (lf 134156391448686)) (node (lf 16040452263) (lf 9445732885817342951584) (lf 8855274911780210950174) (lf 16040452263)) (node (lf 9076653868811560468630) (lf 139654890217658) (lf 82472767504396) (lf 9076653868811560468630)))) (node (node (node (lf 2483101701) (lf 138001528610995) (lf 9445881521099733975230) (lf 9530130446)) (node (lf 84023517546404981246148614) (lf 61028197556295) (lf 3227987) (lf 9076897052742051069988)) (node (lf 1368103) (lf 137453853442267) (lf 117659958689846) (lf 1368103)) (node (lf 1378133375436873746) (lf 139654084813006) (lf 1125988426924900364) (lf 1378133375436873746))) (node (node (lf 92369178460297) (lf 12685058205) (lf 3293443) (lf 9224173760060007530518)) (node (lf 7969822190145161576584) (lf 14027432137) (lf 3285391) (lf 11945951282)) (node (lf 11342749833) (lf 16980353229) (lf 6862891440528599253016) (lf 11342749833)) (node (lf 16443187381) (lf 139104933028021) (lf 606241) (lf 16443187381))) (node (node (lf 112160656195725) (lf 96718788214909369626001440) (lf 3293467) (lf 801731996492808218)) (node (lf 990895282853224588) (lf 65426780905495) (lf 3244411) (lf 16375513158)) (node (lf 1417357) (lf 1827037) (lf 9150422815860589019164) (lf 1417357)) (node (lf 105015642841239) (lf 16712130777) (lf 91268592222216) (lf 105015642841239))) (node (node (lf 114908697043081) (lf 1646665) (lf 3473729) (lf 91270471270436)) (node (lf 1319069) (lf 14564384921) (lf 102265050841116) (lf 137455329034356)) (node (lf 131404458746023) (lf 16711753897) (lf 8043699237328807100446) (lf 131404458746023)) (node (lf 12416639145) (lf 14020102025499227619420) (lf 97865930522636) (lf 12416639145)))) (node (node (node (lf 4764803079) (lf 4094124077) (lf 1056893) (lf 137448483930126)) (node (lf 118209782210711) (lf 131405666967695) (lf 3391829) (lf 11140677670)) (node (lf 11678318759) (lf 6241869901) (lf 119860592590926) (lf 11678318759)) (node (lf 12483739827) (lf 1974385) (lf 10805755926) (lf 12483739827))) (node (node (lf 1812045835) (lf 8523341883) (lf 3449251) (lf 130851950936086)) (node (lf 32437673615371) (lf 1522263958689046546) (lf 3457393) (lf 134152364916786)) (node (lf 12550791341) (lf 6376054863) (lf 8043537104443686584344) (lf 12550791341)) (node (lf 1499191) (lf 138554908508340) (lf 15973228654) (lf 1499191))) (node (node (lf 81605370723237347941498886) (lf 1564833) (lf 3309861) (lf 1125991174495322138)) (node (lf 122606218043535) (lf 135254830153943) (lf 3391869) (lf 15972810826)) (node (lf 1433647) (lf 1810649) (lf 9298140883638609985564) (lf 1433647)) (node (lf 105015642742935) (lf 9445854497302812229816) (lf 9127378952) (lf 105015642742935))) (node (node (lf 3422740499) (lf 118761216090248) (lf 3227975) (lf 9224173767756588924964)) (node (lf 29140078370853) (lf 16711884953) (lf 98966650126366) (lf 137447141425222)) (node (lf 7583703057) (lf 16644636840) (lf 9298140884738121613342) (lf 7583703057)) (node (lf 12416622745) (lf 16980549821) (lf 130851279847436) (lf 12416622745))))) (node (node (node (node (lf 90117) (lf 9150418326558640242840) (lf 115457138711704186634616894) (lf 675618014128947214)) (node (lf 12147990681) (lf 12249052440094493458444) (lf 3195211) (lf 134151425392676)) (node (lf 3020201989) (lf 52232909905947) (lf 119858042454056) (lf 1108016358136594514)) (node (lf 11879686289) (lf 16913399980) (lf 9298140900131284402234) (lf 11879686289))) (node (node (lf 4764917767) (lf 8389107757) (lf 2105593) (lf 91269531746326)) (node (lf 1253401) (lf 130856783569038) (lf 3375457) (lf 137450094542886)) (node (lf 92919941079177) (lf 8389369885) (lf 6862891436130552741904) (lf 92919941079177)) (node (lf 12416622771) (lf 1974481) (lf 11141390374) (lf 12416622771))) (node (node (lf 1155085) (lf 17114325179) (lf 3211543) (lf 82468875583510)) (node (lf 85232590831888008332066826) (lf 1531287651155116117) (lf 3277175) (lf 1107983372787433522)) (node (lf 1417261) (lf 14967038159) (lf 9371657643955939688476) (lf 1417261)) (node (lf 101717107957927) (lf 139654621749462) (lf 630578719320277000) (lf 101717107957927))) (node (node (lf 113261375783055) (lf 1515681) (lf 3326247) (lf 15972810778)) (node (lf 8191210140627843072142) (lf 5973401673) (lf 3383707) (lf 16375513170)) (node (lf 131403519221927) (lf 1777825) (lf 8043555122140730982430) (lf 131403519221927)) (node (lf 9076653869361651925142) (lf 1702428837122097210) (lf 135249057988616) (lf 9076653869361651925142)))) (node (node (node (lf 155659) (lf 138001394393267) (lf 140204578693311) (lf 97866064740366)) (node (lf 1237015) (lf 1695823) (lf 3342667) (lf 1125990074983989284)) (node (lf 11544101029) (lf 67626072694811) (lf 113261375242286) (lf 11544101029)) (node (lf 1466419) (lf 13503584177088541343790) (lf 1107974028146950152) (lf 1466419))) (node (node (lf 40134926082057) (lf 12685107357) (lf 3227907) (lf 97866601611286)) (node (lf 101715094462601) (lf 7583965201) (lf 3490145) (lf 1125991174495617062)) (node (lf 101716168335497) (lf 14832804045) (lf 8043492064049366286352) (lf 101716168335497)) (node (lf 12148170917) (lf 8389566549) (lf 573473) (lf 12148170917))) (node (node (lf 42334217805837) (lf 12819226783) (lf 3490073) (lf 90164919828506)) (node (lf 10478164998020239958028) (lf 65426781003847) (lf 3473785) (lf 606278)) (node (lf 1417381) (lf 14966972575) (lf 9297933718055750565916) (lf 1417381)) (node (lf 135802102669479) (lf 2039929) (lf 8781289765007005958152) (lf 135802102669479))) (node (node (lf 97316511015049) (lf 1468216364308684806) (lf 3309875) (lf 4966629402)) (node (lf 270361) (lf 14564384981) (lf 98966247473176) (lf 135255903092846)) (node (lf 12819226767) (lf 958501) (lf 9150422816960100646942) (lf 12819226767)) (node (lf 3825639449) (lf 138555311210682) (lf 747674506507796492) (lf 3825639449)))) (node (node (node (lf 2483134469) (lf 16845889723) (lf 9445881521099197104318) (lf 130851414065166)) (node (lf 84023517546408279781031942) (lf 43435743043599) (lf 3277139) (lf 97867675353126)) (node (lf 1324083581899038726) (lf 137453853442267) (lf 119859250413626) (lf 1324083581899038726)) (node (lf 102816619602099) (lf 139654084812974) (lf 9529729038) (lf 102816619602099))) (node (node (lf 109961364504713) (lf 16980091061) (lf 3318163) (lf 10066903062)) (node (lf 32437673631771) (lf 16174948557) (lf 3309935) (lf 11945984050)) (node (lf 11879653513) (lf 14832738461) (lf 8043483061248158040088) (lf 11879653513)) (node (lf 16443220149) (lf 138555110105300) (lf 1318986) (lf 16443220149))) (node (node (lf 112161729937549) (lf 1564861) (lf 3326235) (lf 11140382746)) (node (lf 1302559) (lf 103367511432038939215052822) (lf 3277179) (lf 16509747270)) (node (lf 11879686285) (lf 1827033) (lf 9297996768450533867548) (lf 11879686285)) (node (lf 100617327796375) (lf 16712130745) (lf 747672310437429256) (lf 100617327796375))) (node (node (lf 7674638256168252850316) (lf 1477229061658451976) (lf 3522881) (lf 747687702794911780)) (node (lf 1319065) (lf 14564368585) (lf 113260167282716) (lf 137455463252086)) (node (lf 131403384938639) (lf 16644964552) (lf 7896134291938117009438) (lf 131403384938639)) (node (lf 12416639129) (lf 14020102025498824769596) (lf 9395814412) (lf 12416639129)))) (node (node (node (lf 1543626759) (lf 4094124061) (lf 1056889) (lf 78070829105166)) (node (lf 100066162573463) (lf 131406606491791) (lf 3424597) (lf 11140743206)) (node (lf 12215189671) (lf 8389369947) (lf 119860995244116) (lf 12215189671)) (node (lf 1482805) (lf 1657395039200477232) (lf 91270269943834) (lf 1482805))) (node (node (lf 5033271307) (lf 8523341855) (lf 3482023) (lf 134150485868566)) (node (lf 50029859659787) (lf 1522266157712302098) (lf 3482023) (lf 135251876560946)) (node (lf 12483674284) (lf 8523603999) (lf 6346391615862070296604) (lf 12483674284)) (node (lf 30239992635415) (lf 1684415537923154006) (lf 16375881844) (lf 30239992635415))) (node (node (lf 81605370723245044522893318) (lf 1548473) (lf 3211559) (lf 11945787418)) (node (lf 855771900802154638) (lf 122060287959190) (lf 3416479) (lf 16375513162)) (node (lf 61026049777679) (lf 1810641) (lf 9371927859933582409756) (lf 61026049777679)) (node (lf 135802505322663) (lf 2056315) (lf 9127411720) (lf 135802505322663))) (node (node (lf 5570224147) (lf 1486230763086635018) (lf 3260743) (lf 11006427172)) (node (lf 29139809902597) (lf 1794139) (lf 102265185058846) (lf 1099009158747635786)) (node (lf 11879702701) (lf 16980517069) (lf 9371927861033094037534) (lf 11879702701)) (node (lf 16711622837) (lf 9445872513900345000124) (lf 134149814779916) (lf 16711622837))))) (node (node (node (node (lf 155653) (lf 1531963) (lf 140204578889967) (lf 9529671694)) (node (lf 12080873624) (lf 14027432077) (lf 3244363) (lf 135250937036836)) (node (lf 3557072901) (lf 67626341195803) (lf 136350717116456) (lf 3557072901)) (node (lf 11879653521) (lf 16107798700) (lf 9371927876426256826426) (lf 11879653521))) (node (node (lf 4765048839) (lf 8389107741) (lf 2105585) (lf 747680006213517334)) (node (lf 10330573028833030774806) (lf 5436465229) (lf 3408225) (lf 91264968605734)) (node (lf 11342766245) (lf 14832853205) (lf 6346391609265000529936) (lf 11342766245)) (node (lf 134702591025331) (lf 1974449) (lf 91270270238758) (lf 134702591025331))) (node (node (lf 24740957921293) (lf 12819292335) (lf 3277079) (lf 1071939182068809750)) (node (lf 85232590957988797898440714) (lf 16443449557) (lf 3309943) (lf 1071954575231631410)) (node (lf 11879686285) (lf 17114587351) (lf 8043537106642709839900) (lf 11879686285)) (node (lf 101717107957911) (lf 139654621749430) (lf 78074452492296) (lf 101717107957911))) (node (node (lf 927837191354318991) (lf 1450145) (lf 3195187) (lf 16375513114)) (node (lf 1318945) (lf 5973385289) (lf 86871082516496) (lf 16509747282)) (node (lf 12819226791) (lf 2105553) (lf 8043591150937750011934) (lf 12819226791)) (node (lf 9076626847213796245654) (lf 1702429936633724986) (lf 137448081276936) (lf 9076626847213796245654)))) (node (node (node (lf 1161938600137375748) (lf 16845873339) (lf 140204310388959) (lf 9530032142)) (node (lf 47830433718291) (lf 44535523106831) (lf 3391821) (lf 1107975676206137380)) (node (lf 12080971941) (lf 67626072629275) (lf 119858847760436) (lf 12080971941)) (node (lf 1378131176279400466) (lf 1648386740299874350) (lf 1125988426656464904) (lf 1378131176279400466))) (node (node (lf 92919001391241) (lf 16980091067) (lf 3260675) (lf 801723201742061590)) (node (lf 119307280507017) (lf 14027448521) (lf 3514795) (lf 1107976775717765158)) (node (lf 12416524455) (lf 16980353237) (lf 8043555114444149587984) (lf 12416524455)) (node (lf 134702322573477) (lf 68727329169461) (lf 1318982) (lf 134702322573477))) (node (node (lf 95118293082253) (lf 17114325167) (lf 3244315) (lf 90165456699418)) (node (lf 12684861581) (lf 47834326425623) (lf 3506553) (lf 671814)) (node (lf 12684992653) (lf 17114587295) (lf 7527109337371195686940) (lf 12684992653)) (node (lf 135802102669463) (lf 13872528070710125068344) (lf 82472499068936) (lf 135802102669463))) (node (node (lf 114908697059465) (lf 1468220762355195910) (lf 3326259) (lf 5503500314)) (node (lf 270353) (lf 14564384969) (lf 119856968712216) (lf 137454926381166)) (node (lf 16040583343) (lf 16712081609) (lf 9297996769550045495326) (lf 16040583343)) (node (lf 8120639513) (lf 139654822838458) (lf 90169349013516) (lf 8120639513)))) (node (node (node (lf 1006706695) (lf 16845856947) (lf 9445881518900173848766) (lf 134149948997646)) (node (lf 100615985504407) (lf 61028197556239) (lf 3293523) (lf 801731998640390182)) (node (lf 1324087979945549830) (lf 16779018459) (lf 119860189937736) (lf 1324087979945549830)) (node (lf 12215287987) (lf 131957436039342) (lf 10805690382) (lf 12215287987))) (node (node (lf 109962438312073) (lf 12684992669) (lf 3326211) (lf 10066935830)) (node (lf 50029859676187) (lf 14027399313) (lf 3342703) (lf 11946049586)) (node (lf 12416524425) (lf 16980353181) (lf 6862900447727854010392) (lf 12416524425)) (node (lf 16443154597) (lf 138555110105268) (lf 1056842) (lf 16443154597))) (node (node (lf 112161730035853) (lf 1564857) (lf 3391773) (lf 91264431472666)) (node (lf 17044242358287) (lf 135804250415255) (lf 3309947) (lf 16778215494)) (node (lf 11611185293) (lf 1827025) (lf 9371783744745506291740) (lf 11611185293)) (node (lf 135801968418983) (lf 16712114393) (lf 97865662087176) (lf 135801968418983))) (node (node (lf 7674638256168252850312) (lf 14027399305) (lf 3547567) (lf 97867541135396)) (node (lf 1319057) (lf 16711885013) (lf 119857237147676) (lf 5503533126)) (node (lf 131404458745999) (lf 16644964520) (lf 8043744273325080887326) (lf 131404458745999)) (node (lf 16711622839) (lf 16980599029) (lf 9395847180) (lf 16711622839)))) (node (node (node (lf 2617368583) (lf 8389107771) (lf 1056881) (lf 10066542614)) (node (lf 117658348617879) (lf 130856783577295) (lf 3490133) (lf 130853024677926)) (node (lf 12215238823) (lf 6241869853) (lf 119861129461846) (lf 12215238823)) (node (lf 31339638579237) (lf 1974511) (lf 1318938) (lf 31339638579237))) (node (node (lf 1812062219) (lf 12819325111) (lf 3514795) (lf 135249997512726)) (node (lf 50031738740763) (lf 1522266157846519826) (lf 3539313) (lf 137450899849266)) (node (lf 1425580) (lf 14967070935) (lf 6862900449926877265948) (lf 1425580)) (node (lf 65424633258023) (lf 1684415537923153974) (lf 16778535034) (lf 65424633258023))) (node (node (lf 113811198828687) (lf 1548465) (lf 3227943) (lf 573466)) (node (lf 999887088878010510) (lf 135254427492502) (lf 3441021) (lf 16509747274)) (node (lf 11879702695) (lf 2105565) (lf 8043537107742221467678) (lf 11879702695)) (node (lf 135802505322647) (lf 69827377979483) (lf 9127477256) (lf 135802505322647))) (node (node (lf 3422773267) (lf 1486237360156401674) (lf 3293511) (lf 11006459940)) (node (lf 3557105701) (lf 51133398278171) (lf 113260301500446) (lf 1108016358136594506)) (node (lf 11879702697) (lf 16980517037) (lf 7600833269868454576168) (lf 11879702697)) (node (lf 12416524441) (lf 2089087) (lf 135249326424076) (lf 12416524441))))) (node (node (node (node (lf 90119) (lf 67623924949019) (lf 140204578889919) (lf 90169483231246)) (node (lf 14228357272) (lf 14832738445) (lf 3260747) (lf 137449960325156)) (node (lf 10773132750418941878276) (lf 67626072694859) (lf 119858310889516) (lf 10773132750418941878276)) (node (lf 16174686353) (lf 16913105068) (lf 9371909873022863589454) (lf 16174686353))) (node (node (lf 1122313) (lf 12685107381) (lf 3195139) (lf 747680007018823702)) (node (lf 10330573028833030774792) (lf 5436448841) (lf 3440993) (lf 1107976775717666854)) (node (lf 97318121824393) (lf 14832853197) (lf 6862900443329807499280) (lf 97318121824393)) (node (lf 12685058227) (lf 2007157) (lf 91270270304294) (lf 12685058227))) (node (node (lf 42333143965709) (lf 12819292319) (lf 3326231) (lf 1107967979624677398)) (node (lf 85232590957989897410068490) (lf 134155184308437) (lf 3408249) (lf 1071954575231696946)) (node (lf 1450157) (lf 14967038111) (lf 6862963500321660567580) (lf 1450157)) (node (lf 135802102669491) (lf 136356019486902) (lf 639585918843469832) (lf 135802102669491))) (node (node (lf 113261375897743) (lf 9445588753034933305504) (lf 3227955) (lf 16509747226)) (node (lf 270367) (lf 5973286937) (lf 92369177608216) (lf 16778215506)) (node (lf 11745419407) (lf 1712289) (lf 7527109338470707314718) (lf 11745419407)) (node (lf 9076653869361651826838) (lf 139654890217690) (lf 78074720927756) (lf 9076653869361651826838)))) (node (node (node (lf 872488965) (lf 12819325107) (lf 140204310388927) (lf 9530064910)) (node (lf 30238650327059) (lf 52232104534087) (lf 3195219) (lf 1125990074984054820)) (node (lf 12081004709) (lf 14899970267) (lf 136351522422836) (lf 12081004709)) (node (lf 1378133375302656018) (lf 140203907735727) (lf 10805673996) (lf 1378133375302656018))) (node (node (lf 110512261177481) (lf 12685058221) (lf 3285391) (lf 801723202547367958)) (node (lf 12416393353) (lf 16174948559) (lf 3211631) (lf 1125991174495682598)) (node (lf 11342766217) (lf 14832803997) (lf 8043681215233716191248) (lf 11342766217)) (node (lf 16443154611) (lf 7852433461) (lf 1056838) (lf 16443154611))) (node (node (lf 94568470151309) (lf 17114325151) (lf 3277083) (lf 1125990074983677978)) (node (lf 14832345229) (lf 65426781003799) (lf 3219847) (lf 15972810822)) (node (lf 1548461) (lf 106390194915959185433296928) (lf 8855274910680699322396) (lf 1548461)) (node (lf 105015642841255) (lf 16712130805) (lf 90169080578056) (lf 105015642841255))) (node (node (lf 97316510998665) (lf 1468220762757849094) (lf 3350935) (lf 137447141326874)) (node (lf 1319071) (lf 16711885015) (lf 86871887822876) (lf 135256305746036)) (node (lf 16040452239) (lf 16712081577) (lf 9371783745845017919518) (lf 16040452239)) (node (lf 12416639157) (lf 2072701) (lf 91268860657676) (lf 12416639157)))) (node (node (node (lf 2617319431) (lf 1126004373065261234) (lf 1056895) (lf 135249460641806)) (node (lf 118209782161559) (lf 61028197523471) (lf 3342675) (lf 11140644902)) (node (lf 1324087980348203014) (lf 16779034843) (lf 117661569302606) (lf 1324087980348203014)) (node (lf 12483723443) (lf 139654017433774) (lf 9530515470) (lf 12483723443))) (node (node (lf 900812294652559497) (lf 16980091037) (lf 3350935) (lf 10067001366)) (node (lf 50031738724379) (lf 16174948497) (lf 3408241) (lf 130853829984306)) (node (lf 6789194545579406164104) (lf 6376087583) (lf 8043492068447412797464) (lf 6789194545579406164104)) (node (lf 9002857885867424759972) (lf 136355885252788) (lf 1318994) (lf 9002857885867424759972))) (node (node (lf 918828892453732493) (lf 1564849) (lf 3490077) (lf 91264968343578)) (node (lf 105014031999119) (lf 135804653068439) (lf 3342715) (lf 671818)) (node (lf 12684992653) (lf 1826977) (lf 8855419025868775440412) (lf 12684992653)) (node (lf 135801968418967) (lf 16712114361) (lf 801715505965973512) (lf 135801968418967))) (node (node (lf 1812127763) (lf 14564270217) (lf 3211591) (lf 9076599815166644076580)) (node (lf 1351717) (lf 16711885001) (lf 92369580261406) (lf 137447141359686)) (node (lf 8781505959783715618958) (lf 16107765928) (lf 8855419026968287068190) (lf 8781505959783715618958)) (node (lf 12416622761) (lf 139105067245757) (lf 9395912716) (lf 12416622761)))) (node (node (node (lf 4764852231) (lf 4094074909) (lf 2105599) (lf 90170020102166)) (node (lf 117659959230615) (lf 122059751022734) (lf 3359063) (lf 134151559610406)) (node (lf 1384489) (lf 6241820749) (lf 138553095848026) (lf 1384489)) (node (lf 33538661834789) (lf 16175194321) (lf 11007172644) (lf 33538661834789))) (node (node (lf 5033287691) (lf 12819325103) (lf 3211535) (lf 137449020801046)) (node (lf 50031738707979) (lf 1744981) (lf 3211639) (lf 97861501501490)) (node (lf 1523884) (lf 17114587355) (lf 7526983236581629083676) (lf 1523884)) (node (lf 65424633258007) (lf 1684412239320891446) (lf 10805198918) (lf 65424633258007))) (node (node (lf 95668115996815) (lf 1548449) (lf 3260711) (lf 606234)) (node (lf 999903581619609750) (lf 135254830145686) (lf 3506557) (lf 16778215498)) (node (lf 11879702671) (lf 1810593) (lf 6862963501421172195358) (lf 11879702671)) (node (lf 135801968320663) (lf 68727731871803) (lf 130851011411976) (lf 135801968320663))) (node (node (lf 5570256915) (lf 1486237360290619402) (lf 3342663) (lf 11006525476)) (node (lf 2751766533) (lf 51133398212635) (lf 117658348077086) (lf 1108019656671526986)) (node (lf 16174686383) (lf 16174915757) (lf 7600869298665473605672) (lf 16174686383)) (node (lf 16711622825) (lf 69827243729007) (lf 137448349712396) (lf 16711622825))))))
set_option maxRecDepth 524288 in
private def p13393 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc1c39447a782ce1e9c07447af8596129215bc141045204f20c3c12f023101ce15b81870ef601ca3d6c29504fd1eae0a787a9841a04fa3d3c119027a08f43d2c1f10f411e8e0a087a102791e6614a843f84fe10fc02d422382d21e8c11187988f470d2c1a683968f43060411482668f3f03d4079812300611e7607a80ef0f351d1e07880f30e8d1e6e0b3805e86630cc41fd479982d205023cbc34701b9111e049826f088e11fa3cac40507851e4e0dd80790f2310c408a478f819a02123c6c1690ef51e2e09e823f027d0e561ce83948f130a1c1c2c39d07091d9e09681cb02350d761ae876689630d74258474b86ba1d2a1b4c35d06d1099e1ae8266815b02b42c14563828e04f22acc35d027a046408e814703e2099a2a9c01f04d5100e2ac8578867702d42a9423b867608ec201455f8a76158c05b855e8b0701a40194429861a10a22acc583016615623c3c149021511c60de84708f0b048c085472781021c9a3c1c0d500b51e0623581908eff134c1f2477d82b60074089477b82a204f23bcc13104f11dde068823101111dd612580e08ee711dc135477184e20dda13dc29104f51dbe38c818c8edb0d2414e476581021d923b5c1bf00f206423b4c28b072d030e216844f01851d9e117817b04cd1d960de818c8ec7049408c4761835a06520f4c469085907960f4825503c91d7e09681c902351d7613f84850575129618484a48eb7118c15c4759891e1d3622180928e4300442e8468b83420632270c0150865136e219846b031912c61f683eb08120fdc13342f985f20222254c0810ce9129613f84850919128e0e9819888eb007c23a44a1832211b424543bb87fa0eea246c3090e0d11d6149826e88df106439040a5883602921e6c41b07990fce20c83f287e310641f8400d88de0032236c46f08d9114e2378452888f11bc223445189421142239c4db0919113e258844e869f12a41a74457894a0d3a21ac4a3069d003621a800c884f109c00643ad81ea115a112c0f5075908861108224884710743a6442185e61382111c0ef044504260fb8108883f0ac4345407581ea01d2039c0f500e5034607880d081c703bc07140df81de037a20ac41f08290f6621183d881c303bc0704413883e104a208c41f08210fee21083fa84a3094423a84728eaf01a4029400b80d2017a004c2cb060e002c00380090e5309fc24282bc80170b2c183872900161cca394c2cb060e1c3a151c0810e510a8615183550541110601e8440897705640a040eb804a03aa25cc2ab069e12a425d84b90e991d5600f870e8ea7054409f4751803e0a5c399442d885a003239dc16702391c6638684648e2f0c2c15d458586160af22bdc1b9059211c22b7c30b0e0d10ae215800c877f09bc1df847b098712c426144d38962134a2adc07f0e0e0104231447d804a11f438245558e3209fa2a1c3090e5d1376020830d04fd10c6006843108c111c6012847086cb05641b244cf859a008c25644af80460b44256c26f08ef003423b84cf084d12761ff838c8937133c25744718e76045a220c07701aa006c02d800d0e2e110222bc18300e511260578088875b0ad4039422588320c841d683f281d710dc08a40e982ce0502065c0e9044a0c8c22b80ca814b03ac0f682e9014a11241e6444b8896156c2aa80bd0a85112e225856f016a16121cdc4710735112e05b80b30af510e626e843909360b0a053c0eb014d10f621e849c88931334256844a8197089406540a7814e112406544bf899e12fa3a7c1230219117e22f846903191326054809e894f0d3c1e684c9094d11560da810e8893115426d8448887710ec25c4481897612023a6c17905560e6a390c22506460f341f984c709b3136c26c445788ae10f426f83f28a9702043904493857a118e0068493096210b221bc463086e09b22a3c3070575088e12080e08213060408481368433088c10e82190a95088e2a382230aa51386158827889330d3c24c82c288070d3c20184e109451d2e078822b047a099a347c2ad04f11a2e195828881bb03bc06e44c98872132224cc4a509b61262255c43d09560d3a271c353053d138627184e08887133c22145a18d1e0c2434544c183761aea248c0c709221136260844c842316842cf8266839f08440e781988e9308f40a040db81de036a3a3c1ab010902c607980b08e870a4c366443f887e133c2414485890a124223cc05b0e8611e23a2c70b0905117622e8743898211023a0c21502811cfe20283c888e3094425c84bb08e110be0028003018e113c217848704fd1cf624884d18982134224fc4e3093d1116258844488fb11f41354433801a10c621984308e77118c1378437886e11fa39cc4cf087d0d961b2811688fb11f425084608e6f09ac214c4770852120c13f473581a60282399c2bd0e631cb4137472f859609bc383872d88ee133c247448589821212395c1bd03211ca60de82cb0e411c9e0c7871f0575125625084948e4b12c42494723804a0452390c2bd03221c7e24a84a108d5116e00e815b022d109608a836588b610a4232819086bb10942108381084a10841b2835d07061c760a8828888d312c4234471b84fa1c6600684850e2f1304215471580d2018a244c4a109111c4e020827e8e230a44387c27f04de120c386c4cf08ed1c2e267845a8e130a44137470780fe0af2382c025022d) (ReplayFast.packedGroup 6 0xfbc0cd83b8839307241bf45238376136a28dc15b00b50d963bd83650ea512de25b8190873705741cd438b87fa0e2a1cdc1650735014603480508a27113c06344fb827a0d961028364896306ec22d411788c211ac2588116862f0c5c08b4249878e09243d9433b80820cea278c0410526115c3ee44ef880a1da226cc2930ea913361098140892312440c844cb859a1232134c2690919131e0b7877a84f7122c13d44bd8696037a1f6c40507d908960188225006912ee0dc841a897305a405944b7818e11442354479803e11e41354441852e056c22044b1862e0642255c01f004a1822253c01f007a10ca248c74d08c9115e00f845688e701a4027446f8e620ae222bc03d0019112e16a87948887059c05940b9891e152c22180b90125111e10a813e88770c2402080ec8847075439d441b82d204721acc2cb04dd0d461a8835905b508c60db8231010d100e07880f5009d0fc603d83df859a008c39943dd8e3e0ae2143c24506b90a16142807100a5033e14380cf00a90f660b2811c879b08f413343b183921ec408d439b84ce072c1bfc12b02350df607980f101090dee126841282af05a415b415382ae054c133436f819e0b1a1b6c40507890cee184827c866f07540ca431d82fe05da0d0c1a10ec90c6e39f83050f761e5218cc30900821c6a18bc20509750c560c883e503720ff41e44305829a1ea2180c2070616152a174c31100510aae0a28161027903b623182ba806f03b401b42a9807e1f1a141c0210f2508ee011844681cf039c11d425180821eba11cc07f0921086e01484b084331e9c3db421182d20e5a0f6c025022505e612787da81c7093c07141238f3e048a0aac39d06e9039610487d8816b0c5c1a883148167077c08e402b83ae0652014c0290a261674014802b01de02cc280403782f20aac1cd402b806e00a62ce80ef01e200ac0148155074e167407a80f10a6214d417481ed016a148c10880e50a9a0f3426384cb09b210ec211854f06f60cec18d83f081cb03bc078853d066e03d4291853103da0ba420d80e505520c64253421181de03c405a853d066e03d4291859d0a6200a429a81ed05d2106c0aa83a701ca0c04108854d0552129a108c59d060203bc07880b50a7a0cdc07a85230a6200a429a82e9083605541d380e50422131c26684d909560aac2a7837b06fe0cec10c83f28423167429880290a6a07b4174854102a902d62ce8531005214d40f682e9083603d407780e5016a0c7429382110676086c18683050472159c1bd84b90ad108e6154804708ae11cc141421b81de03d4293815507d60e9c2ce80f1079a132c21d84230ad20dec1be80570ace157c02485908423167429880290a6a07b41748155074e11ba014c59d01de00a405b8211016a13ea108c0b701e213c205bc59d01de03c4015c0b7017a13ba014c15507d616741ab80ef01e20964289802900560f64208844b047200dc20e859d0a660e9c07a80ef01ca02cc10d852b02f2108c25e84b704a213640f585650762084429b83f2806f03c427a40298a2605541f583cf005100ae07780f10aae02cc2bb402981de03c42ce835704b21044225853301ea03cc1ce836f06da00dc1ef83dd005200ac29743df81de03c42a280b30ab90f762c6858b07fe16221ecc3cf02ab0f640aa85bb04be0d7c1fd821107560d8c1af82c70a3508462ce80ef01e2100a0aac25f06be0f641fd859d02aa0f7c2de41558b760dac12f835f07b20fec2de859d06ae098c07780f104be099412c83dd0896104c1ce8383070208441b3835f02aa0a221ecc3d90b7513ce02083090fc10f66279826306c60f641b5854906ae09641f6841506c60d9c1ce83750ef20dca2a4c26304be099412c821089e70fb4202859d01de03c41b385b90b661db42d6829109e514b607a80f10a5a011c2a447e9882215e61ce839287830ffc1e0456d835e065a2b5c3cf06e515461e7837488e30b2c2384541874e0f321efc0ef01e202f405b83df0a8114d607780f10ad602d42a8433b81de03c419d453181de03c40798531016a14d229bc0b3064615e2299c0ef01e203cc29b80b30a650f7607780f107ba0cee19d856c8fcf1614012847f04d51f960b381188fc705bc0a047e18102124a2c2c0250019129602084a4887f0a540ad843e89231614185849087d70fd41f547df802a0a542aa47dd891609fa3edc34d08211f660b5815f04cd1f5e0cb81ef03311e9611e810f0f4a0432214c041052210a4384473d85761cf41f147d5840a1c9a3e9c2cd0376152a14ec0f501de018402f835706ce05bc14e47d1879e0ed23e7c1e903211f360f9811a8f9707dc0f7811a8f9306ac08647c7803e0a4c25647c5806a00c417682b506d11f0e0c2817d00c50b7e0be817f06e90b7616f835305b90ab6156829e81c70d3407144f389fa146405a84f28e2f01fc38b47c1823a046c0ca8199047e05f40fb81a904cd1e160ec811c8247048c3b1810d0f0a1b0608d824503de0d7235fc6c1052a0a5c35f46c18d8a0a4c360478b849e0d34070414982921e2a3dfc14b02151eee0fa82668f1704f409f878b0f751dd61a387748f7705243c387bb0f7e043a3aec3070eb91efe113817d04cd1ef608781f702151eee0a4878703ee043a3dcc34701c1114e229848a8f6f05cc08e47b5860e0af23d9c34908251ec60fe809a8e53)) (q (ReplayFast.packedGroup 6 0x43e0a587bf027e04f408787bd02fa10c20ecc78503b2092c04d423184620222290c777010d144e3a18610899f01ec26740df849e037a272c4050725126610b823f02791046126841088a7114c062448585da02da240c23d01dd11de1168064813b0d2c1a1809c805300a43b0437386ee0dcc0be81ff00c9113610b823f0ef50b96172849884e7120413943418682038206fc34d01bd0ac619582b1016d10c6113823f00c90ba60e982e8885705a40a0841b047a030a14ec24505390e461ce839088070b2c3a843cd80fe124a02ec0d700ba050415b8216873718b4165862e86fb0d1c16c43698c4a18a4165862686cf0b3431e435f8242004409b40dd81ba03821aec081031d0d5e1998386865b16ec156839486370a54242827e862702a404e412b824e04ac03241078336041a187c081007e0a4c39441ad844e0192014c02903590ba601487c0853b00a429540bb805202ea144c02906590a1e014828684cf00a41e6418180520602085c02902150526014814884cb00a41cd425980520c6a0a9c02902a5039601480e483db00a43e240f580521f62078c0290f4503be01487a0818700a42ac40c180520d7205bc02906d10196014826680af075c0cc404b807e0a4c024c01f08ee154a023c1d701410116219846b0ed500ce14884dc805300a41b3835f05120df420140298066019410a8047005100ce14e8595006603bc2ce80d5008a011c2b885a70b6d011e1ab835f061d01160198045053a16542ce80d50b66015c2c7803b0b5201e407a80ef0296167c0098049008e1392024c033003610b42278048808b015c2c7804500660a742ca80d50b39011602284308093035406080b70185011607a80ef01e2012429f80450a51012607a80ef01e2012c024852082730b34249406585d2096402b858f03da167401c803300ee16f41ab80f501de0d7c2d98313061a00a4132879b0b460084006842b0916113413f827d018a0a2c0258065027214b221bc2cf092510c607a80ef01e2158429d80470a4907b600981ec85d3081417440c38036035406142e980520d5c174405781ea03c40a8805686c7007c219403380661662132c0330b3a1654289859884c708540cc41ed8e8e167a019c5bf0b3600ca0dac705004a10da09bc025086207b2089c2950ab900ce2d480330b4903ce090811281d700e422340338b7e03bc079809b03be0f3c1b1826306ce0994019827906f206d409b403386ae0d7c1878029040a03cc077809d0592026c0dc85ad01d600cc2b4854a8b7f0d8c1ab80ef01e60b6404e45a78b3a0c242d941e983d2063a2d2c36306be0b1c07880f3010d09661ab825881d703bc079809b013a06e40ef82c90b4e16fc019c0f501e600c4019811f04e203aa2cdc0ef01e6075c04d45698b4a169c184859a8a2701dc289437d86ce0d7c38e41b5836a0df2291c0790a4515360ea8439823605f408e432d85d60cb41b440dd848e027c06e43ad8416065a1adc35b0cd615a437a435b86b61be4186866c86b70c24183866e846b0e741bb422182fa00c2068c4390441013611a804d075a0d6c06843ad809a0eb220ec2450e91104e20983c2835b06b420e4183848e15320c0c23504ce06040c18030879b07bc1e6444780fe10ca143c1ef088e0a1c3a0432587ea0fac1f4833f064a0c3a326c1c7034606520b8c1710f09192e0ef811a8b430214044832f01a102ee0b680ba89b3136429bc53706120c2c36f45378dce0c3436b44d98cd21984183865e897b1274327864d060e192a24ec5a1061a0c2c344449189221abc32b830d0d511246248830b060e1952248c5370cb11216241849b0939018e02f84bd00c50cd619a80d0887f083c10a8410883b1e940cb42f985f20eda1f0c30707c110660f781f50769105e10283e286771234242833a826304c43e443e783361c9a10cc03f09b100de20e8036831b00fc21f40e7882e039a065c419019502fe3ce8218814705bc1ca40918122028c0c640bb82c2099a05cc3f507cd024e01182cd010206ec04980b9017e02ec24840938376008c1668081085a1f8404982d28147066c05180888d5704bc08d461b82b20a2c1ca45238042148a2a4c549025917ae1fa83868b770e741b945b980820c2416584d88b230fd40a883868b1b0074301458b87ea0e0a2a7c0250572080e396826c825b0094386870b04d6153c0f640e98f3a059c07487e5027a084c09687a0817b04d41014093888a02f404944638046118a05cc023059a02e438343dd85960f7439544cb85d60f1a1efc30705220f7a231c04108c6132a0b9c17307290dfe15f837e8b130f3c1d9437f88d2134c0c7837f07c515de09887868ad30c2c37b4567859615ba2b2c4610ef9157e1fa83808abb0c243894557830a01d227dc4fb027d153e08f87708a9b07c40f04415849e10522a4c3990711151600e803d0862116a293c3f50a4e0faa1dcc3f5077111560a58454893f05443c44311808200f430d42e986be0c42169c02103761f3a12fc49f05a5096612c835f04be085c1744541860e14f601f87de8a6f0c243554535868a104a261c03d00360354261842c8a2700f400d80d50a2610b2124c2490785130e22280928783130c1e04533879e0f12298c03b0bd514be1e783b6821b0f3c1e1410b8ec6049408686c1021514ae3e5835c8a4f0f9c121841486ff) (q (ReplayFast.packedGroup 6 0x12b409681b905920e641c583c8850f01fc253846b0882163c359833f098a1184143444180fe009401e84270e72115c23f829702b611042a284ad066a016c323859d8372132a024c07f094e11ac01e82f907ea06b4102859d04ce1f440b08271033601241ae86be8b3b01fc22b8497057e0efc36e459980fe0c242784317837a0c5c395458f8d8a1bf40d086fa8a9f1b342a7860c8ac70dac36d454f803a1b2c1f482bf035a104223ec2cb0a9d11e63d5806501ea158a215c29702b611f423c81b90855159610283ec8a930dac3714287837a0a1a1e6c2cb0799138e1b585e089c30dac2fd44db86d61852266c0130be5126e2cc80f5099910461b586d0881f0484270856487b3004c2fb43cb86d61c0218dc16f02790b7e01d80130aa9077e0ad831a82e703040a0412b82ca04aa074c39d070502fe06f865f0cc203a40b980b509b219a432e81df0c3a0b341ef8663096202fc32d830f0c09077e32e865f03be12e439d866305420a4428c42b9860e15520b9c0df072203a20b3c2950a3103a633080df0cbe197433380e90cd211dc17980090c0a05cc33140e981be198432e86490cce059c165865f06d619940d682bf0572123c386816b01d218120b3c08100f6196c16f861c8187059c39d82b7083a030a0b9c28b02e50ef610483fa8743006c21b43918f560ad43b3806503960f621acc39f053d0b7e0e98359094509261458271075904e6011813881bf037c32941e185be158a0d4c4390331037e1c88661016a078432f864909b2037c2c7865b01020f3c32e802503520f2c2dd860504e200fc149873683531974124866281bf19242c786690352187432e859b07e20f7c302828b0cc605bc06f42f585920ab20d4c3cf0056015c1de81a9034a083c05d806505ea0e821e5c7e302de0adc2bc840f042d092614887330a320b24124427b8b0a09ea1dec05703ae10e21c8c1e10cc2192432f865d004a082c0b0865b0cc60a442c783f504ce0be43e88271040a066c135871906b90ab60eb83c682c31eac202839d072215e40b7816d02c2138c1b982ad0d1d0e0609a80308417082c131437789361522179c2910011078632f81e10cc202d4179434581fa136a179c669060e199c32e800905960a2c1488663072a0e4428e8345082105e60bc8066850f1c143918159023e15e40aa83fd07960ef20f0c59d0c9207842c7420b842a0a1c0cb41e1835a0fd417c823d083207841058065074a162c1c082f302a6107c1bb459d8cce194c33086490cba098c32d82d30b1f0dac33242d3835a0be415f820505a5121616484c88253026c3ba809e81230afc04840b18c9602cc0158057025202c21e0c3c108f5101e072820f0b1d04ee0a7813a824b04943e443bb83be1aaa133c3f5079e15ac17c87d106f20e94133822703ee0f142038064875b16ec1c883cb0775049e037812700610cf619e848486b30eb40ca4335803e0d6211bc2370669063e103818e85df06e435540e381c60bba2cdc2cd043111d60cc8227032910362068013001e173a206c5ed00221702156c2ad01760cb61e9813502a90ab62bc840d081e0ab4196806503fe08d21fbc3f7076905ae165847482bf057c0b580c1086204fa2ccc06501ea166204ac09500bd16660358062810f02a40434595815216822c7c2090b13158c03244c3807e10ca258c1d5083511de149800888bb056c258845d098510ae069852c86c306e439a423f885606520fec23f08ed02c60fb843080eb00b40fe807506c202c22b8c14d027d15a617682da8a4f095c2934561825604622abc20f0c9a0192293c18500c5130e01e801b0f0512de1788582893307f43e640df80ce037c1cb44818022173221dc24100bd10d624c813e88570eb40cc43a187420dd220ac141060a03d2205c1df01410c960d8844885f30c940d642c5858a0be21fcc03f0f310c6e01f831a87d701dc261431980fe0c621f4c07f08750966155825882af055c215418d803a0632179c1f109010ac617982b0869b0d3420a4223817e088a1eec07d096d0b4e04083dc80f301e41694355878e0d141e2434787f21f4215ac15d0ac500be15a802f0aad0bbe1e483c506a20d541a382ef016d092e125824501350f561a18345072d0a66030829b053107b60f681f701110ee60de862a86d30da41dc86a7059a1ab21dcc2cf05a21a921cdc1bd03820e6a1d9c2bf03590cfe1b586fe84bf097c21a42b386d61ba214cc299016d093611f80c0835b0fd41dc83b303f606b4117814700ca084c1f48141049a03020d6c5eb07ea0e0c15983b3035a16241ce83d50a4e0c9c05b41ad87ea0e0c1d983b903f60e940d6833f07d210c409e41ad81720fac20581ac8a7b01fc184853c8397076c0e580648ab306940d48064886f01ec21b4553842601922a6c06900c504560de81148a970b2c39944e18022138229fc2dd068e026a172c2a7063e0b921aac35506c20b6a1efc07b07bd10e61e383c5048614d21d6c439023a1f2c21841a7834e0eb229dc3cf078e0b5416b80b68a5b02a404d452b835e00aa1dfc2cb05710ea60d7819484df020416583bf04de11bc1d4876e89c70d842714529807e1eb2292c1bf00fa0b3c3ac87068997034c16480a0866f193419b81d50a9a0664218811c84cf089c133444582fa0bd6130825701e1024603c844508d202420a5c2f50995) (ReplayFast.packedGroup 6 0x19f4148820b0d0e0f7c17983070c3e1a1421181d700ae19c41028025017e10a41a080e686b30a4412880be8683132c21742858ebe0a1206ec29101b90cfe19a8648831b063433f82cd0cfa0a442528648831b0d640c5867f0682187c33e835d0c0e007c01f80bf02260c241a782c909061c2c19f8671031a0d8422d433f803e02cc19f815901a60fe21aec67d0522110c3388025017e010407383090aba0d3c2418487059211a41ae8205028205641bb435d885e0d840c843598cfe1a1433e829104a219221abc29101cd0d3e1848710868b15640ca433f8592102c19f4341895219fa19fc67f05961a1219ac3090b350ca60ac811c864f0c2405f432586fe1c5a18ec3cf08710c5e14b8334862300e4188431581761622188c30b079906fe0e3831081970a5c01e877280b7005426140018002016a062c3e301960312048c081037e0b3c00d842d01221d6a11bc68d03b310cc230846b062d06060dc8484810f0724054808703b214840c0823706ad0a1603281650f090146193832900a1037606e8284841b02a4118413b82d205c409d8560824f076409380648277083409d418f80fa063a188c1a503290c362f6803b0cf90c0e3c580db048e0f22022c01b00890bfe2fa80130cf90bf633880130bdd0bee240861e85c71a1c00885e485a719d400885d484371c8433841bd8436181a08ac5c50022181a000c005000206f407f810508be0452160c0130bf90aa601f801d052a146a067c0cf0c3d0a9e0968674851b136c303416380ca058c2b04285861a1374103848708d2134c18a426d84da1a1a0c2c2090aad04e60be852680f701ec09c4075830a01d2024c0f700910a0e10384a109b909be03e80be84db0dac378414386d61a7a073c04100fe039a025c0d5009503f603d846281730a0c07e852281270bec05c40498092050c0498011002617dc11d85dc8287050c0128093017e082c36b86b5008201f41b584330dc6118423583170dca1b5c0b082670dc209c414887e682871b34049c0bf04de0c24049801104da0124142814309c50a1605f809304de09b40248285002608ec270426f8126012400880130bea176c11dc23b04dd024e05f809300820c24146802507d20f3415382bf035a0dac0b086ee854f01fc02085850916068401283e9057e06b4159428d812609b405f804908220a161848143835a0be414282bf040a0f9a083c0390be9024e365826d017e012404985db020e00e42fa856305a606b42c886dd0842099a083c121004a01fc223835f06d611640ac86db027a0a140a18106812709b405f86cb0126012431a828d007208ec2fa428d812618d4012807f088e0dac230846b0db60c5c36e83cf04760a341ae820505f10a360cd83f70b290a161fa82f9076a084c1eb847884e70b2c1b3426d809209b40098011041609cc2f8826f0ba909ce2f8823b0ba909be1828069093602bc1c0426d817e01fc024826f00820c2410586b1004a16141e6848b034209b2137c20b0d6508ee05480690062111409a823a84db1adc35d855d02de13ba125c0170aa908ee18285530829086e00985e68093012405f41a1852215720adc2910aa9039e006848b0ab9037616484a4819f0dac31d405b884e1c2c0de83450229012e16881c10475012602586110096012400885c501ba012c024805b0026001400085e709b60d940a882d3037206ec14280cf0c2e14ec30040dd8096082c305405b8c1a012e02480110096177402d804b0092004c00185f7060a039c37286cd0dae144c06e84050a9204340ad815907260e5c1ea835882b70f3c086857b0789039e00982a70bed037636b85130d9a044437082a102b6117431b80a90856142c138824b063a0dca02dc04b04161ad2025c04900b6004400980050006000415481a105260c2402583f10e661cbc164821b01ba17042f185cd04b2077439f40dd81ba1e5439f81f504da0c14073825884db1cfc0dc85e90626077406983410aca0f7206ec63d01520c4c264824701ba02741a08518843717e42ef86390dd60c1419f84c883430aa40088013000a17d42ed830505fe06840b086dc8343004c2fa82ab060a00442ed85b10b6a001400082cb037a0b8c1df8707057e0bec18182fd04361b6c0d0826f05821194146870d069e09cc136421b864a154c10d42ff85421b6414b815b08ba11c431a86dd01520cfc094850a8553000410586b305260c24025872f0d6e058435d405b80b6082c154804885c7125c236848f0e16000408a80fb0ec90aa635882a902c21b4a154c0130be60a9e0028001037a0d92096c36b0d71016e02486cb0d9e012e08984830e1603fc3be404980921844024820b009601f435a404b80b6153c02486d7009609c411a804b04e2099c09683ca80b7082c02d807d00921ad202dc20b0a9e012436b831100b6012c1388235846a16ec22281ff0f5609ee03280e7817610242bc405b804a109c3858739085a11a4154829307b60e2c154804b05c6009421387390b0a12d424582930e06056c13d852900b60e3415382ff01cd0e2e1c5815b0d8e06f4395868b040a0be4380438b85920094382805b03721cd41cd40498a9e0124307802506d60fa41d98614867f00940dc81cd03ba13ec143c14500c901262a78599041601fc024828702c204b41b586fa825b129c2598025007a109c14b815b0a8a)))) (q (q (ReplayFast.packedGroup 6 0x6200ac0150cfa011c33f80b1073a1d4c0a88385070608b419840b1810200fc149818b0d0e11dc18780450eba1a1416482cd081a0afc06784c9039a083200ac005002a19fc15380df097a01fc01e86870d0619f40598293066a1d74243861f0756134c20b8056802b19fc342867d08ee1a1a002c0050cfe001400a80b10962023a058c0050c0e001434280050162007c05f80fd0cf902c6002867a811f011c33d400582ae040c00286110dae0a4c00a82a1011e02c40ea863701c6198406a84fc811f1b5c370803f003e1b9406586e707fe045431b82d1011e0aa41778372822b0ba42a440cb81961b9436b829301160b4416e8516819718dc0e98262800b040c00a80050c1e032c30b81150962184a08ac0b10c020b34011818d0c09032e307815b052209443024005802a0cdc0818115000a0054111811b05ba09cc26c80bf016a15d406a812b0c79001608a80cb02060a8400284d9016a04741498518823b1b6420186dc822b032c00880050206007c00a8115024e0a4c08e83270a95047608e85e2824f04741b2411582060a840658005003e005410a84a3017e0b7413981150db20a5c28b40cb8206032c093412b8c7e11dc31a4127803e136405f8127007a0f3424586dd00b21bca047c291011612bc16882dd0552161c047834d0ae5049e03f84568207040c04386cb043a183208ec1cf034e08fc0e18162820718343668103002a12c406580150daa1b4c20886cb05d200fc18383a10c65046e0e9841a8207032c15086cf0d9602d41ad81668197082c00a4019891a02fa00ac0190cea005400c860681671a1c02c867c808b007c0654015803219fc00a80190cfa02fc1498081003e0c242a58685008e12e419a861e8033040c0228019002a183c308811b0c32056c1ef82f30166180208dc61102ae183c30980bf052206f4128833f0c2d040e0228019002a055c08d82930542040a08dc15705421b6414b8103820a040c07f812f0d5615f40c3829d0afd045614983090e6503f61498542808b011400c80150c161844040860501fa186410381150c26106c0ce860e81fb184408a86130276183c07e8600822b183c07e82910c020944059c3bb0c2d01160228015016602fa02dc6b500fe196a022c26f0032016c00a8019008a05c41b1846b02360ad408a81b3068d046e09786ab030e06e40ae8165032208143a98225093202a40f1411583960452022c01f02e2003423f836b0566152418b80450dde133c1dd863a822b046c095811c81e312fc12440cb807e0a4c15c4045852e0a4c37d401980320b4c02240b38d66166435a40458032196c00c860b0032005402280b3007a115c23f848b0d660a4c02c80cb0d6e03c425c81150c62133c364411582d210142728211055e0a7c1ea810c81e31ad40b586ba8197007c07886b4816701fc35a4045825a006600a8019002201140ab85de808b02fc008836506e60a44206811500060684184859b04a2121c17d85e3089e11a439280b3024e0c141714019803202fa01bc0810cc1006600c803d0082183a00cc015008a00dc065820700fa067c00c842d08d2064425d8612833f081c03e85cb0b92171c20d819d84d206e43c040cb819600de103807d06c6115c235848b031e064402c819d033e06e420d86d9003e109c39c836309660ca401b4045808a0054065815b82ae184a065c07d0c1e171400c80f10c21011600a80450dbe16643734045802a01140ab86e1003e1b6414980e6808b00541b5801f00fa032c1388457091611fc0ad81db056a1eac17c8267050a081437280450c6d076e0d0831704ce1b720adc6db0dc614f42f040598526137201bc01f052e0e241c68059080200da078c0410612056a00ac67b002a1ac200dc44f08d2076a00ac60d01e20054365801b04c9087608180ff099a1e340a882a10d9e04bc14a857c8037006c02dc169030d006e05f86ab0d9e06e414a8282802b006c36a836b0d960054043878d0575005601f83770576176400a805b09aa1b34006848b092e0c1c3da85470aaa09f4170828b063e084416183fd087a0f841f284df043a0fca15dc5d90d9a1504367426580361b520edc725024f0204103830b0ade049c0c841c985920c020b8c03d017d049e2ce80c68233085c3a9401b80361ac2043c0110bb1006e33d8087003502460d9878e8037006c366860d0bb217cc00881190c66197401e80910da61b2c00a84f30a7a0b24367873f03b6096208cc3050bb21974365853d0d9e0aac142401b8c1a1b3436585f3060a0464319801b017e0c2406a852504ca1b4a08cc0a90392049a043c08701e3020436640878d96004c1c880870c1a1b34369801b059e13cc05f40878c1a1b3431980bf010e03c436740878612004c02181130a7a121c2ec872505760afc04340f182d2046411183b102e203c21c0c0130bfd0dfe00985f086ef004c00885c286e700442ee4367873a13921b2c0110bb5041e020810684d301042448495088e09a426e436180d200c21a7c255069d035e06b821686bb0dec0a0434f84c207141a2434180fe02fa19fc30504cb09940a082130ac102ce059815d0509037606e80be85530f043844047808e1a020c6c041069d011e0c6867f0cea19f41a08607067e0d04303867d0c3e082c34382f3060e1a1410c852901620b2424186710e720aa406980468683) (q (ReplayFast.packedGroup 6 0x14e099805300de01c4130815280e30e940c44053822601c412e806f02f605f40bf8053009e0ccc2a880fc80e301c4089801500ca05342b880b5044e01cc28681010a0d01ce08984d880e3018c055812880c70574031825504c201dc04183d3012a07c403883c30ef60dd41c7817680e3018c03b8083012a07cc0f8803504e200c403883d303de06e408982c901860dd40da815900e5030e00a8351067a02141ad804d01dd02561e983c706aa0d4416d82f105d607b2041c083033a0f1c1aa82db0ad212da041c1ff04020d8203bc01902ba0b740f28077010601dc0ae801903ca18dc16e809480ef18f40ae801903ca0b7437280c30d8606ec03b851081870b342608510812b18cc16583b90a21020e0e0851105a20b3c36640778c7a1b9416686d280c71dec00c80750226018a03ac0f500d7053408a813e80c7054409f84350456089c0278015016a02fc0428075027100660ae80950192053c041801900d205b4031815f01ca065a00cc0bf00321074089835b016a06e406d81e70a0201ac06a860c80d7180c3218641003e01fc0358644803306e400c404b82820adc09e823d050d00660898015017e006431b86010c7e18d400f84770c72030431e40198226136405a80770c221b5c14980d50096140400c86e480ef01dc08984d9016a030c166851d0f2e0b7428080d50c1e0104388812d0c25020e0a7819908ea0654107806500de0514027813d010608820a7c1a304c2025405f8195032e07c40cd8015022602d40a881398a6e03be286850301f2141a064c0c9029e07140c38194819303240cc819703a205cc09f40c9841e0824032806f028a04f40548220812b057434c80bf02e202540ae8609019205d403f820506121a5c255829309e2152c21786a101a6075c29640c98c12188c34d8699066a1a5a04ac171040a02fc0ae818d04ae05d403f819f032603bc1b0809502f61d5c239828101921a64020830908a609f2077c26104ae01a409c817d01de1f0c054805f0eae0d2c2c182b10111067e0b8818d032a04cc130825706c2067c12680a90a99067e0418472812b01a404a854c831b06340ca819b833606760f981f106c1066e11e874b00ca08a4239418d80d2089c0c38431087601920c3c1f903ee0d820bac15d0d3505c60b8815d0ada050a0b8c15d0ce105b6122824700bd029e10f80a682d71864309860f05e6185a0b4c06508320d120b3c1ab0e9d044e087804900290376089821680fb020406e403780fa00da0a7c25502cd03de07b814e82cf0714055809f0f72026a0b2c753012211320a7c13f0282053c05d4155879e14bc3e8856b06aa0f1c13a8288816705541e980b282b7058c12d81a302b5058e203814102be065a094c1cd025105861ce81ad0abe162c11a8151083d0576091800482af080c3da41358092043c023801502de0d9c024810f008e005405f87e3040a00940ae813500fa010408781d903d2055c1d78690826b01240878047002a1f8c1098479063605440b782b7081a02bc1ce813506ea07ec2d0415d821e012400a87e3042611e418d815102de02fc15b81ad057e055c20681b102b702bc2d0415780fa010408783e9046d04ee1ed812a826f03a41988384816702cc3f4412b821e19ec02486d481ef08241078314810303dc03e80810cad03de328807f0d29037606e80f70009037634986990256037407b836b0d361a7c1fa81ad0fa20afc0cd813681bb1a7409580f70d361a5c06e86a2825703dc00286a101ee00140958696826f02fc17c83090fa904ae07b80050d3a03dc00280f70d360d6434c40c1855619340c2813f0282065c0b680c0818f04ac2b1406b80d6031c096841102570f3c0f0812a825b012409682ab025605443a9849f077a03a2096c025009202d408780bf06120104096811f025f04140d7850c825b0dac18485fb00260b7c2cc828b0146136a063c06b0d9a031c2a481bf0ea61dec10480ba825706142b640c7821e02fc02083d9023e1522035c06b021e19f2035c12b021e0054263810f002a0c6c0b787e3017e083c1148741040a1274020839505161574243844f018e034c096805f00d60cb4032412d8082043c206824b021e173a095c10f0cfd049e087834081e3009416583bf08fa11bc078848e823f0094006847f073a15ac2a88271023e09ac30d8136823b0d5c376411b821e19d208bc10f017d04561158472822705d421d40b786120f32036c0b700da0a62086c207061602043928324818f0c24063410386ea0de41cf82788043008408140e38526038a081c1bb084903f61fd838281c70a5436740df852e1b62065c0bb072d030e01280210b1902ce1ca83490af102c61fe877e809701dc025409387021a1a002c0c30009005630380150cf5007e22d8745022500663cb8302802b19fc0028671002a19f40588093003e006433b82150ad9007e0408293003e0c9c0594093802a19f40588047002a1014049840504320b2408640b181620d04149801f01961a12058c0b106820a4c00f83cf01be19e425e859b0e660bd431040df807e0a4c18387290b360b2433a82ad0c3d02c6058868501020a4c00f80cb897a152a058c3cf0d0e020401f8293003e0c3c18382c904fe0f1c24480b08167152c34240b18372045a00ac67f002a19f405880190d0902c60b0804680330b2c0b5847b0e4a) (ReplayFast.packedGroup 6 0x8140dc83e50e0a116c1fe81590af21b82007c00f000e082c0878005002a000401284db0a920dac136803f052611dc18383f10e1e1bbc13f80cf0592015c0eb8487040a02c41e4400f821e00142b18014800b0014000820b002200640b180b509b2045c12a8261037e0d3c01c834505ba06e40f881f3008a003c0038025021e011c09080170b021e4429c808d0c6d00660078043004e001c012820b021e00642a4856304da0c1c01d807b019e00741598357017d0076003820b02220c6c0b780f7008a016c084802a8033001c012820b021e19fc3438047061a19f418d87e3060e051c0c28117079a1a1200bc007004a0ea40dc81170e4603ac2304011800a000400885f70dae001c10586e7021e19fc0a8877b0cc20c6c0ac86e100521d140194011800a000410580170032058c0df836b0bf605440084019802e001c105804500321dec08b815900fe00a41af84610082125436f85670db900662ff85f50bfa0bcc2fc4017821e011c26385ec800b062c002864d02c500460df825b026e008a000c6cb0cba001c00e80410d9a01fc09583070b5e16ac087867b040e00042ec8019004218ca000c04100fe005c00880e707d2156c18c800100f20a941708339063e097a00ec6cb000e043c33d812b0d9a1ac4208865d061601fc02f860d003a00bc0df806301ee038c073402f821e0054369860d007e007409586b108220c1c0ef86cf00c603dc21b834f0c65001602a8005024600d4002805502621a4a002c035009602fc002802e80ab00d402a80050ba1015601a810b0ba1012e01a804b0ba601742eb404b8096057434a404b80ca1a6a01ac0350d6a1774005815a808b1f8c0b783950af20a6c21f4035821e019c02286cb0bb600d4012800b00a217d4188865e808b019c087804b008a015433a80490d7901561ed800905e60a2c35b816f02f20e5a022c20b00d2045c012810f00aa01142f2406985960094087830700120bcc1458069024e055c15e8271091e12fc1d682b3008d01a6087834100bd012e02585d902b61ac2033c5e30016056c35d406582ce0012031c4cd0016021a030c2ab075206bc2b682c5047a0824027806507ae07c4081405d824a0012025c00b0bb101160058092806b19f402486de8043008407f80b88063035c033402d83720d541e2843906b900a600b80f28047071c1e981a8800f008c085800680470014003c06108aa018400386a30052058402540078052020434d86970d320f6c0188045005a18240038023021e012c3f1816f056e085c11e824304820e5c1458729059200d2018c10f0062086a016c69900ba01040168149017d017634d8029010201842168693021a194a014c0610052062c02e869a80c3050c087867080bf058c12a826104b61f5c0d2834502d208140fa83ef076e0afc39e405d805e194a025c0050095016e12a80b280ab010405b4053826a04ea01bc03700b5014608782fe809f043c028404d804a0002017c6930d2e19c434c802f0c121664390803180160bf2017c6990d2e00bc10586a2805f00bc1ed86710d3a0bcc1ef86a10c460dac0eb8057063a1a7a017c67100820c2418d80f702a20bf403d8623069e050a016c0410a61006600c80d30a5a0c4c0dc81c8803308e40c083dc801715dc018800b04b6095400c81188017014400c815d00960aac0ae801900a2012c0188491016a02fc02180270016053415b806b027e07f400a822b044e147c02784f50a1a03bc191802f005a145427682e703d6029a025c07d00a5002e03280bb0282012c03882430a02032c1c982af00160574304829f01aa0d0c01ac0a10c4500c6028801902ba08ec00a803100fa0c14155827a8063015411d801500a200640ae803100ba01f2018c0550156022c11d801500be07c40fa81ef006a00c4224808504ee0cbc02682c7074e018403180f90a1e0294275406389ce0294282406189d20294284405f8156095404f809b0a7e038202ec1cd07a60db202ac23b002a0c14028801902ba015403e82ab015e09ea02ac05102ba08ec00a83050032015402e827b00f90176037844500610156028815d0c4608ec30480150032095406d80bf00fa035402a82c905ba0f4c20283c5037207c40f783eb09ee03ec27c405584b20da427f4053808e19ca028c05300c6006402a805100da01a402e8075039a02ac1e9806106f60f1202ec0690e2a017402f406d80a2014c034801906361f8c0a680dc80a3012403b805500a6018c02880ad05ee112a028c06300aa01cc0ee805304b201a416b809701320d8402f806d02fa01440cd83ec80e701540298063010602a41b080730b05020e024807787b6011c0954073880a0dc41e2405580a6018c00c805480c30364030405580d2057405483610b060154176837d05b2018604e806080a7018c00c80530152044c0b2801506d60a342b1826d0a92104423b86ee80e30adc0a0824100c9015626481830625014e031801900a6094c12a81dd00aa06dc296824f0a650156031805303ba01541e787d10a5e05541e3835507460a2202ac05300c607740548089010a052c1b7405380c6014c03880530226018c0398065045e0152039c11300c6073405583d303ee027c1e28375073a14d202ac0a90032096c04880cd046608c402a832b058e0d4c1e882d501d2104a038c0a90f1e01940e683d30179))) (q (ReplayFast.packedGroup 4 0x114426880c4801b0014003810f001a003c169804f06fd003e002811a801b00143598009000a045c006860b0b321ac2006c001000a003c08b800900fe1acc020800d0916039c14581a101461ada007c007004a0002004c117000a001c087867f006e00243bd86d702b20104000835f00161772004c007021e19fc00286b5022e00dc02486e7040e0dac37183d90bee00e40008025009a10cc372846b079e047c0168190800b004400783a7000e001400080250416005c08b807f0032007430c860f0b2e164c30b82cb0012055c19d828f05ca03c200ec019000e082c26c811700220004012803d003a16641e686dc803b003c00b8007003a0184028401d8032001c105800f002e136408b8011021e001400a8001004a0a4c397806105810066008800f002e045c03f820b016a13640878005002a00040638019025e13c200cc007021e006406081bc8033010403f811e802f004400780050002082c00c80170c32183c30983df0a56180200bc0190022003c00380010416045c26c8017075214ac0dc8635003e18e200cc011021e001400a8001041605ac003811709b201fc01e80190806103c36e85e30b32002c16040198db216e4375401787e2166c06f40118dae0014308800704161b9c0078001022e136402c8483090e1c2c269856d0752) (q (ReplayFast.packedGroup 3 0x81c00483090082005400287e3063605bc00082290fa6187c018801b0516121c2ae40038006001c024800d0012045c002853700161d4c2268151040a089c11683870502000401282a306321b743e885628017003408b800900fe001c083800b009a0002005c117020e000c0038049001201fc0878001004a002c379826d0dbe047c08e400b8006045c00380490a6e0dac004811700fe001c0128585088e03b4249849709ae11ac1708009001a045c18582070e2e063c1f1832101a1000e0038049021e002c00182e28017004c00380490006002c2ff4003801a045c004807f040e0dac1858013000604140c7846b08ce) (ReplayFast.packedGroup 0 0x878003011e003408b8003000e043c33e80530d0e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13393 : (runProg 5 (evenMask 217) (s13393,get4 s13393 0) p13393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h34 h50 h74 h77 h85 h97 h98 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u33 := (R u97 Z1659 97)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have u81 := (R u113 (R u97 Z2520 97) 113)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s13393 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1458 96),Z3226,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u1 Z426 1),Z1924,Z3656,(R (R Z7527 u34 34) u98 98)⟩,⟨(R u50 Z901 50),Z2305,(R u97 Z4236 97),(R Z7827 u105 105)⟩,⟨(R u96 Z1238 96),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5403,(R u96 Z1238 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1532 32),(R u112 (R u96 Z3306 96) 112),Z7319⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z2026 u99 99) u101 101),Z3756,(R (R Z7595 u34 34) u98 98)⟩,⟨Z992,(R u48 Z2360 48),Z4751,Z992⟩,⟨Z1316,(R u116 Z2873 116),(R (R Z6364 u34 34) u98 98),Z1316⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1601 96),Z3385,(R (R Z7362 u99 99) u101 101)⟩,⟨Z639,Z2139,Z3854,(R Z7701 u99 99)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2431 112),Z5071,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1380,(R (R Z3025 u51 51) u57 57),(R (R Z6721 u34 34) u98 98),Z1380⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u96 Z1652 96),Z3505,(R (R (R (R Z7446 u34 34) u77 77) u98 98) u105 105)⟩,⟨(R Z774 u77 77),(R u48 Z2243 48),Z3880,(R (R (R Z7750 u34 34) u98 98) u105 105)⟩,⟨(R u85 Z1178 85),(R u112 Z2481 112),Z5213,(R u85 Z1178 85)⟩,⟨Z1408,(R (R Z3126 u53 53) u57 57),(R (R Z6845 u34 34) u98 98),Z1408⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1497 85),Z3252,(R (R Z7097 u34 34) u98 98)⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z1972 u98 98) u101 101),Z3668,(R (R Z7539 u101 101) u105 105)⟩,⟨Z920,Z2313,(R u97 Z4360 97),Z920⟩,⟨Z1250,(R (R Z2810 u51 51) u53 53),Z6014,Z1250⟩⟩,⟨⟨Z158,(R u96 Z1547 96),Z3320,Z7330⟩,⟨(R u74 Z593 74),(R u48 Z2045 48),Z3761,(R (R Z7605 u101 101) u105 105)⟩,⟨(R u116 Z1022 116),(R u112 Z2378 112),Z4775,(R u116 Z1022 116)⟩,⟨Z1340,Z2962,(R (R Z6494 u34 34) u98 98),Z1340⟩⟩,⟨⟨Z263,(R u96 Z1605 96),Z3433,(R (R (R Z7401 u34 34) u77 77) u98 98)⟩,⟨Z671,Z2189,Z3860,(R Z7717 u105 105)⟩,⟨(R u85 Z1127 85),(R u112 Z2435 112),Z5097,(R u85 Z1127 85)⟩,⟨Z1394,(R (R Z3051 u115 115) u121 121),(R Z6741 u105 105),Z1394⟩⟩,⟨⟨Z380,Z1783,Z3559,(R (R (R Z7452 u34 34) u77 77) u98 98)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2261 48),(R u97 Z4064 97),(R (R Z7763 u34 34) u98 98)⟩,⟨(R u85 Z1187 85),(R u112 Z2487 112),Z5264,(R u85 Z1187 85)⟩,⟨Z1412,(R (R Z3153 u117 117) u121 121),(R (R Z6922 u34 34) u98 98),Z1412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1505,Z3260,(R (R (R Z7130 u34 34) u98 98) u105 105)⟩,⟨Z536,Z1989,Z3701,Z7564⟩,⟨Z936,(R (R Z2344 u77 77) u105 105),(R u97 Z4492 97),Z936⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z2834 u115 115) u117 117),Z6098,(R (R Z1280 u17 17) u57 57)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1557 96),Z3325,Z7352⟩,⟨Z616,(R u112 Z2067 112),Z3823,(R (R (R Z7688 u34 34) u98 98) u99 99)⟩,⟨(R u116 Z1031 116),(R u112 Z2388 112),Z4910,(R u116 Z1031 116)⟩,⟨(R u74 Z1349 74),Z2985,(R (R (R Z6537 u34 34) u98 98) u101 101),(R u74 Z1349 74)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u32 Z1642 32),Z3447,(R Z7412 u77 77)⟩,⟨(R Z721 u77 77),Z2209,Z3869,(R (R (R Z7738 u34 34) u98 98) u99 99)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u112 Z2472 112),Z5145,(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1398,(R u116 Z3086 116),(R (R Z6808 u34 34) u98 98),Z1398⟩⟩,⟨⟨Z392,Z1818,Z3617,(R (R Z7491 u34 34) u98 98)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2275 112),(R u97 Z4148 97),(R (R Z7767 u34 34) u98 98)⟩,⟨Z1192,(R u116 Z2674 116),Z5280,Z1192⟩,⟨(R u96 Z1444 96),(R Z3179 u54 54),(R (R Z6982 u34 34) u98 98),(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u32 Z1521 32),(R u48 (R u32 Z3280 32) 48),(R (R Z7136 u34 34) u98 98)⟩,⟨Z557,Z2013,Z3708,(R (R (R Z7589 u34 34) u98 98) u101 101)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u48 Z2350 48),(R u97 Z4632 97),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z2840,(R (R Z6254 u34 34) u98 98),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R u1 Z199 1),(R u32 Z1576 32),Z3333,(R (R Z7358 u34 34) u98 98)⟩,⟨Z632,(R (R Z2107 u33 33) u57 57),Z3829,(R (R Z7694 u34 34) u98 98)⟩,⟨(R u85 Z1070 85),(R u48 Z2406 48),Z4947,(R u85 Z1070 85)⟩,⟨Z1360,(R (R Z2997 u114 114) u121 121),(R (R Z6554 u34 34) u98 98),Z1360⟩⟩,⟨⟨Z323,(R u96 Z1646 96),Z3495,(R Z7422 u77 77)⟩,⟨Z768,(R (R Z2236 u99 99) u105 105),Z3874,(R (R (R Z7744 u34 34) u98 98) u101 101)⟩,⟨Z1148,(R u112 Z2477 112),Z5185,Z1148⟩,⟨Z1403,Z3101,(R (R (R Z6839 u34 34) u98 98) u99 99),Z1403⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1866 u98 98) u99 99),Z3645,Z7521⟩,⟨Z894,(R u112 Z2287 112),(R u97 Z4204 97),(R (R Z7781 u99 99) u105 105)⟩,⟨(R u32 Z1221 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5305,(R u32 Z1221 32)⟩,⟨(R u96 Z1451 96),(R u118 Z3202 118),(R (R Z6997 u34 34) u98 98),(R u96 Z1451 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1463,Z3234,(R Z7059 u99 99)⟩,⟨(R u74 Z497 74),(R Z1948 u54 54),Z3663,(R (R Z7528 u34 34) u98 98)⟩,⟨(R u50 Z902 50),Z2308,(R u97 Z4296 97),(R Z7828 u105 105)⟩,⟨(R u96 Z1241 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5745,(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1534 32),(R u112 (R u96 Z3309 96) 112),(R (R Z7322 u34 34) u98 98)⟩,⟨Z565,(R (R Z2029 u99 99) u101 101),Z3758,(R (R Z7596 u34 34) u98 98)⟩,⟨Z1018,(R u48 Z2364 48),Z4757,Z1018⟩,⟨(R u74 Z1336 74),(R u118 (R u116 Z2878 116) 118),(R (R Z6410 u34 34) u98 98),(R u74 Z1336 74)⟩⟩,⟨⟨Z247,(R u96 Z1602 96),Z3424,(R (R Z7363 u99 99) u105 105)⟩,⟨Z640,(R (R Z2162 u10 10) u34 34),Z3855,(R Z7703 u99 99)⟩,⟨Z1095,(R u112 Z2432 112),Z5072,Z1095⟩,⟨Z1388,(R (R Z3046 u115 115) u121 121),(R Z6722 u99 99),Z1388⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u96 Z1653 96),Z3506,(R (R (R Z7449 u34 34) u77 77) u98 98)⟩,⟨Z775,(R u48 Z2247 48),Z3881,(R (R (R Z7751 u34 34) u98 98) u105 105)⟩,⟨Z1181,(R u112 Z2483 112),Z5217,Z1181⟩,⟨Z1409,(R (R Z3130 u53 53) u57 57),(R (R Z6846 u34 34) u98 98),Z1409⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),Z1499,Z3253,(R (R Z7118 u34 34) u98 98)⟩,⟨Z512,Z1977,Z3670,(R Z7545 u101 101)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2314,(R u97 Z4392 97),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1254,(R Z2812 u51 51),Z6022,Z1254⟩⟩,⟨⟨Z161,(R u96 Z1548 96),Z3321,(R (R Z7343 u34 34) u98 98)⟩,⟨Z599,(R u48 Z2050 48),Z3762,(R Z7611 u101 101)⟩,⟨Z1023,(R u112 Z2385 112),Z4779,Z1023⟩,⟨(R u74 Z1341 74),(R u50 Z2963 50),(R (R (R Z6533 u34 34) u98 98) u99 99),(R u74 Z1341 74)⟩⟩,⟨⟨Z267,(R u96 Z1606 96),Z3437,(R (R Z7403 u77 77) u101 101)⟩,⟨(R Z697 u10 10),Z2203,Z3862,(R (R (R (R Z7733 u34 34) u98 98) u99 99) u101 101)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R u112 Z2436 112),Z5100,(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1395,Z3052,Z6744,Z1395⟩⟩,⟨⟨Z385,(R (R Z1788 u33 33) u51 51),Z3560,(R (R (R Z7453 u77 77) u99 99) u101 101)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2269 112),(R u97 Z4072 97),(R (R Z7764 u34 34) u98 98)⟩,⟨(R u85 Z1188 85),(R u50 (R u49 Z2531 49) 50),Z5265,(R u85 Z1188 85)⟩,⟨(R u32 Z1425 32),(R (R Z3156 u117 117) u121 121),(R Z6933 u77 77),(R u32 Z1425 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1507 85),Z3261,(R (R Z7133 u34 34) u98 98)⟩,⟨Z538,Z1990,Z3703,(R (R Z7578 u34 34) u98 98)⟩,⟨(R (R Z959 u17 17) u51 51),(R (R Z2345 u77 77) u101 101),(R u97 Z4536 97),(R (R Z959 u17 17) u51 51)⟩,⟨Z1281,(R (R Z2835 u115 115) u117 117),(R (R Z6129 u34 34) u98 98),Z1281⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1558 96),Z3326,(R (R (R Z7353 u34 34) u98 98) u99 99)⟩,⟨Z621,(R u112 Z2070 112),Z3824,(R (R (R Z7689 u34 34) u98 98) u101 101)⟩,⟨(R u116 Z1034 116),(R u112 Z2389 112),Z4916,(R u116 Z1034 116)⟩,⟨(R u74 Z1352 74),(R (R Z2993 u114 114) u121 121),(R (R (R Z6538 u34 34) u98 98) u101 101),(R u74 Z1352 74)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1643 96),Z3449,(R (R (R Z7413 u34 34) u77 77) u98 98)⟩,⟨Z724,Z2214,Z3870,(R (R (R Z7739 u34 34) u98 98) u99 99)⟩,⟨(R u118 Z1137 118),(R u112 Z2473 112),Z5146,(R u118 Z1137 118)⟩,⟨Z1400,(R u116 Z3087 116),(R Z6811 u105 105),Z1400⟩⟩,⟨⟨Z403,(R (R Z1844 u34 34) u52 52),Z3619,(R Z7492 u99 99)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2279 112),(R u97 Z4160 97),(R (R Z7768 u34 34) u98 98)⟩,⟨Z1193,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5286,Z1193⟩,⟨(R u96 Z1445 96),(R Z3184 u54 54),(R (R (R Z6992 u34 34) u98 98) u99 99),(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1522 32),(R u48 (R u32 Z3283 32) 48),(R (R Z7145 u101 101) u105 105)⟩,⟨(R (R Z559 u67 67) u73 73),Z2023,Z3710,(R (R (R Z7590 u34 34) u98 98) u105 105)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2351 48),(R u97 Z4656 97),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1307,(R (R Z2866 u52 52) u54 54),(R Z6298 u77 77),Z1307⟩⟩,⟨⟨(R u1 Z201 1),(R u32 Z1582 32),Z3335,(R (R Z7359 u34 34) u98 98)⟩,⟨Z633,(R (R Z2108 u33 33) u57 57),Z3830,(R (R Z7695 u34 34) u98 98)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u48 Z2411 48),Z5058,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1374,(R (R Z3020 u51 51) u57 57),(R (R Z6558 u34 34) u98 98),Z1374⟩⟩,⟨⟨Z326,(R u96 Z1648 96),Z3500,(R (R (R Z7434 u34 34) u77 77) u98 98)⟩,⟨(R Z771 u77 77),(R (R Z2237 u99 99) u105 105),Z3875,(R (R (R Z7745 u34 34) u98 98) u101 101)⟩,⟨Z1167,(R u112 Z2478 112),Z5186,Z1167⟩,⟨Z1404,Z3105,(R (R (R Z6840 u34 34) u98 98) u101 101),Z1404⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1894 u33 33) u53 53),Z3647,(R (R (R Z7522 u34 34) u98 98) u99 99)⟩,⟨Z897,Z2295,(R u97 Z4212 97),(R Z7812 u101 101)⟩,⟨(R u96 Z1229 96),(R u118 Z2774 118),Z5306,(R u96 Z1229 96)⟩,⟨(R u96 Z1452 96),Z3207,(R (R Z6998 u34 34) u98 98),(R u96 Z1452 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1466,Z3248,(R (R (R Z7072 u34 34) u77 77) u98 98)⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u118 Z1966 118),Z3665,(R (R Z7529 u34 34) u98 98)⟩,⟨(R u50 Z903 50),Z2311,(R u97 Z4304 97),(R u50 Z903 50)⟩,⟨(R u96 Z1244 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5746,(R u96 Z1244 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1535 32),(R u112 (R u96 Z3310 96) 112),(R Z7323 u99 99)⟩,⟨(R Z588 u10 10),(R u48 Z2032 48),Z3759,(R (R Z7598 u99 99) u105 105)⟩,⟨(R u116 Z1019 116),(R u112 Z2375 112),Z4769,(R u116 Z1019 116)⟩,⟨Z1337,(R u118 (R u116 Z2879 116) 118),(R Z6418 u101 101),Z1337⟩⟩,⟨⟨Z261,(R u96 Z1603 96),Z3427,(R Z7366 u99 99)⟩,⟨Z643,(R u74 Z2178 74),Z3856,(R Z7708 u101 101)⟩,⟨(R u85 Z1124 85),(R u112 Z2433 112),Z5083,(R u85 Z1124 85)⟩,⟨Z1389,(R (R Z3047 u115 115) u121 121),(R (R Z6738 u34 34) u98 98),Z1389⟩⟩,⟨⟨(R Z350 u69 69),(R u96 Z1655 96),Z3555,(R (R (R Z7450 u34 34) u77 77) u98 98)⟩,⟨Z777,(R u48 Z2253 48),(R u97 Z3984 97),(R (R (R Z7752 u34 34) u98 98) u105 105)⟩,⟨(R u85 Z1185 85),(R u112 Z2484 112),Z5242,(R u85 Z1185 85)⟩,⟨Z1410,(R (R Z3131 u53 53) u57 57),(R (R Z6847 u34 34) u98 98),Z1410⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u85 Z1501 85),Z3254,(R (R (R Z7128 u34 34) u98 98) u99 99)⟩,⟨Z516,Z1984,Z3672,(R Z7550 u105 105)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2315,(R u97 Z4452 97),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z2813 u51 51) u53 53),Z6026,(R (R Z1278 u17 17) u57 57)⟩⟩,⟨⟨Z184,(R u96 Z1549 96),Z3323,(R Z7344 u99 99)⟩,⟨Z600,(R u112 Z2061 112),Z3763,(R Z7616 u105 105)⟩,⟨(R u116 Z1024 116),(R u112 Z2386 112),Z4808,(R u116 Z1024 116)⟩,⟨Z1342,Z2965,(R (R (R Z6534 u34 34) u98 98) u99 99),Z1342⟩⟩,⟨⟨Z287,(R u96 Z1607 96),Z3445,(R (R Z7404 u77 77) u105 105)⟩,⟨(R u74 Z714 74),Z2204,Z3863,(R (R (R (R Z7734 u34 34) u98 98) u99 99) u105 105)⟩,⟨(R u85 Z1129 85),(R u112 Z2437 112),Z5139,(R u85 Z1129 85)⟩,⟨Z1396,(R Z3078 u52 52),(R (R Z6769 u34 34) u98 98),Z1396⟩⟩,⟨⟨Z386,(R (R Z1789 u33 33) u51 51),Z3561,(R (R (R Z7454 u77 77) u99 99) u105 105)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2273 112),(R u97 Z4104 97),(R (R Z7765 u34 34) u98 98)⟩,⟨(R u85 Z1189 85),(R u116 Z2671 116),Z5266,(R u85 Z1189 85)⟩,⟨(R u32 Z1432 32),(R (R Z3157 u117 117) u121 121),(R (R Z6949 u34 34) u98 98),(R u32 Z1432 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u85 Z1510 85),Z3262,(R (R Z7134 u34 34) u98 98)⟩,⟨Z544,Z1993,Z3704,(R Z7581 u105 105)⟩,⟨(R (R Z960 u17 17) u51 51),(R (R (R Z2346 u77 77) u101 101) u105 105),(R u97 Z4572 97),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z2836 u115 115) u117 117),(R (R Z6130 u34 34) u98 98),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1559 96),Z3327,(R (R (R Z7354 u34 34) u98 98) u101 101)⟩,⟨Z622,(R u112 Z2074 112),Z3825,(R (R (R Z7690 u34 34) u98 98) u105 105)⟩,⟨(R u116 Z1035 116),(R u112 Z2390 112),Z4926,(R u116 Z1035 116)⟩,⟨(R u74 Z1353 74),(R (R Z2994 u114 114) u121 121),(R (R (R Z6539 u34 34) u98 98) u101 101),(R u74 Z1353 74)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1644 96),Z3452,(R (R Z7415 u77 77) u101 101)⟩,⟨Z735,Z2225,Z3871,(R (R (R Z7740 u34 34) u98 98) u99 99)⟩,⟨(R u118 Z1140 118),(R u112 Z2474 112),Z5147,(R u118 Z1140 118)⟩,⟨Z1401,(R u116 Z3092 116),(R (R Z6829 u34 34) u98 98),Z1401⟩⟩,⟨⟨Z404,(R u116 Z1863 116),Z3620,(R (R Z7512 u34 34) u98 98)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2280 112),(R u97 Z4172 97),(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨Z1194,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5298,Z1194⟩,⟨(R u96 Z1446 96),(R u118 Z3189 118),(R (R (R Z6993 u34 34) u98 98) u101 101),(R u96 Z1446 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1523 32),(R u48 (R u32 Z3284 32) 48),(R (R (R Z7297 u34 34) u77 77) u98 98)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z2024 u99 99) u101 101),Z3713,(R (R Z7593 u34 34) u98 98)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2352 48),(R u97 Z4676 97),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1309,(R u118 (R u116 Z2867 116) 118),(R (R (R Z6310 u34 34) u77 77) u98 98),Z1309⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1599 96),Z3337,(R (R Z7360 u34 34) u98 98)⟩,⟨Z634,(R (R Z2109 u33 33) u57 57),Z3832,(R (R Z7696 u34 34) u98 98)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2428 112),Z5062,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1375,(R (R Z3021 u51 51) u57 57),(R (R Z6566 u34 34) u98 98),Z1375⟩⟩,⟨⟨Z346,(R u96 Z1649 96),Z3501,(R (R (R (R Z7444 u34 34) u77 77) u98 98) u99 99)⟩,⟨(R Z772 u77 77),(R (R Z2239 u99 99) u105 105),Z3876,(R (R (R Z7746 u34 34) u98 98) u101 101)⟩,⟨(R u85 Z1175 85),(R u112 Z2479 112),Z5203,(R u85 Z1175 85)⟩,⟨Z1405,Z3108,(R (R (R Z6841 u34 34) u98 98) u105 105),Z1405⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1896 u33 33) u53 53),Z3649,(R (R (R Z7523 u34 34) u98 98) u101 101)⟩,⟨(R u50 Z898 50),Z2302,(R u97 Z4224 97),(R Z7813 u101 101)⟩,⟨(R u96 Z1232 96),(R u118 Z2775 118),Z5319,(R u96 Z1232 96)⟩,⟨(R u96 Z1456 96),Z3211,(R (R Z6999 u34 34) u98 98),(R u96 Z1456 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1485,Z3250,(R (R Z7085 u34 34) u98 98)⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u118 Z1970 118),Z3666,(R (R Z7530 u34 34) u98 98)⟩,⟨(R Z904 u17 17),Z2312,(R u97 Z4352 97),(R Z904 u17 17)⟩,⟨(R u96 Z1247 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5827,(R u96 Z1247 96)⟩⟩,⟨⟨Z141,(R u96 Z1546 96),Z3319,(R Z7325 u105 105)⟩,⟨(R Z591 u10 10),(R u48 Z2041 48),Z3760,(R Z7603 u99 99)⟩,⟨Z1021,(R u112 Z2376 112),Z4773,Z1021⟩,⟨(R u74 Z1339 74),Z2946,(R Z6422 u105 105),(R u74 Z1339 74)⟩⟩,⟨⟨Z262,(R u96 Z1604 96),Z3430,(R Z7375 u101 101)⟩,⟨Z644,(R (R Z2183 u98 98) u105 105),Z3859,(R Z7714 u105 105)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R u112 Z2434 112),Z5091,(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1390,(R (R Z3049 u115 115) u121 121),(R Z6740 u101 101),Z1390⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u96 Z1658 96),Z3557,(R (R (R Z7451 u34 34) u77 77) u98 98)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2260 48),(R u97 Z4060 97),(R (R (R Z7753 u34 34) u98 98) u105 105)⟩,⟨(R u85 Z1186 85),(R u112 Z2485 112),Z5259,(R u85 Z1186 85)⟩,⟨Z1411,(R (R Z3152 u117 117) u121 121),(R (R Z6891 u34 34) u98 98),Z1411⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1503 85),Z3255,(R (R (R Z7129 u34 34) u98 98) u101 101)⟩,⟨Z524,Z1988,Z3699,(R Z7551 u105 105)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z2343 u77 77) u101 101) u105 105),(R u97 Z4460 97),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1279 u17 17) u57 57),Z2822,(R (R Z6062 u34 34) u98 98),(R (R Z1279 u17 17) u57 57)⟩⟩,⟨⟨Z186,(R u96 Z1556 96),Z3324,(R Z7346 u105 105)⟩,⟨(R u74 Z605 74),(R u112 Z2064 112),Z3820,(R Z7617 u105 105)⟩,⟨(R u116 Z1025 116),(R u112 Z2387 112),Z4863,(R u116 Z1025 116)⟩,⟨(R u74 Z1343 74),(R u50 Z2966 50),(R (R (R Z6535 u34 34) u98 98) u99 99),(R u74 Z1343 74)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u96 Z1608 96),Z3446,(R Z7410 u77 77)⟩,⟨(R u74 Z715 74),Z2205,Z3868,(R (R (R Z7737 u34 34) u98 98) u99 99)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u48 Z2471 48),Z5144,(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1397,(R u116 Z3080 116),(R (R Z6796 u34 34) u98 98),Z1397⟩⟩,⟨⟨Z391,(R (R Z1791 u33 33) u51 51),Z3613,(R (R Z7460 u77 77) u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2274 112),(R u97 Z4124 97),(R (R Z7766 u34 34) u98 98)⟩,⟨(R u85 Z1190 85),(R u116 Z2672 116),Z5267,(R u85 Z1190 85)⟩,⟨(R u96 Z1440 96),Z3158,(R (R Z6961 u34 34) u98 98),(R u96 Z1440 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1515 u77 77),(R u48 (R u32 Z3274 32) 48),(R (R Z7135 u34 34) u98 98)⟩,⟨Z548,Z1996,Z3706,(R (R (R Z7588 u34 34) u98 98) u99 99)⟩,⟨(R (R Z962 u17 17) u51 51),(R (R (R Z2347 u77 77) u101 101) u105 105),(R u97 Z4628 97),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R Z2839 u115 115) u117 117),(R (R Z6131 u34 34) u98 98),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1561 96),Z3328,(R (R (R Z7355 u34 34) u98 98) u105 105)⟩,⟨Z628,(R u112 Z2076 112),Z3827,(R (R Z7693 u34 34) u98 98)⟩,⟨Z1036,(R u48 Z2405 48),Z4932,Z1036⟩,⟨Z1355,(R (R Z2996 u114 114) u121 121),(R (R (R Z6542 u34 34) u98 98) u105 105),Z1355⟩⟩,⟨⟨(R Z299 u66 66),(R u96 Z1645 96),Z3456,(R (R Z7416 u77 77) u105 105)⟩,⟨Z767,Z2234,Z3872,(R (R (R (R Z7741 u34 34) u98 98) u101 101) u105 105)⟩,⟨(R u118 Z1141 118),(R u112 Z2476 112),Z5183,(R u118 Z1141 118)⟩,⟨Z1402,(R u116 Z3093 116),(R Z6832 u105 105),Z1402⟩⟩,⟨⟨(R u1 Z417 1),(R u116 Z1864 116),Z3644,Z7520⟩,⟨Z883,(R u112 Z2285 112),(R u97 Z4192 97),(R (R Z7775 u99 99) u101 101)⟩,⟨Z1199,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5303,Z1199⟩,⟨(R u96 Z1450 96),Z3191,(R (R (R Z6994 u34 34) u98 98) u105 105),(R u96 Z1450 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1531 32),(R u112 (R u96 Z3300 96) 112),(R (R Z7310 u34 34) u98 98)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z2025 u99 99) u101 101),Z3716,(R (R Z7594 u34 34) u98 98)⟩,⟨Z989,(R u48 Z2359 48),(R u97 Z4704 97),Z989⟩,⟨Z1312,(R u116 Z2872 116),(R (R Z6362 u34 34) u98 98),Z1312⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1600 96),Z3384,(R (R Z7361 u34 34) u98 98)⟩,⟨Z638,Z2136,Z3852,(R (R Z7697 u99 99) u101 101)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2430 112),Z5064,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1376,(R (R Z3023 u51 51) u57 57),(R (R Z6574 u99 99) u105 105),Z1376⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u96 Z1650 96),Z3503,(R (R (R (R Z7445 u34 34) u77 77) u98 98) u101 101)⟩,⟨(R Z773 u77 77),(R (R Z2241 u99 99) u105 105),Z3878,(R (R (R Z7747 u34 34) u98 98) u101 101)⟩,⟨(R u85 Z1177 85),(R u112 Z2480 112),Z5211,(R u85 Z1177 85)⟩,⟨Z1406,Z3115,(R (R Z6844 u34 34) u98 98),Z1406⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1897 u33 33) u53 53),Z3651,(R (R (R Z7524 u34 34) u98 98) u105 105)⟩,⟨(R u50 Z899 50),Z2304,(R u97 Z4232 97),(R Z7815 u101 101)⟩,⟨(R u96 Z1236 96),(R u118 Z2776 118),Z5344,(R u96 Z1236 96)⟩,⟨(R u96 Z1457 96),Z3222,(R (R Z7000 u34 34) u98 98),(R u96 Z1457 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13393 ok13393)
