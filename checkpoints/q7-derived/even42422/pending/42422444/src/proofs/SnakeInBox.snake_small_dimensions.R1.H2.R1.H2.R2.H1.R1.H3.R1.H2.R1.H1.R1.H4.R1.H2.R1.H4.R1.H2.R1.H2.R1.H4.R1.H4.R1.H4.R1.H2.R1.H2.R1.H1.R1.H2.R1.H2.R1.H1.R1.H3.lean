import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s16340 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 15570108438) (lf 22541666230281) (lf 22541666230281)) (lf 15369674957) (lf 136905372803301) (lf 3391835)) (node (node (lf 119857371906203) (lf 135255500439656) (lf 119857371906203) (lf 119857371906203)) (lf 114912858300615) (lf 9445818463007429755056) (lf 8043591149838238384156)) (node (lf 59926403964965) (lf 135804116164807) (lf 114248139091603013227069498) (lf 98312)) (node (lf 12416639157) (lf 14832738461) (lf 3473689) (lf 1044946171204288524))) (node (node (node (lf 113811198828687) (lf 13556596772) (lf 113811198828687) (lf 113811198828687)) (lf 1646665) (lf 8255266891) (lf 3178857)) (node (lf 999903581619609742) (lf 7583965257) (lf 139104933028053) (lf 7527082324569524437036)) (node (lf 3154468879) (lf 14564384981) (lf 139105067180221) (lf 294920)) (node (lf 138001260044443) (lf 14967038159) (lf 3309861) (lf 84664140349460))) (node (node (node (lf 188437) (lf 108863060230186) (lf 188437) (lf 188437)) (lf 1486246157188956235) (lf 13429734148749316948012) (lf 3252619)) (node (lf 161631833489447) (lf 6107619411) (lf 13798732086116386258998) (lf 8043708252224643252268)) (node (lf 11879702701) (lf 104576584825608357357895706) (lf 1153061709118619870) (lf 111055640625164)) (node (lf 12684992669) (lf 1810641) (lf 3440955) (lf 16375513108))) (node (node (node (lf 84628054252200188107210772) (lf 134153707094086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12249124504285802504204) (lf 8523751471) (lf 6641602564839673528336)) (node (lf 127555161366694) (lf 16443449557) (lf 136905775554793) (lf 84671052595220)) (node (lf 1499191) (lf 9224371956933029675162) (lf 3350935) (lf 11140382732)) (node (lf 12819226783) (lf 15638257863) (lf 3342663) (lf 1126035154961088532)))) (node (node (node (node (lf 1188989886728962057) (lf 16778215446) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 125358554317000) (lf 8855486620552901755048) (lf 3408225)) (node (node (lf 15944730714125) (lf 137454792163436) (lf 15944730714125) (lf 15944730714125)) (lf 113813078204559) (lf 8255365235) (lf 7600833264370896437278)) (node (lf 90673421238059478307651596) (lf 1108007568621101266) (lf 139105067163867) (lf 2416082952)) (node (lf 16711622837) (lf 6376087631) (lf 3440925) (lf 9529622542))) (node (node (node (lf 113261375897743) (lf 945864778902454308) (lf 113261375897743) (lf 113261375897743)) (lf 99135754527527676485877768) (lf 15906726091) (lf 3244397)) (node (lf 270361) (lf 14027448521) (lf 1117027413064843444) (lf 8043591158634331406380)) (node (lf 105015105904807) (lf 14564368585) (lf 139104127525053) (lf 13556596744)) (node (lf 4094124085) (lf 14966972575) (lf 3227943) (lf 10334978068))) (node (node (node (lf 679959) (lf 129753781469226) (lf 679959) (lf 679959)) (lf 129207314800843) (lf 139104396091621) (lf 3449251)) (node (lf 126455515512999) (lf 120410953392339) (lf 136905775308983) (lf 9298276000423524368428)) (node (lf 11879686313) (lf 138003542139083) (lf 1153061708849987774) (lf 93461307113484)) (node (lf 4228341807) (lf 23757471850) (lf 3350935) (lf 1098987168514752532))) (node (node (node (lf 14496825497) (lf 127556905664586) (lf 14496825497) (lf 14496825497)) (lf 15906480331) (lf 1648386740367212590) (lf 8043555114444149587984)) (node (lf 1342130966160048171) (lf 65426915254355) (lf 136905641107641) (lf 1318934)) (node (lf 135802102669479) (lf 6241869853) (lf 3547567) (lf 1098969576328445964)) (node (lf 1056825) (lf 15503777959) (lf 3162443) (lf 127550328438806)))) (node (node (node (node (lf 1171471) (lf 115459056353306) (lf 1171471) (lf 1171471)) (lf 179226167279687) (lf 1925227) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 8707908148962381332554) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 999913480378728590) (lf 66528306159669) (lf 6641602578033813061672)) (node (lf 129754184655018) (lf 5973401673) (lf 1144052860663447738) (lf 111055640625160)) (node (lf 1531963) (lf 8523604055) (lf 3359007) (lf 108861181181966))) (node (node (node (lf 82209907356971112272592904) (lf 93469628776486) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 128107132035271) (lf 15772246187) (lf 3309935)) (node (lf 1319065) (lf 16174948557) (lf 69827109511223) (lf 9371756731943835041836)) (node (lf 855780697969082534) (lf 14564270233) (lf 9445872513899808129212) (lf 16375513096)) (node (lf 4094074925) (lf 761945) (lf 3195179) (lf 11140382740))) (node (node (node (lf 46731190542357) (lf 9224263843047671382058) (lf 46731190542357) (lf 46731190542357)) (lf 128657491853515) (lf 9298240007368016167084) (lf 3244411)) (node (lf 22542605918217) (lf 14631485651) (lf 1117028512710705334) (lf 9150512897748741242926)) (node (lf 16174686377) (lf 122610245066907) (lf 1056881) (lf 127550328324108)) (node (lf 4228309023) (lf 15705358564) (lf 3473729) (lf 1126010965704917012))) (node (node (node (lf 32437673631771) (lf 137452510462026) (lf 32437673631771) (lf 32437673631771)) (lf 1062970472298815690) (lf 7584194665) (lf 6641602569237720039448)) (node (lf 128654538801323) (lf 65426781003799) (lf 9445854496202495295672) (lf 909811795781828634)) (node (lf 135252279746726) (lf 6241755165) (lf 3211535) (lf 14093533196)) (node (lf 1564857) (lf 66528037642281) (lf 3342667) (lf 891806189405683734)))) (node (node (node (node (lf 1216014783430770703) (lf 11140382756) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1035945575865450695) (lf 7315742763) (lf 3228003)) (node (lf 105014032031887) (lf 5436465229) (lf 66528305913909) (lf 7600842279266732589100)) (node (lf 3288719403) (lf 8120901717) (lf 2072701) (lf 135247849226248)) (node (lf 138001394393259) (lf 14967070935) (lf 3522847) (lf 129751902421006))) (node (node (node (lf 114910844559503) (lf 134151559610406) (lf 114910844559503) (lf 114910844559503)) (lf 1044953874766045382) (lf 62129722466349) (lf 3506545)) (node (lf 160532187643941) (lf 16174948497) (lf 69826975031351) (lf 7896107278036934131756)) (node (lf 855780147877691534) (lf 52232909905995) (lf 8523833439) (lf 2416082956)) (node (lf 16980091067) (lf 1827037) (lf 3457325) (lf 13556596756))) (node (node (node (lf 3691241495) (lf 111063962566726) (lf 3691241495) (lf 3691241495)) (lf 59929625469003) (lf 9298240007367613317292) (lf 3408255)) (node (lf 57728185999369) (lf 14564368595) (lf 66528440295513) (lf 8657207304)) (node (lf 12617973941) (lf 138003407855771) (lf 2105585) (lf 294924)) (node (lf 17114325179) (lf 16443613413) (lf 3162439) (lf 1099008059235991572))) (node (node (node (lf 50031738740763) (lf 135254024044626) (lf 50031738740763) (lf 50031738740763)) (lf 43435743043599) (lf 132506789224625) (lf 6346391615862070296604)) (node (lf 26941055131685) (lf 135804250415315) (lf 69827243630651) (lf 1342275592)) (node (lf 8120639543) (lf 14832804045) (lf 3457297) (lf 16509747212)) (node (lf 1515697) (lf 1621357445551554600) (lf 3424597) (lf 1125993373518610454))))) (node (node (node (node (node (lf 40133852274697) (lf 15838576662) (lf 40133852274697) (lf 40133852274697)) (lf 1745101) (lf 136905372803273) (lf 3539291)) (node (node (lf 981886983952629915) (lf 137454523727976) (lf 981886983952629915) (lf 981886983952629915)) (lf 114912858300559) (lf 7986913395) (lf 6420241643651337650206)) (node (lf 59927477723179) (lf 135804653068487) (lf 114248139087094465260372026) (lf 108856348868616)) (node (lf 12416639145) (lf 16980353181) (lf 3522841) (lf 1044950569250865164))) (node (node (node (lf 95668115996815) (lf 14093533220) (lf 95668115996815) (lf 95668115996815)) (lf 57729259986953) (lf 8255266859) (lf 3211625)) (node (lf 1318945) (lf 5436416017) (lf 139104664461525) (lf 7600869300864496861228)) (node (lf 3154436111) (lf 14564384969) (lf 139105067049149) (lf 11140382728)) (node (lf 1126004373065261226) (lf 17114587351) (lf 3326245) (lf 180244))) (node (node (node (lf 221205) (lf 111062083518506) (lf 221205) (lf 221205)) (lf 1486246157188972619) (lf 13429788191944845393964) (lf 3277175)) (node (lf 161631833538599) (lf 7718232147) (lf 140204444672231) (lf 9150539918246993887276)) (node (lf 11879702697) (lf 121510733439179) (lf 1153061709118619838) (lf 127550328307724)) (node (lf 16980091053) (lf 1777873) (lf 3473723) (lf 16509747220))) (node (node (node (lf 84628054252200188107210760) (lf 135253218738246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027432139) (lf 7583948847) (lf 6862963493724590800912)) (node (lf 127555698237606) (lf 16443482325) (lf 136905775456473) (lf 270356)) (node (lf 65424767508519) (lf 9224371956933029609626) (lf 3449251) (lf 891803990382395404)) (node (lf 17114325167) (lf 15638257831) (lf 3424585) (lf 10334978070)))) (node (node (node (node (lf 42333143965709) (lf 91269800181786) (lf 42333143965709) (lf 42333143965709)) (lf 1630279) (lf 9150634525732254580904) (lf 3440993)) (node (node (lf 85835946946058649289785356) (lf 135256305746036) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 122609439694991) (lf 7986896979) (lf 8043555122140730982430)) (node (lf 130304007577771) (lf 1108007568621101254) (lf 139105067032763) (lf 91262015406088)) (node (lf 16711622825) (lf 8523604059) (lf 3473693) (lf 9529638926))) (node (node (node (lf 9346855575561) (lf 1044946171204288548) (lf 9346855575561) (lf 9346855575561)) (lf 14027399367) (lf 15906726059) (lf 3211631)) (node (lf 270353) (lf 16174948559) (lf 1135041811574325428) (lf 8855247897879028072492)) (node (lf 96218744414351) (lf 16711885013) (lf 9445872513900345131228) (lf 14093533192)) (node (lf 4094124077) (lf 17114587295) (lf 3309863) (lf 91262015537172))) (node (node (node (lf 679963) (lf 134151828045866) (lf 679963) (lf 679963)) (lf 1053962173398221003) (lf 139104396091597) (lf 3506553)) (node (lf 126456052383911) (lf 119861130461395) (lf 140204310192311) (lf 7600869301964008489006)) (node (lf 11879686289) (lf 121510733373595) (lf 1056895) (lf 180236)) (node (lf 4228341791) (lf 1892581) (lf 3375425) (lf 1126008766681628692))) (node (node (node (lf 118759605141657) (lf 129755928952906) (lf 118759605141657) (lf 118759605141657)) (lf 130306960629963) (lf 1648379043382935598) (lf 8855211853688846254096)) (node (lf 1342130966965354539) (lf 65427317907539) (lf 9445854497302812360920) (lf 2105366)) (node (lf 135802505322663) (lf 6241820749) (lf 3326217) (lf 11408850956)) (node (lf 1056817) (lf 1108013067185733798) (lf 3195211) (lf 11140382742)))) (node (node (node (node (lf 43432789811215) (lf 129752707727386) (lf 43432789811215) (lf 43432789811215)) (lf 179226167328839) (lf 893035) (lf 3539297)) (node (node (lf 120958896832669) (lf 9224434997425697816650) (lf 120958896832669) (lf 120958896832669)) (lf 999913480378695822) (lf 64329148440629) (lf 7822194198753371848744)) (node (lf 129754989961386) (lf 8120901719) (lf 1144052860663316666) (lf 127550328307720)) (node (lf 67623924883483) (lf 8523604047) (lf 3408159) (lf 111060204470286))) (node (node (node (lf 82209907429036952849072140) (lf 111061815083046) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 128107668906183) (lf 1126029664986939562) (lf 3342703)) (node (lf 1319057) (lf 14027432081) (lf 66528440148023) (lf 7379535393577343860780)) (node (lf 792729753094504590) (lf 16711884953) (lf 9445872510601273245884) (lf 16509747208)) (node (lf 12685107381) (lf 1056861) (lf 3244331) (lf 1044926379994693652))) (node (node (node (lf 46732801187861) (lf 9224281857446180896810) (lf 46732801187861) (lf 46732801187861)) (lf 128657491869899) (lf 8855504637150434525356) (lf 3416479)) (node (lf 57727112241189) (lf 1744981) (lf 1144050110474928310) (lf 8043618184630142189620)) (node (lf 1482805) (lf 138003676356811) (lf 2105599) (lf 137447140933644)) (node (lf 12819325111) (lf 15906709733) (lf 3506497) (lf 1062977062656868372))) (node (node (node (lf 50029859676187) (lf 127557442535506) (lf 50029859676187) (lf 50029859676187)) (lf 1695823) (lf 7584194641) (lf 7822194189957278826520)) (node (lf 128655344107691) (lf 65426780905495) (lf 2056315) (lf 127550328438817)) (node (lf 135252682399910) (lf 14832853205) (lf 3244303) (lf 15570108428)) (node (lf 1564849) (lf 66527500509225) (lf 3457357) (lf 909820588183601174)))) (node (node (node (node (lf 96217938927759) (lf 945847186716147748) (lf 96217938927759) (lf 96217938927759)) (lf 126457663258823) (lf 1007723) (lf 3260771)) (node (lf 122606218076303) (lf 5436465225) (lf 68727329169461) (lf 6715425585324827770924)) (node (lf 25841409253391) (lf 8120901705) (lf 68727732084845) (lf 137447140917256)) (node (lf 138001394393243) (lf 14967070927) (lf 3178789) (lf 134149948997646))) (node (node (node (lf 114359947894926) (lf 135251071254566) (lf 114359947894926) (lf 114359947894926)) (lf 1663051) (lf 68726792233005) (lf 3178869)) (node (lf 160532187676709) (lf 8855378520966094717072) (lf 13798732086666477846614) (lf 8043681230626878980140)) (node (lf 3288719405) (lf 67626072694859) (lf 8523800671) (lf 91262015406092)) (node (lf 12685058221) (lf 1827033) (lf 3424565) (lf 14093533204))) (node (node (node (lf 5838725143) (lf 115462009143366) (lf 5838725143) (lf 5838725143)) (lf 59928551710733) (lf 8523751531) (lf 3506559)) (node (lf 128104984289447) (lf 14832804051) (lf 66528440295481) (lf 2416189452)) (node (lf 16376070325) (lf 138003407790235) (lf 3219847) (lf 108856349065228)) (node (lf 12819292335) (lf 1941733) (lf 3211591) (lf 1126029657402867732))) (node (node (node (lf 6107389979) (lf 137453047332946) (lf 6107389979) (lf 6107389979)) (lf 6375989323) (lf 1153054011597586640) (lf 6641539521041959993372)) (node (lf 59926672416811) (lf 135804250415303) (lf 69827243499579) (lf 1476493320)) (node (lf 3825639465) (lf 16980353237) (lf 3522833) (lf 16778215436)) (node (lf 9445588753034933305504) (lf 1621361843598065704) (lf 3490133) (lf 13288128534))))) (node (node (node (node (node (lf 40134926016521) (lf 16375513110) (lf 40134926016521) (lf 40134926016521)) (lf 1876173) (lf 132506789159081) (lf 3318163)) (node (node (lf 119859250954395) (lf 134156257230956) (lf 119859250954395) (lf 119859250954395)) (lf 114912858267791) (lf 8255348851) (lf 6641602572536254922782)) (node (lf 59926403964941) (lf 9076798002144061571270) (lf 140204713140459) (lf 9529573384)) (node (lf 16711622839) (lf 1826911) (lf 3375389) (lf 1108013059601661964))) (node (node (node (lf 113260302041231) (lf 15570108452) (lf 113260302041231) (lf 113260302041231)) (lf 12101532535098593321030) (lf 7181262891) (lf 3309929)) (node (lf 270367) (lf 7583965201) (lf 1135043461982748884) (lf 7822230229749414133804)) (node (lf 97318524510351) (lf 16711885015) (lf 139104664527069) (lf 11408850952)) (node (lf 1126004373065261210) (lf 14967038111) (lf 3162407) (lf 115454224023572))) (node (node (node (lf 679957) (lf 115460130095146) (lf 679957) (lf 679957)) (lf 120410416455883) (lf 139104396091627) (lf 3408249)) (node (lf 100617059377319) (lf 7718264915) (lf 140204444672215) (lf 9298113870836938735660)) (node (lf 11879702673) (lf 138003542139091) (lf 9445881521099733975230) (lf 134148203380748)) (node (lf 16980091037) (lf 9445732885817342951584) (lf 3506491) (lf 16778215444))) (node (node (node (lf 84628054252200188107194376) (lf 137452242026566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 130306155323595) (lf 8523472943) (lf 7379472327789397770256)) (node (lf 127555698294953) (lf 1098999269854716114) (lf 136905641238745) (lf 1318932)) (node (lf 65425170161703) (lf 1810525) (lf 3482023) (lf 945847186716147724)) (node (lf 17114325151) (lf 16577781959) (lf 3457353) (lf 294934)))) (node (node (node (node (lf 1207006484530069517) (lf 93468823470106) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 47834058006599) (lf 9150666052579047833768) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 137455329034356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 122609439662223) (lf 8255332435) (lf 6862999530218191224862)) (node (lf 130304812884139) (lf 1777753) (lf 140204578660539) (lf 163848)) (node (lf 16711622809) (lf 6376087583) (lf 3490077) (lf 9529753614))) (node (node (node (lf 26939175837705) (lf 1044950569250865188) (lf 26939175837705) (lf 26939175837705)) (lf 14564270279) (lf 16846250187) (lf 3244399)) (node (lf 1319071) (lf 14027448465) (lf 2023543) (lf 9150395803058917769260)) (node (lf 105015105904783) (lf 14564368537) (lf 9445872513900345131196) (lf 15570108424)) (node (lf 4094124061) (lf 778333) (lf 3326247) (lf 294932))) (node (node (node (lf 5704458261) (lf 135251339690026) (lf 5704458261) (lf 5704458261)) (lf 119860593524939) (lf 139104127393965) (lf 3187075)) (node (lf 126456052433063) (lf 14363033811) (lf 1144050661371723990) (lf 7822347324439237607470)) (node (lf 16174686381) (lf 122610245066955) (lf 1056893) (lf 108856348950540)) (node (lf 8523341883) (lf 1925349) (lf 3408193) (lf 1044946171204288532))) (node (node (node (lf 118759605141657) (lf 134153975529546) (lf 118759605141657) (lf 118759605141657)) (lf 15906513101) (lf 1648386739964330030) (lf 9150359758868735950864)) (node (lf 1342130966965370923) (lf 65426781003847) (lf 9445854497302812229816) (lf 108856349040662)) (node (lf 1107989974287311014) (lf 6241820701) (lf 3178765) (lf 13288128524)) (node (lf 96718788214909369626001440) (lf 1908841) (lf 3244363) (lf 945847186716147734)))) (node (node (node (node (lf 1216014782356914191) (lf 134150754304026) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 118211393167559) (lf 8255283307) (lf 3162467)) (node (node (lf 86441664369572614550798358) (lf 9224435001823744327762) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 999912930287337614) (lf 68727597867093) (lf 7600842277067709333544)) (node (lf 129754989985965) (lf 5973401625) (lf 1135045110511911098) (lf 129749619998728)) (node (lf 11585104751533025091610) (lf 6375989279) (lf 3440927) (lf 115458251046926))) (node (node (node (lf 82209907429036952849072136) (lf 127554489745446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15638077641) (lf 1941613) (lf 3457393)) (node (lf 29140078370853) (lf 16174948553) (lf 69826975260727) (lf 8043618180232095678508)) (node (lf 855780697969082510) (lf 1794139) (lf 2089087) (lf 16778215432)) (node (lf 12685107373) (lf 729121) (lf 3309867) (lf 11408850964))) (node (node (node (lf 3691192343) (lf 9224317886243199926314) (lf 3691192343) (lf 3691192343)) (lf 1679437) (lf 9298240007368015970476) (lf 3359103)) (node (lf 57727112241161) (lf 12544200349672429731860) (lf 2039929) (lf 9372081014206750490710)) (node (lf 64324987297813) (lf 138003407855819) (lf 2105597) (lf 1044919782924828684)) (node (lf 12819325103) (lf 16443580645) (lf 3522881) (lf 1099005860212703252))) (node (node (node (lf 50031738724379) (lf 129756465823826) (lf 50031738724379) (lf 50031738724379)) (lf 52232104534087) (lf 111225898279994892218925104) (lf 7600869289869380583448)) (node (lf 128655344124075) (lf 103367511432038939215052822) (lf 69827243696219) (lf 134148203511841)) (node (lf 3825655861) (lf 14832853197) (lf 3293455) (lf 15838576652)) (node (lf 1548473) (lf 1621361844068098120) (lf 3539277) (lf 1044928579017981974)))) (node (node (node (node (lf 113810124972175) (lf 909820588183601188) (lf 113810124972175) (lf 113810124972175)) (lf 126458200129735) (lf 876619) (lf 3309923)) (node (lf 999903581619609754) (lf 5436465169) (lf 13724936103172250681396) (lf 6862999537914772619308)) (node (lf 3154468903) (lf 5973286937) (lf 139105067245805) (lf 180232)) (node (lf 138001528610987) (lf 17114587355) (lf 3195173) (lf 135249460641806))) (node (node (node (lf 936845490254913678) (lf 137450094542886) (lf 936845490254913678) (lf 936845490254913678)) (lf 50033081294923) (lf 13429788193594314408012) (lf 3342709)) (node (lf 1368103) (lf 1728595) (lf 13798732086666477846582) (lf 8855337969871575646252)) (node (lf 7583703087) (lf 67626072629275) (lf 8523800639) (lf 163852)) (node (lf 12685058205) (lf 1827025) (lf 3359035) (lf 15570108436))) (node (node (node (lf 5838921751) (lf 127556637229126) (lf 5838921751) (lf 5838921751)) (lf 12249124504285802504266) (lf 7584178255) (lf 3539327)) (node (lf 128105521160359) (lf 134705007206611) (lf 113643749955258445950943320) (lf 9529729038)) (node (lf 16376103093) (lf 9224371956933029675210) (lf 3252619) (lf 115454224138252)) (node (lf 12819292319) (lf 2007269) (lf 3227975) (lf 1108019656671526932))) (node (node (node (lf 120409073901723) (lf 129757942218856) (lf 120409073901723) (lf 120409073901723)) (lf 5302214671) (lf 1153054011597390000) (lf 6641602571436743295004)) (node (lf 33538124898341) (lf 122609976631495) (lf 67627683373115) (lf 2416017416)) (node (lf 3825639449) (lf 14832803997) (lf 3408153) (lf 945864778902454284)) (node (lf 14295867593) (lf 136905372803303) (lf 3424599) (lf 13556596758))))) (node (node (node (node (node (lf 40134926082057) (lf 16509747222) (lf 40134926082057) (lf 40134926082057)) (lf 1876181) (lf 9150666052579048063176) (lf 3375457)) (node (node (lf 119859250970779) (lf 135255768875116) (lf 119859250970779) (lf 119859250970779)) (lf 122609439695047) (lf 7852679251) (lf 6862963501421172195358)) (node (lf 59926403915789) (lf 999917878962176198) (lf 140204713140443) (lf 1476558856)) (node (lf 12416622761) (lf 6376087639) (lf 3391773) (lf 1126027458379579404))) (node (node (node (lf 113261375783055) (lf 16778215460) (lf 113261375783055) (lf 113261375783055)) (lf 12101460473106039095304) (lf 16846266603) (lf 3178861)) (node (lf 270365) (lf 14027448525) (lf 1135043461982748852) (lf 7896017206044386557996)) (node (lf 97318524477583) (lf 14564384921) (lf 139104664527037) (lf 13288128520)) (node (lf 1548349) (lf 17114587343) (lf 3211559) (lf 137447140933652))) (node (node (node (lf 221207) (lf 127554758180906) (lf 221207) (lf 221207)) (lf 129207314784459) (lf 139104127639757) (lf 3424633)) (node (lf 100067236446375) (lf 12470512453668972429395) (lf 136905775440087) (lf 8855419034664868462636)) (node (lf 16174686383) (lf 121510733439131) (lf 1153061709118423230) (lf 137447140917260)) (node (lf 4228341815) (lf 942187) (lf 3522875) (lf 1044943972181000212))) (node (node (node (lf 12349341849) (lf 115462277578826) (lf 12349341849) (lf 12349341849)) (lf 14832738507) (lf 1648386740367212622) (lf 7895981161854204739600)) (node (lf 1400875) (lf 1761367) (lf 136905641238713) (lf 2105364)) (node (lf 65424633159703) (lf 6241869901) (lf 3514795) (lf 1044926379994693644)) (node (lf 466993) (lf 16577781927) (lf 3539273) (lf 108856349065238)))) (node (node (node (node (lf 1207006484530167821) (lf 108861986488346) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 179225630408775) (lf 9150666052578913616040) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 137455463252086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 936862535504150670) (lf 2007157) (lf 8043591150937750011934)) (node (lf 1062952877965025450) (lf 5973401685) (lf 1144052860663447770) (lf 108856348934152)) (node (lf 9150418326558640242840) (lf 6376054863) (lf 3522845) (lf 93468018163726))) (node (node (node (lf 44531361882121) (lf 1099005860212703268) (lf 44531361882121) (lf 44531361882121)) (lf 15638012103) (lf 16846250155) (lf 3285391)) (node (lf 1319069) (lf 14027432137) (lf 69827109511255) (lf 9297969755648862617644)) (node (lf 105015105872015) (lf 16711885001) (lf 9445872513900345000124) (lf 15838576648)) (node (lf 8389107771) (lf 1056863) (lf 3162411) (lf 127550328438804))) (node (node (node (lf 29139004497941) (lf 137450362978346) (lf 29139004497941) (lf 29139004497941)) (lf 128656686547147) (lf 9298240007368016167116) (lf 3219847)) (node (lf 1384489) (lf 14631469267) (lf 1144050661371723958) (lf 7896134300734210031662)) (node (lf 11879653521) (lf 138003676356819) (lf 1056889) (lf 111055640641548)) (node (lf 4228309039) (lf 1925351) (lf 3440961) (lf 1098989367538040852))) (node (node (node (lf 1269787) (lf 135253487173706) (lf 1269787) (lf 1269787)) (lf 15906611405) (lf 1974385) (lf 6346436649659320827928)) (node (lf 102266259734699) (lf 47834326425623) (lf 9445854497302006923448) (lf 891797397272313882)) (node (lf 135252682408119) (lf 8389369933) (lf 3326221) (lf 13556596748)) (node (lf 1564861) (lf 66528037642313) (lf 3293515) (lf 11408850966)))) (node (node (node (node (lf 1216014783430656015) (lf 135250265948186) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 127008023060679) (lf 7315742795) (lf 3195235)) (node (lf 86441664369572614550798350) (lf 1712209) (lf 68727597867061) (lf 6641611587432091074604)) (node (lf 1433647) (lf 5973385289) (lf 1144052309766652090) (lf 134148203380744)) (node (lf 103916399583387) (lf 8523603999) (lf 3473695) (lf 127552879132686))) (node (node (node (lf 82209907429036952849055752) (lf 129753513033766) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15638143177) (lf 62129722712141) (lf 3482023)) (node (lf 160531650773029) (lf 14027399313) (lf 65428660084791) (lf 8855274919476792344620)) (node (lf 855780697969049742) (lf 51133398278219) (lf 8523833463) (lf 1044943972181000200)) (node (lf 12685107357) (lf 106390194915959185433296928) (lf 3326251) (lf 13288128532))) (node (node (node (lf 47830836387863) (lf 9224434979833511772202) (lf 47830836387863) (lf 47830836387863)) (lf 59928820162635) (lf 9298226494919463764140) (lf 3383707)) (node (lf 57727112224777) (lf 12544308438262711230484) (lf 66528440393833) (lf 8657141768)) (node (lf 11363464596172608667668) (lf 120410684874907) (lf 2105593) (lf 91262015537164)) (node (lf 12819325087) (lf 1908965) (lf 3547567) (lf 1126027458379579412))) (node (node (node (lf 6107160603) (lf 134154512400466) (lf 6107160603) (lf 6107160603)) (lf 5302214727) (lf 132507057660081) (lf 9297969744653746339864)) (node (lf 1417261) (lf 119311441748167) (lf 69827243696187) (lf 134149076582436)) (node (lf 3825655849) (lf 16980353243) (lf 3326223) (lf 16375513100)) (node (lf 1548465) (lf 1621361844068098088) (lf 3293523) (lf 1062942977795899414)))) (node (node (node (node (lf 113811198713999) (lf 13288128548) (lf 113811198713999) (lf 113811198713999)) (lf 126458200178887) (lf 876587) (lf 3342691)) (node (lf 8191210140627843104910) (lf 5436448841) (lf 13724918087124272185396) (lf 7379508371979579588652)) (node (lf 4228243499) (lf 8120901657) (lf 139105067245757) (lf 127550328324104)) (node (lf 138001528610971) (lf 14967070879) (lf 3227941) (lf 137448483930126))) (node (node (node (lf 114361021759633) (lf 7748524314949199642662) (lf 114361021759633) (lf 114361021759633)) (lf 1486246156383649867) (lf 13429788193594314407980) (lf 3211639)) (node (lf 161631296618535) (lf 50033618231379) (lf 13798705064518622036022) (lf 9150485875051465343020)) (node (lf 7583703057) (lf 104576584825608357357961242) (lf 115457138711704186634616894) (lf 108856348934156)) (node (lf 16980091061) (lf 1810649) (lf 3391803) (lf 15838576660))) (node (node (node (lf 13745439023113) (lf 129755660517446) (lf 13745439023113) (lf 13745439023113)) (lf 12249052440094493458444) (lf 8523751503) (lf 8855193839290336739344)) (node (lf 101166882300070) (lf 16443416787) (lf 113643749955258445145505848) (lf 9530515470)) (node (lf 134153036562613) (lf 8191345281055680184474) (lf 3318163) (lf 127550328438796)) (node (lf 17114325175) (lf 16577798375) (lf 3293511) (lf 1126034055449444372))) (node (node (node (lf 102265185861787) (lf 134155988795496) (lf 102265185861787) (lf 102265185861787)) (lf 5302181903) (lf 1153054011328954544) (lf 6862999529118679597084)) (node (lf 24741897609229) (lf 135804653068499) (lf 114248139091603013227069530) (lf 91262015340552)) (node (lf 8120639513) (lf 16980353229) (lf 3424537) (lf 1044943972181000204)) (node (lf 1745097) (lf 136904835915977) (lf 3359067) (lf 14093533206))))))
set_option maxRecDepth 524288 in
private def p16340 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x250e19284ec9283096c3b0493f8c32046c2d980e8927b03442d3493b823603a249cc223042124de26b849e833f060c0b7419b8336067c0fd493584b61dfa499c383038a024a498c2c1048524be12d802b0019241608088f4897f054c25443f1898212fc29a8511016e14641f8843e92070bb417887e68c7712fc0b080cb019e0fec1fb8221087218ec10d48f581ae02da470c0c911b3033c05b45cf827a173a329c5b31162194a46ac0490fd122ce06680cb022e033c07488af917a02da32bc5a10b6a194e05b864f81d2193606781170191192626b890f0c6a12fa320c10504b6110a31dc273047d18de12d823e8c5309e4109431588aa182a052c0a50629188e05388d48117029c0454579815215e21b5c36d11650186054806084c30dac13045d78aa222ba2e4c18711b1137e2a784de89bb153c26e408f814e023a046c0a70119024605380908a7f152c29f4031815600c201bc0ab006d0196054806480c702a403145c78bae171a2c7c5d70b1d15be2e4856e8ad717242b545f38c6e17ca2dcc6370b7117f632485fc8bf319242fc45e38c92178a300c6530c0116fe32985be8bff195c2ff46218c8218a230ec64f0c45184e326863a8c1b193431043c98c3a0f221dbc613076d182e30683b68c13182c1db46078c120eda2e9c607076d07b62e981ec8ba317440f6462d8a6e106c2364095814a025204bc0a5012d00d605580348aaf106c31640af874a02ba2a9c553120915562ab88e081631554481406b816201aa019c0ab006506b61b481ac8ab3154447a403f816600fa01dc0b3007500f6059803c814302b4050409d815a027223fc55908fd11f62ac847c88f7156423d4647884a0902034c0b100d114ce2aa853289e3155c27845498aa61522277c55709dd13b62ab84ec89d7155c275409f815a027a2a3c5530a8d15162a985448a87154c2a145418aa61502298c5550a6114be2aa852e8a5b1554296452b8aaa14aa2eac1ed076e191c2ea489b820224a242bc0490fc9172e2e581ec8c5b107c2098856852b0a54447848d10f10a56245848910f50a3e1e4889b0c5904e614a83bd051d04ce09981f3027124b61eb83d09257083c2cec5db0b3924a62cd80b68c2b18541e448a3825600a22afc55f04860cd445182d0924f1074456492584860cd416848a385ce228a2adc55b0485234609580cc8aef17242bb460591a2030a2bac6050ae9248e17982128c870d5c129462f8c5e190a490c213123f176c2d848ef8176166e1e488ef0b352476109846b123719442ee4917922e1772328c6410c591576326859b016d140e20d84890a6e140c2ae86509233106c45149178c8218b42364915883e2272489c5df042522961ab82d08c2f185c452461b8c360f22060c8b7018118ae327862a9223230c061461f8c3e0f22487c6170791243609080e89217048407648a187922284107490989460f42483c1c1012518c62f78630920b0e742a444bd88d20fc425e4903838a14c2301c2af06ea0f12057c0b10141024e05780928b330c8c1d082a90789098614f8260835b029c0d6807501190c5604a833f0c061662030c31500ae0182480c0ab00160dc404848ff82aa1eda2bcc17f063e0edc2bc806080d70c9c03548fd825603d2019c13f054a00ca47dc3d50c230f7c1e845fb87ba17ea2c6c6110b1915a62b4859891970f642284475919611d247cc3dd07a123de0c980ea88b3029c22c48b38632029c0bf805108b3019422c808c8c7f02a431f45fb8aae1554459457f8c9215fa2e7c5cf03d9159e2b385fa915f04f423a45798afe192430545658aca15e2301c5690c05164632b85908c7f019422c80908c6b193c31f457b8ad215ea2c3c8a1079115f61e488af047d11662c386530af911562b28634881f11641e68454881b103c1e5840c8bcb18dc2f248f5827e0a9423a48f38b6e0302478c3e907a1160e2b4858291df193430a48ed82aa02ea475c553074e0f12474c1ed09be158c2e748d591aa0242240c559090117362e681ec91cf11c423548e5848a09c2471c31311a9191e2b486128ac7158c32348d5876e161c329860881172354045460f8ace183c1db46558cae1952470c32f09dd237e21384568b7719242dd48dd885e0f4246dc3d307a123660dd814903f5019e058806691af109c1e848d58b1a07b42b385d280db02c403645a78792169c05f48d3803215cc2ee48d1803216a42b9c6410ae5233e21882528b7b195c2de48cd8ca6161a465c1ed0c6a18dc2e8454d8a9a154421f48c98c821942313c64d0c4d177e30285de8967046c07643f389660fcc10848c7817e02e42dbc8b10b4915862b085b69153109412188a901d9231606185ad8ac216b2461c5ad042615842f045718c9e15c2460c5df0c0a16aa456c8ad079117b632085ec8b4715842d148bf820202ec45ec8b10b5d17de30285f6917708bc20348b9823a03a245bc3c90b4f169c3278616916b048c06148b385be1292458c64d0b3515b6326856c915f226c2f648ad8c3a22ae2f78242915316d42f7c6050bdd157e2f783c90abe1872453c2430426156e2ed85ea811316c42ad85a7017d003e083825b0112003a452c4830791228e1e482131143185c2edc64f0bb522761e4889d01d916ce32085b28abb157430cc6190791227e1e4889d8b66226e3208618913316c444bc64f0b4d) (q (ReplayFast.packedGroup 6 0x9f4090817288cb088420441738c3216cc2f6865102e510fe0148025087b051401f443985da084a1fac277047d0fc604c812f00510cde2b785f085d719442f685b304fa04840b9c17301d10b1e1ac82d084f70274014425789ae0fea0bdc32d00d903ee155821a801b041400640d9858e17c2051c6190ca217b42d980a304ae03ec074810501b205ce11f843908d503ee30c86210bda028c12b80fb047e0cdc13b81050eb503ee12d83c90bbe18642f680a301f6095c379875a81b309dc3ad40a384ae18642d985ed087e03a408280a3047e0bac13981570ebd028e30c85b3087e03a4082890f0c6a187432885ed07e20fa410580fb04ae10e4235846904e609ec2a581570436087c110822d04560b9c3af83f5087a13640bd80d90bf60b7c0518172887f243c31a86190bda0fc41f48117019a058421f823f04e6119410f82e7098110fe25680fb07e20fa430c85ed022e032406680cf121e1874328820b04ae10d412d843f07da11c424e83f704420c6c26b821b04e6090c23383350a760b3c16f817a887f1d7c1eb822f035e055c2fb82c907d20b3c16882d905be085431d875f07ae036c2a643f18c3217b412b843f07e208fc175827302ae20921f8c6190b6610fc07481050ca210e4235846904e609ec2a583f102ae095c3af82570db6243c30e820b01b213642e583f687e3095c1f8443f8c3218842f68257023a0fc419b81050ead0fc612d875681f7095c07d83f1087e20a22dec5610c6510fe13b86190bda08fc12d875c87e318642d9825701f616f4487861d04ae03ec37a881b07d2045c06480cf0dee0b9c21f83f08def06bc10e882d0442127237ac25701f6047444f85bd81d210fe082875c876b0f8410d4257887e095c30c85ed020218842d980e9066e096c07581910c2a22c41e485df086a12b437a83b5079e0f8c2de8335048609dc3bf89050e050ed630c85ed0c420f242ef81010b6603a41da86f582020cdc12d811d0ec61bce13b8243066a0b44329c2e71281095e21f86190bda040431085b301d20cdc12d811d0c2a22c432983e907e20b9c12b821e8ca7040437f83d7045e17dc16f80bb0ed2055439d443f8c3217b408086210b6603a419b825b023a03ac0c883c90bbe03ec37986f50efa09dc12183350ca60f3c1f185150a3210fc23887828deb20fc13b89230fd91bce30c85ed020218842d980e9066e096c08e80fb0eca0fa41da46ed859e0b3417b85ba8ca704041da464d87461522323c5150a22077c2a945338a2e143c0dc85328c77061427642dd85ba0b3a0b9c5bb059d05c60b981f102e117de16782090bab0cd412a86468b97035437e45c5846208cc2dd82d1059e0bf416e83c4814b0e3405245c186b20b3a2dec5170a2a0b3c16d82df0a6607bc2a483a305a116ee1a2834f078915f628a853303de15222b3c2db059d136e45885e487f30b7c166425784e6249208cc3c904f2244a07dc0fb0232095c26d83f901f6046412b890309b70f8c117821b04e6136c2be454d880e144e155847c89b7096c022873884af046412b890307f30f242ef8941103d095e12b80fb07d2046430c85ed047e09cc10d822111aa243c30e847105d619341fc425784ae03ec1f4820b0232096c30c890f07e217b430e863509b601243f4863b0a9e136436d80d8887b0fa426b863a87e3186448785b30bda188431a80e901d6045c0c880cd02c2130429a846508c2144c121425781f60fa4173821f04e618642f6893082f720bc37a86f701b1047e0f981f902dd046607d81010c3216cc07481170c2a22c421e8101079217bc30c86210b6603a419b80eb0232047c2a684db0c2a22c42b380b70176033c0bd81a904ae0f2408085ef0c3218842d980e9066e03ac0c881170c2a22c448786350bb6032406383cf02c20fc44a0893484af095c12c82ed05d20bc437685d48acf045c1f488e08a270cd42898519087d127623883f888e7036c064446387aa0f4221ec3e311c110ee2ba85b4876b1864329861486df01243fd41038096203a07dc4f308c62514081836f01f6047448783c9112e17bc11f8277128e1f9a1b7c10312050bae238890f0792186431585ef0b661884234824101da10f429a83350322146428940d9921e186430e862b0b66188406c42c78ac203a20bbc17f0ba9058e115821a8207058c08e84f3121e0f2430c862b0c6a17bc2d9862101da064407d823f048209cc19a810308e2117c26081670fd2055e1f0822f0435040e21e84690a3214d428940fb823a18642d980e9020603ec07683c90bee012c30a8613121e18ac44b8259087210ec235836f08d208f42a582c7008a169c061819502ee12c42e285c10b7a159c2dd85cb02ae0ed424e82d682c70b9c08e890f0792186444b862b0bde16cc07480fb020606bc17582e912961544238847308721bcc0b18240929711a425c80c2928b04043b3c6190b6622e22f2c0d1016d14f62c3894088c7118c40c44db867209ec12141af87c2251206cc471035e0dbc07d810304b203621b7c11f0a7a11a20d7c47101d603a421f8441039204641b781af01b3095c2ea860b09b617941fa83f701b2089a37fc767120a1bfa4a0c2770425118e08086190b6603a431083c90bde250419bc23f08c611020b1c33702c6030a4a4c11b128f059c06141658236030a0b1c16502c617524a2c22f0439) (ReplayFast.packedGroup 6 0x27ae28789e983b215224f3c4ab094a06242e6483d90f2120c43b483b907a122441d4895883622524f2c1670f85239e20988e693b3040407449ab882626aa146c28d050a07ea233c41d079109461ad8250866f034c4ec42fb81a6047423340ad851202b44b0424185f60872007c25b001e0cdc120455b84f2156c31449ab88e226aa4f1c5510a9e0fda4f0c3a90139277e069846788ce1d924eec1551109276e1ad82528caf040432b49d9816e25743b249d7819a060c06449d58a6a11b24e9c16901992746209841f109124d61e683cb025623444ca893511f9273e06480cd03060392346c82501aa2062220c68d088127362d187628c4b0c9c03445e18446178431249ab88d626ac3b246258446035c31249cb85de084a37ac1e1013914ee1cd853a8da7107429e468f81b60572346c6210b3d1a06458841d0c2919fe20f861e8cf707cc0fc80db0de9078e0f184ce80f303340cf80c880e701cc03c867b00ea1a3a03cc0790d0101ce33f86d300e61a324e4c2f712e60b3241fc253130a20fa4e3c413079127161bb852a9387190c1ab8205054e0b441d082929383088448349bf8f2610943c749bd823a1d924ddc425048526de4db825092bb03dc4ae49b987320c2a417c355105e26de44f8252936b0cac16649b3841a22b24d2c0490f1505de054817692eb104c4ba45fb883617ea18ac551062911d6055847491d302a4474498f83a605ba234c41308d11dfe054877e85370a6c4c744cb8352132a4a5c22b129512ee24484ba926f120c49b42eb882e0baa051c4170145190620b86408af3153c2bc497b84d225ea481c129120525164a2894e93170c7c4d2441587be1052071c4291315038607181f901c11b9e1ef86e6821b10bc086482f885a20ba11fc425047d26c62188250932307744c849af87d2087a483c3e9043914360ec850c87070df448340b1870602c2488c27f02462442260c489098126b61798210935719442d449a986360fbc26f49a786ee14ba4d2c17f09bd11d609f82a508e90c5615283150ab11a06038868091df03fc4774767883e1d9a375c41b0dd5268e21580f493430c04168499f8b7a11b20bbc31f02ed130629b84c0933b0b7c16746b380061aca20ac3d509c2101a0a2c415028923a60bf831f11d11dfe2a7817f063e1dfc26f499b92e607ea4ccc1410229265e07f80b6932b04ac06449938242107c2354991874a02724c7c311071e0eda4c6c431049d0b8e17082e303f5262e134825093130874154821e930f06ec0ac498584a20a9c1294983884e147428a4981815e0c9c0f8806c825b107c1e44125825a04940ae497f894a0624255489f854e0de4168889f059d25f6209861492f715341cd825092f30f7c4964977885e147428a851103c6154a4bac6190ca2239a3adc3e1045e0f5c20440b3820e02da056c0b3015a0a2401245b781a21d6c2f244678b6e02da221c4e1094d051628d848508ce110a089c2ad0289044608881f702250fd620e83f492e70ca4190821c92e30ee41e0829092df0a24127496d92aa03ec23f48d5828e23544aa88ae92d70f9c1e8496392c625a613e827f10b1259e1bb853092cb14c425549638f2209dc3c94145828a007c01e450d873a14342a249618862093c467821b043e17261cc85c892bf11c4220495d822e03c24adc1a10a290e061c0809292b30b44167895786420c2a4aac2b508fd254e153829092a314d428b494f87d20332312c05f00110fee31283fa836b03d40da80f0929b247c09c45c9864617220ccc27d04850436086819901e5252e133822d03f5251621883e901ea032449ac0f103a6060c0a4493181ea0524078492983ba24961d280a083af075c050491f886203ca0a4c149036a0572481c0c9018e0f3c0e980f491e702cc05688db8256008a26dc4db0b492356155814708fd18962ef8624915f0fa410d48ab879e0f2c22b8451056211fa44fc321107f0e840fd482f86aa0942416c1d7073e01f404e414b829604522e6c32509dd132e0e381750b99077e1d181df099615122a6c2690a990636199818d00d90de61ba8379059d1bb621388da8dcf03740b480ca8b8b1b9c2e246038dce1bb22ddc6e70b75066e373819a8b931b9c30145998dce16621e2c6e70b9107ee37383c482bb1b9c0fd415b82ba07d40ad447b88fe11ec0a3810b821603c2414c4b908d9206e48f820e8d170a3c23646878512094a33cc6790d1601d4343480f885e068407947ed808202323f4c08f0fcf00cc2b2858a8f07035405f45f7885e17da3bfc5630c111bae3168489051d17ee24485fb097508061e68201040b0d5c1284201840a091410082ce840b0f34102824e82e7105c0b946e78dce0104375477d812a15a41db44bb8a6e12ea309c6130c291da61ed873a8ecb034c05f476382aa02e23afc0ff11d91d7624183c881b3109406c475b8b6e02fa3abc3d907a1036606c823e8e7710ac1e8473989ae12ea381c41b07911bfe20f80e88dfb177c10746f781ee02da37ac16f01951bce09180be8db7047405f463b915e03aa30ec8ab0b6917ee317861a8bef068407a445b88b60f222f6c8f3016d1786107856b8ad617822e5c0ff12511536214824e83cf02ac30586090aca15fc01a81e700c914ee1b9836289b30f341e78233043a0c94203449d828e11f2234c4710882119e310861882e7))) (q (q (ReplayFast.packedGroup 6 0xf0434e81cb00e2153c053809700d62334303831b06261a7c3538599056e1a8c009866080d71a740e58071012a069c3f64051838606e40df869d0396071433e807103ee0a6403585850b22014217ac4fb04fa0d0214cc1bf03860bd435381c50cfa0db414c83210d4901ae0df81c305ea1a9c0dc869d038a19f403881f5034e023435e806b009d1af60df81c305ea1a9c2a781f5141a0d9c35483a30d621af418f86bf80d619c235ec1c3037206fc34e84fb038a19f403880a703ee08a435086bb88be19ce3558665889611f217ac1c3037206fc34e81cb038a19f4038854f014e07dc18980510b220bd42e9829d0bfb00fc33042f583ee06fc0e181c50cfa06e434e8071039601442ca85fd062607bc1b683690d4a1aa414c83bb065a0ca4338869f00ae083417a84ad095e1ac428385448533070c0df81c50cfa0da43548365053207ea028c0970022004c0284299838606fc1cc839d0d4e1ac425781c3037e071433e81f708be1aac23e847f08960fb4350837105321dfc03386708c9b1284276409f80e201d434286a9073e027a033c1f500cd014e14f8607119a023c0058051807a1982027c04f0ce20144352404f80a6013c33940a981520c7c30745cf8aa2173a262c4c50c990a9615286648d730a9c472406380ae018a17fc2ff05a10cee246833b11591ade20e810704b611c422046b585b207ea359c43106b6256a11cc2a904711a3613b811d1151030e061889901d11a26156814e8d071a3406880d7106919e63d580d50f5d19b638680450e5519a6069870a8ccf034c39640d982020362331c8571045160e0aa873c8af31ef40aa887e88b327743df422987120a6415f41e983d2007400f868283d31a2400d869882fb0c341dd83c301520b9c0be804f00a21aa4352869f0d560e1c1958551076e182435685830ac6178c0bf83ef135215e403182f3045105f61e1817d03d200fc35c41e9861a0f0c054838703d20edc2c7803f035a1acc33141e98aa21adc03a80850dc105f618680a90cce0e1c0be83b70aa207a435b807508b105f62c78583035a01940be869c8ccf0c341dd80a90d6a1aa435d86c702fa154422c806500de01c42c085830cf2159414d809f0d82004400e86690ccb04fc01a4579815200fc33386650d720da41c3866d0a9e181c4668579009e1a7c00186608af315e402b808d00de027433c466d8d7e000c33646b98d76000c33446658d721af415286648d73000c150866a8ccf1ae4001866694630fa44d78989073607ea0d1c081036e068a0f2ca3107560794347854894630eac0f2842f0a8d230e39881550e1914ee166853b05a11b9646180be86cf1b941b3483f8dca20fa4dbc6e5136d28363728a0c93371b944cd428d8dca0a32417c6e5105d0b8e37282e2824b1b9409245c98dca172244fc6e5113d252e372894a92c31b944b049458dca25122e2c6e50b89180e37286028b771b942dd419b8dca066a2ccc6e50b3123ae37288ea878b1b941e241fb8dca07ea0aec6e502b9113e131824e829b1b9413483db041208bc116822b12f6038c0fd8377089e115c0a68954945f026c21f4a2d87ba25aa374c42712d51b9637486e494570c0416349cb87c224b22c3c587139528a61348429089d289e2f783f491bf0f6446f46e980821ba239dc3d30e7518de20b8636944b048c3754a2391621d8a50ec0d1017112ce50e84b28407080c1674a2187c624b250fc4830c3103a621280e8943b22640b2490d883e243230ec61d01d1286e08d89de9433046c05f4a1787ae102a184c3a106112856508806c936b0e6416745cd89de17344da4a138a5a259c16e853094230c9c19682cc829f053c01f436786420dec0fd42bf847a0d9c30386010681070615f833e837b07040774093837a024a507c3e107a1231e06888c68a2f10bc28b499b93360a4a24ec2ab093909161ba824506c5278621880f08b870dd41b1445588aa170a4d1c02313c2009a08ac9a3022914be229844f03860dec29749b7879e26da506c37306420e640fd4181830206142534a0b87420a4207dc23101f6101a504c1411261257606885e512ba02fa462c3a9052519ee08e88c50cfd0c561f1867a815702ac18a44758aa211d2417c42d105d1ce6241873888870f542214a0587ce281247bc42311ed27fe1ea89fe93a70f9c4e9497b885225ea498c08703c204da0cfc8d1132a23f434781d3033d23c621383d911e123ce28e850e8d1f0f9c09588f313a624c206ec3e3132a23cc50280dd0d1d24d64798934829310bc1f18148926326540958a05126127ee144821e88cb27ec23248df8a3a237a477c41f11dd11962ed8897041e119405f414991e604ac47e899501e2067406e814884a310b412849db885a276a503c3e711b928160b5812f019928061588a009407102c500c15108f927fe27084a493fb10a423e48518836107c42843378b5a0cda413c41b104d13fe29b84fe915714744c185111156154e0f9855293ab275428b4465819e11924a3c41f128d27ce20d89f293f711bc23549eb8a3a27ac4c149f98a3a12aa3abc42b0ead215620f841b10a9214e20d88529127107420d88928883110405b49f781ee045c4ef49f58746151a37bc6f701dd251e4878897023a251a25fc4d5097d27ce30d862f0981094e216825293e3138425449ef89c213324f6c42f01e9) (ReplayFast.packedGroup 6 0xfbc00e852100e20e443538327009e14e43eb4071886a029c30780ab0c7219842eb845f0d2e044c351403d861a029c19283330d4e013c1c883b70b1e07b200fc1c3037e000434f80570d560a840098035038a19f405381b90d3a07d40d381f703de0fb400f84350a420f4c294854703f61ac41868071065600f2038c69d039a0fb434f86ab05421ab420383df07c605b434d84b102f2137c23a864b0ac6198430785cf07260e5c34b81e9026d00f618680a7064a0ccc353804f0722183c1db80ab0c72163c33085d7011a00f422f807103d1007e0e181bf00021a7c02b86ab0542004c01a81c50cfa029c0dc869d034e07bc00f86ad01061ac402981fb061a0c94199832b0d4e013c1c883b70b1e023422f846100e202440164053802600d40e181bf00021a7c0e2867d03721a740d381f706fe0dec1bb86a10d4a1aa418b8052810707bc2a385490a46138c0fd401f87da070c0df801303de007435885470a9214144bc401d838606fc000869f0636004c01a81c50cfa06e434e81a703ee00740fd837f06ee1a8402986a8803b070c0df80670d4a06e434e81cd00021a7c18d80570d560a840098035038a19f405381a703ee07bc1df80730d4e0c9c338804f01060e4c1cb86a30d0a007434d84b111d2262c09f813d0c8a198434b88cd003e00b4046408382ee04fc2fe4073872212bc307865b0c9614fc26e84f3091e14aa033c1c3037e000434f80570d560a84009837b06ce07ec353832d072212bc3bf867080cb070c0df80010d3e015c35582a10026071433e81b9034e07dc0f783670d4e0cb40be867080af004c0e181bf00ae1ac40fb81ef0a8e148423e4057838606fc0fb80570cca1a8202bc013038606fc00081f704aa015c1c88066803b24a44c8801d00de1984001836a80af01cc0e181bf00ae1ab40fb847d08fe10d422483ed038606e40df869d09ee13e40e2867d014e004c01a80010d3e0c6c14f860b0be618242f181f7034e014c12a80650d4e08944d9825c80e707140e181bf0cfa029c009803500021a7c02b86ad06360a7c2e9865504aa06e434e81cd03ee14fc25780678d4e11f41b384490411014e14f80a700ea13ec114838b00a61a8c1db80110b1e15a435f808f0d0a002c00e866080cb000400983670411015e0fb847f03ee015c1fe83d1088a11f2030c4e503f500d60df81c303ee07bc2a8854b0a9e1aac35886ad006a015c03083fd09c6151428283d080c307dc23f405788021124240403583de00be0fd85230a8d004e0e181bf00021a7c0e2867d03721a740d381f707720eec36080130d4200bc01a85510a961aac35883ab11d60e7435186a9010608f437889fd049500be1dd81c3037e07d418e802e806b0a7c3608385014e014c1db80110ad21afc342839f07560ea435486b10d4613ec15f4013837e070c0dc869d038a19f4360838500021a7c05381a703ee004c33080350d0a072c02b865d00c201941db82a10ce501960df81c303721a740e2867d0d820eec1dc869f03ee15442a5854f0d561ac4356844b11d60e741d184810d46020c35383fd041a0864377406187760e140e181b9037e1a740fa831706360c4435286ad0d4e19341cc83a3095a1aa435884fb0a7d015e0fb85690d7e004401e40358d82029c01a4013837e070c0dc869d038a19f436080010d3e029c0fa81a7054601940338671063a004c3428035873e0eac1d483a50d521ac435186a709f6152c0e680610535004e1dd83850772072c01a80130d4623ac1d086b10d4e152c02b877c806b025c2cb85910aca174c0f5803480cb0eec031c003005f01b43384001838a070c0df867d03721a740fa81a70d7a1b1c330800103f61b04017808d011e002c350806d03fa013a030c5c7032900be34e867d03f61b041c285850caa16442ff802f00c21a140e58013012a1a8c2cc88eb07361a9c35886a909f614fc178833e80c30e141cf83ab07521aa435882f50d4500be2c285ff0b2219542c7869d0cfa1b041c280a700e61a9c35f8685073e0eac1d486a90d621a8c2a581cd09f614fc14e833f05d20eda000c1bf03861b1c33081c50cfa06e434e81a703ee07bc1dd830d065e0c8c19880630d5a1a9c338817f005e0044000863f00ca002c2c086a10aca0a94355844b046e1202017c02d011a16242bf806101421a12016c06f013d00060df81c3066219c419786ad02fe153c19186a7038a19f4031830d0776029c0dc869d034e07dc0f78011000200b401781c903db1b8404641c98b121634466857f03da181c03081c9071e0246342869700421a8a000c3310ce2000434880630122162c2b280330d5610144aa46e180de01c404e86848d8f07dc01f46c180e201d4342839f0d5101ce1c2869d074a0e6434280730d7f072c04b46bd838a070c0df81b903ea07dc0f783b9077e0dfc291837b06ee00fc33e86a107621a74354866100161d1c27d85958a8e1ac21d8c06d009d018e1948331009d01460e181bf00d6014435181b90d3a072c0e2867d00e207dc1b283b106da0da435286a9073628340fd86a7065a0ca4338869f00ae05fc04a85950afe018c00185fc80d7070c0df81c50cfa07bc1de806b06e20da435086a905620a9c35586a308be1ac41a0c5070a8d01ae14b81c3037206fc0e2867d0a9e029c0fa806b0b22174c189831f05331afc353406b852e)) (q (ReplayFast.packedGroup 6 0x7bc0d381b90d3a071433e801b06da0ef414b83c1014e002c1db86090b1e17e404681ad05aa01bc35482bd06be0d84284824e8017070c0df80010006198415686a3077a07bc00e4003802600040df81c3038a19f40dc869d03ea069c0f7801f00060ebc010869f055e0aa415a86a10d461aac005890107260e3c1c4813f0b161ac435386a90aca141c262803303be1ab4008869b02f200b40e3808a804307bc0d381f5038a06fc0e181b90d3a0004009801f000619f400d86a506da0a5c1e08021005a02342c4858b0ac617e42f9802f0d5600c435182a70d42002c13082d505ae097c21a8437091e121c19c852b0d52090c28385ef08b61ac2018c001077a06fc0e181ef07260e3c1c483950d621a9c35486850a0e131449485450d5a1a6c2568179135100be0d381c5038606fc33e80130d4a0db40dc8001003e07bc34e8021005a02342c585f30b1217e40fa800300360aac15886a30d420e4c1c4800b0d621aa413082d70a0e10d424789c4804307bc0d381f5038a06fc0e181b90d3a0004009801f00060ef433e8011004200743514021854e0aac35086ab00161f9c48040038cfa006c352836d078601b433880210aa21b643558003056a1a7a010c3c3052e029c31183b70016163c350808d055e00b434f801100c6079a00fc1f50cfa0f0c1d8401b8d4a0c5c18c830f0d3e1ab435382a9056a1314351801f0d55004e00081c3037e07d400986ab056a1a7c00d831d02f619c200ec3930712014c358401b838a070c0df867d0002004c35582b10d420dc415c866100160aac35182b50d3e0f0c14b80a703721a740fa81a703de018c00d85f50bce089c12f82750dae0eda00dc58f0af6023c01880110059004e00083c3052e07140e181bf0cfa029c0fa855100261aa41b4801b05660abc15386610d3e1a8c1c4801d0d4e0c4410686090bc6018c113401d838606fc00986a90002006c15386a307120abc34f81b90d3a071433e807506d215441e183bd052e0f0405381ef00421ab418d85d30bfe117c358854709e6147c00e4021838606fc000801b054e1a8c0f784c5003d006e0e181b9037e1a740e2867d00261aa403a836900020a5c0d381ef0d42006c1c38389071a1a9c3518685055a0aa4330869f001604fc04787e90b1600442b280af006e000c338401b838606fc35081b90d3a071433e80130d5201d41b4855100020a5c05381a700421ab4035868500361984005802f011e238c353401b83de06fc0e181b90d3a071433e8001077a154400986a900361ac403a80a7056e0ab434f86a3063608a42798546805f1544053800b011e1fa446680110c0e260418f86708043070c0df801b0d62004c00081ef094213141e183c105a20b9200dc1c3037206fc34e81c50cfa004c354807506d200041e183c103ea073427d838b00361ab4250864d095a14fc32c8601003b0cfc15e82e480370e2c0e181b9037e1a7427d81cd038a19f41b4855100020a5c05381f500d61a1400d865b0c1e02a41898298803714fc25784b108be1184353869b0d461a5c0108928802700041e183c1038a070c0df867d00261ab400d85210a3e141c358802f0d420dc400e86a705920b92017c2a70069006e0e181bf0002006c15386a3077a07bc2a3801f88be1ac200dc1c3037e004c00083bd0782071433e81ef0d420dc400d801f05920d742a386b10592070c0df800107860ef40178305050200d2017c1c3037e00bc124803588be1a8a017c1c3037e128c0dc891f03ee07bc4b5813108c21a5a00fc527038606fc3568001077a07bc3538595003b0c4c2a88001052e0f040e281c3037e19f405381b90d3a073403983ef08be1a7c15486a28037070c0df80130d5a11bc00083bd078207dc0f7852b0036151435883db08a610ac214835d05921a9c1c8806b0d0a117c23086a30d2e008409a401b88de006c1ed852e80370ef41e083cf0852151c1ae82c90999004e237800107860ef41e081bf038607d40fb81ef0942193427883df002614ac1e9801b08a610ac214854706ba1ac416484d308be11843518697055204c406284088037111c1e8401383ea00041e1864d094213c42848978800306fc0e181c50cfa07dc000836506da0dc41b486a50d421aa400986b100361ab419581fb07361aec351401b838606e40df80130d62071433e800106d21aa41b686a5141a0dc435083b3075a0d940d381f703de0144342839f03f60ca419686710ce61a7c35384af0d3a07341f788e9027e04f433086970036117c09b81350d46241c4a64013838606fc0e2867d00020da435481ef073a0d02000c1c3037e07bc009801d0d6200bc0e181bf003a1ac4000869f00ae1aac1508013038a19f40dc81a703ee07bc00f832506661a9c338834102f9007e0e181bf007a1a94186801d0d62007c000869f00ae1aac1508013006a071433e80a703de1ab41f780650ba617fc02786a70a8e07140e181bf0cfa06e434e84f30a0e1aa403a81c0809f07140e181bf0cfa0c9c02787bc80cb070c0df801d0d62004c0e281b903de151c28386a9071a1a14042809c80a70d04354403d838606fc00e86b1002607bc1a08064803b070c0df80570d56004c000869f00a607ec00e832b0d5a0fbc033401d8026014c0fd830d003e070c0df80010d3e015c35582a1006a071433e81b90d3a069c0f7803d0d5a) (ReplayFast.packedGroup 6 0xea602387ee85330a6440b43a3820203fc3ba439d85de1fba1cdc0470ff9083e11187831182083a0c9c8491112064c4094069942201a21c5c309117a2412115c22b05020e2a035c06b069a0b3a1cbc2ab0a990e561ee82df07f21664104438f87b610a417a80e3071e114a1c9c23504110e46214852e85170a0c145438f8386269a1c5c24f079e086a019c3570066093210cc3430acd06ee16d8179037608e429d8218859721c428d886a831304f427781f50312259209ec13d059612921bac2d906310b2e0df853084970b7c1654177864205da0bfc17f05ee0a040bc837482ff0bf417b81a902fe0f3c0b182fd05ee0e2a0bfc17f0632092a1c6c23107170c640fd8379049900ce144803287130f744f3837713390b961e083c305c90226080808885cb0b94153c22b04120a9c0b14387912220ac0838780870b14cc054857c87070f8411783d7055d0e060bf832503f60e6441f437f845e042a154c111133227b213dc1e9007e10f40f9827a84cf0f8423141a984ce06a2121c98d048626c2150c3e10dd9072e1c182a0835710a40a6817f141a038a0d3c2090552093a0b2c2df034d02564e3827f0df9022e212811b018605942598605035616ac0e585ef13760e3404a808b0b25074e1f0898903a608721bec3e713420c0418b82cc86f70d5c4db4375859e0c661a6831884d709ac13281fa83af075c4614373808a1efa119c0471021076e3f580471015074e11981fa822b076c0e981f303de0454077437187d200d21b6c0cf13290dae20e868a86d3104c449436781a603021b2c4890842187a1a5c28106950d861a683430d6a0b321afc41f0b4d0c4e189859d12710d7606b822307f624e21a5c265049d0d2613f8921060d0d061fc899d05ce0cd42ad4053822e014a19fc5a10b56257219dc1c3089a266219cc4890cfd0cde45b816485170a2c0fd4333885a23e2198c0d50db50cbe1a581fa80030004296432d8876005a120c241065a1b0c24d86c8865b126424b86c484831abc35684950d4908b611682408657121c246888c865303344eb89cf03e605ba193c273022e25d20f3c27d03cd0c7e2d18336863b06444a8431b881628042034319868607ea18bc37312e628c203ac2f700ea2672189c0d701710c46241864882631074098430f877a28ba186c42713d508a620d8228861310644ec4307883e242a001c32b00050c161ba86b8829b10a40a642f587b628a2122c39b048907061ea89f0837306e40e0407586ea01d2178c4190cad0ba624489f285af13841ea84a5037e27c216ac4d10746133a10fc21f0cfd0afe46a82148013088c06a8009127106de0db8a0c857b0c940fd42b9856610f215bc1070bc90ad61598270831f056c0c742af9406101a152c0470f150a8e2e482b508a50a864998456853f0c8c15b81fa853b107430e418f81c2063a14dc86111fe207a14cc0430f8507260e487a284bf1ddc2c1875884bb034c0e341d981a2071e07f8050811b071c04641bb8b760b42054c3a313d1029e053804701522042053c0a70fc5069e28e83d9034e09740dd825f094907160e281d90cf10186030847e852f01243f1827580861e8a12ec42707b209741e842618aa611fa12ec42707b2147422884a507fa098428a851109860972130c1a707b2147425281b304bf06240ac425d884e1434455424387360d2414081fa847b09fc48c423982f60d440fd416b8826257a0b4c16b02d20572114c48909fd089e282892c844b104c20d87da815b02b4214817f01c625ec2a6814d06e6266a10fc5611219003631b825b005617a42b6800c8113046c044893a842b0fa4064403386ae09341438281059e0b44019832106fa07ea028c6db11320142055c0ab0c5908361798167122107f628e88ca83db13d423641eb8e7a01043a541e9804a1bd401341e7824224342de88e683c3041c49740e9820203a20efc1e11249076606880d70f65075e06b85788393055440241c58e2619a438441c18a16259a0dbc3bd07860c1a0d6c155126e034c4e6863c8353098c0fd41a787b227e206fc4e1079a0f3c20a840b02a2037a0ccc42711e505fe140844e82fb134426781d913e905ee16882cf02f30bf40bbc2db03f505b62418613126d05161338263050e252c1f2824103f504fe1e684a8827b0f2c2544135938e09fc489413184ee229a089c21d0612086a085c3dd05be080c10440c588420cea057c39906c502ae48d82128153012402287a0814f012c04fc043008e1e9204bc41d033102461f2830105a20b3410f898907360dcc4b981fa811f1224381408d8352132c045c5bf0329020e215810a80eb0e6c15381fa80e708bc1f08301043901c61ef89ee80db120c051406b859e0b341a182f903f5019e1ab826304ce0b640fd8065074a2292032c087010206dc1c0406386ae080a02bc90d04fe206a029c0ff01d1014608e86fe809f0fa4065402d844600b201ec223125623d201bc80f13ee17da01ac42b033d00262b58008806702040eb8084806309e42af402f8b820d6440781a107060212016c2770dfa119a010c4131129007e309849e803b096c0a2401b8646085411c401387ae22ec3ad818b128606ba008c32303f5002e2018554800712842784001838606fc0e281f50cfa00041e180130762070c0df80010006198400986a505660ae43558551055a)))) (q (q (ReplayFast.packedGroup 6 0x1ee200fc01f060e027c03b83ef017a01441058963028201743c78799023a04042db870480bb0fb4279812302e6065407e8473020203642d880c3053a09642ed85710c52006402e80a481fb13cc43a82c705ce03f43144195908a0f34068872482e705cc1ef8123083a0f5c1bf85eb121e0b1404b4173883a05cc0ca843b110d05ce20e82271099014600f807707de02f40288141885e0684154408986de216a028c01f060e01443c78799023a040407485af116217943824051860e107400f809f00ee0fbc044814100a228ac228884480a301444204141883a05040b981bb08a105ce0dd88448283217c420886306121fea044c09f011205040b9837308e60ec42da81d1858a11e20b9c1731096121c22a4173817a0fea0a0c12310be258c420810102e60b1414e40898282022423781d1041a0eba0e8c123083a213413e846b09160a3a044c41d03a21d6c067820d0112221a106c4a306e50746426848b0966033c3ad414190be21042518862803f0c1c04f8077003e0fba045c9a50f29007e00f841d05421e441d9879d01161e541ac82c705ce06644a081d10f35022e20e82270f39007e1e98427003e082c09c81410c22022a0e8c5df0eb9022e21380bd083a048c1af836b066e022c43c82c705ce0d2418e83b68117048c20e827909e6083404581d108790dae0d085f71412203a1afc41d066a0d6404b84b510f10cde422884d06b20b1c0cc8381109505061d98141009210941138806828302f420e8123066e1074113884d111606842fb880f090e050425e8448866f09e424f8133109a0bb42ad86cf066a066200fc3d3084e125c1d984b7141e048c13e841d10b6218c1ac82c70b820b4c0cc886109060cdc3b3835f06d612c405a801e8333260c0548198896f12dc1e9842704fa048c50784b8897b0cd449844b990b62104431886106b2068424185170a6a0daa25bc3d3084e283c420849f834225dc2fb4497808a0f4c2138a0f0f6d115624b8724886b22fc0744307813e01dc1f7830706b20b1c1738435005e210a21ac79309e6046c22a8859086a21ac23985b10bb625a4109443590b21e4c1f6843512c603f410944558542268443587fd10de0c2624f8948860f027c0e6c2a510cd065608d83b106120b0c49040fd8bba15cc2d9865104fe107c183890d1326005c23681cd01fa156422a8194893f226423942a5808a1ee203bc07705490e0620e849f0c2d01de023809f070203443fe812304fa1bcc2d585750bde006403b809688f317bc04b43cd8de60f342d582e70bde0b44153c335012d06ee1f082a107ae01cc11782a705be0b6400981bb08f2144c0ab44b5893e17aa259c123083a169a257c48b090e222a251c48b0145128620b861e893f048c13c85db112e18ac3148829116912761ed820889370f5c104449984fe048c1bf44978246125620e893c89030f9416a409f8676027c128835b13b6227c1a9c7ff00821eea04fc09f067620bc408405190be1c9c08080508677011402487a2848703fc06884db143102b6121842d0159049612885f7101e0cec359410d808a1ed2041c10d02ba049404142a993da03cc0a0813703de0aa2121c3530352090a23fc73311f61cc223ac27f02461a621d8c10107610e06023871c813f012c04f40ad87c20f0c1df80ad07060e040d7447382360c2220cc0d308320222233c4130c3d0d7e08e835e88cb047448a44638916218a230c4191135117e43987710f2a113442242b3856607a21a9c28706a6233a220c10708e2104c220405181a2014222dc11d1279115e02180470f45114643a872b01a2022204fc82f013d113e02387fa889b03fc50d444984ee249a223c42507f9111606b86b686070fe4181899c888710741fe443d823a09dc33d83c906d6177c25c8940887709dc08e848b05da250448e83b70bbe116a113c48b044d074625b84b5076d02960e880a4886f03fc3b3441582560ca2205c013035e055c1558a0a88131324459440781d2045c4704245848a0b8a0c1c183102d101609384728807033c20140c584fa0312201c5030c2a064445886f685e324d446e423f84ee08fc2f782f08803058417443fd84ee157a1d5c41d07550fee11780de87df1ea41ecc0410fc50eae08089bd113222e21bfc62b08c9042e16f810b07f208241cc85c2848b08bc1eb82df06fe055c1228208815f0b7c1fc899d071202ba181c33505ce04c2153c2a70c050b8e1d583f885ab0f6c46b422785da14f210ec421023a09dc10e822709ee13f423686311375089e13b811d08421a3407684f5133d087608e8421113a22b427d836a8437086c10e41e385da122c3694183890620520b4c0d10181036e27083d707ce06bc03080fb0dce0c0c06d816905c60b5a030c157035e0e8411783e907ba08543ad840b028e1274155806105c609bc104416987ce05a40ae81e3129d013e0678215009e045c0b084bc81bf0f7c27088fb01be285c0f88183030e0b542678443044e151a1e6c27f02461b921e0c59b056d0d761ae84bf0625070616b81590381002602f80088773167405d43ab86020bf417b83dd05be0e2415381fa84370eac10d43b7928209dc48b43b387be1bb21a2c34505b90ec620c893e841f09dc08e820e857b0e6415e4011873200421d7c0450f85068e0d18086875b27943d143ab85ee0a321d3c3a70a81) (q (ReplayFast.packedGroup 6 0x1dc019803900e605fc109890f0c3e225c2d18171031e201c40082811011063e4a3826f110105c641c87610f621d7c40c4039803205c416383590b820bdc17e862502f2080c4ce82db03fe081c275828d031e01741e78385039602140cd847700720aea140c3390b5a0cc438e426f86621cca132c24f0d0e09941a6827a84a70064144835504a505fe212817e802709bc0094099931e05bc04c808684fb115c1f48019139201740bd83ee84eb10740bf4217891221c20bfc41f10a500660bf801880e70f7417182df07f207e417b82fd042e07ec039818882ff06640bf836105a1098e256883b106a1d8441b810708d1098648389af050e252a00cc01900a10976241886c84630a0411888ae81f325144b0811704e61baa027c48301f10066027801904b3000c3f2800300b1095e2078432812f12143f0401984b2006418083f880b301043d6401980321e743cf878d0842013c3c5848904c10066027841d04ae016413e812304ba223c04b85770b5a006212ec48902390966048804f04b2084c027841d04ba1e743c6826182ce05a4382425d809e016630f85770b5a09f40918019916a016400c42598f16095e404880704fa2892115c883090a21fa0f6c84b090a213a0f3c417084222220e9c3bf07760bdc0e9409784fa17c431981ed012d060e090838a820b04040f340f989121f7a039c26d0411013e0398089009e03e403b40478532120c0c18047100903e61f4837d01f200bc0b180d90456120c16a82e3110a1e6c0f5810503cd08e63d6822d80821f92115c3e9005e03641be816305aa028c0cac7bf0082200a027c08900e6013c0ca4227900a01043e0404f883a0df41f48163023a12241718615121e183431a82270082013c402422789120fa4171890f0c6a185430687c1009f287c32884d7091214dc2fd804f05ce270412b421384261214241888e8427222c244888c841b2224242888483fb04042d085b5080d042e1ee810a827b0f2c09e41f985be0e220f1c269071d01d603a83f881b7036c1fd41d187c61bb20d3c263034d03ee1f080fa82f30b640bc404380860f620e4c3df0e7506de1f48316835b0f9411641a1884e07f2031c2c9036d00ce03180328333098c115419580e603e601b880080e701cc044401387c2004c1c1851303f213b2039c23b00e603e200ec107003905ee11c834702f503e61f480f882e70d1c16e416d8f1601043c44163900e01043e1411d901201043e240f9835e055c17e897112a60a441558395002502263f580410f6101761428162806f01043de400381f2000c020873c800700dc12e8002806f00dc07c817300821ed201bc00301f2017401b8089108900de01b811c8007000c0b687bc82e700bc08e416d808203e208ec04707dd03e607c8003023a200422b83ef06b20b1c173899d0e3a0724189414189061a043b140f981f2000c13a83ef023a00bc1ac82c70b820b4c3f7880107561e8c3fd8a2b05fa201c40181ad061a201208ec05d0ffd022617d80ff0ee10176024808900ba03e408e87ef041e1c7208ec003100103e604f87fc80bb0174044c003100200dc14b405d8006017404487fb09020e8c17d880081130174001809f0fe61fc424087f70fea1d2412d80d301110176001809f0fde1ff421288010e96017440340898fea11043fb405d8916034c2e5400380ee000c017809f00ba07341eb842f0c2217dc08b802f01121cac41e849481130f5c21786110bee045c2578045092a1c3202ec42f101e03dc2fb8117091e099c044805d01f216dc39540f98b6e078c23f405d8b6e1ca2001c07701520d6404f80d90376267404f807702820b1c173800300ba047407c806c823b1c3407cc0d1023a09dc372405d81f201720a0c7b90e5221b40aa811d118d01b6020871c80bb1edc51582a100ba1f0c3df806d0f8103f63db80f980821fea028c0510ff9030e086884481530cec1a9408d921e22b42ed82c1042501de22b83ee80bb0f841a285c50435007e28780a90a29000e03b83ef003e01743cb8003006e1e3a001c09f003e000c02e87930f320eac3cb405d8006027c03b83ef00ba00dc04680c30746286a076c0410f7d03663da80410fdd030e01b8849024609f44d5408d90d61064421405d803e000c04f807707de02f443480c310e60d642e0805d06d6211a02ec87d023610d416f85788007007c04f807707de000c3cb89a50f2a00bc2e082d3058e0d643c789bf05ce034c17d811d01f20174180879112c61b9202ec2e70dbe1b74279879d03321e6c241831102da0234232400380ba007c04f807707de036407e803701fa034c21380bd02661074091876513be169c2d585a50b5203dc2f788b10b66194405c814102e603b40c881a1032a124c24882a70a2a000c515845e8007258c09c86950d9a1b440c580028343260c2ea88de82e7211451583cd1081050609187650b5219442d9841d01a6169c2138141089a03b40c88173032a120c3bc419590ee0d6413e89d482e7109c28e898311be07f428882b104c10506422884d06b20b1c2418199109503f6439802f108e046c16382e706b209f407e8a2b10ba2004488894100b2234a07ec881033221fc24189471001036602e80c301a6107409185a70eca07442d540c3803e0296024880080bb007c04f807707de1e4c4348037108611343b740518082) (ReplayFast.packedGroup 6 0xc0c1094053803608ec13a80a90026014c038884110ba1c9c03cc0a90026207c06b85cb0ed900b63b9802d0e0101c600d80a9047609d41fe4053803602a40098071103e004c420867f0ac2004c42083e300f2014c3b64071803601ec0388081837a0fba038c07b003608ec13a86190ca20f8c13b8449066a01c408b862d08da213427d889c80f702a4009801b047609d4012c88f04ee0f242ef807a803f02a4221801b804a006c00f839b07dd007e0548025011e109c00982c70b820d6400f832112660202047c0a90026009400d885910de2084438818108360324421812b006a10ac07883e301ee21a43fe808f0c2a0bcc2ef88b105d217ec1f980b6819321c420d886f03020ce42d185610ede032407f83e310d223d439440c98ede03fc32785ca803702a4417801a810f218c3db876d0906077a03dc8651246202200dc01b0151010e0cf80a8804b02a404380250086123c11c886b10de09744be88b100f6210c058c02f085e062203dc07b10d5021e012848f0426010c11c83690c32187c46485a310e221bc16585370a020644043812b11fa03bc1e780f706da02da043c0250086123c109823906d221ac30f85a3108601ee08088ed0f71010e054882f0152067c2ab848f042608e430c83c9121e010c2d985df0c6a2224424888700f6064c02e877480f714dc009885f06ae08041bd880305e626b4491873909760884139887d09aa05ea021c0a9033e155c24782130c320f2448788c90bbe18d4021884f109a146c29b82290a020cd40c8808700f62032043c9b7109a213c29b80131082053c1008085010e1fbc058809b05e626b436a873909760884185884709aa0f0c1574043891e084c0548239033e155c30f85a30c3216cc0808461017623b4067815300861ea408088f70f89010e054819f091e004c1ab837b0192032c097812702de068c0fa8185013614b408788a512ae0902012c02510da02a40098861015220bc0cf8557042608e444688851116212c30c8461020216cc06788f7102a0dec40280cb05e61002012c025013e02a416f87b90b82010a0c4c12b11fa03c40da819d0296268a0c0c21710dd0096054802507c60b7c16682df079607e40dd8188804b00940c083dd07a210542194181804a0f541e8807508650096054802507c60f2c16f8219027a062427485cc804b02a401283dd07a204fe1ee82df133a0fe412389e70412284c0df832303ea13bc09f402587aa0f4416f817104320a2c056824d004a092c1d281a8815b091c1c9831881071cac3b8844510e5018e095842f11fa06740418063036a24d40a4851d0302129c05680c683e3096c11f41e384b6289a0eec2770c6d04c616182c50261072e2168a20831702dc0eb80ba82bb01240f1414f874e0fc42a1409d8256268c344814f013a228a066c04903c61fba04cc41b083e213a01fc12b1146236c156803e80f3033403c81dd004501c606689d70131018e0c58185018d00a60ae806300e1008e01480230d1203220aeca0503961b9c16b815c834b04ac1e783e311fa06d40d241e38e3a1d2c0e9880083bf055447741d381ae172a0e5c3e3080905461ee81508343215420d841f00921fe20afc87b090a21da0a8c2e10411047e12f80b8807f008c344803f023e031a012c029004a0ae412640ad830e03941e2815f02a2068204ec3bd013902460568090828b0fa415f815112d901961f489db06b60944130814500ca077c19441c1802607020dbc0651361038e0d580e3036e05320e0c431138506f619e844880d710c403540eb81aa066a060c42b01aa038c4bd826901d60d0c06082d9046e12720ddc3250279067e21888fd0256067c0da837b07c606960d281f103e60394481419787be126206ec12b01ba065c0de8084833715344bd818f83c60e5c149417f8dce07020bdc31b049905e6128835b00c90206031830b074a0202055c1210155006e06a82690a9a038c0f1839706320dd424e823700360b320b8c3dd078608dc27282ae82d30d5c4ce41638446025206ac2690432035208ac09f104d03ae0f1839708f503561ca854c812f088c450406786ae0b3c168832105b6019c04b406b85be0f740d3806a818310a4145826b049d025e145824c81230f5c1f0842f0292281c133840a80b301640fe4073808a1f1202ec0ff01d500de30f85cb0ac2033c01b40598bde18da01bc053042900ce257883c802702440094019812e1f72009c1630472004c00c842b00ba0454001803300e6084c02c841d006e187c18f880080b31ff4438872902ce106c0b44037806e000c18f83650239006608a801300b20064410886b0ede1ca42098003042e0f0200cc019051210c44b78687069a190c159827a80b3045411d803300b21f9440188010e3a1d2c06a86b680b3016408a8167047600cc001836900e6084c06081690ccd045600c8013022a0dc404441158032004c08a88190ec21c8c0bc883304a605c4218896f04aa098a0bcc837103208ec12d8033106a1a0c220411587d201d609588d113ae04540b74033837600ca02ec0190512190c13240338032074c1f0805d02f605fa009c03307c2006402e822f035e055c009817900ea126a0bfc3e1048a004e00c81d307c2017411781af02ae05e424d8013043505c600c81d307c20a244fd83b505fa0e3201cc425084621c2019c27d01b2))) (q (q (ReplayFast.packedGroup 6 0xce00f832b001a008c1058163006625a41b485870ff9001e0ad8006806710c40248a211001008e398872b0e5e121c09a82ef0e39007e03b800d004600cc00f800510d6072c43e401f844600d44ed8273003d00ce0198223006e210c0e58846806f0494217886d10ce21ac4348487026a0f5c176896b10dd00ce01a8125109621140198848806b21b4433886b0067121c04a40238e621cac394872f090e049423387250ac2008c486402989c2129416b8a12804f0b9c13f891302590006000851b0d5d007e1d1803c800b04044868057003e16bc002855c804703fc380401f84fe0484196890c800f088443487b907c605543b180cf000e285c0c68674801b007c006881e803f004c331800d81fa00d4011801f001a004c1a980730072011424687b9006e1cf2011c01f001a008c073809904620fa40d7805903560e0c1d184088047007c02e800d0846004c013802310e6219c3b8872b01ae03fc4cb863b03a6168427e8478804f0fa40098145004621cc019812110ea0e2c3954023884612340ae401f806a004c0618023003e010c009800d0ee2004c395886707d2009c06d82950e7600a443a404380ba008c00f83d7035e055c01382e707420a4406d80fb09aa01142fd87c28047007c009804300462112021c01f021a008e218897900b1007e02e8013001a007c011884500261cac4338771002621cc06b83e90d6e1da443a4023801a017400f80c50549007e1f48013003e211420d80f910f20fa44b08273128a045c00984310ee21cac01580170ae628b40af8618803f12340a283e9033200cc01d801f00861dac3ba804b0045010e0a2802b008a017c42388490222041c021405f87d225144b0811704e61ef44ba87be803f0fa4392872f003e1cb202ec00d002601cc43d405984620fa4009822f01c60c54089847d09b22882021c4710cd500ce21483db04d2053417a89090721008e0cc83e9128a2584094811704e60a1c4ba87870eaa03e43c280a1036e06b4197401f928a0c9c4b0400d801a010c40f400d801a1e4400f8033004601640e8885e80b32164080836f10b625a4090829d086a0cd44ce829a8067003400f803310b6016442f816507b62184374808680b30034011885910ba007c0828790806700341b74023801a007c3c8802310be20bc134885b04a2040a011c023105e216a011c101085a008c5168463043d008e0808861090e087a006c035004623c41f48013003e0ccc019805d01b6055c13980590e5621d4006877080b3055c139837307d2128c02c877880bb008c009801f11e201743958875030621ca02ec01f004623c41f4833300660dcc08280a4806721ac3948101024224341c585af10d222c446c8060804700d4011801f00ba08ec0098033004e21ca019c0130e56035c0198481020a21d2019c4250066172c3b8405d804608ec0138023003e10940738049100a121c06640238026017443387ff0026008c119405d854a008c14b405384d20942023c179130a2312021c0130cc5009e1f4801307ae06bc0ab82e51415007e01388410086216c227801e8087009c1b740358026022a014c1e10ade1282013c0270026030a011c02300c9009e11c8013004e0cec43383e9085e23e400988770122020c0148875090221e2014c01310e61cac06b81410f75009e0098125014d008e21689ca803f00bc1f7401b801e0f9c00d82f101b207ac007801b0472008c00f83e705aa01040f887be8047003c00f801b04720f9c3a5827700b20b54401401f8152006c41780508037006c11c80a9001e0f9c5028013003e009c3b5874b0ef604ac01a899504ee274c3ba873d142a1c0404e805f0bc2008c3b981e501ba00a44e2815b04be1ddc28d8676804f0f9c013804301b200d407640438fde00d4401402787ce096c06c8995019e02cc51385a0803f006c0138041003d00b642181691019009e3dc80430f69007e3fe80430fdd006e054801f0472006c012c303008204743e08485088d006e404874b0f46006c1818804803f115c02880a9001e007c1ab83ee803f0bfc16882cf040605dc141824c803712140ef400f804a006c0548013001e10bc0a4812b036a03c407b801f103e218c42e8727083a23d42cf88b10c421854241886100c60d1442f814b02d6009c12a8394803f009400780a9005e007c0168063008d00b6012800f016202a2007c0a9002600b4393802d0152004c43180530906218400d80a9002600b44208425103e00943b682df133a05942e0833510be1edc00783ee80a7006c0548013005a21042128863004a028c03c885f03a2217201fc77909061dda016c0d90472006c01683c7004a02a40298483007e0a62029c05300ba03fc1818731110a09dc0e8803d10fd017612d83f50bd217c42f788b10c4e15840fe89970c82017407483cf019e14640c881170c8e031a029c3030eed00b606c80a9003610940128239005a028c1e481e30ef100b6212830300a6074401685cb03ae23ba029c77508b223ba01fc0a900260b1c2e0832106160e8418740258152004c012886510c6014c40f801b083a00fc244812b07de069419e840313290096038802500a6006c040803f815204ac03a8329079e23f401f8013013601f44ac407587c601d2012c0a90026006c20e802480a702a4009805300f62194244886280f7014c038c01b0152) (ReplayFast.packedGroup 6 0x13cc03b8029059e01ac4998a13037207bc0e1801701de045c09580098112004c11c800b00121d9405f86830e5900262d5803100121ca2018c5a5116216ac11c82df059a0b9c1ee85e506ba00241c3400b801602fc2d288b10e4e217c15b876c80530724014402f80260c2a000c11d005e0b7c2e080310002076a018c2df0b8226741668345069e00c42cc829f03d100c61ee882f05be08241a28165056a267418285c1069e07a2017c259023900361ee823709ca126c252803d095100160068004805700341b34025801a0f02011c00d0c3d0086006861a803f003430a4017810a008c03f4015801a169a008c90f001b10740068017083e007a006c021002200341ed80150dd2003a010c00d082209a410280a8802f1044012801181120084008841d0f71004601780030042004420d87a68023005c0088021001a012400387ba802f00bc0018098802300bc0018013034200cc05e8031005600ec01780030026106c01c8123002203dc4f081d5006a04dc0a3803f002e1d4a01fc049005e000c43d4039805e000c3cf4033805e1044019403583aa00d2018c013005e10441448687005610fc4168031006703d4079811701ee0042018c02f00060682017c115083a2082010c22d0082008402287fe8043004c001800d0042001c04c40118b6e0042015c00d08220d2a00bc01108220cfc00880d10aea00ac00b845d0cbd0036006809f00610046008841b0e69009601280008023027c008841104b210740178025106500be20e800110650096347800e802310740088099013e000c20f881c803f0ea44064011803e02a441780110152004c00d88508023107c418400b81a6034439b40098bbe194c1fc40078a9a25ec41780d50182063a002c005002602a2002c0fd001208e400180050762001c0ca8429001600b4054400b847200140194007847200240028003000e002c0e68279043a023443d400b868200ba003c0070012001411c800b0236039c05e815b026604e44b186ca8017046c49f80b50b4d00160048007000a02a411c8003004a08e400180e7017a002c016899d07460444124813308e9002e001820d042611cc20c85b104560f5c0cb400581520024003800b023608e400180e7017a056c0028279043a04cc09c87c5111a0554365400b86820142004c16d000f02a40048007133a0b7c1ee800b013e00e2005c99d07f20e641ee82df01ce08e4001801106c602bc085837906ee129425584e707fe002c4c38257125900461ee82df02e600444dc823709ca0f0c0a884a5095209c401ec527089605640c3840c807300b406a83cf027e05c405640338c3e168c01980ff0bca230c05d40338e02097c50e4007801208e4001821308b6001a004c00900ce01da004c259001200ca008c239000e03440e3876f0eda083c3b94009933a0fe416f83dd047202f40048011007203fc0e382fb01a20714020871e807300e402086fb0e9a1d3c107875080731d04181873e802302f406f89ff046a14940084033806608e201bc745090a1d1a019c1eb086e07640194009817a00a407082e700d2039c08880090746001c06885ed0d2619bc02a804d0f4500263d6881f0e421f940048824806b050c09b4031882600c2019c731090a1cd2018c41b111100be39482430edd006602780188037006c000400f801e0002016c0d507ba0b7c4ce83d1034e086409e82bd07f1009600980ea80470e7c0504001800208e2010c41d0029003620e800c803f107420f8842800300040b6400d882621aa002c86d090a21c2000c00d000a0004181800d000a008c1a9400580020f74006807700de082c00283f905be05a417385c10e5221c41ae886907c605fc0c0886f026a21ac39d8969015600b2002c00d0002001433681cd07ba082c134842912f615341398293072e114c07b8a21007a02944394015883621c2002c001001a005400f81cd145a10c4336833b10ea0014422401f803e09fc14a83c90bbe0d4c21c83ae803f00840228224802b01dc006820b039a0d6c4ed842d008d0006006801f000200540178031006607b408e8485004a2012019c001001a110c00f40318062084c221403187ce1da2017c001002a003400f802f023a1214113402f83ce00c2013c48508850056000801f00ee003401782c705ce00541ed86e903a2107431481190bb20364458818b01fe00fa00ac2c705ce00bc31485dd01b20bac0ca400780da1c32000c077003e003410580330002001c0cd886d10e21214438876f0056082c4b4823d083618642b9801500b61ff2003c077003e00340198007000200cc01a827f004d00d6106800503d9009e01989d1012e00dc06c8027000a200a013c9d1006a25e42198357004e0b4201bc847000a21f201ac3c90bbe010449187c2800f000403b81c110e221ac4368485001a082c4b48139012a119c11185a3000d000603b800d04161cc439487350382066c0ad88c302221c043978107000100ce417802f058e21b4394884305ce1ee40aa831310d20744002886a803f0d4c006801f004704c420e82790119007e03b800d0416007c011819b0399008e02981cc803f007c00680230066001443a8889041a00d2019c00d0046007c019884510ea219c0af8163086228844394033801a007c1958033111200d611e82ef100500ce00f832b001a00cc427839d0479)) (q (ReplayFast.packedGroup 4 0x4424287d901661d12008c0030e8e0adc3ed400b8022225c00f88b1001e000c005871b056e257421587da8017007c45883d70002003c00d800b0862007406882b708b202e200ec7170e2a0074388400b8022225c010862f003e22c4009800f0c22002a00dc011112e0084317801f1162004c007842b0392002e4ae87190e1e002c3834015802a003c11c80030f8a123424287bb00021f0200ac00f0472034c00f80230056005445881cf022e02e405b80f702761b8c18f80ef079e10ac00d80b30f7d006e0d88175001e08e4069801f0c1a278c0b0800301ce17442dc810908e20fdc26a817d0759005e3e987d70e861f5400e87cc801f022400480a8800f004c003400d9446007a005c16705e61302000c0090002036400280888013004c00d80fc8003000400483f88003000427984310059002616f8009136a0032004c009000213cc191810b001e002a006c009005d002e00483dd05be004c0b98169133a0b341cc830b07860c8c1048271001a0fac3ab400987ba0b7c0098077059e05cc1a882cd05ce0be411c81fb00121d5c215826d098e127425482210546054c07b83b9042203f2004c2df07ba0004279807700520b340b9806b001625fc25284ab02b2261c263809303de07dc0d980e5002e03bc4ca81170011002e16f83dd0002) (ReplayFast.packedGroup 3 0x2a400382390012000c0008004801300240444005800a213c3da8725109603440054007800200340038804801b08e4003800f000600342428808801b08e4003800f003e22c43d1876301a21c72003c041000d002e242800c800f1cf40078239002a000400387bd000600640054007801e004c00080150472000c008800703921f343eb87c7004e1f52008c001001e000c008843112f21f5c3ea87430e261f4c24280248023000400780130006005c00d8021002216842f78037003a12143e587d103ba1f6a010c00f01a2000400f800b1162047a00ec7c90fb207743e7401b8e36007437c401181a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16340 : (runProg 6 (evenMask 217) (s16340,get4 s16340 0) p16340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h55 h66 h75 h89 h98 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16340 := ⟨⟨⟨⟨⟨⟨Z158,(R (R (R Z7347 u25 25) u75 75) u89 89),Z158,Z158⟩,(R u98 Z1755 98),Z2665,Z3735⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7721 u25 25) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2004,Z2892,Z5122⟩,⟨Z1102,Z2229,Z3127,(R (R (R (R Z6720 u25 25) u68 68) u70 70) u89 89)⟩,⟨(R u96 Z1440 96),(R u112 Z2389 112),Z3436,(R Z7010 u70 70)⟩⟩,⟨⟨⟨Z346,(R (R (R Z7514 u25 25) u82 82) u89 89),Z346,Z346⟩,Z1818,(R u49 Z2698 49),Z3793⟩,⟨(R Z775 u75 75),(R u48 Z2047 48),Z2984,Z5434⟩,⟨(R u55 Z1164 55),(R u112 Z2269 112),Z3193,(R (R (R (R Z6795 u25 25) u68 68) u82 82) u89 89)⟩,⟨Z1512,(R u112 Z2432 112),Z3495,(R (R Z7173 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z7634 u25 25) u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R (R Z1896 u5 5) u33 33),(R Z2757 u50 50),Z3854⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u9 Z2096 9),(R Z3025 u51 51),Z5483⟩,⟨(R u96 Z1229 96),Z2319,(R Z3258 u119 119),(R (R Z6909 u70 70) u74 74)⟩,⟨(R u96 Z1559 96),(R u112 Z2478 112),Z3593,(R (R (R Z7245 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨Z588,(R (R Z7702 u25 25) u89 89),Z588,Z588⟩,(R Z1950 u34 34),(R u55 Z2796 55),Z4800⟩,⟨(R (R Z1038 u68 68) u82 82),(R u98 Z2176 98),Z3080,(R Z6175 u74 74)⟩,⟨Z1360,Z2344,Z3328,(R (R (R Z6960 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1606 96),(R u113 Z2604 113),Z3651,(R Z7292 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z7352 u25 25) u75 75) u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u98 (R Z1759 u97 97) 98),Z2677,Z3759⟩,⟨⟨Z676,(R (R Z7726 u25 25) u89 89),Z676,Z676⟩,Z2016,(R u49 Z2904 49),Z5214⟩,⟨Z1119,(R Z2238 u75 75),Z3139,(R (R (R Z6750 u68 68) u74 74) u82 82)⟩,⟨(R u96 Z1452 96),(R u48 Z2403 48),Z3454,(R (R (R Z7042 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7532 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1843,(R u113 Z2713 113),Z3813⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2061 112),(R Z2996 u121 121),Z5438⟩,⟨Z1185,(R u112 Z2279 112),Z3204,(R (R (R Z6831 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1520 32),(R u112 Z2436 112),Z3501,(R (R (R Z7191 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z7638 u25 25) u89 89),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z1911,Z2771,Z3861⟩,⟨(R (R Z985 u67 67) u81 81),Z2110,Z3035,Z5506⟩,⟨(R u96 Z1238 96),Z2329,(R Z3262 u119 119),(R (R Z6920 u70 70) u75 75)⟩,⟨(R u32 Z1574 32),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3613,(R Z7262 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u75 75),(R (R Z7706 u25 25) u89 89),(R (R (R Z613 u68 68) u74 74) u75 75),(R (R (R Z613 u68 68) u74 74) u75 75)⟩,(R u98 Z1956 98),(R u55 (R Z2809 u51 51) 55),Z4808⟩,⟨(R (R Z1065 u5 5) u17 17),Z2192,Z3094,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩,⟨Z1395,(R u48 Z2352 48),Z3339,(R Z6968 u70 70)⟩,⟨(R u32 Z1638 32),(R u113 Z2617 113),Z3661,(R (R Z7314 u75 75) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z7437 u25 25) u89 89),Z300,Z300⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2681,Z3763⟩,⟨⟨Z697,Z7803,Z697,Z697⟩,(R Z2027 u119 119),Z2950,Z5314⟩,⟨(R (R Z1144 u70 70) u82 82),(R u48 Z2247 48),(R Z3153 u121 121),(R (R Z6756 u68 68) u74 74)⟩,⟨Z1466,(R u48 Z2407 48),Z3460,(R (R Z7119 u25 25) u89 89)⟩⟩,⟨⟨⟨Z375,(R (R Z7567 u25 25) u89 89),Z375,Z375⟩,Z1850,(R u113 Z2726 113),Z3824⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2070 112),Z3006,Z5442⟩,⟨(R Z1196 u119 119),(R u112 Z2286 112),Z3208,(R (R (R Z6836 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1530 32),(R u48 Z2461 48),Z3519,(R (R (R Z7216 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨Z472,Z7659,Z472,Z472⟩,(R (R Z1922 u69 69) u97 97),Z2782,Z3869⟩,⟨Z992,(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z3049 u121 121),Z5563⟩,⟨(R u96 Z1245 96),Z2334,(R u48 (R u32 Z3284 32) 48),(R (R Z6926 u70 70) u75 75)⟩,⟨(R u32 Z1578 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3617,(R Z7271 u74 74)⟩⟩,⟨⟨⟨Z621,(R (R Z7711 u25 25) u89 89),Z621,Z621⟩,(R Z1974 u70 70),(R u55 Z2841 55),Z4953⟩,⟨(R (R Z1091 u69 69) u81 81),Z2205,Z3104,Z6319⟩,⟨(R (R Z1410 u75 75) u89 89),(R u48 Z2363 48),Z3384,(R (R (R Z6985 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1644 96),Z2646,Z3670,(R Z7334 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z7490 u25 25) u82 82) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R Z1812 u97 97),(R u49 Z2688 49),Z3769⟩,⟨Z764,(R u48 Z2032 48),Z2962,Z5423⟩,⟨(R u55 Z1152 55),(R u48 Z2254 48),Z3158,(R (R Z6762 u68 68) u74 74)⟩,⟨Z1501,(R u112 Z2428 112),Z3467,(R (R Z7123 u25 25) u89 89)⟩⟩,⟨⟨⟨Z389,(R (R Z7585 u25 25) u89 89),Z389,Z389⟩,(R Z1869 u68 68),Z2750,Z3831⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2076 112),Z3018,Z5467⟩,⟨(R Z1200 u119 119),Z2306,(R u55 Z3225 55),(R (R (R Z6903 u70 70) u74 74) u82 82)⟩,⟨(R u96 Z1549 96),(R u112 Z2472 112),Z3531,(R (R (R Z7240 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨(R u9 Z524 9),(R (R Z7697 u25 25) u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,Z1932,Z2786,Z3882⟩,⟨Z1009,(R u98 Z2164 98),Z3060,(R (R Z5963 u68 68) u74 74)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z2340,(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z6948 u25 25) u70 70) u82 82) u89 89)⟩,⟨(R u96 Z1602 96),(R u113 Z2553 113),Z3642,(R Z7284 u74 74)⟩⟩,⟨⟨⟨Z634,(R (R Z7716 u25 25) u89 89),Z634,Z634⟩,Z1990,Z2885,Z5058⟩,⟨Z1096,Z2218,Z3120,(R (R (R Z6714 u68 68) u70 70) u74 74)⟩,⟨(R u32 Z1420 32),(R u112 Z2385 112),Z3395,(R (R (R Z6990 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1652 96),(R (R Z2651 u50 50) u51 51),Z3710,(R Z7342 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R (R (R Z7348 u25 25) u75 75) u89 89),Z159,Z159⟩,(R u98 (R u66 Z1756 66) 98),Z2671,Z3741⟩,⟨⟨(R Z667 u73 73),(R (R Z7722 u25 25) u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,Z2007,(R u49 Z2895 49),Z5208⟩,⟨Z1104,Z2232,Z3131,(R (R Z6722 u68 68) u70 70)⟩,⟨(R u96 Z1444 96),(R u112 Z2390 112),Z3439,(R Z7016 u70 70)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z7515 u25 25) u82 82) u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1828,(R u49 Z2699 49),Z3794⟩,⟨Z777,(R u48 Z2048 48),Z2989,Z5435⟩,⟨(R u55 Z1167 55),(R u112 Z2273 112),Z3194,(R (R (R Z6807 u25 25) u68 68) u89 89)⟩,⟨(R Z1514 u89 89),(R u112 Z2433 112),Z3496,(R (R (R (R Z7177 u25 25) u74 74) u75 75) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7635 u25 25) u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R (R Z1897 u5 5) u33 33),(R Z2759 u50 50),Z3855⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u9 Z2099 9),Z3030,Z5491⟩,⟨(R u96 Z1232 96),Z2326,(R Z3259 u119 119),(R (R Z6911 u70 70) u74 74)⟩,⟨(R u96 Z1560 96),(R u112 Z2481 112),Z3594,(R (R (R Z7246 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨Z590,(R (R Z7703 u25 25) u89 89),Z590,Z590⟩,(R u98 Z1951 98),(R u55 Z2797 55),Z4802⟩,⟨(R (R Z1039 u68 68) u82 82),(R u98 Z2179 98),Z3086,(R (R (R Z6189 u25 25) u74 74) u89 89)⟩,⟨Z1369,Z2345,Z3333,(R Z6962 u70 70)⟩,⟨(R u96 Z1607 96),(R u113 Z2605 113),Z3654,(R (R (R Z7296 u25 25) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R Z7412 u25 25) u89 89),Z262,Z262⟩,Z1765,Z2678,Z3760⟩,⟨⟨Z692,(R (R Z7730 u25 25) u89 89),Z692,Z692⟩,Z2018,(R u49 Z2907 49),Z5217⟩,⟨Z1125,(R Z2240 u75 75),Z3141,(R (R Z6751 u68 68) u74 74)⟩,⟨(R u96 Z1457 96),(R u48 Z2404 48),Z3455,(R (R (R Z7057 u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z354,(R Z7540 u82 82),Z354,Z354⟩,(R u98 Z1845 98),(R u113 Z2714 113),Z3820⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2064 112),(R Z2997 u121 121),Z5439⟩,⟨Z1186,(R u112 Z2280 112),Z3205,(R (R (R Z6832 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1521 32),(R u112 Z2437 112),Z3505,(R (R Z7202 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7640 u25 25) u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R Z1918 u97 97),Z2774,Z3863⟩,⟨(R (R Z986 u67 67) u81 81),(R (R Z2130 u97 97) u121 121),Z3044,Z5513⟩,⟨(R u96 Z1241 96),Z2330,(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z6921 u25 25) u70 70) u75 75) u89 89)⟩,⟨(R u32 Z1575 32),(R u113 Z2506 113),Z3614,(R Z7264 u74 74)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z7707 u25 25) u89 89),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z1958,(R u55 (R Z2810 u51 51) 55),Z4809⟩,⟨(R (R Z1067 u5 5) u17 17),Z2201,Z3099,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩,⟨Z1404,(R u48 Z2359 48),Z3359,(R (R (R Z6971 u25 25) u70 70) u89 89)⟩,⟨(R u32 Z1640 32),(R Z2626 u119 119),Z3663,(R (R (R Z7321 u25 25) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z309,(R (R Z7439 u25 25) u89 89),Z309,Z309⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u55 (R u49 Z2682 49) 55),Z3764⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z7811,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R Z2028 u119 119),Z2956,Z5320⟩,⟨(R (R Z1146 u70 70) u82 82),(R u48 Z2248 48),(R Z3154 u121 121),(R (R Z6758 u68 68) u74 74)⟩,⟨Z1486,(R u48 Z2409 48),Z3462,(R (R Z7120 u25 25) u89 89)⟩⟩,⟨⟨⟨Z377,(R (R Z7580 u25 25) u89 89),Z377,Z377⟩,Z1852,(R Z2731 u119 119),Z3825⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2071 112),Z3009,Z5454⟩,⟨(R Z1197 u119 119),(R u112 Z2287 112),Z3210,(R (R (R Z6837 u25 25) u68 68) u89 89)⟩,⟨(R u96 Z1546 96),(R u48 Z2463 48),Z3521,(R Z7221 u74 74)⟩⟩,⟨⟨⟨Z478,Z7666,Z478,Z478⟩,(R (R Z1923 u69 69) u97 97),Z2783,Z3875⟩,⟨Z993,Z2136,(R Z3051 u121 121),Z5603⟩,⟨Z1307,Z2335,(R u112 (R u96 Z3300 96) 112),(R (R Z6931 u70 70) u75 75)⟩,⟨(R u96 Z1599 96),(R u113 Z2549 113),Z3618,(R Z7278 u74 74)⟩⟩,⟨⟨⟨Z622,(R (R Z7712 u25 25) u89 89),Z622,Z622⟩,Z1977,(R u55 Z2843 55),Z4959⟩,⟨(R (R Z1093 u69 69) u81 81),Z2209,Z3105,(R Z6377 u82 82)⟩,⟨(R (R Z1412 u75 75) u89 89),(R u112 Z2375 112),Z3385,(R (R (R Z6986 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1645 96),Z2648,Z3675,(R Z7335 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z334,(R Z7494 u82 82),Z334,Z334⟩,(R (R Z1814 u67 67) u97 97),(R u55 (R u49 Z2692 49) 55),Z3771⟩,⟨Z765,(R u48 Z2035 48),Z2965,Z5431⟩,⟨Z1160,(R u48 Z2259 48),Z3163,(R (R Z6763 u68 68) u74 74)⟩,⟨Z1502,(R u112 Z2429 112),Z3488,(R (R Z7125 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z7586 u25 25) u89 89),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,Z1871,Z2754,Z3842⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2079,(R Z3020 u51 51),Z5468⟩,⟨(R u32 Z1203 32),Z2312,(R u55 Z3228 55),(R (R Z6904 u70 70) u74 74)⟩,⟨(R u96 Z1556 96),(R u112 Z2473 112),Z3566,(R (R (R Z7241 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨(R u9 Z525 9),(R (R Z7698 u25 25) u89 89),(R u9 Z525 9),(R u9 Z525 9)⟩,Z1934,(R u55 Z2789 55),Z3885⟩,⟨Z1022,(R u98 Z2167 98),Z3061,(R (R Z6045 u70 70) u82 82)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z2341,Z3320,(R (R Z6950 u70 70) u82 82)⟩,⟨(R u96 Z1603 96),(R u113 (R u98 Z2554 98) 113),Z3644,(R Z7286 u74 74)⟩⟩,⟨⟨⟨(R u9 Z637 9),(R (R Z7717 u25 25) u89 89),(R u9 Z637 9),(R u9 Z637 9)⟩,(R u55 Z1991 55),(R Z2887 u119 119),Z5060⟩,⟨Z1099,Z2223,Z3121,(R (R (R Z6715 u68 68) u70 70) u75 75)⟩,⟨(R u32 Z1424 32),(R u112 Z2386 112),Z3399,(R (R (R Z6991 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1658 96),(R (R Z2652 u50 50) u51 51),Z3713,(R (R (R Z7344 u25 25) u75 75) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R (R (R Z7350 u25 25) u75 75) u89 89),Z160,Z160⟩,(R u98 (R u66 Z1757 66) 98),Z2673,Z3756⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7724 u25 25) u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2010,(R u49 Z2898 49),Z5209⟩,⟨Z1105,Z2236,Z3133,(R (R (R Z6737 u25 25) u68 68) u89 89)⟩,⟨(R u96 Z1446 96),Z2401,Z3451,(R Z7025 u70 70)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z7516 u25 25) u82 82) u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1839 u34 34),(R u49 Z2700 49),Z3799⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2050 48),(R Z2993 u121 121),Z5436⟩,⟨Z1177,(R u112 Z2274 112),Z3201,(R (R (R Z6818 u25 25) u68 68) u89 89)⟩,⟨(R Z1515 u89 89),(R u112 Z2434 112),Z3498,(R (R Z7181 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7636 u25 25) u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1899,Z2762,Z3859⟩,⟨Z967,(R u9 Z2102 9),Z3031,Z5492⟩,⟨(R u96 Z1235 96),Z2327,Z3260,(R (R Z6914 u70 70) u74 74)⟩,⟨(R u96 Z1561 96),(R u112 Z2487 112),Z3595,(R (R (R Z7247 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨Z591,(R (R Z7704 u25 25) u89 89),Z591,Z591⟩,Z1953,(R u55 Z2807 55),Z4803⟩,⟨(R (R Z1041 u68 68) u82 82),(R Z2185 u74 74),Z3092,(R (R (R Z6190 u25 25) u74 74) u89 89)⟩,⟨Z1378,Z2348,Z3335,(R Z6964 u70 70)⟩,⟨(R u96 Z1608 96),(R u113 Z2615 113),Z3656,(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7423 u25 25) u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1770,Z2679,Z3761⟩,⟨⟨Z694,(R (R Z7731 u25 25) u89 89),Z694,Z694⟩,Z2021,(R u49 Z2910 49),Z5236⟩,⟨Z1130,Z2242,Z3147,(R (R (R (R Z6753 u25 25) u68 68) u74 74) u89 89)⟩,⟨(R u96 Z1458 96),(R u48 Z2405 48),Z3456,(R (R (R Z7084 u25 25) u82 82) u89 89)⟩⟩,⟨⟨⟨Z365,(R Z7546 u82 82),Z365,Z365⟩,(R u98 Z1846 98),(R u113 Z2724 113),Z3821⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2065 112),Z2999,Z5440⟩,⟨Z1188,(R u112 Z2281 112),Z3206,(R (R (R Z6833 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1522 32),(R u48 Z2456 48),Z3506,(R (R (R (R Z7204 u25 25) u74 74) u82 82) u89 89)⟩⟩,⟨⟨⟨(R u9 Z463 9),(R (R Z7641 u25 25) u89 89),(R u9 Z463 9),(R u9 Z463 9)⟩,(R (R Z1919 u69 69) u97 97),Z2780,Z3866⟩,⟨(R (R Z988 u67 67) u81 81),(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z3046 u121 121),Z5559⟩,⟨(R u96 Z1242 96),Z2332,(R u48 (R u32 Z3280 32) 48),(R (R Z6923 u70 70) u75 75)⟩,⟨(R u32 Z1576 32),(R u113 Z2507 113),Z3615,(R Z7266 u74 74)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),(R (R Z7709 u25 25) u89 89),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,(R u98 Z1962 98),(R u55 (R Z2813 u51 51) 55),Z4810⟩,⟨(R (R Z1068 u5 5) u17 17),Z2203,Z3101,(R Z6257 u75 75)⟩,⟨(R Z1408 u89 89),(R u48 Z2361 48),Z3372,(R (R (R Z6983 u25 25) u70 70) u89 89)⟩,⟨(R u32 Z1642 32),Z2628,Z3665,(R Z7325 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7441 u25 25) u89 89),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1796,(R u49 Z2686 49),Z3765⟩,⟨⟨Z747,Z7826,Z747,Z747⟩,(R Z2029 u119 119),Z2958,Z5332⟩,⟨(R (R Z1147 u70 70) u82 82),(R u48 Z2249 48),(R Z3156 u121 121),(R (R Z6759 u68 68) u74 74)⟩,⟨(R Z1489 u25 25),(R u48 Z2410 48),Z3463,(R (R Z7121 u25 25) u89 89)⟩⟩,⟨⟨⟨Z378,(R (R Z7582 u25 25) u89 89),Z378,Z378⟩,(R u98 Z1856 98),Z2734,Z3829⟩,⟨Z894,(R u112 Z2073 112),Z3012,Z5459⟩,⟨(R Z1198 u119 119),Z2295,Z3211,(R (R (R Z6838 u25 25) u68 68) u89 89)⟩,⟨(R u96 Z1547 96),(R u48 Z2467 48),Z3524,(R (R (R Z7227 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨(R u9 Z515 9),Z7672,(R u9 Z515 9),(R u9 Z515 9)⟩,Z1924,Z2784,Z3880⟩,⟨Z999,(R Z2158 u34 34),Z3052,Z5862⟩,⟨Z1327,Z2338,(R u112 (R u96 Z3306 96) 112),(R Z6940 u70 70)⟩,⟨(R u96 Z1600 96),(R u113 Z2550 113),Z3619,(R Z7280 u74 74)⟩⟩,⟨⟨⟨Z628,(R (R Z7713 u25 25) u89 89),Z628,Z628⟩,Z1988,Z2866,Z4983⟩,⟨(R (R Z1094 u69 69) u81 81),Z2214,Z3117,(R Z6389 u82 82)⟩,⟨(R u32 Z1414 32),(R u112 Z2376 112),Z3388,(R (R (R Z6987 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1648 96),(R (R Z2649 u50 50) u51 51),Z3679,(R Z7337 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z335,(R Z7504 u82 82),Z335,Z335⟩,(R (R Z1815 u67 67) u97 97),(R u55 (R u49 Z2693 49) 55),Z3773⟩,⟨(R Z773 u75 75),(R u48 Z2039 48),(R Z2968 u50 50),Z5432⟩,⟨(R u55 Z1161 55),(R u48 Z2260 48),Z3189,(R (R (R (R Z6768 u25 25) u68 68) u75 75) u89 89)⟩,⟨Z1507,(R u112 Z2430 112),Z3489,(R (R Z7126 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R (R Z7587 u25 25) u89 89),(R Z403 u70 70),(R Z403 u70 70)⟩,Z1873,(R Z2755 u50 50),Z3849⟩,⟨Z936,Z2083,(R Z3021 u51 51),Z5469⟩,⟨(R u32 Z1210 32),Z2315,(R u55 Z3229 55),(R (R (R (R Z6906 u25 25) u70 70) u74 74) u89 89)⟩,⟨(R u96 Z1557 96),(R u112 Z2474 112),Z3589,(R (R (R Z7242 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨(R u9 Z528 9),(R (R Z7699 u25 25) u89 89),(R u9 Z528 9),(R u9 Z528 9)⟩,(R Z1945 u34 34),(R u55 Z2790 55),Z3886⟩,⟨Z1024,Z2168,Z3073,(R (R Z6125 u25 25) u89 89)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z2342,Z3322,(R (R Z6952 u70 70) u82 82)⟩,⟨(R u96 Z1604 96),(R u113 (R u98 Z2556 98) 113),Z3645,(R Z7290 u74 74)⟩⟩,⟨⟨⟨Z660,(R (R Z7718 u25 25) u89 89),Z660,Z660⟩,(R u55 Z1993 55),(R Z2890 u119 119),Z5089⟩,⟨Z1100,Z2226,Z3124,(R (R (R Z6717 u68 68) u70 70) u82 82)⟩,⟨(R u32 Z1425 32),(R u112 Z2387 112),Z3433,(R Z7002 u70 70)⟩,⟨(R u98 Z1749 98),Z2659,Z3719,(R (R (R Z7345 u25 25) u75 75) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R (R Z7351 u25 25) u75 75) u89 89),Z161,Z161⟩,(R u98 (R u66 Z1758 66) 98),Z2675,Z3758⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7725 u25 25) u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2014,(R u49 Z2901 49),Z5211⟩,⟨Z1114,(R Z2237 u75 75),Z3134,(R (R (R Z6748 u68 68) u74 74) u75 75)⟩,⟨(R u96 Z1450 96),(R u48 Z2402 48),Z3452,(R Z7026 u70 70)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z7521 u25 25) u82 82) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R Z1840 u34 34),(R u113 Z2712 113),Z3810⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2058 112),(R Z2994 u121 121),Z5437⟩,⟨Z1180,(R u112 Z2275 112),Z3202,(R (R (R Z6830 u25 25) u68 68) u89 89)⟩,⟨Z1519,(R u112 Z2435 112),Z3500,(R (R Z7187 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7637 u25 25) u89 89),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1905,Z2768,Z3860⟩,⟨(R (R Z983 u67 67) u81 81),(R Z2104 u33 33),Z3033,Z5499⟩,⟨(R u96 Z1236 96),Z2328,(R Z3261 u119 119),(R (R Z6916 u70 70) u74 74)⟩,⟨(R u32 Z1573 32),(R u49 Z2499 49),Z3596,(R Z7259 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z612 u68 68) u74 74) u75 75),(R (R Z7705 u25 25) u89 89),(R (R (R Z612 u68 68) u74 74) u75 75),(R (R (R Z612 u68 68) u74 74) u75 75)⟩,(R u98 Z1955 98),(R u55 (R Z2808 u51 51) 55),Z4807⟩,⟨Z1042,Z2189,Z3093,(R (R (R Z6192 u25 25) u74 74) u89 89)⟩,⟨Z1380,(R u48 Z2350 48),Z3337,(R Z6965 u70 70)⟩,⟨(R u32 Z1636 32),(R u113 Z2616 113),Z3660,(R (R Z7311 u75 75) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7435 u25 25) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2680,Z3762⟩,⟨⟨Z695,(R (R Z7732 u25 25) u89 89),Z695,Z695⟩,(R Z2026 u119 119),Z2946,Z5242⟩,⟨(R Z1143 u82 82),(R u48 Z2243 48),(R Z3152 u121 121),(R (R Z6755 u68 68) u74 74)⟩,⟨Z1463,(R u48 Z2406 48),Z3458,(R (R Z7107 u25 25) u89 89)⟩⟩,⟨⟨⟨Z366,(R Z7554 u82 82),Z366,Z366⟩,(R u98 Z1847 98),(R u113 Z2725 113),Z3823⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2067 112),Z3005,Z5441⟩,⟨Z1191,(R u112 Z2285 112),Z3207,(R (R (R Z6834 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1523 32),(R u48 Z2459 48),Z3517,(R (R Z7209 u74 74) u82 82)⟩⟩,⟨⟨⟨Z471,(R (R Z7642 u25 25) u89 89),Z471,Z471⟩,(R (R Z1920 u69 69) u97 97),Z2781,Z3868⟩,⟨Z989,(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z3047 u121 121),Z5560⟩,⟨(R u96 Z1244 96),Z2333,(R u48 (R u32 Z3283 32) 48),(R (R Z6924 u70 70) u75 75)⟩,⟨(R u32 Z1577 32),(R u113 Z2511 113),Z3616,(R Z7269 u74 74)⟩⟩,⟨⟨⟨Z618,(R (R Z7710 u25 25) u89 89),Z618,Z618⟩,(R u98 Z1967 98),Z2840,Z4937⟩,⟨(R (R Z1089 u69 69) u81 81),Z2204,Z3103,Z6315⟩,⟨(R (R Z1409 u75 75) u89 89),(R u48 Z2362 48),Z3380,(R (R (R Z6984 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1643 96),Z2645,Z3668,(R (R (R Z7332 u25 25) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7442 u25 25) u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1799,(R u49 Z2687 49),Z3767⟩,⟨Z748,Z2030,Z2959,Z5418⟩,⟨Z1148,(R u48 Z2253 48),(R Z3157 u121 121),(R (R Z6761 u68 68) u74 74)⟩,⟨Z1500,(R u48 Z2411 48),Z3464,(R (R Z7122 u25 25) u89 89)⟩⟩,⟨⟨⟨Z379,(R (R Z7583 u25 25) u89 89),Z379,Z379⟩,(R u98 Z1858 98),Z2737,Z3830⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2074 112),Z3015,Z5460⟩,⟨(R Z1199 u119 119),Z2300,(R u55 Z3222 55),(R Z6850 u68 68)⟩,⟨(R u96 Z1548 96),(R u48 Z2471 48),Z3525,(R (R (R Z7239 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨Z519,Z7681,Z519,Z519⟩,Z1927,Z2785,Z3881⟩,⟨Z1005,(R Z2162 u34 34),Z3054,(R (R Z5955 u68 68) u70 70)⟩,⟨(R Z1328 u25 25),Z2339,(R u112 (R u96 Z3309 96) 112),(R (R Z6946 u70 70) u82 82)⟩,⟨(R u96 Z1601 96),(R u113 (R u98 Z2551 98) 113),Z3620,(R Z7282 u74 74)⟩⟩,⟨⟨⟨(R u9 Z631 9),(R (R Z7715 u25 25) u89 89),(R u9 Z631 9),(R u9 Z631 9)⟩,(R u55 Z1989 55),Z2882,Z4989⟩,⟨Z1095,Z2217,Z3118,(R Z6391 u82 82)⟩,⟨(R u32 Z1418 32),(R u112 Z2377 112),Z3390,(R (R (R Z6989 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1649 96),(R (R Z2650 u50 50) u51 51),Z3704,(R Z7338 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z336,(R (R (R Z7513 u25 25) u82 82) u89 89),Z336,Z336⟩,(R (R Z1817 u67 67) u97 97),(R u55 (R u49 Z2694 49) 55),Z3774⟩,⟨Z774,(R u48 Z2041 48),(R Z2970 u50 50),Z5433⟩,⟨(R u55 Z1163 55),(R u48 Z2261 48),Z3191,(R (R Z6773 u68 68) u75 75)⟩,⟨Z1508,(R u112 Z2431 112),Z3491,(R (R Z7127 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z7598,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,(R (R Z1894 u5 5) u33 33),(R Z2756 u50 50),Z3852⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2084,(R Z3023 u51 51),Z5470⟩,⟨(R u32 Z1221 32),Z2318,Z3234,(R (R Z6908 u70 70) u74 74)⟩,⟨(R u96 Z1558 96),(R u112 Z2477 112),Z3591,(R (R (R Z7243 u25 25) u74 74) u89 89)⟩⟩,⟨⟨⟨Z567,(R (R Z7700 u25 25) u89 89),Z567,Z567⟩,(R Z1946 u34 34),(R u55 Z2795 55),Z4795⟩,⟨(R (R Z1036 u68 68) u82 82),(R u98 Z2170 98),Z3077,(R (R Z6127 u25 25) u89 89)⟩,⟨(R (R Z1359 u74 74) u82 82),Z2343,Z3326,(R (R Z6953 u70 70) u82 82)⟩,⟨(R u96 Z1605 96),(R u113 Z2603 113),Z3649,(R Z7291 u74 74)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7720 u25 25) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u55 Z1996 55),(R Z2891 u119 119),Z5116⟩,⟨Z1101,Z2227,Z3126,(R (R Z6718 u68 68) u70 70)⟩,⟨(R u32 Z1432 32),(R u112 Z2388 112),Z3434,(R Z7003 u70 70)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z2662,Z3733,(R (R (R Z7346 u25 25) u75 75) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16340 ok16340)
