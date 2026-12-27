import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s31070 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3539297) (lf 1044917584841736214) (lf 1138821)) (node (lf 97318121824421) (lf 9371900838335818137628) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 738665113598590984) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96216999387275) (lf 6346391609265000529936) (lf 8707809048879858073636) (lf 96216999387275)) (node (lf 105015105904807) (lf 8043735266125826129950) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965257) (lf 1157509776159227918) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913489) (lf 1062934181702746124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 6862900447727854010392) (lf 8707809069770579001418) (lf 118209782161559)) (node (lf 8120639541) (lf 8043618180232095678508) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 141297579900954) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498287898684) (lf 8781343811501069385742) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 516145) (lf 9371900852629469298742) (lf 516145) (lf 516145)) (node (lf 778329) (lf 141301337997394) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 7231889370199221420052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677860873) (lf 3457393) (lf 7748380193164053757978) (lf 1677860873)) (node (lf 1400875) (lf 8043537107742221467678) (lf 1400875) (lf 1400875)) (node (lf 1053955576194228362) (lf 738678858701897736) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68726792233005) (lf 8781532959386884407304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 6641602564839673528336) (lf 8707745999584586399782) (lf 26939175854089)) (node (lf 3288719377) (lf 8043555127638289121320) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 1157555955648282638) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582613) (lf 882798990016725004) (lf 16980582613) (lf 16980582613))) (node (node (lf 84122774184073) (lf 8043555118842196099096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371881811994) (lf 8855419034664868462636) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832853203) (lf 141298250989604) (lf 14832853203) (lf 14832853203)) (node (lf 2105599) (lf 7231889366900686536718) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 7379472334386467536924) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 9298140900131284402234) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 945830694041518088) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 6051225692985136201750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 882790197279359002) (lf 110512261177481)) (node (lf 1053944579064422538) (lf 8855220868584682405918) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130305886871749) (lf 141296371941384) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 738668406630367244) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004497941) (lf 7527109330774125920272) (lf 7453367404769078444074) (lf 29139004497941)) (node (lf 16174686353) (lf 7822257249148155150376) (lf 16174686353) (lf 16174686353)) (node (lf 117112149942421) (lf 141297177247764) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 1071972167417741324) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 8043618169236979400728) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 8855355985369596788782) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 91270270599206) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 8781559984283183562766) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 9371729701549977747484) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 9298086866831360507980) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676901) (lf 6124985639985762959368) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 738672810179985430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 9297843639466133225488) (lf 7231871364596804927524) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 7600896314765679738910) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448463) (lf 141300398063628) (lf 14027448463) (lf 14027448463)) (node (lf 140203773485263) (lf 81371779465228) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 9372026932528314974224) (lf 1062942978467528746) (lf 117110136283269)) (node (lf 12148056213) (lf 9372026945722454507560) (lf 12148056213) (lf 12148056213)) (node (lf 14430134423) (lf 1157515274522755098) (lf 14430134423) (lf 14430134423)) (node (lf 16980467899) (lf 6124994650483552600078) (lf 16980467899) (lf 16980467899))) (node (node (lf 51129237069845) (lf 9298122867041077215256) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 1157536168062566468) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 8559964871516177481748) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 7896107269240841109532) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101460473106039078920) (lf 9372081009808703979598) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1621361844068098088) (lf 6051225685288554807304) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359055) (lf 7453367393773962166294) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13221568645) (lf 3195245) (lf 6125057707475405668378) (lf 13221568645)) (node (lf 128104984289447) (lf 8855419025868775440412) (lf 128104984289447) (lf 128104984289447)) (node (lf 181424653697099) (lf 88520619204628) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906726091) (lf 7748380183268449107976) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 8043492064049366286352) (lf 8781713118765142343716) (lf 113810124955787)) (node (lf 131403384971407) (lf 8855419026968287068190) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 765700456868823054) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279994892218925104) (lf 909817289648668684) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870386419859607) (lf 8043492068447412797464) (lf 8781695125257353756746) (lf 963870386419859607)) (node (lf 12416639157) (lf 7822338316140471222316) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 1157518573728776228) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227999) (lf 7231862345302922264590) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664234464075638292494) (lf 9297870667660967264284) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 9371927874227233570870) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 127554154315880) (lf 1056857) (lf 1056857)) (node (lf 3260709) (lf 765693308432629780) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 747682208457998362) (lf 22541666230281)) (node (lf 163831125213227) (lf 7600833264370896437278) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710789) (lf 1157518571849728008) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399271468) (lf 8707773004689676255240) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849072140) (lf 7600833256674315042832) (lf 8560199068592405823526) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 7600842277067709333544) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1157509776561881108) (lf 1744981) (lf 1744981)) (node (lf 16980418741) (lf 1071950177184858124) (lf 16980418741) (lf 16980418741))) (node (node (lf 7969822190145161576596) (lf 7600842268271616311320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325099) (lf 9298239971626505338924) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066955) (lf 1157532867514368038) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 8707628892800135020558) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 7895981168451274506268) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 9298077857433082495048) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 5534662808028219293704) (lf 1712289) (lf 1712289)) (node (lf 3506477) (lf 7453178242589612261398) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294115631236) (lf 3359103) (lf 8781559990880253329434) (lf 900812294115631236)) (node (lf 59926403964941) (lf 8043591150937750011934) (lf 59926403964941) (lf 59926403964941)) (node (lf 990906280989769924) (lf 141297176444940) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648386740367253582) (lf 945833992576417804) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1243022086335823893) (lf 7600977371862391160848) (lf 8781532978078582079530) (lf 1243022086335823893)) (node (lf 1491124) (lf 8855355982071061905448) (lf 1491124) (lf 1491124)) (node (lf 14564368533) (lf 765700457405693974) (lf 14564368533) (lf 14564368533)) (node (lf 8523800631) (lf 1071986461069115404) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776331) (lf 8043681219631762702360) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 9150512897748741242926) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1157532867782803498) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 8781596013080202592270) (lf 3326221) (lf 3326221))) (node (node (lf 99517413499013) (lf 8043600157037493141532) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843529) (lf 8855419052257054507084) (lf 15503843529) (lf 15503843529)) (node (lf 16040927463) (lf 8559955857719852957704) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 7748380190965030502422) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1207006484530069517) (lf 6346382602065745772560) (lf 747687706016137252) (lf 1207006484530069517)) (node (lf 1433647) (lf 8855274911780210950174) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 141301337702412) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773452463) (lf 909809593067159564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087250813060) (lf 6346382606463792283672) (lf 8781560013969997512772) (lf 954862087250813060)) (node (lf 1499191) (lf 7527055302971760164908) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1157518573057687578) (lf 5973401685) (lf 5973401685)) (node (lf 17114554555) (lf 7748308128972945932302) (lf 17114554555) (lf 17114554555))) (node (node (lf 85837127663781805736280084) (lf 9372062965723380514840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 8855355988668131672116) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 141300398473284) (lf 8523604047) (lf 8523604047)) (node (lf 3162395) (lf 6125057704176870785044) (lf 3162395) (lf 3162395))) (node (node (lf 126456052383911) (lf 7600977378459460927516) (lf 126456052383911) (lf 126456052383911)) (node (lf 14564270277) (lf 9372026969911710318676) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 7453178234893030866952) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424597) (lf 8781532967083465801750) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 882795696851320965) (lf 3162479) (lf 7748371185964799000602) (lf 882795696851320965)) (node (lf 128104447385737) (lf 9372026939125384740892) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813212455051) (lf 141303082745889) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 7453250292487068925960) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764490) (lf 6420223621556246741008) (lf 7453250308979743342630) (lf 927828394321764490)) (node (lf 8781505959783715651750) (lf 9298239963929923944478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 909815644944941070) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856689) (lf 90167872618508) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13745439023113) (lf 6715371531134182948888) (lf 8707908153360427843666) (lf 13745439023113)) (node (lf 12416622761) (lf 9150503889449974857772) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1157536165915082788) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 8707601871202370748430) (lf 17114718431) (lf 17114718431))) (node (node (lf 87421577519247) (lf 7600815248872875294748) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 9372080996614564446262) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 130852689199214) (lf 1827033) (lf 1827033)) (node (lf 3211559) (lf 8781559987581718446100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 8560054946807259938842) (lf 84122371432581)) (node (lf 102815948431499) (lf 9371720695450234617886) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 945844441561317384) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 8707809033486695284744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059465) (lf 9371720687753653223440) (lf 8560235097389424853030) (lf 114908697059465)) (node (lf 11879702697) (lf 9150368779262130241576) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429617172) (lf 1157518572655034388) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 138555109966004) (lf 1071964470836232204) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 32437673631771) (lf 7527091320773662916632) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532059) (lf 7527091332868290822190) (lf 1532059) (lf 1532059)) (node (lf 120410684874907) (lf 1157540564095877158) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 7748515294555805351950) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 9371720694350722990108) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 9150548940839411433544) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 6272532570977943535624) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 6125057705276382412822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476787339) (lf 5756068777307456864272) (lf 8781596019677272358938) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 7600878300367170224158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472298815684) (lf 141297579147276) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648386740299874350) (lf 78073244532748) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 99516339658901) (lf 9298077826646756917264) (lf 8707773023381373927466) (lf 99516339658901)) (node (lf 33538661720085) (lf 9298086847040151207976) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 1157536164975558678) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445145505848) (lf 6272559595874242691086) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 837756402579759242) (lf 7822338305145354944536) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685058205) (lf 8855401021365870575662) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1157540564364312618) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 8781713106670514438158) (lf 3490065) (lf 3490065))) (node (node (lf 1026915284316102788) (lf 7600896313666168111132) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15436726472) (lf 9372026965513663807564) (lf 15436726472) (lf 15436726472)) (node (lf 16040911015) (lf 6272568599774962565128) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 747680009434742806) (lf 3490121) (lf 3490121)))) (node (node (node (lf 3154255887) (lf 7600761199080276983824) (lf 8781415881189735350308) (lf 3154255887)) (node (lf 61026049810447) (lf 8043681222930297585694) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040714383) (lf 141303082745868) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 1071939182068416524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238650343447) (lf 7526974227183351070744) (lf 8781596042767016542276) (lf 30238650343447)) (node (lf 12819292327) (lf 9150368781461153497132) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1157540563290570778) (lf 5973385289) (lf 5973385289)) (node (lf 139654889947322) (lf 6051225688587089690638) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 990879889489084564) (lf 6420178592157042720796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 1062960573539254346) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 738671710668357652) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 9298077833243826683932) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 9298239994716249522262) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803273) (lf 8781343808202534502408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539291) (lf 8707773012386257649686) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 188431) (lf 3342703) (lf 738675009203240986) (lf 188431)) (node (lf 8560081976655523119240) (lf 6715371534432717832222) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129207314800843) (lf 725157614459142152) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 765686711362863112) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 8043537100045640073232) (lf 765703204037279782) (lf 1187857)) (node (lf 8781505959233624260750) (lf 6420241649148895789096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 945833995731091470) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 945847186716147724) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48932092846101) (lf 6420241640352802766872) (lf 48932092846101) (lf 48932092846101)) (node (lf 16711622825) (lf 9371873825534146887724) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 1157552658589745188) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056895) (lf 7453232281387094294542) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 9150341751067296202780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 8043735281518988918842) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 693629111150673928) (lf 1810649) (lf 1810649)) (node (lf 3506473) (lf 8781596016378737475604) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 7748515301152875118618) (lf 110511187370117)) (node (lf 837765199746654346) (lf 7379481342685233922078) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939109294114897932) (lf 1062938031873163272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368015970476) (lf 1062924286769856520) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 936845490254913678) (lf 8043564121643404345360) (lf 1044926380934758438) (lf 936845490254913678)) (node (lf 11879686289) (lf 7896026211044618059816) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 1157540562887917588) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043460841767092) (lf 1071967769371164684) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1270046982769180699) (lf 9150404799263056248856) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124061) (lf 9371765740242601426990) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1157554857747251238) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 882783600209592334) (lf 3482023) (lf 3482023))) (node (node (lf 1315079681447624741) (lf 7600842270470639566876) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 9298276015816687157320) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 8559928836122088685576) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 7748371183765775745046) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624500363) (lf 7379382255796850196496) (lf 8781713113267584204826) (lf 13624500363)) (node (lf 130304007577765) (lf 9297978755151535980574) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879407095822) (lf 141298384551948) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507192058031) (lf 909808493555515404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 7896161305839299887120) (lf 8707809052178392956970) (lf 117110136316053)) (node (lf 1515701) (lf 9150548923247225389096) (lf 1515701) (lf 1515701)) (node (lf 14564384979) (lf 1062938032812687382) (lf 14564384979) (lf 14564384979)) (node (lf 1153058409375531192) (lf 8781316789903305113614) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 981886983952621706) (lf 8855364980474223640600) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341815) (lf 9298239972726016966702) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1157554858015686698) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 6124994653782087483412) (lf 3293461) (lf 3293461))) (node (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 7896161339924160348238) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 8559964864919107715080) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260747) (lf 8560054944608236683286) (lf 3260747) (lf 3260747)))) (node (node (node (lf 43433863553039) (lf 8855139796094808195088) (lf 882795694837497892) (lf 43433863553039)) (node (lf 97318524510375) (lf 9298077834343338311710) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465169) (lf 725160913396727822) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 765696601867108364) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 8855139800492854706200) (lf 8781713136357328388164) (lf 3691241495)) (node (lf 3825655833) (lf 8855256905078282829868) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 1071945232335880218) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 7453178238191565750286) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8855355989767643299894) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 141300801126474) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 8560036929110215540756) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999397) (lf 8855364982673246896156) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 9298239996915272777818) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 7231862342004387381256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440993) (lf 8707809041183276679190) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1130628) (lf 3211625) (lf 8781713111068560949270) (lf 1130628)) (node (lf 92919941079177) (lf 8043744272225569259548) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 9372081032898448162936) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052578913616040) (lf 6272640657369000624136) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113809185431691) (lf 6862900443329807499280) (lf 8781596025174830497828) (lf 113809185431691)) (node (lf 96218744414351) (lf 8855401012569777553438) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 738678859104550926) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913457) (lf 84670314397708) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782210711) (lf 7379409281792660979736) (lf 8781596046065551425610) (lf 118209782210711)) (node (lf 3825541145) (lf 7527172396562072010796) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 747687708901818404) (lf 14564384921) (lf 14564384921)) (node (lf 2072813) (lf 693632415859687438) (lf 2072813) (lf 2072813))) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 8855401025763917086774) (lf 466993) (lf 466993)) (node (lf 778321) (lf 1157554862176436328) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 7453250299084138692628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899086345) (lf 3482023) (lf 8560036932408750424090) (lf 4899086345)) (node (lf 32438747504683) (lf 6420241643651337650206) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173263995018) (lf 747686057956655112) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1639378441600868428) (lf 882780301674709000) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 44531361898505) (lf 6862963493724590800912) (lf 8781532975879558823974) (lf 44531361898505)) (node (lf 7583703087) (lf 8855211866882985787432) (lf 7583703087) (lf 7583703087)) (node (lf 14363033811) (lf 88520216461326) (lf 14363033811) (lf 14363033811)) (node (lf 16980582581) (lf 909820588183601164) (lf 16980582581) (lf 16980582581))) (node (node (lf 119307280507017) (lf 8855211858086892765208) (lf 119307280507017) (lf 119307280507017)) (node (lf 11584834534455803985946) (lf 9298140892434703007788) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 121510733439131) (lf 765703206922960934) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 7453250295785603809294) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 7527046286976412385308) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 1044909887320064008) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 6125012669280108625942) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 7748542322750639390746) (lf 110512261243017)) (node (lf 1417261) (lf 9150368773764572102686) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 88520215609356) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574767) (lf 765690004797243404) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 7748515309948968140842) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 8043618178033072422952) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916693) (lf 725164212468531222) (lf 14295916693) (lf 14295916693)) (node (lf 69827109511223) (lf 1062977062656868364) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102814874558603) (lf 7600959361861928157208) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107757) (lf 9298077843139431333934) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 91268123115558) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 909805197973864462) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552453) (lf 6862999529118679597084) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276696404100) (lf 8855392030659290234956) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876165) (lf 6272559592575707807752) (lf 1876165) (lf 1876165)) (node (lf 3178821) (lf 6272640665065582018582) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217805837) (lf 9371630615761105649680) (lf 7453232293481722200100) (lf 42334217805837)) (node (lf 1062952877965025450) (lf 7822257243650597011486) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14966972619) (lf 111061479538700) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485231) (lf 738672804676943884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733705035423876) (lf 9298275985030361579536) (lf 1071950177722286122) (lf 810733705035423876)) (node (lf 1482917) (lf 9298275998224501112872) (lf 1482917) (lf 1482917)) (node (lf 14967038103) (lf 747686059164614682) (lf 14967038103) (lf 14967038103)) (node (lf 16980336827) (lf 6272568603073497448462) (lf 16980336827) (lf 16980336827))) (node (node (lf 33537051025421) (lf 9371909843336049639448) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 1157552660737228868) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 8781325800401094754324) (lf 3473689) (lf 3473689))) (node (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593320968) (lf 9298122900026426048596) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1621357445551554600) (lf 6125012661583527231496) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277139) (lf 7748515298953851863062) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 11074183301) (lf 3244397) (lf 6272631660065350516762) (lf 11074183301)) (node (lf 101716168335497) (lf 9150566931048665137180) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 88521021857818) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726059) (lf 8707610875103090622472) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198697611) (lf 8855148803294062952464) (lf 1062939679932645412) (lf 113811198697611)) (node (lf 131404458746023) (lf 9150566932148176764958) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 1157518572252381198) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 945846087204503564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117659959230615) (lf 8855148807692109463576) (lf 1044946172144058442) (lf 117659959230615)) (node (lf 12416639145) (lf 7896125292435443646508) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 882795697723179044) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227967) (lf 7453223274187839537166) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 86441664369572614550798358) (lf 9371657643955939688476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 9150666024534118629430) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 141302814392424) (lf 729121) (lf 729121)) (node (lf 3309861) (lf 7748515297854340235284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 7231889373497756303386) (lf 40133852274697)) (node (lf 163831125229611) (lf 8043555122140730982430) (lf 163831125229611) (lf 163831125229611)) (node (lf 42336231399437) (lf 882794046778015752) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 8781559980984648679432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849072136) (lf 7822194185559232315408) (lf 8707773021182350671910) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 7822203205952626606120) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 747686058761961492) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980287669) (lf 93466407550988) (lf 16980287669) (lf 16980287669))) (node (node (lf 7969822190145161576584) (lf 7895990173451506008088) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564859) (lf 9372026947921477763116) (lf 1564859) (lf 1564859)) (node (lf 14967070931) (lf 909818394999078950) (lf 14967070931) (lf 14967070931)) (node (lf 3219847) (lf 8781415869095107444750) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 8043555121041219354652) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 9371864833728054919240) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 5682236760618164142088) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359023) (lf 7748326147769501958166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294652502148) (lf 3383707) (lf 909811795043631130) (lf 900812294652502148)) (node (lf 59926672416781) (lf 8855247890182446678046) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027697860) (lf 88520752545804) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1648386740367253550) (lf 1044913185854963724) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1243039678521868309) (lf 7822338300747308433424) (lf 882798993372381226) (lf 1243039678521868309)) (node (lf 1523892) (lf 9298077839840896450600) (lf 1523892) (lf 1523892)) (node (lf 14832804037) (lf 1157518572789252118) (lf 14832804037) (lf 14832804037)) (node (lf 69826975031351) (lf 129750291808268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194820747) (lf 8855337958876459368472) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107357) (lf 9298086850338686091310) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 909820594022334506) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 8707908115977032499214) (lf 3408145) (lf 3408145))) (node (node (lf 125906229502117) (lf 9371765730346996776988) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 9298140910026889052236) (lf 15503909065) (lf 15503909065)) (node (lf 1908967) (lf 666607519560531976) (lf 1908967) (lf 1908967)) (node (lf 3342661) (lf 8560036930209727168534) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1207006484530167821) (lf 6420169578360718196752) (lf 7231889378995314442276) (lf 1207006484530167821)) (node (lf 34637770743847) (lf 9150422816960100646942) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 127554154201100) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 945838390622994444) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087519248516) (lf 6715317487938654404632) (lf 909834884787814468) (lf 954862087519248516)) (node (lf 65424633159703) (lf 7600842279266732589100) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 882794047985975322) (lf 5973401673) (lf 5973401673)) (node (lf 15772377275) (lf 8707538820807587446798) (lf 15772377275) (lf 15772377275))) (node (node (lf 85837127663781805736280076) (lf 9372080980121890029592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9371864822732938641460) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 1157540566511796298) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 7748371182666264117268) (lf 3277083) (lf 3277083))) (node (node (lf 126456052433063) (lf 7822338307344378200092) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638012101) (lf 9372062998708729348180) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 7748326140072920563720) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490133) (lf 882787998256103446) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 122889) (lf 3211631) (lf 8560027925209495666714) (lf 122889)) (node (lf 128104984289417) (lf 9372062967922403770396) (lf 128104984289417) (lf 128104984289417)) (node (lf 129207314784459) (lf 17247944737) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925323) (lf 7748398197666958622728) (lf 1925323) (lf 1925323))) (node (node (lf 927837190414786698) (lf 7379454313390888255504) (lf 7748398214159633039398) (lf 927837190414786698)) (node (lf 8781442908838841073806) (lf 9372026940224896368670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 1157536164438687758) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 765703198936973324) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48929945346069) (lf 7379454317788934766616) (lf 8781695129655400267858) (lf 48929945346069)) (node (lf 12416622745) (lf 9298077842039919706156) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278219) (lf 945846092506480676) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114718399) (lf 738668412133474318) (lf 17114718399) (lf 17114718399))) (node (node (lf 122606218076303) (lf 7822176177757792567324) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 8855337977568157040698) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 141303217045614) (lf 1827025) (lf 1827025)) (node (lf 3227943) (lf 909808496508747796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 8707628899397204787226) (lf 92918464454789)) (node (lf 129205167038635) (lf 6641611579735509680158) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625468997) (lf 1157540562082611208) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368016167116) (lf 8781596009781667708936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114910844559503) (lf 7379481334988652527632) (lf 8707809049979369701414) (lf 114910844559503)) (node (lf 11879702673) (lf 9297942731852075089960) (lf 11879702673) (lf 11879702673)) (node (lf 119311307530437) (lf 1157532866306408468) (lf 119311307530437) (lf 119311307530437)) (node (lf 138555109834932) (lf 107760058925068) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 50029859676187) (lf 7600878297068635340824) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550758555) (lf 7822239238048180518958) (lf 12550758555) (lf 12550758555)) (node (lf 14698569883) (lf 1044926383820439590) (lf 14698569883) (lf 14698569883)) (node (lf 3350935) (lf 8560172033800502018062) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9298122893429356281928) (lf 125907840344261) (lf 125907840344261)) (node (lf 15705358564) (lf 7231763262812585050120) (lf 15705358564) (lf 15705358564)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 6198790635077291409424) (lf 8707908122574102265882) (lf 13624270987)) (node (lf 97318390292645) (lf 8043600158137004769310) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 90170758299660) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 675621309442588684) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525703317) (lf 9371864802941729341456) (lf 8781559999676346351658) (lf 117108525703317)) (node (lf 11363464596172608667668) (lf 7896161319033439420456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1761367) (lf 945844442500841494) (lf 1761367) (lf 1761367)) (node (lf 13872528070709319761976) (lf 7231790287708884205582) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 981871590655615114) (lf 8855355973274968883224) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091061) (lf 9150548926545760272430) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1044928582843695146) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 1062927585304739854) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682362613892) (lf 7822257242551085383708) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15436792008) (lf 9298276018015710412876) (lf 15436792008) (lf 15436792008)) (node (lf 1892519) (lf 7231799291609604079624) (lf 1892519) (lf 1892519)) (node (lf 3162443) (lf 7231889371298733047830) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 765702104525652004) (lf 5301739535)) (node (lf 34637770711055) (lf 7600977379558972555294) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 141303216979980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762365821102) (lf 82471291109388) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830836387863) (lf 7822122132363240767512) (lf 8707908145663846449220) (lf 47830836387863)) (node (lf 12819292311) (lf 9297942734051098345516) (lf 12819292311) (lf 12819292311)) (node (lf 8120901717) (lf 1044923634571608090) (lf 8120901717) (lf 8120901717)) (node (lf 1144052859522465978) (lf 6125012664882062114830) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 8117414157133615939732) (lf 6641539521041959993372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 8855337975369133785142) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 1157554860163170378) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 6272640663966070390804) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 9371864809538799108124) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143177) (lf 9372026971011221946454) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 693629117324804104) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 8781559988681230073878) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 319503) (lf 3375473) (lf 6272640667264605274138) (lf 319503)) (node (lf 8560118005452542083208) (lf 6862945487022662680606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410416439435) (lf 725160912994074632) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 7748515291257270468616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 8855193839290336739344) (lf 7453367402570055188518) (lf 9346855575561)) (node (lf 1450033) (lf 7379472340983537303592) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1062938032275816462) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 1044926379994693644) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 6862963498122637312024) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 7896161321232462676012) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 1062939682818326564) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 7748380186566983991310) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 9297915703657241051164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105529) (lf 9371909862027747311674) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 747672307484426248) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 8707908119275567382548) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 8560172040397571784730) (lf 110512261111941)) (node (lf 1053944579064430763) (lf 7600842271570151194654) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724082885) (lf 1157554855733985288) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 1071931486024613896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7674638256168252850312) (lf 8855220860888101011472) (lf 8781713119864653971494) (lf 7674638256168252850312)) (node (lf 16174686381) (lf 8855256902879259574312) (lf 16174686381) (lf 16174686381)) (node (lf 14832804051) (lf 1157552657516003348) (lf 14832804051) (lf 14832804051)) (node (lf 8523817079) (lf 111058593857548) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270064576834273307) (lf 9297978751853001097240) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107771) (lf 8043618181331607306286) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 1071947981584711718) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 7748542316153569624078) (lf 3514795) (lf 3514795))) (node (node (lf 160531650773029) (lf 7895990175650529263644) (lf 160531650773029) (lf 160531650773029)) (node (lf 125907840311429) (lf 9372062992111659581512) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 8560027923010472411158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 909820593553129611) (lf 7526956208386795044880) (lf 1062934182374506522) (lf 909820593553129611)) (node (lf 130304812884133) (lf 9371765731446508404766) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448523) (lf 93469293232140) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 945837291111350284) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339626117) (lf 8855391997673941401616) (lf 8781596028473365381162) (lf 99516339626117)) (node (lf 12685058213) (lf 9298122875837170237480) (lf 12685058213) (lf 12685058213)) (node (lf 14564384919) (lf 1157554856673509398) (lf 14564384919) (lf 14564384919)) (node (lf 17114833131) (lf 666610818095415310) (lf 17114833131) (lf 17114833131))) (node (node (lf 1286173) (lf 7896161310237346398232) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9372026949020989390894) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 1071950180607967274) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 6272568606372032331796) (lf 3326229) (lf 3326229))) (node (node (lf 3154452519) (lf 9297996768450533867548) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745221) (lf 9298239990318203011150) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 8707538817509052563464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293515) (lf 8707628897198181531670) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5301854223) (lf 9297861653864642740240) (lf 7748542328248197529636) (lf 5301854223)) (node (lf 131403519221931) (lf 8043708244528061857822) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448841) (lf 725162012908371982) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 909811792090447884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 9371648634557661675544) (lf 1062957272118689860) (lf 47832447049751)) (node (lf 8120639543) (lf 9371765739143089799212) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 1157555956453589018) (lf 8120901657) (lf 8120901657)) (node (lf 1711438235534458972) (lf 7748326143371455447054) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 9298077847537477845046) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 1157552661676752978) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 8707610881700160389140) (lf 3359007) (lf 3359007))) (node (node (lf 57727112224777) (lf 9371873816738053865500) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 9372026973210245202010) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 7453223270889304653832) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473761) (lf 8781596017478249103382) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 10000343173) (lf 3342697) (lf 1062931983351250966) (lf 10000343173)) (node (lf 128104447402149) (lf 9298122869240100470812) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486237360290627659) (lf 10805583884) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040960235) (lf 7231871349203642138632) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 7379409277394614468624) (lf 8707908128071660404772) (lf 113810124972175)) (node (lf 131403384971431) (lf 9298122870339612098590) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 747686058359308302) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 747687700647411724) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100066162573463) (lf 7526983234382605828120) (lf 945866980341727306) (lf 100066162573463)) (node (lf 8120639529) (lf 8043681230626878980140) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 1157516374705487908) (lf 14564368585) (lf 14564368585)) (node (lf 2072797) (lf 6125057700878335901710) (lf 2072797) (lf 2072797))) (node (node (lf 52231030431771) (lf 8855148809891132719132) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 9150548930943806783542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1071984265468428392) (lf 761945) (lf 761945)) (node (lf 3195173) (lf 7748398204264028389396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899151881) (lf 3506545) (lf 8707610884998695272474) (lf 4899151881)) (node (lf 1342104577880981547) (lf 6862963501421172195358) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1053962173398212746) (lf 1157516372826439688) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1639378441600868396) (lf 7748542312855034740744) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 44531361882121) (lf 7379472327789397770256) (lf 882796794349125670) (lf 44531361882121)) (node (lf 3288702993) (lf 9297933724652820332584) (lf 3288702993) (lf 3288702993)) (node (lf 14631469267) (lf 725162013311025172) (lf 14631469267) (lf 14631469267)) (node (lf 16711852213) (lf 945849385739436044) (lf 16711852213) (lf 16711852213))) (node (node (lf 6789122479188201341064) (lf 6715398552731947221016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107371) (lf 9371927868729675431980) (lf 12685107371) (lf 12685107371)) (node (lf 14832853195) (lf 1157518573862993958) (lf 14832853195) (lf 14832853195)) (node (lf 2105593) (lf 7748398200965493506062) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 7600833263271384809500) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 9372026955618059157562) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 1062924286097981448) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 6272586621870053474326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756688309946753156) (lf 3506557) (lf 8560199061995336056858) (lf 756688309946753156)) (node (lf 24741897609229) (lf 9371729702649489375262) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 141296773742604) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 882783596853706764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801155093) (lf 7527172381168909221904) (lf 8560172049193664806954) (lf 46732801155093)) (node (lf 12550856885) (lf 7896107275837910876200) (lf 12550856885) (lf 12550856885)) (node (lf 14564368581) (lf 738678859641421846) (lf 14564368581) (lf 14564368581)) (node (lf 66528440148023) (lf 1071984262045827084) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407060603019) (lf 7822320290746845429784) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107741) (lf 8043708253324154880046) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 141298385207334) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 8560235084195285319694) (lf 3260685) (lf 3260685))) (node (node (lf 125905692598437) (lf 8043591149838238384156) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839556) (lf 9298113888429124780108) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876133) (lf 7453151213295266594824) (lf 1876133) (lf 1876133)) (node (lf 3195205) (lf 7231871356900223533078) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1206988891270283277) (lf 5829873768000938803216) (lf 7748380198661611896868) (lf 1206988891270283277)) (node (lf 1062952877763674276) (lf 7896044219945569435678) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040714443) (lf 141300800765964) (lf 16040714443) (lf 16040714443)) (node (lf 131407411798191) (lf 765694402843820044) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954848893111279748) (lf 9372080975723843518480) (lf 7748542345840383574084) (lf 954848893111279748)) (node (lf 1482901) (lf 9372062974519473537064) (lf 1482901) (lf 1482901)) (node (lf 999917878962176150) (lf 1157516374034399258) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17114685659) (lf 7231799294908138962958) (lf 17114685659) (lf 17114685659))) (node (node (lf 51129237069837) (lf 9298239960631389061144) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 8043618184630142189620) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 1157554859760517188) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 675621315885056020) (lf 3490073) (lf 3490073))) (node (node (lf 100067236446375) (lf 8855337961075482624028) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485861384) (lf 9371909876321398472788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361843598065704) (lf 6272586614173472079880) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375445) (lf 8560172038198548529174) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 13221666949) (lf 3309933) (lf 7231862351899992031258) (lf 13221666949)) (node (lf 128104447402121) (lf 9298140883638609985564) (lf 128104447402121) (lf 128104447402121)) (node (lf 181425459019851) (lf 93469293944874) (lf 181425459019851) (lf 181425459019851)) (node (lf 1958123) (lf 747672312853348360) (lf 1958123) (lf 1958123))) (node (node (lf 113811198828687) (lf 9371657637358869921808) (lf 1071946879187402788) (lf 113811198828687)) (node (lf 131403384938639) (lf 9298140884738121613342) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 882794047180668942) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107217) (lf 1062939679260966924) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117659959279767) (lf 9297870665461944008728) (lf 8781713139655863271498) (lf 117659959279767)) (node (lf 12416639129) (lf 8043699245025388494892) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1157532867380150308) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893308837950) (lf 7748371179367729233934) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86441664369572614550798350) (lf 6346436651858344083484) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 1157555961956515948) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 8707745989688981749780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 7453250302382673575962) (lf 40134926016521)) (node (lf 102816082665643) (lf 8855211861385427648542) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 909815644542287880) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 909801899438981128) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82209907429036952849055752) (lf 8043555114444149587984) (lf 8781559997477323096102) (lf 82209907429036952849055752)) (node (lf 7583703057) (lf 7895990182247599030312) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 1157516373631746068) (lf 48933972254741) (lf 48933972254741)) (node (lf 15369674933) (lf 945863679390810124) (lf 15369674933) (lf 15369674933))) (node (node (lf 7969822190145161560200) (lf 7379508360984463310872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550758555) (lf 9298276000423524368428) (lf 12550758555) (lf 12550758555)) (node (lf 14967070923) (lf 1157536166049300518) (lf 14967070923) (lf 14967070923)) (node (lf 3252619) (lf 765690009897746446) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 8855211860285916020764) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 7896161336625625464904) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892581) (lf 6051171642093026263048) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 8707556839604143472662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652559497) (lf 3506559) (lf 8560235090792355086362) (lf 900812294652559497)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298815690) (lf 141297310679052) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1648379043718479918) (lf 1062927584632881164) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1243039680132481045) (lf 8043699229632225706000) (lf 7748542331546732412970) (lf 1243039680132481045)) (node (lf 1523894) (lf 9371864816135868874792) (lf 1523894) (lf 1523894)) (node (lf 121510330671253) (lf 882794047717539862) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 130849803452428) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 9298059816646293913624) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 9371873826633658515502) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 1157536166317735978) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 8781695092272004923406) (lf 3440913) (lf 3440913))) (node (node (lf 810742502202318980) (lf 7379535384781250838556) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15503909071) (lf 9150666036628746534988) (lf 15503909071) (lf 15503909071)) (node (lf 15638257831) (lf 6051207670890045292552) (lf 15638257831) (lf 15638257831)) (node (lf 3408201) (lf 8707610882799672016918) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1171471) (lf 6862891436130552741904) (lf 7748398213060121411620) (lf 1171471)) (node (lf 25841409253391) (lf 9297996769550045495326) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845519) (lf 141302814277644) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 1044917583901540364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 6862891440528599253016) (lf 8560235113882099269700) (lf 1237015)) (node (lf 12416639143) (lf 7822203208151649861676) (lf 12416639143) (lf 12416639143)) (node (lf 8120901719) (lf 909815645750247450) (lf 8120901719) (lf 8120901719)) (node (lf 139654890078426) (lf 8781325797102559870990) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 85837127663781805736230924) (lf 6198817663272125448220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 9298239976024551850036) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 1044946175029739594) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 8560027921910960783380) (lf 3293467) (lf 3293467))) (node (node (lf 1384489) (lf 8043699236229295472668) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 9372081013107238862932) (lf 13490495625) (lf 13490495625)) (node (lf 128108608430249) (lf 8559982879317617229832) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359067) (lf 7748542320551616135190) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 188425) (lf 3285391) (lf 8707601877799440515098) (lf 188425)) (node (lf 6789194545579406164104) (lf 9372080982320913285148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410282221707) (lf 88519812939784) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925291) (lf 8560054936911655288840) (lf 1925291) (lf 1925291))) (node (node (lf 927837191354318991) (lf 7527028265980833103888) (lf 8560054953404329705510) (lf 927837191354318991)) (node (lf 8781505959783715651726) (lf 9372062969021915398174) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 945833992576573454) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014928) (lf 882796790993436684) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759285257) (lf 7895963151853741735960) (lf 1071984262582747240) (lf 31337759285257)) (node (lf 16711622837) (lf 9371864818334892130348) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 1157540563961659428) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153061708313116862) (lf 6272640660667535507470) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 105014031999119) (lf 7895963154052764991516) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105533) (lf 8855355991966666555450) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 639585914816921608) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 8560235087493820203028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 8781415875692177211418) (lf 110510650499205)) (node (lf 129204227498123) (lf 6715398556030482104350) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132458639373) (lf 1044923633363648520) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298240007368016167084) (lf 8707908112678497615880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114910844559497) (lf 7527055287578597376016) (lf 8781596026274342125606) (lf 114910844559497)) (node (lf 16174686383) (lf 9371729708147047514152) (lf 16174686383) (lf 16174686383)) (node (lf 14564368595) (lf 909815645347594260) (lf 14564368595) (lf 14564368595)) (node (lf 136354744402100) (lf 945866977925742604) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 50031738724379) (lf 7896026202248525037592) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 7896026214343152943150) (lf 4094124085) (lf 4094124085)) (node (lf 14698504347) (lf 1157552658723962918) (lf 14698504347) (lf 14698504347)) (node (lf 3416479) (lf 8707745986390446866446) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 9298239987019668127816) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 7453124191697502322696) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 7231862349700968775702) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476885643) (lf 6346364587667236257808) (lf 8781695098869074690074) (lf 11476885643)) (node (lf 130304007577771) (lf 8855256897381701435422) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806795) (lf 141298250317836) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735783) (lf 738671705165299724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 7822347307946563190800) (lf 909820591136653354) (lf 99516071190661)) (node (lf 12416622757) (lf 9298113868637915480104) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 1044923634303172630) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712016089) (lf 7453151216593801478158) (lf 16712016089) (lf 16712016089))) (node (node (lf 981886983952629915) (lf 9371864807339775852568) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 9298122879135705120814) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1157552658992398378) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 1071934784559497230) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631049348) (lf 8043618171436002656284) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15436792014) (lf 9372062994310682837068) (lf 15436792014) (lf 15436792014)) (node (lf 1908841) (lf 7453160220494521352200) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 25840603766799) (lf 7895909104260166680592) (lf 7748515306650433257508) (lf 25840603766799)) (node (lf 61026049777679) (lf 7822338308443889827870) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 10805493772) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762097385646) (lf 738675003700232204) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691192343) (lf 7895909108658213191704) (lf 8781695121958818873412) (lf 3691192343)) (node (lf 12282290327) (lf 9371729710346070769708) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 1062938033081122842) (lf 5973385241) (lf 5973385241)) (node (lf 138554170359994) (lf 6272586617472006963214) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 990895282853224602) (lf 6715326497336932417564) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 1071967770646528074) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 7231871355800711905300) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128485) (lf 7896134290838605381660) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564270217) (lf 9372081014206750490710) (lf 14564270217) (lf 14564270217)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 909809596020375574) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 319511) (lf 3408241) (lf 7231871359099246788634) (lf 319511)) (node (lf 8560118009301034123400) (lf 7379454321087469649950) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053962173398221003) (lf 725162012505718792) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930605) (lf 8560172030501967134728) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854093) (lf 9297915697060171284496) (lf 7748515307749944885286) (lf 26939175854093)) (node (lf 3288719405) (lf 7527046293573482151976) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 1157554856136638478) (lf 6107603027) (lf 6107603027)) (node (lf 9445818463007429755056) (lf 1062940778772611084) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252200188107210760) (lf 7527046284777389129752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 9371900847131911159852) (lf 1531963) (lf 1531963)) (node (lf 12765570287955624935450) (lf 1157554857613033508) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1056889) (lf 8707610878401625505806) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 9371702679952213475356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 8855419042361449857082) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 765686706262343688) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 1044916485330108436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 8707745992987516633114) (lf 92919001391241)) (node (lf 1053937981860438154) (lf 7895990176750040891422) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323595) (lf 1071945231127920648) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007367613317292) (lf 675618010907656204) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 936845490254913672) (lf 9371729694952907980816) (lf 1062940779444273190) (lf 936845490254913672)) (node (lf 11879653521) (lf 9150404808059149271080) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785941) (lf 1157554856539291668) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 1044950569250865164) (lf 8121147479) (lf 8121147479))) (node (node (lf 1270064576834289691) (lf 9371765728147973521432) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074909) (lf 8855337970971087274030) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 1157555957258895398) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 8560199055398266290190) (lf 3547567) (lf 3547567))) (node (node (lf 160532187643941) (lf 8043564128240474112028) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026937276964864197) (lf 9372081006510169096264) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1941733) (lf 639585921796259848) (lf 1941733) (lf 1941733)) (node (lf 3506497) (lf 8707601875600417259542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 24740957921293) (lf 7600743184681767469072) (lf 1071941381629263898) (lf 24740957921293)) (node (lf 846773498580123812) (lf 7379535385880762466334) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300559) (lf 141298653020172) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 1044916484389896204) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 9298113855443775946768) (lf 8707908131370195288106) (lf 117108525670533)) (node (lf 12685058197) (lf 9150666016837537234984) (lf 12685058197) (lf 12685058197)) (node (lf 14967038163) (lf 1071945232067444758) (lf 14967038163) (lf 14967038163)) (node (lf 17114833115) (lf 5682272792713718054926) (lf 17114833115) (lf 17114833115))) (node (node (lf 15944730714125) (lf 8855392002071987912728) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 9298276001523035996206) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1157555957527330858) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 7453160227091591118868) (lf 3375385) (lf 3375385))) (node (node (lf 1324087980348211239) (lf 9371783744745506291740) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 9372026966613175435342) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 8781325793804024987656) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 8781415873493153955862) (lf 3342667) (lf 3342667)))) (node (node (node (lf 43433863667727) (lf 9371648630159615164432) (lf 909817292601770020) (lf 43433863667727)) (node (lf 97318524477583) (lf 8855364983772758523934) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 1157507577135939598) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 945840589646282764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985504407) (lf 6198817661073102192664) (lf 1071964471373447236) (lf 100615985504407)) (node (lf 3825639465) (lf 7379535393577343860780) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 84670314455066) (lf 14564384981) (lf 14564384981)) (node (lf 1711438235534327868) (lf 8559982882616152113166) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 9371864823832450269238) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 1157554860700041298) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 8781397857995132813332) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678582280) (lf 7896161312436369653788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 9298276037806919712880) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 7748371176069194350600) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 8707908120375079010326) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 11074084997) (lf 3178861) (lf 1071939182606008342) (lf 11074084997)) (node (lf 97318121824393) (lf 9371909845535072895004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 88520216551438) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941739) (lf 7453232278088559411208) (lf 1941739) (lf 1941739))) (node (node (lf 113811198713999) (lf 7526983229984559317008) (lf 1044925281423130660) (lf 113811198713999)) (node (lf 131404458746027) (lf 9371909846634584522782) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448525) (lf 1157516373229092878) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991730552880) (lf 882795691481792524) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117658348617879) (lf 7600770210677578252312) (lf 8707908148962381332554) (lf 117658348617879)) (node (lf 8120639513) (lf 7600977387255553949740) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 765702107411333156) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 6272631653468280750094) (lf 2089087) (lf 2089087))) (node (node (lf 86440483642843358226989070) (lf 9150296715071022415900) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564861) (lf 9371909859828724056118) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 1157555961688080488) (lf 761937) (lf 761937)) (node (lf 3227941) (lf 8707628896098669903892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3539313) (lf 8781397861293667696666) (lf 4899282953)) (node (lf 163830319906859) (lf 7527046288075924013086) (lf 163830319906859) (lf 163830319906859)) (node (lf 1679437) (lf 765700456466169864) (lf 1679437) (lf 1679437)) (node (lf 1639371844329504812) (lf 8560199052099731406856) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907356971112272592904) (lf 7527046280379342618640) (lf 7748542329347709157414) (lf 82209907356971112272592904)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 14631485651) (lf 725164212334313492) (lf 14631485651) (lf 14631485651)) (node (lf 16980418773) (lf 1044928579017981964) (lf 16980418773) (lf 16980418773))) (node (node (lf 7969714099905612644488) (lf 7379481339386699038744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548475) (lf 9150666019036560490540) (lf 1548475) (lf 1548475)) (node (lf 14832853147) (lf 882796797234806822) (lf 14832853147) (lf 14832853147)) (node (lf 2105585) (lf 8560054940210190172174) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 7822194192156302082076) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 74774709633032) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 7231817313704694988822) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900803498022609028) (lf 3539325) (lf 8707773014585280905242) (lf 900803498022609028)) (node (lf 59926403964965) (lf 6862999530218191224862) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 88520618311692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 909805195020582924) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 7822320286348798918672) (lf 8707746001783609655338) (lf 46732801187861)) (node (lf 12483739828) (lf 9371846801737359360040) (lf 12483739828) (lf 12483739828)) (node (lf 119311307415701) (lf 747686058896179222) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 127551268519948) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073885339) (lf 7896107267041817853976) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 8855364992568851546158) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 882798996258062378) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 8707809036785230168078) (lf 3293453) (lf 3293453))) (node (node (lf 99517145063557) (lf 7896026204447548293148) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430101705) (lf 9298122895628379537484) (lf 14430101705) (lf 14430101705)) (node (lf 15369543845) (lf 7748299118475156291592) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 7453232285785140805654) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1207006483456327693) (lf 6198808649475800924176) (lf 8707610890496253411364) (lf 1207006483456327693)) (node (lf 1062952877965025444) (lf 8043618172535514284062) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893197967) (lf 115459526115340) (lf 13893197967) (lf 13893197967)) (node (lf 140203773452495) (lf 882787994900283404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087519273109) (lf 5829873772398985314328) (lf 8560199085085080240196) (lf 954862087519273109)) (node (lf 12148056213) (lf 6715398563727063498796) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 765700457674129434) (lf 1777753) (lf 1777753)) (node (lf 17114685627) (lf 7453160223793056235534) (lf 17114685627) (lf 17114685627))) (node (node (lf 85835946946058649289785356) (lf 9372026936926361485336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341871) (lf 7822320306140008218676) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1157555959272161348) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 6051225691885624573972) (lf 3522841) (lf 3522841))) (node (node (lf 126455515512999) (lf 9371846795140289593372) (lf 126455515512999) (lf 126455515512999)) (node (lf 14027399365) (lf 9298239993616737894484) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803303) (lf 7231817306008113594376) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391829) (lf 8707745990788493377558) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13221798021) (lf 3342701) (lf 7453223280784909303834) (lf 13221798021)) (node (lf 128104984289445) (lf 9371927859933582409756) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416455883) (lf 141300800765985) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 7231889363602151653384) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206245908618) (lf 6346436645261274316816) (lf 7231889380094826070054) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 9371927861033094037534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 1157532865903755278) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 1071946878649925644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 9371657641756916432920) (lf 1062960570653573194) (lf 1253401)) (node (lf 16711622839) (lf 8855355984270085161004) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 909817295487451172) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002892771967038) (lf 8560027918612425900046) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 86441664369572614550765582) (lf 7379454319987958022172) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 9372062982216054931510) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 141303082827884) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 882786898744475668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 7748398207562563272730) (lf 40134926082057)) (node (lf 96218878664843) (lf 9150359766565317345310) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162629) (lf 1157536164036034568) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 8560235080896750436360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97316511015049) (lf 8855211853688846254096) (lf 909818392113397798) (lf 97316511015049)) (node (lf 11879702701) (lf 8855220874082240544808) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 765700457271476244) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 138555109966036) (lf 1044942872669356044) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1269787) (lf 7379517368183718068248) (lf 1269787) (lf 1269787)) (node (lf 1532075) (lf 9372080991117006307372) (lf 1532075) (lf 1532075)) (node (lf 14698569931) (lf 945847192018108454) (lf 14698569931) (lf 14698569931)) (node (lf 3285391) (lf 7453367389375915655182) (lf 3285391) (lf 3285391))) (node (node (lf 1319065) (lf 9297933718055750565916) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 8855401035659521736776) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925349) (lf 6124958618387998687240) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 693636813906198550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403045515) (lf 3539327) (lf 8707809043382299934746) (lf 10403045515)) (node (lf 59927477723149) (lf 7527091324072197799966) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472097464516) (lf 88521021014028) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584177088541343790) (lf 1071934784021839884) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1243039680132513813) (lf 8855355968876922372112) (lf 8560199070791429079082) (lf 1243039680132513813)) (node (lf 1482805) (lf 8855364989270316662824) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 909815645481811990) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259286072) (lf 5682263785514463297550) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073868939) (lf 9371846792941266337816) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058221) (lf 7896161322331974303790) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 945849391041364010) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 1044913186795225102) (lf 3457297) (lf 3457297))) (node (node (lf 1026919682631073957) (lf 7527109337371195686940) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14362984648) (lf 9298239989218691383372) (lf 14362984648) (lf 14362984648)) (node (lf 1958119) (lf 6124994647185017716744) (lf 1958119) (lf 1958119)) (node (lf 3457353) (lf 8781397859094644441110) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2080514063) (lf 7379400270195359711248) (lf 8560054952304818077732) (lf 2080514063)) (node (lf 61026049810471) (lf 9371783745845017919518) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966972559) (lf 129753177489420) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017710) (lf 1062931982679457804) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 7379400274593406222360) (lf 8707809066472044118084) (lf 2080579607)) (node (lf 12416639127) (lf 8855220876281263800364) (lf 12416639127) (lf 12416639127)) (node (lf 5973401625) (lf 1157536165243994138) (lf 5973401625) (lf 5973401625)) (node (lf 139654890078394) (lf 675618017350172686) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 846764701413228692) (lf 6346391615862070296604) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819325087) (lf 9372026952319524274228) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 1157552661139882058) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 8707601874500905631764) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 8855355975473992138780) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 9150666042126304673878) (lf 15638077641) (lf 15638077641)) (node (lf 128108474212521) (lf 8707556831907562078216) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391835) (lf 8560199059796312801302) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 319497) (lf 3309935) (lf 8781388854094412939290) (lf 319497)) (node (lf 8560118009301034123428) (lf 6346436652957855711262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129206375243915) (lf 141296371073032) (lf 129206375243915) (lf 129206375243915)) (node (lf 15772246187) (lf 8707628889501600137224) (lf 15772246187) (lf 15772246187))) (node (node (lf 927837191354310794) (lf 7822176171160722800656) (lf 8707628905994274553894) (lf 927837191354310794)) (node (lf 8781505959783715618958) (lf 9372080983420424912926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 945844441963970574) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107210014896) (lf 909818389160312844) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 48929945329673) (lf 8855193843688383250456) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416524441) (lf 8855364991469339918380) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 1044925284308811812) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105473) (lf 7231871352502177021966) (lf 2105473) (lf 2105473))) (node (node (lf 7010483411371519295630) (lf 8043537106642709839900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 9298077849736501100602) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 675614712372756488) (lf 1826977) (lf 1826977)) (node (lf 3457321) (lf 8707809040083765051412) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 765696606967513114) (lf 92919001325701)) (node (lf 129205167055019) (lf 6862972508620426952734) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 1157552656710696968) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1044909888260341768) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 936836693155233928) (lf 7600842263873569800208) (lf 8707908129171172032550) (lf 936836693155233928)) (node (lf 11879686313) (lf 7379517376979811090472) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530389) (lf 945844442366623764) (lf 119311307530389) (lf 119311307530389)) (node (lf 138553767657652) (lf 1044946171204288524) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 50031738740763) (lf 8855256894083166552088) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 8855256906177794457646) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 1062940782329954342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 8781532962685419290638) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447624741) (lf 7527055294175667142684) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111478853765) (lf 9372026963314640552008) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908965) (lf 7748272096877392019464) (lf 1908965) (lf 1908965)) (node (lf 3408193) (lf 7453223278585886048278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624369291) (lf 6420151563962208682000) (lf 1044919783864991770) (lf 13624369291)) (node (lf 130303739125925) (lf 9150404802561591132190) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 91270269943820) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058063) (lf 765693303332175884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 8043708236831480463376) (lf 8560235099588448108586) (lf 117108257235077)) (node (lf 12416622741) (lf 8855401018067335692328) (lf 12416622741) (lf 12416622741)) (node (lf 65427317907479) (lf 1157552657650221078) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712016057) (lf 7748299121773691174926) (lf 16712016057) (lf 16712016057))) (node (node (lf 981886983818403978) (lf 7896134288639582126104) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091053) (lf 9150666020136072118318) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1062942981353209898) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 6051207677487115059220) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 7748308125674411048968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244363) (lf 7748398205363540017174) (lf 3244363) (lf 3244363)))) (node (node (node (lf 43432789811215) (lf 8043483056850111528976) (lf 8707745998485074772004) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 8855355976573503766558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 17247944716) (lf 7583965263) (lf 7583965263)) (node (lf 9372022478413690945710) (lf 747682203089190924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447000599) (lf 8043483061248158040088) (lf 1044942873609175108) (lf 47832447000599)) (node (lf 855785096552431766) (lf 7379508371979579588652) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901705) (lf 1157554856941944858) (lf 8120901705) (lf 8120901705)) (node (lf 139653681987770) (lf 7231817309306648477710) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 990895282853224596) (lf 6862900449926877265948) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325175) (lf 9371846809433940754486) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 1157555959674814538) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 7748380189865518874644) (lf 3490077) (lf 3490077))) (node (node (lf 31338833158153) (lf 8043708243428550230044) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012041) (lf 9150666044325327929434) (lf 15638012041) (lf 15638012041)) (node (lf 136904835670185) (lf 6272631650169745866760) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 8560235088593331830806) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1122313) (lf 3441009) (lf 7453232287984164061210) (lf 1122313)) (node (lf 8560118009301034107016) (lf 7895963155152276619294) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 981897982156300426) (lf 725164211529007112) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129722466349) (lf 8707745983091911983112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 6420241635954756255760) (lf 8560172046994641551398) (lf 44531361898509)) (node (lf 3288719401) (lf 7822194198753371848744) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846528083) (lf 1071945231530573838) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 974931) (lf 91267384262668) (lf 974931) (lf 974931))) (node (node (lf 84628054252200188107194376) (lf 7895981166252251250712) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064422427) (lf 9298122878036193493036) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 1157555957124677668) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 747675611388231694) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 6420241642551826022428) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 9150566947541339553850) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 882780298318807048) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 1062930883839623188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 8781532969282489057306) (lf 110511187435657)) (node (lf 1053944578930204810) (lf 8043564129339985739806) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793849541) (lf 88519813808136) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 693632409685573644) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 9371765723749927010320) (lf 1071947978699030566) (lf 1220629)) (node (lf 16174686377) (lf 9371765736944066543656) (lf 16174686377) (lf 16174686377)) (node (lf 14295916741) (lf 1071945231933227028) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 1062964968028782604) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421711769739) (lf 7379535382582227583000) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107765) (lf 9150485876150976970798) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 91267384262689) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 8707773007988211138574) (lf 3383707) (lf 3383707))) (node (node (lf 160532187676709) (lf 8855220867485170778140) (lf 160532187676709) (lf 160532187676709)) (node (lf 954875284611965060) (lf 8855365009061525962828) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676933) (lf 6051198663690790535176) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 8781388851895389683734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143965709) (lf 7895891089861657165840) (lf 6272640672762163413028) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 7527109338470707314718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 107762944606220) (lf 16040730831) (lf 16040730831)) (node (lf 132507191861423) (lf 1062930883167813644) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136348821) (lf 9298122862643030704144) (lf 1044928579958013994) (lf 117110136348821)) (node (lf 1548469) (lf 9298239969427482083368) (lf 1548469) (lf 1548469)) (node (lf 122609976631447) (lf 738678859909857306) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980467931) (lf 6051207674188580175886) (lf 16980467931) (lf 16980467931))) (node (node (lf 33537051025429) (lf 8855401009271242670104) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 9372062977818008420398) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 141298653642794) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 7748308132271480815636) (lf 3408153) (lf 3408153))) (node (node (lf 100617059377319) (lf 7527172387765978988572) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593321028) (lf 9298276019115222040654) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098120) (lf 675614718815289352) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490125) (lf 765694407944257558) (lf 3490125) (lf 3490125)))) (node (node (node (lf 87420906365067) (lf 6198817656675055681552) (lf 8560235096289913225252) (lf 87420906365067)) (node (lf 131403519221927) (lf 7896161313535881281566) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 725164211931660302) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946225) (lf 1044919782924828684) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171548823) (lf 6420178589958019465240) (lf 8560235117180634153034) (lf 118208171548823)) (node (lf 3825639449) (lf 7527109346167288709164) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 84671053348890) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025498287898684) (lf 8707556835206096961550) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 516153) (lf 7896161326730020814902) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 1157555960211685458) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 747678909923115028) (lf 3473695) (lf 3473695))) (node (node (lf 89464347826477860678565896) (lf 8043735265026314502172) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 9372063014101892137072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 8781388844198808289288) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 8781695096670051434518) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p31070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d4645513b8b4e1674001800908a144ce1cf8395001e099a895c5a707420e7c05c4c779b1e1e9e1248c768e5f1c9c392872e8e671ccc3d34d878e661f2a328c6510b9e194430687230e421bbc19781d70e4e34c61cf838f0cda19bc238828e99e31034670cae704553306270810c959f002c00147d78012000a3d0c7270e4a176c2ee8b8a8e5f176c2ee8bee8e5720a43eb46518e461c8432886ed0ca21c8c390872b0e5e1bbc18e832f159e35742de8d8d0b6e17146c38d1f227607c4123872d8f4206ec396878699731ccc3c64acf959e16f46a881d71a620e3c1cf82910e4e0e6c6be85b70b8a35ec10b8d150cf607c45574acf8b3a165429b85b70b7a171434f8395073e097c0eb838f0522363c3938721159e34646aa824704de2bd45598aef0c822ba42078aea959f0e6c1cf81d7042e19ec56781f11a412b3e39387230e422abc56f8ae11546191c3108acf081e2b22397c72f0ca216ca3aac5c30b651cbe39586510e461c842d686ef063a0cbc3978d7f1aa2447c3ce87290eaa33c439287230d5e1ac417284a9059e32e4067815d18d11cbe32887230e421bbc197831d0b5a16742ca872b0a6e144439387250b460e7c1ca86af0d622d6417282cf09a20e94899825d0c6a1cbc6288ce9225633dc670824922aa0892397c72f065e1e8e34f8d5e8e5f0c7488f87a30e5e1dac09d869f1982057463b51339aba347c899913b048e45560df91538f061e728a8c8370ea9453e0ae813aa29b038400147e3902a1f8a8a1c26f044d44ce39387231b1a359c2208632a25f07c40de472b8ca21c8c390852f0dde0cbc395511d82ba033a59bc4bf0d5d1e0e41b87828e8320dc3a04a998e4a1c8c26186ae8e570c7428887270e461cac2d68a991aba35dc59b86331b1a447411487a50e621f6c8a1840aa23b09246394b379aee16b43938723084e102c3ed87310f4a08a412186351b1a2d6489d4a998e5616b418e85110e4e1c8c54c86330c6a090c2138511063a44bc3968787223a1444213911f0f4a1cc43ed840b048616b439287230b961ac45ac82cf1a222cdc0dc511d863a44bc39687870b5a172c5ac8d09223a06ea897c7a10fae447c2058d4c953316b454c8b598e4a1c8c17186b0953316b454c8d4d229a3562579cadd08192a662d681d7071e0e7c148826f225e447c3d287310fb609bc1ca839f04be075c1c7829108162acc2e58d1d153207c46c14ab38e4e1c8c5ac8af28e570c742d9872b0b6e2aca686c42908162ce68a383aa95cf1e9456ec7f30fb52ace2de81d7071e0e7c14885111566171488e911f0f4a1cc43ed8b3715ce170c56e4b379a2207c46b74ae784de102c2068429166d2b7668681f11ac52ad6214840a956716f42e28a9983ae0e3c1cf82910e4e1c8c390839b072a097c10b8add04de447c5578ab3156a2a643d286410c3a1cc46b987db08192b761cd839f03ae085c1ca825f0e4e35646848d550cf62a8c3e1c24d18b91e4639387250e422b9456e864315611cae2d985bd1aee0c742888d8d1aba1cac20584290b86359a395c7db0e621e942e2913a8ca31c8c39086070c26185457386f1226616742ca85370a22075c1c7839f052216c42d787270e4a19446ac8d8d04de2cdc20687d30faa1ca439587c30f22204c32682cd05d2077400b801d03da30ec66d85fb09c2360c25183d30bb612a41f683ad1ac92cde0eb87270e420e6c1c7845307aa363c2708cdb05ee0bac59b864116711946899859d0b2a14dc28885af0ca2453639287230d5e12a425f8d49229710a48a4c40b075e451e3e99145906e1f0a328d1330b3a165429b851103ae0e3c1cf82910b5e1c9439186512286102c3e987290f861abc25484bf075e359a8a1c42d18e519462ce85950a6e144432882cca283128435751398762111a89ac5a70b4616541d0839b09c2128c1e983d5021604342398089000600e406b812c8ca309bc89a872b10261e442d885af03ae1c9c392839b071e0ba40ee81ed0bf60bdc32882270f4a1cc43ed840d08a62d5627083d48ca316c4392872309c20f5422986510c9a19ec30e8d8b16aa1b045ae51358f3e1f54113840b16b31c9c391861f0c422d62899c59d0b2a14dc0eb838f073e0a442d78d4d1aee09bc897cd731a9a1c9c39287230b4e16741cf83950d5e1ac425f844705c6344412f824715d22bce579861b15dd2b9e30a86130c0e16bc3928723063a2b9c6a68d771ae6447c3ce87290f061ac416782e322663442573c5af063a1c9489791350e461ac417182e515ce1cb43a187a1227244ec6848cb118ba44fe126842d227b0574035513ba23e08a41238d1ea273356488f8d8c95cf0e541cf825f03ae0e3c14891391ab236346c78d1d04de2b9c1228c70a2731e1c2d787230e4a1ac416786af2272357c8998d20a2731f1c3c384a90d3e44e48998d51097e44dc6a451398952345425f8d0d226f10a41d74ae78e4a1c845788af50d862b9a89ac7250e4633dc674912b04561e7439487830d620b3c1718ce12267091c0df51318e4a1c8c358512f8b5e1c8c392912d858a1ac2895ccfb04de33a2894c8290f41449e67d8d770a3635fa892c4e1094d2fe630f862117f1448e41c8790a2431c9c39082850cdd447e137822aa23b35540f88d08a237134c24f4d319afe09bc698511989020aac2ed8686a22f0e7c1cd81df042d) (ReplayFast.packedGroup 6 0x7c3928b8f0e2e168c2ce83a107360e541d283b1170213cc2a091fd0baa1b4c41587350fce12c405f91f1825a24f406191f0a3fb1c8c3908b9107621c941d98727171a47d400f861d15f60e7c1cd9203043d47d60db87210e4a2e3c3938b8d0e462e442d385a3073e0e6c8fa85d50bb22afc8fe8c3b07fe087c30e861b0b8e2bec5be81c107621ae28fec7210e4e2e343928b8f23ea176455f8041007622fc8fe8b7d241b1c843938b8d0e462e4430d81b70b3a0e841cf839518e2017c03089cb15f605d48f58262a3fb1c843938b8d0e4a2e3c8fa85d9157e010445f803b036e169c2ce83a1072a114422683b1076647f49068afb00ba272c907c17500ae000a906c7210e4e2e343928b8f0bb22afc0db8723073e0e54133920383821ae28fec7230e422e4439281b70e4e2e341cf839518e2187435c920915f547d60db87210e4e2e343918b910b4e1674901861b16fa482c8fe91f508a1482e3908727171a1c8c5c8861d15f606dc3928b8f073e0e541828301157e2d8c904c1c104cd47f6392872323fa30dc903c5b70d5d47f63908725171e2e04279872317221c5c36988310e721e5c3938b8d2406186c5be861d15f606dc2d3859d073e0e548fe845104ce0ecc0d981ff0d72070455f5203836e30ec1fb8d82a3ff11445be51fd85560ab455f8041117d47d60db87210e4e2e343918b9107622df430d8c3b07fa360a0dbc5bd0c0e1c843928b8f0e4e1c8c2d1859d0c6606dc8fa84f309ee13ec5c08b77127a0ec426880d90d6147d68fa86190e421c945c78727171a1c8c5c887170b4e0e841cf91fd1396151c1a291fb0e020e0c1828307107a2afc49e8735103a1a24240848516ee22fc02180bca3fb47f405f872723ea18643908725171e2e3438b91ff0da620ac41688330e6a1cdc39d883d103e1d94901893d034e047c00f9201117e481615684850d11480e391872117221c5c06980d117022d8c2a0833f0e0147fe1838301127a03445b151fd8e4216741d0839523e247d430c87210e4a2e3c3938b8d0e462e4438b85a307420e6c2a383450e0247ec41e8383060a0c1c39a8abf127a20740968689008612045bb51fb868a151c36987010b0f20ac1d4c83f107906de393872323ea18643908725171e2e345c887170b3a0e841ca81b7157e0c1415583a9017e47ec369882b105a1cd439b883d103e1a242c38701068a47c28fdc3a9017e1c843928b8f0b460e841cd84ed09f62e1c49e84e102510ea63908725171e06dc55f830509361c8c8fa8b910e2e47ec1d491fd23fe1b4a900c5a707420e7c05e51ff8e421c945c7860709da13dc5c38b77079616ca8fec7210e4e2e341558725171e0c148fa86190e2e169c1d0839f105a20c439b8739103e1e5c34481ff090a007c05e88bea3f713cc2a086d3095e1f7c41543a9836e1c9c39186070c6618d412191f50e422e041d484c3197547e63c683ae87531c845c08725084e1c8c393860307ae0ec41d48cb3859e1ac21d4c3a9153232ca1d4c3a90f1b1f2c65c81be836f1c9c39186070c66109c31a824323ea1c940f686af0d6216cc25484bf059e07042e58d191ac61e340db51f78f16361e3f987c88f1b1e346c383aea3eb181c3908725171e1c9c5c687230baa176455f85bd23de18d28f9c82f10811d9e39e8766a3e305dc4e551ef8e4a1c8c1cf839b0b661ac42e981c1042d47b626786ae8ceb356463882451a3919ce33a85b10ce547ae02a8002a3d30cc416651e79ab236341378d38a3cb17145ac51e3809e05628f0cd7d0d3e363a8efc33102a147762e783d4a3b71c8c39086ed0a6619428ecc04f0005475e2de91d58e4e1c8c3058632a3a71c842be85aa82930dbc0a4819ca3a30adc0e08214a39f1c74276855d0b1947361c785950339472e0a18002a3930c2c18882c886270c4c16451c78e3214e48e2c58d0e1a21243fa51c3835a05d28e0c4a30a6d46fe2e381d2a37b0abc131469d8e4e125434e4c6198be31841d151bb8762154422445ed8bda17bc2d951b98e4e1a728dbc7b7070946d61b68373059946ce33d864ca35b1c348d68384a363070410f51af8e7a20028c5c7371059059e8c581668ffb06b42ac81748fbf20fc3f347a98e761ff42c64439835a15540ba42518a8a188412884390f521ffc3ef51ad8f6a21264258848a357103c29b51a98b320ffa8d3c5b9078546962e985b2a347181c31d51a186560bc4166519f8b8a0752629cc5518a60e8a8cec2b7069e070412e519b86920b2a8ccc1af0256168c1d1519782da0b4c3b99195905e1eb28c9c6150b6546462da85b2a31f0d3c15b83a2824b06bc092518d8a0a123c1d883fea3171ddc1c2873b0f7932b66558cad074523f60d581af11f946266918d250745461e3069178a30b12fc2525183865e45fa8c0c31d22ff0b941654cb185c2038a657ccaf19620e8a8bec40915ce08a28bdc2e3059104ae0d7812a832f06ac1b78196a2f3173c2d9517786120bda8bac5c70b6545ce30b8424a2e3130c252516f8c2a45ba3d7c84b0f5d45be1978240a2db18342d9516b907e1dc28b4c71f0d0e0e1441088230f75459e41f881ca2cb17142d9516390361f8642587e0906f1e74403c837100d4586573840a8e53089c3ce8729100e18a28afc729100e188a8aec2e703a9456e18e82cca2b31c9c391872117c2190c5ed515784de)) (q (ReplayFast.packedGroup 6 0x1ee41c252178b7217e290ac5d50da5484e8f28214a423069c08f80ad241f1d84417874ca41b169c2ce8a97153216f4904c5c3088d1fae39d87eaa40f09c469e52018c321c02640c7270e42169c2ce83a1073e0e54224841500a6015c2088bfb017205d48e68bdd11c228445498077026632028ffc7170b4e167441e87010c3211428fec8330ecb1ffc3b251f780a6000a5c8c5db172147d639387210ba20a3433751f3820204aa890c34502d92f46392912081a71c9c39080d30bae2f42069c7270e42034c5db51b1873e0e6c8d84bab8bb22eaa8f5c7270e46475e2de8634a3ab1dec3fa51978b3a0e841ca920f01c91d3e3b0882f0ff11ce639c874ea2431c8c2de86ae8ef7212c3bd4c41a3e61fa261bc00d07892a5e54b87230e4a309617286b297db047c410816c97d7080c5c74a97898600ec8f282e5152e1ae456691e0965f04840854acd8e4e1c8c3908acd165e30023e4c7250e460b943584731a40612a41d687c90e621e2c65981bc97af0b9454b4bd5a3ee0eb25e8c5dd15c12b1e6b484291af1034e2ec8ac681a31c9439180d301a21aca5c8c02d186d2cbe30f8b2e96d7171435849cb8e4e1c8c1cf8395139618e2566c7270e42186c3108b2a93e7234c1d54955875e234e8fb81bc8ea71c9c39285cd041a17ea01dc03b23ca2ddc390872317ae1c9c5e8859d07420e7c1ca8267162a187433a875311a618045c889f28ea747945bb87270e422f443918bd7072a0e7c1338b150c3a19d401d85a7074202e40a0c051000500ee01d91e516ee1c843918bd70e4e2f44392859d07420e7c1ca814104ce2c5430e8c71187600140bb89f300ba234c019803501191cf639e87528283007c1cd839f23ca1c844aa8acd042a00045bb872317ae1c9c5e885a70b3a0e841ca8267017a2c54469861d0cea31c402e809b13e632740ba8283047205040474955803e47945bb87210e462f5c3938bd10b4e168c1d0839f07360e5413380bd162a234c30e80291a3a31c44aa81b500ba04b45b580db13e500ee8f28b77073e0e54133803a975700a461b403ba3ca2ddc390872517aa1c8c5eb872717a216741d0839f07360e5458a861d1b06175c2ec8bab159a087c020803b11a618044f98675172347ac0ba4b8f8b8a074a5c6c1a5232d2e2630891209703169c1d0839f008202f25bec5bb0e4e1c942e682050bf52dde3938723073e0e5431c85bd23aa2d8e8f2825c95f70eac55fd1f703752a5e39287230b7a1ac2410c771107e1d7a31ec739104118e631e85af0c71272e8eb825c90630e7c1ca88310392099a418c5a707420e7c1ca80030d72070402480b900a2098a35cc39f0c070e5413346018c3a0174638408d8c0616b43004085836e03c405f82f90e4e1c9439187210e2e16741d08395010a2a5c5498a950bae47ec0bb898a810b03b40db83d7021e1c9c392859507420e7c1cd838f03361ae416486ad23ca0b34196808518820bac61285d30bf2087c0f440858b2a03b41c783a1033e1c9c392839f07360e5412e88310bf20f44046808503d6085c02648318e4e1c8c2d885d30c6a363c1758d388f9f208c3e746b9836e03b417c86b90e4e1c9439187210e2e030c5f48bed17d6175c8fd46b98d720e3c2ca83a103361c9c39287230e421abc16685bd0282360c50885d7142520b60078009043d1e6e1cf839b0903085c10e83a7800e000a0e5c7270e4a072c0e0860285cf1cf43cd41b7874e1c843938b8d0e4a2e3c1738b770bae13dc24081b70e462e4438b85a30b3a0e841cd8395106216dc3588abf15f60a9c30e83430d12207440f87350e6e20f441687010da6151c29e8545060e272c5c48b7d127a037c0b9812d028a44ea55fc8310b6e1c94391872705ce1ac430181b7073e0e5490448318e421c9c5c68725171e0b9c5bb85d7036e1c8c5c885a70b3a360c30d8b7d08a20e9c26787210e4e2e343928b8f05ce2ddc2eb8cbb0e462e440db8d830c362df430e8afb0b4e168c2ce83a1073e0e6c1ca826704c611340bb8059139620c449e913b025920c60d987210e4e2e343928b8f05ce2ddc2eb84f70e2e0c1c06086d316c620c40e08739157e1e5c155802f03fd0e9e3908727171a1c945c782e716ee175c0db872317220e9c5c0913315f61ae430e8d829703170c1e143a78e422e042ce85a7036e1c843918b910e4e2e341738b7723fe186c1d38d6485cf1c9439185a70b4647d400f82e723e2481c1ff51f18e4a1c8c2e186ae917f19146c642e7a3e20edc39082e716fa47d400f85a707420e7c05e920d117d47c63908727171a1c8c5c882e716fa186c8fa801f036e169c1d0839f23e202f463888bf00be483406e89caa3e347d400f85a30e421c9c5c6872317220b9c5be861b036e16741d0839b197a04b4268893d0222336c270810a85cf47d400f87270e4a169c2d182e723e20ec41ff85cb0b6e17ea8f8c7210e4e2e343928b8f05ce2afc2ec830523ea007c0db872317221c5c2d385a30b3a0e841cd8b8109e61504369882b0e6a1f9c90088bf005224f409680bf09620e9422846b98b6e480a173d1f5003e06dc39087250e46169c2d1859d07420e7c1cd839523fa48442ea83ff043e0ec41d98b810d720b9c8f88cbca42347f40db85a70b3a360c2f7920324170ec422852038e4a1c8c35751fd836e169c2ce84510e421c8c5c8920b23ea) (ReplayFast.packedGroup 6 0x4bc20087230e421c9c60083450a8e1c5c28e87ed0e7e20ec37e42518252259a01fc7230e4200fc30986ec807f00f407687230e421c9c60083450a8e06942d183a1073600fc1288967025202fc0b487770e76211402142518e421c9c392803f0e4608bc5f480c3184a32a201fc7210e4e0e3c2ca803d01da0e840cd8a9302fe09445f482fb12ce030c01f42fb8e4e1c841288be9071e165401e80ed0742066c549817f0b460e6c09480bf007d09463908727007a03b41d085a3073608bc4b381290e421c9c117896701ae000c20a8a96845f1c84393838f0b2a00f407683a103362a4c2d180f317e6062625084e4807f1c8c390872718020d142a381a50e4a2ffc38b85a707420e7c27986fd107a210442287350e6e1cec3af87f70fd21ddc2c684b1224210c401d840f17ba11e423a88e1176e02f45c0803f003e2b844b38305023d061e16286b281430e541cf825d0e4e1c8c01d8639159a19d2021c3450a8e1c5c37e403d8e461c843938c01068a151c38b803d0e6a20f4900818723ca00f439a87710e4e1c842d3859d073e0e6c1ca838f04ce11442268b2b031208bc629824718ba016489d804301422fa41d88bb6845f06243908727072a0e7c8f28267165616742d38187089a0e8402e8249049a238468480bd00b244ea0c4c7210e4e00f439a883d0e4630041a285470e2e1c020c3d1e50e4e1c841cf839500762ddc1338b2b159a05b60318c7082970164001412b8c32169c2ce839f072a015402b826301fb1134053cacd0075028e18082d280871c8439385a7073e0e8405e88e1107a1f9c3b8872318020d142a381a50e4a2ffc38b859d09e61c0430c8043224212c402f83a508a200ea021c7270e42168c1d0839b017e030c02140a18e421c9c2d3839f074202f4470872318020d142a381a50b460e6c0b68c17017e00ac021c12d12cd00f639187210e4e30041a281a50e4a2ffc38b85a70b460e841cf875f105602845b7803d12ce13ec183811d0236007c06180bd17d22384014802b15c22edc02181b303822cac02e80a3242a0ffa051c2a5074a0ec401d847f04a1010e38b839f0736485410f403d8e421c9c0508b6f0b460e841cd803d05ca04a201ec82b0e421c943938bff0e2e169c1d0839f014e2fcc276804311c202f490f8121007a00fc570808d060a31b465d86d102ba0622021c7210e4a1c9c5ff80a717e613b40508b6f10561fdc3be87231802151c0d287170256052c1bf830505f62b840db804301fa048454985670b1a063c051809f182d052e41587210e4e02845b7872517fe029c5f984ed02561edc3918c01068a069438b83850d9e1b140db80fd15260d741628ba480870e841cd85a3025a007c39087250e4e2ffc27687f70e961c8c6008547034a1c5c0218037176e120c2c691cf0156159c5fd806d152647340a5800282571c9c39085a307420e6c1c182a9054a0a845708b2b16b64674117812b025a00dc001412b8e421c943938bff0e2e048409586d2814f1c8439380a116de20ac3db872318020d140d2872517fe1c5c2d383a1073e03fc0808a93036e0bec1b08385014e048406c80bd17d2238427982a9054a1b4c5708b2b025717548d840a78e421c9c0508b6f0efa06943928bff0b4e168c1d0839f073604b4053812b11c200f405c921f011a01b465d8c6d02ba061a095c7270e420aa415282a115c22cac5ad8037233a08bc00140a78e4e1c8401f804311c20aa457040a18f6e1df43af87230e421c9c6008345034a1c945ff87170b4e0e841cf83011046259c053858109da13cc27b8bf317d22edc1c080ff02022a4c0db8361070a063c03680b911c204ac05043818b460e841cd812901ae2a5c2678c81000504ae39387210b460e6c1c082a9013a2b840c78043152603fc09540a18e421c9c3928bff014e13dc5db84ed17e616043af882312ce0c043db877d0e4630041a281a50e2e313407f8101152606dc1b08385031e0aa40508ae10086305a053c7210e4e1c945ff875f1046259c18082cf10561d2c0d287170b460e841cd86d30d7202fc063812d17d2007c3e68003171a487c4708beb014e02b25f5c7270e4211fc241803b176e0ec464040a7803e1c9c390839f072a0e3c15482a505422b845958b5b008608bc5db825d09062fac053806d051d487e01e803f01a52e361d0839b0e421c9c3928bff0ebe208c4b385a30d7202fc09483010e46300438b882b0d9e1edc3be8345034a169c1cf815d03122fcc07f8101152606dc1b08187070a01b404e8b8c83131fdc3be87230e421c9c6008547034a1c945ff87170b4e0e841cf86c5036e03f454985670b1a0624036809f171b02e447046b98e421c943938bff06021c5c41586d30ebe208c4b382cf0b460e841cd8b8d243e04b435c87cd807200dc06946b98e461c9435983a10736168c096801f0f9a1c843938bff00061ae41d285c324420ec45db80d3007a23841f0c48307c14886390872700760f0402f803f11c11ae68988c810b8a16f401d86b9159a32f290fc7230e4a0b3c2d3859d0d662a5c5ebc4cf17ae11425c6c5d50e421c943938bff06021c8c60083450a8e0e7c1cd8c49189a2e3409081b3182e087c0fd8ae090470c040d284fb0182046a3cbc8230f2d2fb60d38beca43b0d148ff521b8e4a1c8c59b5219905e1d8205dc5a707420e7c04380ba8f73))) (q (q (ReplayFast.packedGroup 6 0xd143808169108a135e3ff877688fb069c39287230e42207440f87350e6e1d8408d858509f6300c90e8a12886300f439187210e2e218c47d896b090a0ab42a383450d12459c8ff437f886245cc298837f0b4e168c1ea83cf0b960ffa218c59507420e3c233840f033e054a11ac0a70146479411a42a787da012a128c6170b6508d61ca859d074205dc2c0839f04a2099c31691a5073e0e6c1c7832d0b66054416682410b9e0bdc0c88296814f00f42d3859d0ca20a9c05381cb046a184c303844c846b169c2ce91eb0b66170c22841cb8e4e1c8c2d685b10ba6172c2e7863508f9029e11a82a70ca200f40e586070862174c2e580a71a6910c62c085b2814f175401e82350ca20a9c0e586070e4a1c8c2c086af0d62029c2ce8395074205d40518721073e0e6c1c785d323de31648a68cad02ba135a0e5c7250e46160435786b10b4e16741cf839508a2098c13383b10862072c2e985cf08fb34f469a867b1a710a9e54b82a723ca0942153c03d007611f42ce8395074205d439387250e461c8438b8639159a13b46388a13142a26c406e85450df60a9c43e883d0e6a207434485d90bae26745c089e6814f169c2ce865119ca174c36285b30b8616f42c08451014d1b162d3859d073e0e5430a86130c0e113413180a7814e33da218c581046616ca20bc417141e277409b898a882f10c45378133174508d620b82348d730ee40014581873e0e542e285bd04cd105e39187210c2a1bba11ac2350b3a0e541d0817501461c9439187210b4e16541cf91e504ba1bbc2d785b10c26181c3578537089a128407e83d3000600d405e44118b4e167420991eb08a20eec90d42358e461c8437840d18e4a1c8c2d3859d08ce107c21285af0b6218241e8920b0d5d028e1cf839501a201445b180a2814b1c8c39086070ddd028e068859d072a0e840518175014a16c4303805100a6169c2ce83a1073e113401d80fd159a02f40418d7318e20f4421583ed1ac902960298051014a16741ca83a102ea1c842d391eb089a00ec07e8acd09da020c04089c1007a1c841178d8d0c8a27ea068c59d072a0e8405181750e4e1c8c2d3839f071e02e4068823500b203f420a8411082e08bc14a86b923ae160235cc59d072a0e840ba803d0e461c8435c8a150c3a26c235cc3a1239a169c1cf80b9007a1c8c39086b90c3a23945b08be100ba01e462246b9807a1c8458c8af514622c94322813319f516061cf838f052a169c1d080b90e4235646388c9d1b1a09c445e89c100ba2bd207ec7270e4600ec31c8acd01f908d62d3839f074202e42ce839502ea1c8402d8235089a00ec54b8acd09da31c406e887c89db33dc638815d197908d639387230b7a182c31a40d18146169c1cf859d072a1c8c390859501a2016411a823123ca099c12885bd0892486c29b86f289af284c2ec899c89ab0fb40244431826a04c45474251873e0e544e58266845f1c9c39081e18b9e19b2095c15d1959028e2d3859d07420e7c1ca812b00ae013c02a80b9014a05dc051803b16ee03f6390839f072a31c413180df81ba21f403188b081bb017c03089b08147167402b80550b4e013c3938723089a16f405191bb01ba034431a40dd8b4e16542d8860508e60f42068c39f072a2d8a051c59d0b4e028a052c5a70b3a2a5c2268449099e2f4201fc3ed008d00f601f87210e4e00f450883950b3a0e840bb87230e4a169c0528bd70d6502963908727007a28441ca859d074205dc02180d1007e169c06f919701472f4422640438e4a1c8c06d80dd0d6500fe3908727074216741ca803d14222a5c0bb403d8e421c9c2d383a1073e0e6c1ca838f007a03b402180bd233223844b3803f0076017c60b8111152e3122042c639159a31c201fc5a7007e1674224844d0b7e186439087250e4e2ffc1cf838f072a0e6c01e80ed008646644b3830709f60e8405e88e10e4630041a28547034a1c5c2d1859524361c0441e87350fee20ac36784e517e6135426b8c69186602942c64043807e00f407687230e421c9c60083450a8e1c945ff87170b4e168c2ce859507360e3c00f825117d208bc051896709f60c1c07e8043007646ec2268449176e186425f808523f6034c27282f703c20f4a021c1a50e461c843938c010a8e0d1400f825117d208bc021816b073e0e540318b2b086211fe8f282668863109c5bb40438eee1cec42287210e4e1c8c0218c00870733bc2168c5081fb06941c140a3845e00fc01e80ed0e461c843938c01068a151c0d2872517fe1c5c2d385a30b3a0e841cf839b072a04a406c80bf16de05a43b987770e6e1cec3d6884501461c040d9861904ce03f2117c03f007a03b439387210b4616742ca83a107360e3c097819b152604cc5fd8537045e259c906812884a300fc01e80ed0e461c843938c01068a151c3928bff0e2e168c2ce859507420e6c1c784f3086204bc0cd8a9302662fec29b849b0dfa210439b87e9095e02fc061825088631c84392872717fe13cc3918c01007e00f407683450a8e06942d385a30b3a0e841cd843112ce04a405f81690ee61cdc3f484b1074a112454b443189e6069418380c30707047c41081688703001400142fb801e134201fc7210e4e00fc17d853517f50dfe2d1859509c90bee01e80ed0e421c9c2ca83a1071e0bec2af856317ba2a4c233819e8603097431a42fb807e) (ReplayFast.packedGroup 6 0x177459e47a196a62ab42ec8b50806300c405e47738e4e1c943b987a116e617645ba47738e4e1c9455d8abd0bae2ada300c7250e42034c57241758322025a0a7c839102505262eb8ad881fb360406b8d68814b2ff456f85dd176902862d885ad0e4e1c8c39083a10b4e16742ca839f072a0e3c41e8773014201b42e782950dde1bb40a78149014a106c20a80b902ea18cc13180fd0c021c8c2d887210dda029429788238b9e1fb66bf87e78d3e364a052c14f0ca202942e98d2c8c0309c43ed87e7168e2d2c45b860113711f9e32088bb00ee29023edcaef0c822baa3dbc7210dd902960a780a483971c8458c85a7080216742268727160e2c5c575864311910296050806d107a100402d40a1814202940e5804f00a6174c3288d2c8f5b35e434f80d71ad5072e05080a50b621c8c39087ad19250296229883d0ee600042d885ad0e4e1c8c2d3859d0802037c02785d30792029431a844d078219446948c591a72072c2158249161d029641e87730b6216b43938723073e0e5412182630c66109c20487db0fe61e94114831d0149191e21682491171037e2d385950b9e11ca050c83d0ee616c42d687270e4a1c8c05080df009e014c632887d0c6a35cc12485cf1aee194469685cd1ade35e433d847d807a1aec59340df814220f43b985b10b5a1c9c39187210742169c2ce839f072a0e3c3b882951942324c02b80b9188a05d423e8635193a092406f86ed082a03f43f68b0e81bf1c9c39080df1566191c3218b1688fb0e5441e85b10b5a1c9c3918721073e098c4118632814320f43b985b10b5a1c9c39187210b4e1674200887d0c6a1f9c027844d117a194437786ed063a1444050803b08161f6c3f987a5045208ac0b686470c862efa0b6cc7304923632050c59d072a0e840ba883d073e0e3c3db85ad0b621c9c39186351192100441e8773117e02840b68cf1156619046388063137d05b639386470c8645644fc862102d902862d685b10e4e1c8c31a85a70b3a113441e800107420e7c23e8acd014202f469c820303a122fe39382290f4a1fcc3ed840d117e19043238aee919331cc2168d8c917f1c8401e8acd117e2bd245ec04f0b5a16c439387230c6a20f43b987210ba219cc13486510dde1bb462c8d39063a1444216916104551f9e43e883d0ee60e7c1c785cf052a32842d685b10e4e1c8c31a8c9d0802169c2ce87e7089a31141378249085a2ba243ec83d073e0e5443e825c9173458411448b18c8e191401e487d8b5a2d62431c8b5119201f4443483d8e4216c4391882b865e1bba3f3c5d3190d1f363bb888900fa22e23bbc07700f228fa3b9c5b10b5a1c9c39187770f9a356431984410ee6016c0a7c5b10e461c84377814f0dd91dce3f387728f9b173c3e6482197962f2430e8b0c8f9b0e7c3bb80010b621c8c390838f1aba1f3402982951042208e20a86ec904316b4393839f07360e541c785cb0ba610c46aa91891852087433d915703e62aba40fc3c907811f366ae839f072a18641318c5d0b5a169c2ce8d4d089a10b41e087cd0792207601d87270e461fb45df47cd8f9a07fc6aa47ed8c822c1c30e8bc08eef172c6aa8d490b6216b439387230b4e16741cf839b072a0e3c62e87771a9a112421586331ab2173c2e98d5d23120a4433d8b4122ae1f9e02786508f9b1c9c2d687230b6218cc6ac803b073e0e3c6ae867b0c8e2d043dbc5d305211dde02b87768f5b106c37647778ca21dce2e98d248ee31c9c390839f071e19cc33685d1051d1d863938b570e462d741cf83950c3218741338af08ebf06940618303023d1d4635385b28e9f19342048add102d1d2e2b987148e7f0bcc166836f02091cee247854b0b551a1e38f86868e6f125c05c4177835a05da39ac22d23791c0615c82628dff0e8c16a825c8de70d1437f46c58afe0df438a454582020c342a246b98b7e0f02344c5d30b9e0a5a316c58d23aa063a2c0c30709f616343a7811a8a8b140c094447d8b4e16741cf839504c6113407e437f877e0f0c2df844c846b0a0c12041ff8e4e1c942e583eb242d035655f83ac81a30c140ff40a98ffe1d42053c2ad090a02a2051c5c522b90216392872301aa021454b82350b8647b2042c0d5014e028c39387230e42169c2ce83a1073e0e540bb80d108fa00ec31c808501be02e405e819100061c8406f800900620dfc06ec4e1020d02163938723010a00ea068c59d01aa0e541d0817701a20374051847d846a170c39287230d721aba06ec3a10736168c09483950b3a05dc39387230e42169c1cf803b0c722b3465e8cdb18e203741bf85c3086202f461d811110c510c600483ed07810dfe5668d7d197a1c842d1859d09a235942558a0100c62c72068c0d5014e028c39387230b2a0e841c780d7046a00ec31c8acd18e235942158d730a62054c068819e846b169c2ce844908a218248f540d78b86486a06ac395073e2d8c053812f01461c9439187210e2e169c2d1859d07420e7c1ca8235017e2a5c001800b008600140068267017a112430c837f01da035406b83ff0baa10c40d3847d180613b4509447d834e0c1c27d811b23fa1b4a06bc03d0e4a1c8423e843112d2175c4a740d58e4a1c8c06b80d50d6511f601e87250e461c8438b81a70a8a13b460188e508fa2ef22a2c03d0e4a1c8438b8a1313ce21f423ec3070bae11f490244ed8a8e)) (q (ReplayFast.packedGroup 6 0xf4c24483d3094e0fcc5b74b81894a128c26c8b6e96ef117c5924b758dea1bbc1bb874a96e70fbc1f98b6f094e129426e84bb0b5512f625e84a490570f5c4154b6f8a4214ac2d54b638b860f025b0d09d04da3cc25adc4bf09452d66306875496a71be43124b518cf6178a5a6c20903cd2d2e3a487ca968f2ce42044b3f8e66089a595c00907da0f0a592c3e707a12c762e583eb07a12c1e0f781ba95e309c41134aeb8012469a572c5cb15c91e063c083848f631e043d84ae587d60f4a570d153044d2b662dc85b295af0484002804a959b451c2044ac58a22102a55ec20303992aee19382ca956f171c40a4ab18e662abe18e8228955b0ea437e4aa78402079a54bc375033d2a4e04d8068942b091c5074a1385ca20a2508c48b142120ae41583d094230afc8dc4a0f83f606ea500c22913f706fc401c31d100527e63a387a493cf0a340f349dd83d607a413481ed0e5a089a382c7050de9272e17a82cc93830bd48f449bf844e07b413481e6936318342e7916492d70d24131483f85c620a241cc5c7001e0f12417c249085a18a2415c453081120a619882ca902b003c0ea480b885a1022401c2cf05951ffe342863d0ff11bfe1a786fe82cf06940b347f386be471a2c0c1a70b011b1639086c489db069427647d180ae20aa3afc4f50ebd0a9e00482a689ab002426a46f38e361bca3e0c311231d1b4e38e86d28da31c74368416b834a05aa0b4c1a502d11c3638c870c8e1f1c6438746cf8e3a1b3a056c1a90159047e0d3811e8237069c08d411d834e047237ec71b0df91bee38d86fa8d0b1c7c34247798f821de23d9c7ff0fa11e063ff87808eb71ecc3ad47498f661d223b6c7f30ed91d663f987588e8f1fcc3a347e9905e1fa23f7c83f0fdd1d5e40a8756900320a4405474390521d0a3fdc83910051636400858c8ff31fec2c647f78ff216323fac7f70b191ef63fa858c870b1ef41c247bb8f760e120c5c1a3031506360d1818c815706a4055418f8346063a3a5c7210e951cde0d887368e6b0d2439a40a38016028a053c1a9014d259e18891d0817b06c405e40b7836202da0b9c1ad02e502e60d880b882e306b40b8416f835a05ba0cfc1ab033d066e0d5819a8d371c9c34d46998e4e1a6234bc7270d2d1a56393869491f71c7c88c412d835e04b2093c1af024d04a60d781288e2b1c8438a46d98e4a1b620ccc1ab033106760d5819c8a8b06bc2a248e580b245ca45ec5d11711212e37c86f48f7f0e142c691af0f7d1ed61c283210f5e1ed241ec7b50709208e1c287c10f7d1ede2e7847107a90a660c891e282eb013c0ba429385260e2c14c47ab89520eb23d0c84b0f551d8639187b687430e842ca838f0ec11dc600680028ec30cb417a819a846b014411a472f8c2a1cba3a2c28303d5104605085b286031c8c39088fa82f316dc2d9412ba3ca085a050c5d30602028206fc3310ddd02862e980a102f216c42e591db1a69028606f85d5073e0e3c41e812b00da0a3c0bc80a10b62169c2d183950b9e22f46c9874507920f2c00188e5094e128c1db845707fe35e4003842104ba104206fc5d5073e0e3c41e812b00da0a3c0bc80a10b6216b439387250e46169c2d1839501be1dc445e874511ca0f2c00187a109460edc1ff800704ba021431a89670d821d846c640df825601b441180de905714c4212482382f216c4240c7230e4214bc376417982f2174c180c5cb105505e624088230256174c2e7883d117a01b41c7839f052e172c05085b10b5a1c9c39185a70b4616741ca81791b161d1447284571af2108400183b507fe1144003830091cb1c9c3928aa9169217645a341798902208c09585d30b9e20f445e817900da0e3c1cf82970e4a1c8447289670d7a2d7a4b3c7270e4a1b043208b5691cb1c943908b4d0d822d22240c12b0ba6173c41e88bd00da0e3c1cf82970b960f243a2801b1a6905e62e9839f0b9602841cd84810256174c2e7883d117a01b41c7839f052e172c3d083cb0e8a05e46c547a1825601b42e9838f073e173c14b85cb0b621c8c39087a111ca34d23a2c7250e8923ee29a86ec91cb22fc37747458e8a21f455885d7154d23863938723168e18745a548bd917a09b413a8d5c917b481c692482b81421e6a0a4c725029222f2397c7230e4220aa300c32f047d052639286010e5e0522095c5b10e461c84415812a917b18045d885d91589204e503813117351dae30d803a80630e842d3839f00611d163938725102504ae09585d30e4216c439186ef073e0e6c1ca838f117e4622095c5d302551806393860082f31a7c6bd412b8e4216c439186ed0a221bbc18e80a10742169c2ce8595073e0e6c1ca838f11c2173c14888e5066219446728d45117a14dc2338421012e024c2138179013204f4001876b102a316405e874500ce001409548bd8e4216c439186ef066219442e58d350dda02842d687250a5e34b43cd88fb225a22f247dc0a10006172c1d085a70b4616541c780970126066c27084a3079e00d41db83fe917b1c842d887230dda1444377831d0e4e1c9422983c9079a33c43b980d30c861b2c45e48e5917e34f2470c7210b621c8c3778c87117f0cc432840a58e4e1c9439180a48c032b5c3978bae81a71c94390803d01a618042ed8bba917b1b0c5f748bb89a21aba3d0c7270e4a1e8243ec5d90bb62cfa409cb57155e) (ReplayFast.packedGroup 6 0x459c3938725073e0e546a88d810b6e17146bd825f1a2a19ec123847c860316bc180479ba2ce11ec8f0479184c628c23b9c3bb08a11c3602c823e8ccb016412044818c3e18745cb447b8b5e12020e5d1670b4e16741cf839504c611340e588e108f631cc1388c5c88f710b4124881d1ab905b61cf839522ce098c22b8d5d02da229c03c8ae887431c9c3918ba70c3a2ea2095cc4d01a7005460b40bb8c42089a01bc0fd01a61fb405d80d300620f5c05087270e4a168c2ca867b007a0f4c01b847b025613946c082f50d922e2a095c3d7006202ec069812b006e11ec05083d30cf61a7c39387250b4616742ca84e5138214dc1d08d0088f719ec3938725073e0e3c1488b570cca09bc6a8869f08f519968b387270e4a0e7c1cd8395071e46248f2825f1a0a091c593447b84de357a1d0c51b17ed04ae0698d6b0d3e35e207ec0a122d9034e0509193017600c48b387270e4a1c8c2d3859d073e0e540698d4d01ae47942238d4904be10a45888bd30c3a2f32069c0d31af2126c05d803107ae459c05087270e4a169c2ce80fd0742035c214847b088e00ec5e685b30c8618346c940d38142464c05d803122ce1c9c39287230b4e16741cf839501a6479406b825f1a22111c1238b11164e186c59640d381760f5c1d080d307ae028405d83a10baa0f4c09581eb02931c9439187210d5e1ac425082c50de104ae1cf839b0255034e050839b071e034c36486c70ee6052427081e705ed11ee39387250e462d745ab861b0c3a46bc2298b3e8743028439287230e4209a41e983d10b66114c30683a104560c748a086f087431e7c3d2814f15ba102421491b301ae359a05dc3d722ce028439287230e4202ec1e980371ab20e8435786b123ca128468e86f1058a19d44ee43a1a2ce478205dc03107ae02848c991671a7219442ea8725073e0e3c1b182911b1a479c05d887d0f222d24027879a86c7028439387210c1a34c205dd1670e4e1c941cf838f0522479c5ab4031a3ca00c401bc0a1232500ce35d870c8063175c01885d5073e0e6c10b85dd0e4e0e548b3825f0cea2a8a018c5d7007a00c42b084f70bba0f5c2ea916701421c9c38b839f07360e541e88033006e479410f825f2362079c551853d068602ec44d81a90906036655687f4806f00cc1eb80a107a217541cf839b23c647440f3403387ae02841e891670b4e16541cf8395106200dc45e91e308e6079c0f5805101b200cc133808f074208e206cc5a701420f442ca88bd028211ca01bc03707ae175c050883107a200c406c81e706c6011c1cf85a70172020c0014363872a0e7c8b3825f007a158427b87270e461c5c2ce8005006605dc33a88af16522bbc49189ad0352120c150853d06ce0c1c1a287be81b30f5c2eb85dd10620e541cf916704be00dc01e80310ac213dc39387230e2e169c2ce844d0cea2ca45518923161e14f40ef81a708f61ea457c884d06c61b0c386403787ae02841e880d903d207ac01b80030cca16ca33ac6750f8634241248c548f87091c3e151e38b4e165445e828308e503661eb80a107a61c9439180d90d6147562ce8395009e470a332c5a70b2a1994045847281b31514392872301b21aba418d1670406001c0e8883103a500c62eb803d0d7635e42eb803d0d7600c43d3c0a12326357a018c0a10bae16cc01e86bb23aa0f5c901860d235e114c20687dd0e661c8c39080310de20c743d382288063364c05085a70b4616742ca845308e610343ea83d3029e128432684e50a6e09a41378d4505ea00c28ead1671b1d47468f2821ea39f459c2d3859d089947360e0825e905b0e7c1cd882ca3771c8c39091ba99c3338420451c785ea04128ddc6ed0dde144418e8cf0a3630f5c3928723014a176c2eb8ae2a35f02841e847ab8f561aba8d3c3ab228a1e728cecccb05ea33028b3c60722cd46661988536a32f18142d94b3f967e1022552c7270e462a942ec8b288f1b1e341d5518f81421c9c39084650cd945ce303915ca2cf02848aec5bd0b6545663968228a2af00d405e4c8788ee2d7e1d487f48063064402791d9020a00c40474af395e61e925a4cb5f0e4a169c2ca8473190e2d2252ac05522b124de49b80f314a9321e1cf839b072a0e3c8ab8c87231145661968240a29b09143c181ba990f09c41378c868fb71c9c39087daa277080c0f3512d8c0e1d525afc8b10e4e1c943908b570c822d7a58cc60722c92c5e28886ec95eb19045a047db962e1f6c57a4b1791621c9c3908b170c862c62890c5c10b65446630484209a7b19ac38a4d35861e1b62692c00f078129e62d785b107e60f4c28085f893e329e409889f099df0a4c14a82b103d133961bc819c991f323464785aa99ab14cc2524cbb812e0244656c2b3017932a61ff859309c9327666b8cd5074532063a487dc98d31bf462cc3a9236d30ce21483af1853102c612c4a90a221292601c9f900d5300617082ca97ff17242d94bfb8a66129a5f9c19b012d2fae1a782af07452fa62e783d097c331a463383a297bb1aac37a4bd7884e10c25e8c42d08523a525e5c2db15752f262848128976f17345db4bbfa3161b4a5dec55108992eee24583d0976f08140f34bb582b601aa5d8c24900d12ebe17182cb0dc21ada5d2c5bb04220fdc2fe4b3f967e1f725d1c5ad07a12e6e3998818971b172c1e84aeb87fa2baa5c4c4e116aa)))) (q (q (q (ReplayFast.packedGroup 6 0x32e48b38d730076028439287230b661ac41678615037e091c6a6403d83fe358401e8b7d1a2200ec39380a10e4a17e41eb85fb03da1c8c3984289807603f201ec03d073e0e3c144872f05210a2623d803d05120d8a01ecd2d01421c9c390803d0e5e35341378d770c1a19ba301c03b0e4a1c8c3e587aa8bbb185452a403d8bba35dc01d80a10e4e1c941cf839b007a35bc2fd85f907ee484a01ed1671ae61c9c392867b007a1e6c5ab45dd88f61c9c39084710ce511ee649801b1a590ece8f28d1083eb2e840988a0c80771c8439185af0dde11ec2d7803b03ea0ecc64991f5117e34b21d9c47b03ea0ecc39085af01421c9c01d806d0cde459c6b98d4d073e0e3c14785c51a22091c00c89dd05ea33421d9c22106660eca0c3c1871799161e6a4839b072a0e7c1c78caf22ce356439387230b4616746a884d109562c2427bcbc50c3a2f0a23dc5af0e420284393803b0cda114c337826923761c8c377833107671c8439185af0dda00ec0fa859d0b2a0e7c1cd8395071e194429b872f231247d40ce8c8b00324672182c133144d07163938723104102361cf839b072a0e3c046842d18c210a4046d1671aca10ac638403b811a00ec0e283b2807717140fa91670b4e1674904916703ea00ec6b98d770b6e35bc33d830508f63192279c5a70b2a0e7c1c78473052a1f6a23dd16703ea35cc21b85c31ac100ee2db803a836b1e0c0de403b83ea02348b380a10e4e169c2ce839f0736170c2e28447042e0ecc39781b51ab2363468e8d650cea31c44ee842b222e00ec1efcae90c862c3a0dac5c50b860f7c68f81b51acd0f7e23d867b07bd11ee2e285c31a3206d46b143df873e0e6c2e285a703ea16748b385c3088e0ecc1ca838f09e60c120dac5c50b4e07d42ce91670b86111c21487250e4606d435982cf08f600ec04681ed0b5e1c840de878b0f0e2b7440083df0c822c5c20243df860a090c31341b5811a17140f684a90e5e06d468f8d5d048e2afc89b41b58b8617141d984a90852169c0fa859d22ce111c0da830487670e7c8b38602860b459c393872f0cea2c3a0dac5a703ea16748b385c3088e10a401d8641159a44da0c3c7250e462f4c30e8b10814b014411e408d8ec20294046847b0cf6161c21485b70b86358a046c47b0bba021405287610cf606d43928723011a061c5e08bd3078e2f1c36085b71b15061e0fa91670b4e16741d98446811b1774042847b014a190c0da81f522ce1c9c39287230b4e16742ca808d030e2f7c5e98ae316ba2ee423984470776021c0248b9111c5061e2ee81f522ce1c8c2d3859d030e48245d4418788f61d84052867b0bba0214321867d036a07d427b81870f6620cc2e181f522ce1c8c2d3859d088e2b2c18286d2830f459c39185a70b3a16541ef83e3074a111c5e08b43159611cc043802d11a102962d381f50e461c9c2ee81b517b61c945fe80850ec2459c2ce85c30b6e111c5e78ac70d822fc40c383c7085202946b145dd8b0e169c0fa859d22ce170c22381b50ec211ec2db85dd0cf6187430d803b0c862cfc3978d548bbb16dc39087230b5e1bb4288803d0b0e169c0fa859d22ce170c22381b50ec217143938725073e0e542ee8621158e1aec3f68b268bbb00f43938725179a2b2420287d3228a1aec6c58d690bba0eaa2c3c1f51af2061e23d876103ea16dc6b7867b007a16bc39387250e461c8437686ef0d3e1b2436386bb1ad62e2c0c38bee836b170c0da442f98aa07ec60b41b588f607d48b387270e46169c2ce8447085e00ec0da8641179d10be2178761073e0e6c1ca838f09e710a42168c60836b11ec3b085a703ea16748b384470ed600f42e285b7085e115c458845301421c9c3928ac9179a2d041e883d70c4a06d435d8d20836b169c0fa859d22ce111c3938725179a00f42d18595073e0e540f881b50756323c694828304be35241238b0e836b0c143e388010c4e1aec1a181b516d21ab45e1854109e61bf42c386ce8c4b169c0fa859d22ce111c3938725179a00f435d8d8a8867462c3fb442f88f6114c3b085c503ea02843938723181e34443e180850c8215a456f83d107ae1f9c6b087270e46169c0fa859d22ce111c5e7842f08661c945fe8305103a12a435683ad16da1f1c0da88010c49207639187250e4e2ff4042871717ce13cc3d488330d761b3a3f3c1f50b720fb46b781fb185d1f0e2e1876108f607d48b385a70b3a111c3e1876b8c821daa3e1c03d03ea169c2ce9167088e1d8439387250fce18843e18bcc8fcf17148b3839f072a1f9c3f6c72f04bd1f9e01e87270e4a2c9c3e1c1f50f371aec6bc41878942061a3b0d1671b1e1d848b381f51ae616bc05087230e421a7c6be91db0dda1bbc3978d390a220c746ac81e707aa09a42298cf08ec3459c6c785af01421c9439187210dda1bbc34f8d7d0942476c3598d39058a07a223dd1671b1a07d46bb87270e4a1c8c2d3859d073e0e542e185c51ace111c214803b1b261aec5e98bcd0e5e187412f8b1083eb11ec2d7918f03ea1f9a23ecd8f048e348223dc1f508f616bc8c78d7e8603200431341f583ea16bc3b041f5860214443cd847b0b5e1c8c39086ef0e5e0c748b387270e461c5c1cf839508fa1a7c6808d5f182616dc2e28d8b04be348433d8247007a2ca411487a50f3a1db43c1813d027606ec1b4856d068a07d40fc91ac88fb) (ReplayFast.packedGroup 6 0x459c131803d01a602340c380430076028439387250bf60ffc34083d3074213840188cd6810b03348e780370e5e0e7c1ca916704c600f4069808d030e00ec07e80850b2a0e3c33a8a9901c20ecc328819b09c21cc458586c11a89034e8e780d7006f00ec8b380a1073e0e5401b919304c500de0448037019a00ec05080d3025609248c9816c830f1c9c392818682db459c33a800f0016161a095c0850e4a2c442f2803b0142464c3d187251622021401e80a10e4e1c840fc86bb1b2608bc306866f08a611f2069c089006e0334042803d0e4e1cbc62e80d303f20a2463940d3871e0e7c1cd839517c2459c39387230b46167433a800f0016318462484d1095613da01bc0cd007a00ec8b387270e4610b404681ff086244cc00786bd0c4a31b4217803701a6188430f8ade81a72a6c1db8a9e81131cbc8e780d3019a00f401d91670b3a16541cf839b072a0e3c001812b009e098c0b6842d0706023421883c5011214dc5f0851b0389022605085a3073613845aa84c1011204b4083416d8076028439780030256013c2d98289073e0e548b3826323aa03348e7808501a600f4393816d16aa449404486eb0902314467d8ce9049207e20b6c72f000604ac0278289073e0e548b38263019a473c042803d0e4e16742ca839b071e14dc0e2912702da07e412483630d3e2f820fcc143161d05b66a8851b19d104ae01d80fd0e5e0e7c1c78295019a00f48b383952256098c0b6842d1566232462e82711889034e09591cf019a02142ca838f00061cbc069819b22ce1c9c392859d073e0e5413191c30c06061a069c0431996033401e91670b4e16742ca839f072a0e3c027844d189a098c0cf912b18fa10b40fc4043819a459c39387250e460e7c1ca804301a611fc5fe872f0c3e098c596447f819a034c02191670e4e1c941cf83950c36188423f8b268d8f15b41b491c48d870da438741438c82190c59f40d3a3ca010c06691670e4e1c942d3859d073e0e542268267030d010e07691670b4e168c2ce839f0736050c02181ff001a44cc004800f0d7a04a422680bd01a61a0439786748d031c9c48e88a7161e2eac54e40d38286010c004803d019a10b4069404380860ecc042461d8ada0da43df43b38b4e16748b38447019a00ec050839f072a1f248f291310b661cbc070825f02e61a0436384810dd60b140e283050c3a1b0c1d987a68c3b1c9c391861c8d8f033435d8ac68c3b2dec30e8b788d7b07fc41641438286000a279c98101e223d2199c97501e623aa0e5c53302a5050e07680850086050c301804f22561cbc01d833301fa05b61cf839522ce098c06685a70b2a0e3c239829502da311465084f30492322a0b6d1670b4e167422680cd007a05b40e54333873e0e548b382630b4e167422680cd007a16541c7842d188a0a24239829503960ccc4644603873e0e548b3872f04c6169c2ce844d019a180c340812b09031c9c39186830d7a12045ca46bd8e4e1c8c4f8861d14ee04c44f7468395fe268c0988a268c071cbc1cf839522ce098c2d3859d089a033401d80a10b661bac0e286030d031aec6804603873e0e548b382630b4e1674226860302560c12301d16723ca19d2095d1670b4e167422680cd007a00ec216808d086204aa182c3051345179635d8d8089af25bc5158135144905162508536828700ec2ce8595072a000c0a1814502e62a6429b433391622acc199414380761c8c390859d072a1bc40a187c902e50cce39388b115e907e6124816b944e229c0a4c07700ea2cfa021c04301da16541c7819b033e013c8b3814903fe000c899882d001e07e48e7872316262a9430141498b4e16748b38447008603b42ca838f0336067c027803d0e460524567816b011a2c4c0fcc6750c2a0ccc11f414981da16541c7819b01c300ec39287230b46167436488ba808703b42ca838f0336067c02780cd22ce1c9c0a48343068a000c02191cf01c244cc4d181b78c3626b2070c03b0e4a1c8c2d1859d0d621abc07081f8829303b42ca838f0336067c027803b01421c9439185a30b3a0e6c0a480030086464c35886af01c204a40db81f98d9213420dbd1670e4e169c1cf81ff22660024416800f017a19d44c68869135a2eac474416ba2ce0e7c1ca8acf04cd010e0768595071e067c0cd804f000616741ca804302ed05268f280ed0b2a0e3c0cd91670b4e16742268547025e0214066803d073e0e5413386fd107621143d784d702d610b4198872f0cea2bfc1af8320822705ac05387390ee9033601d91670e42168c2ce859507360e541c78d8f0d3e03f46be86c9153219cc3288cf702e634e43988cdb033604a435e80cd0d761afc0db8149058a204c54340cda2ce363c34f8d7d007603f436486511a721cc466d8a9919ee32f48f28d1d01ae359439287230d5e12a433982cf1b1a304438b80850e121c2c00a8c3b0ea6360c01b83ad0f8a1f2c3fd875b1972177c2f280cd019e06fc340868303f2044c1a081610f7d1af639287210d8e1af454a80f312d11cc605082f522691b2639187210a660cc437841c58e4e1c8c0e28b0d1646186c59041c584861c9c3918bf9038919ce01d91308c4b12a48f84603a2ce360c01e842d18d911f61348b3e845f1834117447b94322ae407989108767459c23e4363a2ce31da01ec03d0f5a358201ec3b3007a35bc01d80370c06)) (q (ReplayFast.packedGroup 6 0x1a061b581d50d022e3a23fc48701fa129c23f84a48eaf091488e81bf0eae1e223d8c6150e0616f437a86ef23260dec334874a86470d7419187b1031917f62e583eb0b7217f24e0c24d037526861718b8e92eb01344b4c047000e085a4a7c1ab035e2e0c54180f112bd25260d581af170e2a1c0788962925b1a7c63a49138d3e328a2dac5a90b3e2b642d985b508a122160d881ab01211dbe0d881ab0e47119c048465387ee085a06ec1ab035e0372315c2e30d6d168e0b4818b0ef61dba0fbc5a50b2e16a42cf8c8f0956325a0f1c39907260e741c68be10956317a0e3d2190f71059e1a286fc807b06c40d581e3110a06b44bc803d125a29340b381c7143a077c51c8001011e01c462141e382ce03bc62581ad0362078c0fb886e83c706bc0d5816701de312c08282e90c56317c000839903620e4c1ce838d0b46071c0378021188630540478007009a001462981df188e078c62b878f03b907de310803c83c745143c183ad018a06f20e3c1b1035e07b4014804d1829059e0d781ad11de00f449681af125e06c442c81ab1206168c49381e3038e165c1c6862107a606242c381670e460da44a74167836206bc01e892d125e21640d589030b46249c0ef804d0c5625140b380bf018e194c0084167836206bc42c803d125a24bc0d589030b46249c0ef89130552013460a8399035a0e4c1ce838d188e002c0738c53058a07dc49f8131188e002c6028001035606b41c9839d189e059c0a8832d067a0d04162825d15ed24b60d581af05d2041462581ab035e03e407a8902807b06c40d78c57007a013400b8c148b4700040d881ab0b45194e171892c838f06bc0d58903000206b40a989490266313a01ecc57035606bc3298c47007a0ba40828c4b05d631d201ec1ed000206c40d581af007a216448181c70b4709a403a808f1885071e3158c5f07320e4c1ce838d002e30540038c5303ba1e543c78d870f060eb406381bc807b07b43158c5f0b4a0e640d583930b3e0e741c681af0186030401e8c53000e070c0e38c1516ce04442d180dd1895194e1cc839d0016001410a462b801230541c6839d07320e4c0078c530c5607b40f7865318ad18ae0048c15001a311c4b481110012305400b862a92d3002460a800f07320e740d78913042a188400a8c4a8ca70e341ce83990726003c629800d03ae16a44b481fb18d617342dc85fd03ce16cc32986070d3125a662381af12260444315448d858a0412043c48d010d23ae188830903d105162a4856f0289238e0278191053205442a7817684cb0fdc1e8426184c20e4413248e18b6a2ffa469c04b008a13fc24b804291a30ab4242868691930c1c27d811d241e02aa0c7c07506ca063a45fc30b0562077c10e4675860e1b3a0cbc675059a065c1b7819d09be22fa33ac3750cea067445fc575094d22f628284fd07a522ee2c7859b08e5096e12d8259007522c6214874e915f0ddc2bc8714914b0e3c1ea489b80a6119c210487d8c1a19c239dc73b17761a6a34ec69d177646e2426c5d30b0e0f5427f83fe8b170ad42c5873b0b0d20c62e889e6905b1c0c37748218b9a17f240ec75b0f95204e24586948aff0ffc1e9437d86fa15fc0ce4809838e079a3f6c48f235211423f3c23d00021f9c0f3442f8ba210ba3f3c5ad03a11f6e2e086368f93053c40440878566021c05c47c38c2e0dcc1b586648f8319b433b82b523711c9e30b872711ca0f441ea86ff8ade1bfa3d6c67b0c4d1eae21583aa8f4f095c2e0863a8f4715ec672479b8c2208f23bac5cf0ce11dae2158761959a0eba3a9c55902ed033e3ad80ce8e77125434d47318ba20a340f5472f8aa2010a393c0590841113e24384728897113c2cd844a8e4b001c55e47238afa34f2390c5d303d51c5e2fb821e8d931b2411a470d8a5e129a385c20d03cd1c2624c82c101711bfe27f808c8dd7115c206443f8ba610fa35ec54b089110fe0f386bd04810fa621f83e900851b260f386bd847a0dac340c30b0cbd19d61ba81030af6067a339c6170e1919be22980990125197e15b8349007507960f381e50b620dac1204651998a30742f4c1b1035e17a2315cc570c42312a312cce302ba32aa2f4c0070bd118860d581af238d187e0d581ad0c070cb40a845e9840601122f2c1b10356169a2d5c00b035a06bc65845a78506023a2d1c0a309a116761eb804c8b2b0bac488458b8916197c15a869a8b0f174c1e844f78b6216b431d863509221a6a240c4950d2911fe27e847d8aee010a217c66f0cee28440f344118a5e108a1dbc4290811029605e80b7056602921d9c0530747184c21143a18a021b620c4c4fd03110e7e30685c902f10e6e1a7919a872b16142c4858b06be31a21c7c095012615ec0818375009e066a1c1c4412231019e010806686c70d8c02f806311490d8e4d0806110dd0a2616080bc845f143c09441ff8c56194c34c41f9a3721a642f4860d02f107161248bb113f2089a0c3c5bb039d05b629784a48257153c2aa84a481fb152c2a884a481c3181c8c8403180622faa06bc03116e5034e0188b88819b00c45c040a180622dba046c0310e75022601886fe810b00c43e04043806216aa01dc3a3006300c4309803b082100f646983ac806f119c21240318112021401881c70ce500c61cf85a70112021400380bd0b460e6c005812d019a473c01b872f072a) (ReplayFast.packedGroup 6 0x3460d68033026616a41ce80d102be275a068c0330b4a165c1cc838d01a205f40b28337120105960d881ad026621b44da84850e3e158c47681a109f605943de877b01de063a0b2c1ad0a7a276c36d85cf02c905f62cb838d0e2903460198597071a034438a417b806623b427d8307036206b4099886d090a1c7c2b186ce81a306c40d6813310da158c476863f0cc619a433589d100ee059406883591201034627d80d082cb06b429e853913b61d444e940d1836206b443684850e3e06843de87e108b100ce01985a9073a03445ce815f8d32046e1cf91b881b315b436140d1835e00cc4a080d1173e13ec18381c7035a27540d888c30356299c1cc81a107260e74156848501b207d40b2811b067a0d040af816316ca2c0490886a9003e00a456181c112ce087c12f85cd232505960d789410362230c0d58a67035a0da40c0817d06ca0d8420b88c916762dc4565801f005222fc561411b82fe121415687bf070a05840b280a90eca029c0bd811a82ff0ab40bf40d9855a13ec183834501b205fe0c2818302fe0e140548765157d03661a28547090a0ab427d83070f7e16340c0817d0e7a029c0ae858081a3071c01981af128206b40d888c30356299c2c180d106060bfc5618b650be60d645ce8417090a15b40d78941035a27540d58a6703421a943518b9903ea150c27a80d8838f00cc0d58a67035a16a41ce871f0e321c6c5ce841703ea1b6c34c91b90caa05e2068c0330b0a160c06881af128206b44ea81b1118606ac53381a1070a46dc3b283a903fe2b0c014875f038e2e620ffc0330b0a160c06881b1118617cc0ff8485173916160d58a67035a0da408f4583835a00cc4ea81ab14ce0cf41a28b650d4607d20ffc1af128206b44ea81ab14ce06841c291b70eca0ea40e38b990a8613d406187bf02fe046a0e3c6a103ea151c37e40d18362230c15482ad158617cc5ce4033836206ac0d088f7006604c419c888901a216242c284f509f213ec5408a711516071c0ff858310460aa41568a210d7e2a222c1c1ab05fe1a9452441ff8356211c3508716838f06ac0d6835f023f0d6420b40d1835600cc09881b111120ce447b81ad03fe288401482a90606071c20b8583151212141ac8a8b0bb203440568bbf0e99034618182a9005206ac0d68393073a01740ae84d7023e099c3b181b30f2e03422c1c1b1035622240d085a9073a1a6432d82a514f6025451f84790eee0d6c60387ba838f23dc18181b1035604c444482a900520ce40d085a9073a1c641af81c710460e140ae884f015202b42c184850e1e2a2431f869883ff06ac019813111ee07fc18382ff151629241ac86a30de10d662d2859707320e3419bca950db107fe0198131035606b40ff835b06b20d7c51f8a53082e077c32e83370cc61bd219bc39d071a0cda32ec597071a1b6c5658acf0e290cde14882d38c2a1bd2152c5a9073a197434c41ff806604c40d881ab111206b42d4839d05a60a9415082ad09ae28fc54481ff0d32197437b42d3806604c40d582d3149223dc0d8888903420cdc19c87b92432208c423871d0d561e8454042d3834200cc098833706721ee490c88f701820b4c08f47a18186008408f471d80660ce409881ab12121c5e37e8a8c8d7f16a41ce85f5237117ee01584830ad7047c0ae80ac866f06ac38f871d151217cc54542d3806606ac09888f70362008444442778c2616ca019c8f7073206c40d581a1035a0e740d7898310ee0d745638a0d00661a8c35089c501ce27fc19a82ff018a13d460481c7132e17cc50482ad0f7248648ca811f05a6007c01581b30e2e278a0e3c0290552071c08f4033872606b45638a0d0356260c1ae88f70b520e74505830709f617ec8dc8a0900661b6c13b8337066a26ac4e282e304cd09de0d681b110ee0ab427d83070e3a0684411883d106a1dec3d086d30cea175c2ec89e304ee06b40d589830ad6159c4fb83c7140509de2cb838d0e2a18fc0d68997036221dc15681ab13060e6435f89c9159e26f40c7807504ee03b40eb82f6959f0e641ce866903be459410b4033835a06c443b839d0b5223dc505830709f617ec8dc8a09055a1c740d5898306ba068437b84170c2a18342b68acd063e208c4278032959b356c6a9867b1aad17ee0d68a0b0e3a0e4c0d5898306ba06c443b81a10b520e742ea839f0b6e1b4c34c883514120ab44118337066a26ac4e28acb0dee16c430a91cd0bf52b2e2cb838d15292b1e37c8ac70de12b260d88393073a06bc026821104cd2b1e37c8597071a1c54535c60d0de91b3e0d086ce93b306c40d58883055a29a2480c1ab035a29ac09989d891db06ac0d681af11da04cc48046cf8f5220cc3674abf814e057408d49098262151c54648f7835606b40d78909026223da368c71d060e13ec21986d08be716a41ce85f323711eee05587390f752af62cb85a900a201642394ab399da2ab6627842d19e92a9606383ae95470dec3348714953f09140dd457f945615fa54dc1a50352019254cc50902591936138864c8a9f153c8e14a95873e1c52081c1030af6066a543c2b901792a0e26284cb008528e68ee86ff17d128ae1e9848907a928968aa8228943b108c24384249433181c38186f4877f00241df4a1187ba07ec50785e313e31fec3c246578cae122c34d49e787da0f4a033c06701951e2616583090599))) (q (q (ReplayFast.packedGroup 6 0x190420687d3100e20bc62740bb84d206c40d584530189029e05481ab035a05540198cf5023e04dc38380a704d20a9453e866b19f2059437c864f0dea205c40c86130c2a2b743998ced19ce02ec20440a7826e047c0d580a7147605ec52040a7826e047c0548033035606b40aa81af02be1834053811b121629f4548866701cd046e2d4839d0235057e09b811f015200cc0d581ad02aa0e4c2d4839d0d3229a40b286f90dea18540af8ce682cb33d467c81ab036216a41ce869911161c1c3248811100e188c02f8c4e826f047c01981ab035a055437b86f10c261be409b415f8446098c516413799da33d4559840922be1f4a08fc0a9006606ac0d681550b52167c1ce813702be05fc37b86990c26047c544415f8b520e740af8453036206ac4458a910db6059452080c5812a03120b2c1ab152206c44458a89035e242c3838cf5035a09a40b28cf90cd2039e0c087511496039c0608ca682cb114c3258811100e188c213805f0806107473d4137806606ac0d681550b52167c1ce86f9014e1a6454486f50c26047e6768403089a29da054c1ab035a16a41ce80a902be2612054c1ab035a05540198cf50b52167c05489890c3625ec37a8613089902a60d581ad02aa00cc67a80a919f219ec67981b110ca121415681af11ce260c4bb8c0b03422b2c4c5835f0ac203444b986a30d56261c4bf84fb0d761fca068c33505fe1ed2054c1ad036206ac432803302aa029c4c4817f015219a43338971012a25f4062c07918fd02a630681ad035606bc47381810ea225cc4bf80e7018a329a053c6f914d500ce053817f014e18fc08f81ad0066034409b81b1035604d44328165130a121438f81a10152173c0c188d1104a1ea429e8539131225fc36d8750830700cc0688137026a029c08f81ad035605944c285d50b9e02a40d681b103562194242871f035e239c2d283990db218344c383070bae17644bc896d030a060c0c7853d0a7226243a8897e831f02a40d681b10356219424282ad0e3e06843fc8739003202aa0c2c5a5073216a41ce818e830706b40d581af11ce06842d4859f023a48643fb853b0a7225ec905897e814f165c1c68715014e16c437b40a9835a06ac0d788e709f60d644c340a7823e06b401980d1026e06c40d5813510ca05944c28485055a1c7c0d788e70342029c4c4853d06761bf442287a909ea13ec4bf89870d4a0d644b9841705fe0e52053c11f035a00cc0688137036206ac09a886502ca261424282ad0e3e06bc47381a1014e1a8c35586a9130e25fc2d99193060e13ec29c86db0fee1ea420b918b06be1b4c1c285d5063e2b32053c59f0726047c0d6803301a204dc0d881ab026a21940b28985055a1c7c0d788e7034216a41ce838d12e60cd417f817d082e1bdc1af86130c2a0e1441180a9109e1c3c3218971052a01b4053844d04c625ec03084d6823f00cc0d681ab0b2e0e342b084170e2a06b401980d1026a04dc0d5855f12fa158420b8667023e0cec19a898912e60606354916c823f03440198137026a06ac0d68561082e157c4be866b12e20d6c31f81af11ce15744c08359130e0c1c0d8886502ca261424282ad034245a42eb83c712f103460d881ab0b520e740688883023e12142418a6903f2297208fc1ab01a200cc47681ad12ee047c48084fb030a14fc0d08181082e15843d488330d7619d20c0c597071a1c540c2803311da047c48084fb035606b406889770a7e06840c087a910660c1c2d4839d030646e42ea86d2830706ac06881c714c218fc0c2803311da047c48084fb035a25dc29f81a1030216343b3873d0f7a1f843d48825060e06c444185a5073216a41ce8a6913b20e7c34385fb0306176452e801f1436087c1ff85c70b9e116403c8a370cc616ca0e3c63f030a00cc476811f120213ec0d581ad01a225dc29f81a1030216343b3873d0f52209418381b1110616941cc85a9073a05ec330866714d227641cf86870bf6176452e8a1b0306063e00f821f22ea0ffa0c1c7670e7a15aa0c0c033023e24040d580d10aba14642af8a6514c205ec5348acb02fa06ac1e3846514ba175c6b6417b8b520e7432d8698823f06140d580d1006606b40c1818102f6158408f4185835603440d685a9073a1c7c38c8a69082e2b2c8dc4181835603440d6803311da16941cc84f509de13e45318a6514ba0d6420b81850db206044ec81ab14d2060c0d888830baa17dc50d8029015a02a441286870c820f1c5304185835606c444181ad12ee16a42cf805f2416297a0c0c5a9073a06020c1c1ab0362220c2d4839d090a120c5348a5d030317c48dc417b806606ac0d680d112ee14fc0d087a90b1a21143b38033035606b406889770a7e23b40d581b1110606b44bb816714da1a843518a63148e0bfc3d040d1806623b40d881ab034206b40d781330ac621b406884170e3205944eb848503021bdc309817b12021a8435189d31386039c29c84f5018a1fd465a87df0a3612ba0bdc59f01a21bdc30985af0b6206c40d68033026621b40b289d7090a06ac20b87190ac623b42d4830709f606140c785d7139a060c0d68033026605944eb81ab01a2105c35d817a831f06846b686d30a2a10ca0c2c6cd036206b443689d7090a06842d4859f0baa17e436988330f52060e29d8539139e44e44e9418181a21bc20bfc60d0ded05962d4839d02bd) (ReplayFast.packedGroup 6 0x1141eb81ed15f513e631385db037510ce219862689eb1a7c7114137826e0122180c3010f8d13be159803a89db19ec1238a1089af0de40cd44999e6211fe34f8f3888fb07c47a64125824a04a4286804888f313f4268444782422cbc3d18104860f07c40f78db8848316bc19482cd06e609020d1c1a3060d10fe0df8629086720043c3417386e600c20a3c14702e5105e1b5803a880b16b42024173869605ca208c59b11762132202c4d9117a128a201c425143a11f21f9c5af0b5a19b431786ec87d30c3409443b588be1a3415243b3835e06b407143a389b20fcc0bf43958a36102a1c2c28503cd0da62328425147210821b2c26f1e490d862a4855108450d7e214840486bb0cbc16543598a5e0cf6111847f08490cde2a48042866b0fdc1e94323865a0b2a18fc427075d0c5e37f8424860f1c6430e402b835200aa17fc1a30d8d034e2e580d2854b173c43e42a38b8a1a0214bc3e707d10a2621f872084cb16bc5d7411b890e046a089c2a30225079614081e4814b2a1c052425f8e3613b208fc5bf023d00ce242803282cf151c0b3424f8b8a18aa10dc5c3001a133c1e1421984360e5c10c422f80a61c8a0c4c56f0311088e309841083ff01442f241f98492089a0fac0510b4d071e2e58ba4831f151c379410386ea040a0c6c3550ea50616029876e8307174c1ea41818b9609920bfc5d307a505f602a861e82f712641444169863608ba0b2c6170cc9057e2e38d2482ab0f741d64137862e04a208fc4410861046e2448b6282331ecc3cc4117857e17ac32b41138c8a1a1a068c0ed11910316302915c8183172456c402194320082054c1b1035629ec46b80751689029e30288e0813b16a41ce838d0cb21a6c2e6829080670ab4342402b855a12143ff4021804200cc0d581ad02aa02a46738cf503620e4c2d4859f073a313c13182490056113455988a6805706ac0d6815500660084054839d0726098c67a8ce7189e09240d888a3115a21a419c853f014e158c0d788550802184c28e87f10ef205a406080c311422f744554021806606ac0d68155014e00845568ced0056014c068402b884e0e8a010c1ab035a05540198cf50152339c08d85a90b3e027422680a907260e74131809d035606b40aa803319ea02a467380a70b52167c2288113018a00ac06882290f3a201c0d78021123500ae0d7891b00120ed460f802b15f9044e67381af1242034408982270f3a201c08b8009076a307c0158b04822f06bc4908021822e008460f411780a606c40d78885008e11ac31383fd19f219ec67940d180de31fa062c0a70ac60d7420081ab035a05540198cf50152339c0628c7f031a1df43f780d10e52044e02981b1035609a404740d18a7a1472062c033035606b40aa80a919ce029c67a8075044e1e7440386290c26212a04fc21103a1027601981ab035a05540548ce7014e33d460581a107260e740d78c4f04c6268c48e8b0d15fe14fc2b1835d0672031467683b30a3a31fc3f887ef013a027c3bc88230fea04640b440c5981606840a4818d0efa1dfc3bd916b0e7205a4062847901761ef411381170f3a02ac40382ad0c4d03162048b3f0fa60a8440386270042121405540a98226029c06281ab035a055401980a91566090c62780d100ba27b42b189cf19ea093c11083230c2a1bdc03b823f047627a43358abc81a306ac0d68155006633d406281b1189e093466f824f01522acc11080a70b2e16a446088cd0ac60c8c068806d136211ca068c0a7035606b40aa803301522acc06281b1119a158c4608cf5189e093466f824f0442165c19186150dee03444314113835606b40aa803319ea02a46768ab3014e313c16986f90c5220343a38add081201a422981b1035601dc63f8051012103465519164818b02a42d4859f089902a60d581ad02aa00cc47280590c2e108c0548cf519f2109c33982430c2e19941348453018a338c2e985b30b6e33cc33d91b30f92189a062c39d0c2e199402c838d03ae1dbc14b40a988ca2392053c033035606b40aa80a9014e031406886db022605f408f88e50cd6199208fc17d0db633d4673839f023616941cc86d919ce06c40d58393073a047c8b285d10cd2199c671809518fe098c1368a22823f33cc1cc81b103560e4c1ce8cdf04be220451785d70bb2285c10b8c4f0ba2017c3aa8afb19d5044e06280a7035606b40aa803319ea044c67c867b159633ca089c1ab035a055401980c501a2044c6738ab30db633d408f8243047619a48b28c4f049a337a08fc59f072606ac2d4839d089a289c4d88266822733d4110811b1566044a08dc249189d044e0d583930b52167c1ce844d04c6289a073c45704e22cfa068ca6b02fa031605380a9006606ac0d6815502fe1bdc3788cf90c2618540628a6f0c86039c51b40c5835606b40aa803319ea029c0bf8cf90cf633cc1c986f70c2a184c37880a903620e741c68339018a14fc068888d02360a54036811300ba1e4208dcce703560e4c1ce8a4504de088c6718a31176e097a068c53f19ea33e433d867f0cfa302c0d581a1035e0d7c2b0864301ce23fc0688a330d46290c35d86d081cf0e741c6829119ea33e433d8cf30b5e16c433c80e707d617f42fc81df0d460b1a073cce719da33d40d881ab0b52167c67584470852221c627805d0285031667a8cf919ce33b437c81ab151e)) (q (ReplayFast.packedGroup 6 0xe741c688b685f703742d2859f0b561ad417d89a0925306ac0d783cb020d1f362cb85a90c7e01b4239839d071a0a441cc83931a96309c8c4845704ea1f3245bc27104ea46223e6c1b1035e24a445b8029155102a60d881ab0f9a02a2508caf3044d283630387ee94170e4c1ce825c90db165c2cf823100aa21b2504c01b0032331a501c2cf12a927fe2d4859f089127de0fd81f31a0527c64898c9693db32144f4c0171831278e009801b1845276e235829089f7337466480e718f513360d881af09f5131e26384cd008523062dd88c093b31b8435842d585aa0b224ebc57709c91ad617185c50d692756215914893a7154c09449d1801e25e432f81d4810f021c02643a18db20e844e7c507094527360f482b103d527263038b74938b081c13e81e6938709fc0f382bf054926fe38a874b0af2129a2a9c5030a12128a1bac2bd0179027e2dd809e833313f42a9804282170dd408581988337042c0cd49bd8b82074209fc13f033926d62d685b10c6513be1b984ee9357124c2244997857209724c5c36b05ed188e2e2862285470b8c151421b87da086a0bbc35102ed262625d84a491cb0c3447244178612105a4c3c27d154d05ce184860102e645ba3c8c7030c0e286437785730a9214da21cc791044d03a6071843901d1261612d87349307172c2d948e58a0647ca143c28711c925e600791be880742ac84d84371d2d0d861b084028f4f182c3d349778b8218d20e7c2e3039d13de2df85b30b9a13da0e7c5c5039d080613c820090130b348bb82ca8fcf139427f83d084a70b6c16542018402094a2adc55b2385094e12987e70b6216bc40447e784a609e43f342a385460b2a4b9c6b70d5e142c18a86d8867b16c419e440389fa100a4b8c54909fa15bc02143c5878a0f0a4b6c42b08151bfe184830f0d610f161e286ff0949259e2b880428e5f0f0c1e084fd0e5d25068648275211d248613682712169246e34f8eaa92131a7c74149018d3e394247dc69f1ea923de2e58178906b16f441a475381b61d4a2b0c5cf0ac100ae38f802a85ff1c6417f431780a60c5a1acc61306b1180630a8600822711dc089403f801200fa391c0570e45160602b8580866b172c19a48ed850a17440f348e584f600ea020c5d3051220c4020869d857e1a72470c60706af16f48d24283856e0d5c13141ff83fe014414148d78e061bb2468c46523b920260e7880903a114e60ff85388bff16dc2e68181066a0fdc10685770bfe140427248cd8b9a232630981789187173410681e89183084400381d29177014411f453980a214e23ffc05308ce1ffa456c46707a91a5e029869691471c0c8d148a18d3e3f7a41ac6131069223612b87030c691c8e30987228b03184c2c0488b8e0618ca1dac01b1de9010623887b7051a01041e884ff076a0ffa444c70314321bbc27b838b0e9520d638186b70d620d8441a468b857a085a2b0c5610d160a223f7c7030fde2862441c7030d6d21f6309916490ef10ac74e486d8a6e0082427c20503a1212e2158245117120f62158e6e906b141c26848339a6a1ad2417c7150dd910ce21981ba9057091c413c1bb03b6089a40ec7650f15206613787788e631f2c3ee8730902f006464247ff87a20c5c1ea47f98cf62d4a3fbc61308491fce34f907c862f0614233831711351fc623881808e6310a439847ef8dda1f861b887148fbf155c228428988e20a34152428385060a223e4c6b70f7f1abc3dec31507410da630783688f7712ac28d91488f7312ac3dac51b22951e8634f8eee8f331a7c7fa479784ea46ca29dc53b0af213923c8c8370c4d1dfe2158ebe8efb1d942b6477b8b7a3afa3bcc247044d190621586408eef0edc8a391368cc316f4330476f8b7a16dc7a5476793e22d423b2c4290e791d7e138822a8e9b11bc23080428e8b1e2c39ecd8715ba1cc641583aa8e5316f486c47238a6a108a38ec5bd21551c5e29287048e1f1a7c81447078d3e406236dc24d0db51bce00a8dac8db710dc369c15d0be20eba368c69f206d1b3e35486ee8d930c041d746c788ae1d3a27cd1450756201c3c184f88d871a7c7c946bf8d3e3b6a351c69f1f111a8634f8f9c8ac31edc238828d0e6220c40208561071d01063db8471051a1cc4418838f00820f4234bc1851136119c2c3831703051a3628d8ab48cd7170c33546878d2e120416082bf00911a06640840a8cff0dbc0cd467d8d3e3faa33ac69f21d519b62de90a08cd716f481e456b8b8615aa29ec10f07ae14f230ec5bd0c3919a62e285b7202519962de86648cc716f4331461d8b8a1872332c5b71ff9198e2db90b68cc316dc86e465d8b7a16dc888465b8b7a16dc7cd46598b6e16f4883464f8b6e41ba320d11d103a0eba317c5b7208918ae2e2862a8c4716f4311462b8b864032311c5c320ed187e124806a8c3b16dc842461b849208a22fdc5c50b7a42022fcc5c50b8641d22f9c5c51d1517c65a5806a8bcb16dc7fb45a78b6e170c876458d8b6e16f48294589886e093403541fd83e22a7a08cc11903f90d5634f8eb282df05bc1a58355047d1616022873700950b9e47d81fd05ce209a2c1d097049a3a4a2c0c535084915b6123878b0f4a26fc0dd456b8b6e16f48794561857a14722aec69f200114f604c80468a7716bc2d687c08a7316bc2d682830d921d1228ec1e703d60c2c10f44fb808e) (q (ReplayFast.packedGroup 6 0x1654116823706c616cc1dd844880f306bc0d5810501ba01d40be85970b3e052c001853710da008416280bb233e18841cc81b1073a06bc4628653008901de26184a280eb01d406e892c80eb06c40d5839d071a01d43108077011e1b9c148407780ee00843108079035606bc08282c500fa0e640d8839d0002231402282170bda17dc2f789d880f301e405dcc3f01ba286a03cc0bb073a0e3403c829104d201f403b8021063a005c681824504561e743c18a0f073e34ca05dc39d071a0e641c9811480f306ac0d7807900ea041403e80a900ee00841cc81b107260e741c6808f0002013c16283b3017604568c48017184d02ee0d881ab012a114c1ce8399042a02ec6818017184102ee0d68245017604546118c1f183605740ed899e822b06c40d681af03de1894434802911d102ee010831d036206ac0d68aa1142e2634447805f026645f46764075839a01d460c8621002e321203ac1cd00fa01e4054807701da0e640d881ab034206b41c9839d071a06bc310828f042a01d46069189184e341c0f7809b1132219c429887f1122223c29f83410266158c14e82730b46062c08a878080eb0e7403e8399039a188410a838d051e02ec03a8079015201dc010831d036206bc17d8d03184209b404d889110ae00bc31883eb11650bee0d881ab035a091411487a50f3a1d1c3c182fb184609b444f8a23133e017c0a442fb848a06c40d7809b05f62a4c5078855111e09b42138d33005e0fac1b141cd80ea01f41cc81b1073a06bc00488c5008a0ff43108216817701e4648862111fd01d603e8079015201dc010831d036216a42cf839d071a1124310828f0176073403a84530b6a0c146a58d2b185a11ac687430588560c122dac1b11a8e349c6158d0b08d709b417d4305873a0e6410a81b1060a340c6108d0704da026c45a4305873206c41c9839d071a0c148c48c2703de026c44a4305848a45f20e6c39d073208542cf85a9089202a460c8c83190a32246488c8d048a07bc2158a9c81770e741c68621051e167c2d48079089201f4054807700420c740d881ab035a07346418c8919223234122884b085613344538ae9060a45f40008153017507360d781ab00f2041c1ce838d0c420a3c2cf85a9089202a42cb807508e60f1c1cf886a80fb188403c80a900ee00840d581af00fa041400382c5233d01f60d581ad00ee07340a9807c839b01e4054807700420e640d5839d035e000408282c503aa07342dd821c80fb01e40548399073a0b8c03e821d039d01f603b8021071a01e423580a9063a165c0d881ab0b52167c1ce85bb03aa000424684490522023c23980dd0b96038449680751922325c03e851b18fd12362e4916c88d701e4054800f0b8e075403b8021035606bc246441b8c6227dc69940798c4201e43b9807708d6184c20d841d035606bc0008107078e231220dc46b035e0004310839903620e742da841b10d6011410b81b10b52167c0d78929007e2c64228441b8c4201e406e841a8ee7278c4f645b58c26172c2da446b80ee184c212846508d518c60f781f31a2d11ae03b838d0356184c2118425000606bc08385970b52167c38a83cd0dda16cc318877280f306c40d5839d071a014c047809108d618841484077836206ac1ce838d0c4226bc03b8053011e276c048407781ba0e741c68621051e16941cc81b1035a0e4c2cf81af00ee218c01f8007000a134412e89df00f2353c64b8be1196e344c136824515da2464061899e9157269c02f88aa90c7188420dc9df003627a217dc09b048a227a03cc69f145901de03b89af07260e74131860904ba18842d28399224224a42e588c50db2087417d4077945e0e741c68621051e26bc0018415083601dc34f8c9680ef282c03ac1b1035606b403b886300ea2ba402e89b680eb01d403c8a72945f18846a08a2d8036328a4d7c6210b2e06ac0d6859f01ba14dc8ef804f135d282e34f8c66935f26bc4efcd2f0d3e35024d7c01b13e124b64968c6692eb16fc31d449f8956127a462c1b1035e011a1b1c1b1035a0d8c4ef88c500ba2c0a427c5bb109d22a62e68ad890d70e640d8839d035e25d20dbc1b7135d16560008597035606b42cf802102a214da03ecc911912191c64d4077836206ac2ca807710d6018c440807d113d21ae0d881ab035a21ac03e886480ef06ac0d6806100ee017c4b745959152017c2ca48a9836206b4454806310e11b9633d8438815302a45058393073a174c3724a21987e286e34f8c3089f713ec66749b998f6005460c497d8ba62c6249ac939126a1b0449e48ff803634aa45bc38d10111f3607b80fb11fd16ae5ad85368b2b06ac0d689b900ea25f2054c393073a098c50580a9073206c40d5839d071a06bc2d58b190b96173c6c282911a7632fc6c8801b193e025404783c9079a00040238107187a087417b8cdd022207cc2ca46e7836206ac23880908153282c05481b103560e741c6863f052202541c98263143606ac0d78107079a2c62054c0a9190a007463d80dd13e11b9658c826283831b9c3728020815328842cb85a90c7e01b4239839d071a0a440d581af01ba04140e082cb0f9a02a4198801b1a5634bc28d8ce28f9b165c2cf9198838322dc5058243036206bc0e481c1008a1f3411387a515ba0b1400d80211a5614443754a21871a282c50dc39905ee45ea45bc3990726) (ReplayFast.packedGroup 6 0x10ac21488e118dd0376134807d002a06c40d581af01ba338461384090fa645141d583d7009a077c52780ef1261010611b8075015201f400a85a9073a000412b884f0bd23054613842b02660104124869b1872181c3ed4257846e01d4054807d002a095c60a8c27184210ac122813284af000411b8075036206ac2d4839d035e0114023820d07ae010434d88e1047a10ac06e83ab0f8e44a4395840908a6025413481df04562b345bc423d8ba60e641c9839d071a316c637877d18a508de03e8019192201f400c801d190a005460c85e919060e4c1ce81af188610ac47082671936093448e80ef0291073600a81c18032306208bc11710a905260d881ab035a289c4b7805f1101050e00c8c8c826701f40d581af123a03bc5134117835a06bc474805f123903e600c807c81eb18148bc40dd80fa06ac0d780f501f2241203ec02500fa037418240bb85c6205203ec02500fa333c05d8ccd0856312a06ec07d00ea00942e18ccf0176109c0548c4b085a228c66c407d80fa00940c2830480fb009403e8053189602ec666843719b216f430485b30ba600945048c7a80fb00940a1806d0176109c0128c4b199a10dc66c860904ae009462580bb199a10dc66c85bd234a16cc2e583c900f902ee01280dd199e184c01280dd199e16a42cf81c118f602ec66e81170292282409985d100021194210915d08a1052601281c118f6073401280bb19ba070463d8c4b01ba333c1228cc900b228240128243048a3324142879a822f00940e08304817700940e08c7b01ba333c05d826904e2332402c8117047a090c099c025002608dc0e68c1d099a333205dc025038231ec099814880fb01f405d4251848a089a0a4c025189603746678cd902921e940fc8cc9022e052a0a4c02519b2070463d8c4b0e8e05240e68073049a01a20a4c02519b20e740e08c7b18960e641c9838d029232748d9867b1022201c313824d0399052601281c118f616dc0a441c1804a03740c28cce822f009406e8ccf022e050e0c28c7a822f009406e8ccf002630740028ca5001233340038cc50c2e05f46618143022e12ac6694117804a03746678617002630740038cc5001233340028ca502fa330c0a184a907260e7408b831d0ce604cc1334149a34a28220a1c02518961b6c66c813386ae282208bc02501ba333c0098c1d000a3294625817d198605740038cc5094a144409d876914121d042e9806b04a209342de8cd881bb009417d8cc9080202a40d881ab035a037408b809d144e268c0a1809504d2089c3d28add0816144409980210662330a0a1c14308e2045a0a1c02508020bec08b809d0286331c06e80a919920e741c68cdd052209bc574409d815206c40d585a90b3e0e7422684490b7a181c38186350eaa027404a85cb0cad050e06e840105f602a40d585a90b3e050c30685d102921d542248a268287100417d80a90b52167c1ce8143089a1124303870309ed050e0128cdd01ba100417d80a91992050c2e9828c828716a41ce86070d322c3c0a181c116290a3620082fb015203740128cdd07320e4c2d4839d071a16cc0bc85bd193a1a6c66c816b8cf62c3a0a4c11701ba100417d80a9004a33240d881ab035a16a42cf860d0ba20a343aa808f012a112402784531346330c098917c822f037420082fb0152009466481b1035616a42cf8c7b09f6183408b85d10eaa11240b54117804a31ec20082fb015233240d881ab073a0e34663828f04da227c0a48a2281bb009462582fb1992100405481b1035616a42cf82450492331466c85c50c0e1c0c4bb863b08921d5406e809d022e025418242fb85f61444197802085f701d40128c7b05f633641cc8393073a0e3420587d50fa6053c1d98615232646941b185cb0b9e331c64e879719b90ece0128cd907320e4c1ce838d0b6e17142e18c9d198a333427c824d18950d8e01284570b9e337217dc0250b7a01d463d82fb0812115c66e85cf23250bee01282fb198a0d8c666807518f61c0c2de81b1035e1f4c3c19145075e0eac25483d70d6e0b3c0de81ed009a004c60e4363804a01d4182c23718f50bee38185bd0c1610042d4839d111a0bec3aa80dd0bd626c434d42fb8b52167c22487a684e70c7451240dd801e171c0e880dd0151073601280130399095e012842b086e333c88c8cd8845b06ac0d6822c846f00940d881af002600fc60e422d809e05420e6c6511411068649c80f31709045603a839d071a45bc344832f022a062e01288b6822b464c3008393073a23842e2826681bb095c4de40bb836206bc026802507320e4c1ce838d183a331c64e8c4b18f602ec0f9809b112502ee012839907260e741c68c1d193a0f74666407d873206c41ce81af12d2087203cc61511ed01d60d881ab03ea0e641c6802505ee00f619782cc804b165c2cf807502fa009403c801b007a0cbc03e80211832221423380dd0a6d00f603c801b004a00f41eb8075000201444628c1880fb01d4197803d07ae1884462886b000218048b787b1159101e631080dd13bd009601e81b1035e007c01280270046214c310807507320e7410a821d0b9616ec8c9403d81ba01e44f8807500a200f40014079802601d41c9839d01ba01e4510800700fa165433981650f62099a03ec32f00e900f600081ab035e041c06e8075036216a42cf8885011e0f1c1e6803d030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128a010c0210545078e01083c483b3008427741d180420a1a0e6c0210e5d072e01084c6833300840cc41c180420d820d8c021067905ce0108172835f00844b841ad804226120d5c021082d068601089d0832700843a6418980420d620c2c02106d105f60108a8282bf008451c414b8042096a0a4c02111a5050e010865e825b008414b411580421c9a018c0210061035e01080d681a7008406940cd80420332050c02101410236010808c8113008404440f98042474a042c0210109010e01080428077008401d40f1804216b41ea85711456128c202833681bb10ec06e80e58002108206ec3e708762e8c1e0408f8042014c1e78971084901f60278193197501d6186812c8083008400483ed09c20f3c1e985ad011e0f0c89280fd090e12cc4b34021804201040d881af01e10086010804f00ea144403e407580ea0082047c5ad103d01f6010804100fa06c40d581af002a00fc07280dd184e06140278091011e30b4229826919e20c7411640f1807e037205dc5bf232d02a627989c6813b0c7409d405f8b7e11041c180010781009600491f6804301042d4859f00be171c05485b3013a0084012883908262c6422640258082017c04e802107320e3401285c701520b3417b85b30b2e167c0c48183083216aa04ec04100be171c05485b3013a02ea054c0250ba622dc020805f0b8e003c1cc81af036200fc2e9839d0b9608740e880f1015208c400140f18082017c007814b008206c402f800f0b8e0e640d7803f0ba60e742e5821d03a2173c1c98263028611041e5815e813b16c411982770151017e0d78041036200fc01285a50b2e0e641ce809d09ca017c10a814901f203c403e405f80be165c01285a5013a13940d78041036200fc1ce85d303062b9428e8285157a04520a4c597004a169427281af008206c401f8399073a0e3417b8215029203e6572841b186a30840f88c2280bf165c01285a5013a13940d78041036200fc03e8399073a0e3407c82f7042a050c30687b701820a3c02f8149083607020a4c07d035606bc23d405f873a0e6410a807d00be0524078c0f101f603dc47e414983b2106c61140f180fa06ac0d7891501e2287a0a1c399071a009417b80410b2e0e7438a8291035a17f40a181a102fa0524321805e834316941cc86d9071a165c38a807d0342252459a8b851572190c2ec8d84834316941cc86d9071a165c38a81ab034228d452d8a570c861b046c841a18b4a0e6436c807d035e03cc0d08935122217646c4414380fa06ac0d78143126e253a0d6c5a9073a1a6434d81338b96038202fc07d035606bc099805e829301f40a48d3a82fb01f40d581af129203ec07b890e82930bac6c8414380fa06ac0d7894f01f603dc485413380fa06ac0d787cc81f3165c01285a5013a13940d78041036200fc2cf839d071a174c572851d01f2008429b818511a20a5207cc597004a169404e84e5035e01040d8803f0ba60e745728399043e07a4162875500820e642cb80250b4a139457286d90b5e276204ec041230a01042d28597073216a429780f90b5e185430686df097e1abc36c8b1d07d611cc04e83bc81f301043aa85a50732010407786d9004a0e342d685d310121b8c59b40ef8b962b62051c4410c1218ca020c0410ba6028c0c2807d003a205a020c59f0b520104228915d014601042d4859f0c121142072c07d036206ac00e801501ba07d461140dd839a01f2051c9ff008101d60d581ad02a5017e51e80f11255010603e804102860614020807d036206bc07c8c8d00ea02a40518c5f01de08f406e805f00c6215206ec1b1035a06bc11e88e900c22142051c0410292317a020c07d0032010439180a3030a31fa051c0a300821c8c06e800100a604cc0be80e50b4a0e4c2cf81af09a2062e17280e881cb01f401285a50b2e06ac0d681af01ca31e40ae88f312fe03cc27289fc82fb06b40d784a903ee039463c41338c2600940d881af0a5e1c3420e83c7008e26e206ec041044603740c28c9681bb01040c289128147010407c818518850106020818b189e05f4051818b0b4a167c0548c63188e04cc26881e301ba01f40d581af085225440778a74826701f40d681ab0266072a051c18b02fa02a462d80a318c504ce02780191885028e1cc8393073a0e34051809f18a631bc21482470265062e020818b085610dc6768d7102fa02a404f418b80fa08dc03a80a9047a03bc0a4c18b029108f60d681af047a23c211bc07d008200640d581ad18fe08dc12b80550c05095e03e80a91912007400a8c85183217a411e8c8301de09140a4423d836206bc48e805d10b508de03e81ab035a06bc4bd80ef11e1062e0d881ab035a062c4bd805d110d062e0d881ab035a018c0308864822f179c36c40dd98de027e2de88a2808301f400e8015046e01d4054809f0082037462b8c150bd2238411e40dd863a01d403e8015003a0e640d581ad07260e741c6842b0d0603748c48c270bd2341c12688e11aad037618e81ab035a10ac341807d002a0914124818b01ba30844be8c3881bb17a44708d1a813f06c4054807d002a00740d78d4b18c630b469585e91a1e09140a480ef022d010611b8075015201f400a801d0b520e740208c571a46308c2158133048a09246818d37000e181c2e0809f0c6e461c34d4041836208dc03a81ab0082023c048845301ba) (ReplayFast.packedGroup 6 0x126c31a84270ad20b3c30c82c505ca093c198832b0336051c086853705b20424220829b057e0ad4160804d01521a7c07b40a9809a03cc05485a50c1602b434f8dcb1f1e3e742098f70812b027c30385bd0e0618d424886af0ad202542a5857300861b5430285b281ef377c7e0900108263faa04ac09f0c0e16f4381863509220c5450c8371068e00ec348868f0fde16442d1402f8b7a181c2d986070b7a1c0c31a86af0bce00bc37a86050ddd00be30b8569068e0c742de87030d5e181c31a85e7005e134c04f84910cf21b3418a86190c4214442a586e9028e128c1628331065e0cac01d868f056a0b0407d85fd0212043404a80f7022e3d7c7fd8ff71fae3eac774875f04e21e7c3d287fb029e1db42ef864d0c9604f409d84eb08ea1b2c0b082fe81ef134c2fe85bd0e061abc2b483150c3203dc08bc6d909ce142c079410d8a9615c48d540fb8a1e05a40868575008503de25185fd012a04247748f5f1ff63f5c13889251666030c4d940f381e603ec07b89071206239c06c890c81e70ccc08b856701e616d4497893312761c640d1c4750725045e5288a4d14b203662b284750e360e4a017c6070b7a1c0c31a86af0ad20c54017811722e500be04f86070b7a1c0c31a84910d5e15a436a802f07220d1c34d86ef0caa16ca017c5690b7a1c0c35786070c6a185c31085b30b7a1c0c35785010a16143c36a84e7013e152c3038635092215a418a86190c0a1bbc0a3802f0076195c0d583570d360dbc31f80d917c62f9458d8b4f175a256c4fe8bd916fe29fc1a2829d0a8e068a06cc60b01b202b45028a0713c223d44d489bb13ea271c4c08343053a068e23a82f9034502b60d280c3128e258c4b089570e321bec1cc8844805f0a6c15f82b50582169430580ad17662c7c4b08adb11be2814181802f00ba0d040618bec815b1c6c37d88411086211c3f48739095e02b447a89a9132a26ec0d383430606208c1b38a06815b030c4a3891f10be245402e8483015916965f185a517ca2c6c5698b4f12b627f438d834306060d9c62c818e8c430c54303855b14320dc41a3803b0d221a3c36c85910fdd185e17285688c17150c2a08a0481b312bc3f287eb1092211437d8a8501b22fd2302c6070b7a1c0c31a86e90caa2222264c5410991180e2b8852508b6010a1e2c7dd0e661f4c3c1824714010cb601e817382e60d7211fc055065a29541e2823e85b30b6416f803a8c0314cc66a8829066247a43558bdd0de20ddc30689be8bfb15d40cd45f78c2614bc20e45ef9c82092478845db80a606122aac00700410b9e2ed82e688c7174c0f341538a62015c20f846308b61294253815309fa1554021421f87d6087a2f6c70323ad17ae09085a889af024426b80928bd3000410ac5c3042917661388af1173646ca2e4c1ef03f63de22dac93d01f6243a2d5c4830fe916a600080468b4b06a40d288728b471c4436c83970d350a566e482951b7d0c6e287831b0db10a860168029128901c61a887528047008c15080710155167e17a83588b2f15e42ad459588c20f9c1e745698b7a220a0a1c143180113e627084f88ac7141c3528d350591156e30388d6835f10740d783d486b30d64164453f9ba200646d840dd88b6037216ec2dd1575147602981888a1b138403a84a28973137425c804282870b840a182c885471b8c15144898912125c048421f8b720f4c1e8821f0b7211ea27dc3d313ae0f4227cc8bd01a615fa082c121020911b627f84a2851f11b4147442f85ca0b22145c69f1c0107ae145842f06ee07aa27bc69f1b4d0b5617682d4806f014c01b44f3894e13be25183d5145615c42a488bd0085133628685090b4216641bf844889931bf462084ae83570d1c0d544c78ae2121c021447b8aee07320e9c5b900120cd45758431030213f42a88577043e010a0a1c36b03aa074c185814288ef138c23183ce88d71a7c870445f88562d1a22cc9d30a120fa41894433886e09243144425865e0b2c21282cc83972b9458e83eb0aee072a1a6c5c30d6e003416580eb069a472c2ad42a585ca16f438184c90d6d04562e78465022905ee238830502f60a92212c30902ca19cc3e1803088370b145ba41e98ba607a20e5c00d07820f0c24381ca8833184c8d24417886e093421f419f885220f20a9c153033e055a209c3dd03f627ca1fec4e101e10f96134877481e303c425343c98b5e0b1436741c1894e070425243c785ea1c821e2c2cb0f1200c2191c05523d205cc191411388ee1914089916308b10eee19586f706ee0b321d9c43107da2e8a010c02122f50e7618c803a873315a423a87a8872706942a38b5f031d0e362ed83e4870715d40ce4369846e39d480582492029067e1b7819e86c71544247804286c33c6c490909286b307ac4e688eb059a0d5e1a3836d00750cf6126842d066f19ec219430588e20e3c3db42fb83f61d9c50a42a389421ada14bcf6903e63db214ac1f11b810a3e22f8042851b2f540df410b82160672143cf6f0492395212dc38b04b9095e1228e9c847b3a1c2148e88846f08dc1268245206508de74082471cf102b601680ac8467166436c42318c660aec12e41e3801a13040f1422d8ba6060c5158571008501d6083810d0a1201d2111c5750af6129a105c207041600ea10fc48707f20f0210ac4bf03c507de1fb804883eb184c3ff41e383c6)) (q (ReplayFast.packedGroup 6 0xc7411287a51b0e0d5c0ef83670d3e0b1400c8e6a85b709fc15987a51b0e07641ab81df06ce394434f8e49058b0ea425484c308b216741d6427f86ae0bc40ec834084070b2c1b3832f1cca006472141d986ae0bc42d782c505b21aa413f8b74833f091c57081be824b399c0cf8e6881030d5c17683670b5a0e9c89d8203000e020418882e105b6076409243118e4a04fe39a82ca81c7006c720404b824217ac02582bd00fe085c1c48311027e038a040d13b040602021bfc3d703190de61bf838d06f10ea625285b705961b8c187437f8b7a0ea474e837f07263afa1bfc5bd003a0dfa1d4c5bd07261dec1bf85bd0b5a468400c8e4d138a0e6616c8340871b16f41c68ebf0b7a0e4e34f8eca871b16f400a837f87fa39ba1bcc5bd1b490206000804b008a0204159873683530b940d4407180020cc441487230a6a01c40ab436f8d3e3b1a120c23f0ede090400d8662848308fc3b783670032199211fc23f0cc614e433082410cb218742b5836f085616b41bc83718e7a07b43d281e704d2094211fc2410cb215ac2d6836f085608fc330873d06fd08fe12086590ad6005c1b8836f0856007433283fd0cba01441c0865b0f7608fa1bfc7a50f1618741bdc24514010de62d6836d88561d1454f42418b5e16b41b68663003609021b6c36d0b5e16b400c824086e316dc2de8e34847f08fc2c6436f8b7a16dc761436d8cca0d9e17a835684831ffc3b7423f8b5e0154120823e86c70914114412b825605c2187c2c90d660c3c1d0435b8f9630ca1abc5ad06b1019e3ad815d00cd0c7e254831e8417082c0f3434f8b5e0cbc042c23b010a0b2a1a6c45704e233c21a3c24908710d1623281a4868710b40ae861e86832aec164833b85da00ea16bc2dd00760b5c17782c886731a7c78943338d3e41a2192c46900850c8634f90868637184c3aa43158b320dfa17cc315003a0be218ac2ff1dc2005c6d442ff8036006417f4303803a006c77342ff8026373a17cc019002a36ba160c48110260f4208dc577023611ca15cc5ad07a20f5427f87e70b2615e42b783f30a750ad634f90388563427434f90a485431a7c865429f8d3e410214ec69f21f50a6e12385d8852f115c2ec42958d3e43da136c69f20f103e613680f91e2d09b64a0826d04e2428a143c51f0085097e254802884a7173c062424f8d621adc2838d34846709d4363422d9c920914786421f8a9222f411641eb8ba6072e00489e707da046c23d83d08237046c59241ad8f2200a20d5c5d103d5023e233808e80fb164c03e41a9899e0d320d3c36d035906862e381a0834b17444e141a38b8a193a011c483004506762dc81ca814716fc051419b8b9e2dda0c7c32504a506362388be882d314141b141658b9a1c2a0b0c58b08c505361dd882e829310a41239149226e144c3e387cb2252200465c8229044e18a40dd81bf06b60a7c19d86fd05fa31620a3c5cb043d04ee2f78245048e393208ec245049a3ca2079c0f3008d045e245847281f303e479b410989fe125c02140f984de3c82079c0430a0602e405b82bd0291037e1bc829081b300a422840ad850e09141238e5e81530ac414840958142129a017cf511c9e10dc79b40298e0615a42de86af062a00bc1a78029057600ec19586070b7a1c0c3778713012a179c2d940958d36168436c40298c0e16f44c18028806715d41b7814d033900c62bc87e08057121c26380f90ab500a62b485bd0e061abc18a80df0db2164430385b300520dc42e7871480531c0c30385bd0c6600bc2b482e50b66093c35787bd02120c5406f80310db2139c2c885a10b3225cc18d834f0dea00a40b2825d0716173c3a54029831a128c018834f0c0e186429b812f23d217741bb841b010a00ec31f85d10892265c14d82f7074a01340768029012a06a40158991131e264c4ca80a9133500ae015825f068a063c41d88430f5e18f405680330186245a056cac115560d6c190402b95aa2b6c5688adf0a8600aa04ac86710a6225c44e80c3012900a608b80ad034e00a406c871f023a21c4437887b10e621d42b280f2823b030c46c88d511ba231c2b281a281b321e406188da80530c0c014811d0eba1d8c3d787cf0c7a00cc1f08b93167a04ec4f240ad81b202b4150802d129a251c4a589430a8200ae2b2802a81b3217c428885d10b2036443040ad828e257c4b288f912ba25644a5871b0a82063c2b283a90159051e2428685103620943d787b3071a24fc49388ef02770d6c19c83208213037c2de87030ad21abc3de83150c0e18cc09d86f5081e128c2d981090cce2dd48f4413b81be16f438186af0ad20c5436c859106e21c5433380c481bf15a42de87030d5e0c5401786070c661ef436c85990b22156c4b980df063604ec12c82b70572013425182e50a6e028c20a813d8022000a079c47501e5037e381860701bd04ee38186070dde15a4017834f0b7a1abc18a832b0075045e14a85c9052d03ce274871b0a8203ca086c5990b421122084c6070dea1bbc2b982330a6d03ee15d869a81ef152c29b8593089103ce3fa83a90df502b60d484eb0b5500c61bd803081531c6c2a086fb0aca11d45af402f8c0e16f438186350d5e00bc2f380e0805f15a438185bd0d5e0c5401786d8812b15042588c410df500be2de87030d5e1404285850f09ce164404f80950ab6152c30386ef005e) (ReplayFast.packedGroup 6 0x92c3e288bb028202943fd8039006a15ec33f85df12a6034446741af80ba16bc80c869f202205b429780f10d4e13740a64127a01a04460048214803f007c80a88e1002e402200fd0190d3e4044088900d07ba049c00f81af202e173c27c80151f4106be80c869f2022044480683dd024e12a40aa87c50ff619ec5a881af03da40240f4801505ea3e8223ac35d065e00f430a86ab0d5a461c5ba4127805212940b690150a2234348074111803e170c2f481e3097e0d545ad9187065a3d9c066901509b2138480b83e7024e3e8433d836904c20ef40888491124511b61228a2488d3425c1919024826f108c50e87de808f04dc02344658a121414023445d8076082417b445b9b4a387c2158e28888b13640c944438aee010a085c10b020d10fe216824903761e2c8ac874715ba01ac09a840a86af0d5c2d9441587e2010a209cf85224a3d6a203c77922a628521b2c60912e903761f3845b01ba0d94203405f8916125402f44078b5e0f021fcc3f907790c9622e832486c318fc1b04365800210842d883d086c30d8413a836482a7015c298841f224a054a1ffc50508d90fee0218501139d0fce1f98ebf048a42021f9c249022a3a2a15bc2b712d5054e23381528213014c26b810907a10c5600484ff09fa0c521f4c00907f602c402343e18b861f242a6918486b70f9c1ad83bc877f0f9c59583bf0b5a0d6e2438b24862f184c06e8053006e119c3ff889b062e023c2b785350b5a0d6c59580bc877712843df82a2874f1e943a3913c817b135c05e8cad07162fca189c26f0dc904a61f4831302510ace22283fb00121ae20bad1d9009e05d404882b322ad0e3644d854b006d0d6e233847708760f3c26d804286ab12fc01443458086028426f84a686031f741ad421f8ba6128c10f84a68363015c29881b0855b006400a8db0850f3e9c00c8ef683e7006400e8ef283c300647dc41b78bea1a720d5c43703e5057e8408e8b20da057c12480c6830b10dc063415fa10210dc7454115849a091c75240c786020eaa04ecfb901370064786407b8a520a1a039c443087a010a037c69f1ea501760c284650b9e183c1e888d1022a0f5c129916500de01cc02e807b013a02b404d87a51b0e0eac21b8e5b01571a7c730409d8d463e1203dc60f22ca0f5c2c0807b095602748368ea5205e10dc12680aa813b12ac30791650b660f5c2c0815f048e026c3d2879d0eda361c3c183ab037e109c21b82cf018e107473e8511013a0b2a0afc5f3202210dc12480ab82ba0e7203dc60f22ca0c6c1eb8581075a1f1c894807b013609241238e8b0d3e3a4204dc31b09fe183c1148227063a09a433884950e2e0e9a03dc38d0d3e41cc81b86db1d5501760398253022a01ec02e846b21b101ee129818500e63e7c34f8f9680e72344232816d02be17da02ec5cf0c1e16cc1bc806f04a604548b28261063611941e888d109fe06142c085db00e6109c2fb841d0a5a149423c8171008604241f8805d115612ac718904f1e8e026c0ae886880bb091402e84ab210101ce2e7860f0b660de41299165022a176c039811d048a006400d8fbd06ce419a039c5cf0c1e16cc129846507a20f5c03783ab0f9632e43e3874304820de48b2839f0b0244f480a878d03fa0b3c81281ab068a0d02037c4650b9e0f441cf82530c1e16cc08a916504c20c6c46884ff030a16042ed81b7003e0fc43e083a706fa14944c48705083a0c74213855903c201bc1bc86230cd6431c7c68f35048a01ca037c06f20d63a847c0902b1e420934039c15d12de01ec4d2406f82d208a43d2879d0e8e201c314862706aa2ec403582ad090a059c4218739015601bc0398a2887631a7c7c741e1a1de3ab481c8f8b218609240ae8c03045106de23285cf07a20e7c129860f022a4594130831b11a213fc0c285810bb60ffc3f6859b092a17dc20e81710ce2078437486dd0f460ec48778ead20723e2c8618249036d0ec614e84f50762004c77b43b184c2004c7228ed3023a06de0ae81b70d050e361c68ea4874f010c228856f08390e762f883aa871b430c86c906d205e1b6c7c241f3a34e07e20c2c2e50309038e0718e84835f07cc2f1411d8276390c08e8f06830b2aec0c2415f8b9e0f441d8815e830b173c0c2838d08ca183c1e8839d01ba0ec40d7439d8b9e06141c6846511a20f442c080e90c1e057c0d783f111ca0b220b4c249048e3a1a0afc5cf07a2123c0af81690aa215e42ad8450830b00040c2438d88ca160430780eb2386153c2ac841c8373091c57081b886bf45343ce4311848e10a421f82e1059e203c55882ca85c310a431442db85c61ad48bd82cb0dae262a162c3af23f21f1c1679129155e0b2a016c7a50f3a1d1c6c3878300d20eac01681ba84ff06fc8fc878b09522b7456284a480c7321c37e4061856e0e7202ec05d10e601844f5405d80ba018c465426786560b34165837707910896878869f21f9088e1af83790856101a101c2230cfd02962d780510122000c24480350149079e34f8eba83bf099c11d41b9848e06e2040c5ad0102079c103835705e2082c16c8aba83b3091c8ac408186ae0bc40ec85ad010227141a040818b860de430c808106ce077c73180191c81077e1bc81d904060d9c12381df1cce006472241df84d20764165831d040608941b3827f05660b6c0ef80191ce5077e13481d90596))) (q (q (ReplayFast.packedGroup 6 0xad61ac821f0b3e030c10880b3070a1df415a80191dfd0e167d280191de902ce26e84d90086111413e80b3071d00d610f84d909ba40348098035202a16cc1db80c3003e12a40218de107e2161c2298776869f0d3c1c24399a0b20ed481a435b820a0d6c06888e10b6e464c1cc9039209e1df481743a3a082416c3be903687330414104c3a30b6e468410f80d7018613742c3804309162084104839886b70d6c80843c580860fbc0f4435ba01a034407090150852030c08291a1073e405c23d900b0b6e034410f80d703d213742c38ef108e6114c138848b19c2208418e820903ed0c462e181ca85a7091c13fc1f10e5a450a0dcc35d079200f2082c105205209fc169814103710b4e08282d30e1e4082169c1b90b72041480480d101c2464c812901b05a62b62082c1b901a20414188835b20ae07c45ac917320ba416c19e8e8286b71a7c188810503720d6c06843b7894a128c36f87c886b745cc5ac8141209a414482781f106970cf473e4311820a06e418880e120b616e45ac919320ba40dc12391430f3a1e0c58381d31be50c460dc869f024e005c0e98dea85d7454c8a142d3897e16e425280c30a2214ac36f83c508161abc21383f907f5049e2dc84bf06b60332082c1b9203204141699013074a007c0938de0828305045ad4105a0320414169c69f2021041625f8aeb002e3782025c04b020a0e02160c42b0e790ad60d783b51f5906e60dc9041056a06e4160901c83730d2c0dc80d105a64064814822301a240dc82b81f122e6416c21482470e8a06ea169c69f069606e406883d501a20bac111d19303a3185419782cb059e0c24354841b07920b7c169837703a200ec288823b0576090c33881bf08a61e2c56e822285d703448b982eb204240941da901a85d70c4417583b7048e0ed482681f1103a06ea175d04f07fa0baa188c31107c10ed6123842907690c461db824706221be412782cf103a06fa22ac80304550f86827801d035e3eb21ead009202600d48b9916d2326405480b900b085219ec1b4c26f06d210e21a5c34b053e034434f901901c2416c81485b7073e464c82e83d5206d0d2e1f080d108aa03841a59021204a034c21482672036091c1dac3c518520b121a5c0e10b6e0e7c8c9834b076a40bc1ea905087a71d943d243b58b6e464c06b80c303d20c0465c873310560ed20f4c1e907a51156804901101a61152133d193065e099c404427f8d3e4082139c2c9059a0b3c13941b9837209fc34f90192052415c0f8803d059a40dc18e81d922e6416a23dc035232509fe13f901d20720b060d782c084ff06e4068917308f612148129021085200f4164901b059e091c13f4485807a0edc242904d209e07c48ad81d8890b0b2416681af059e0c74512824705d511ee8049011035e115600e8fa0876f40bc00e81af1f4909d63999142837303440bc80e1073e18540dc869f20ba33f467f9019206e40a4820905b048e05242149143093a45820dcc1790c2a0e7c07080d1037206042298275207e405c82c9035078a0eda13ac27507c3407481c80d3058300747d3427583020cd406882750302114c1f083b70fba1ccc160836922850f86812834ba09e034c175c01d1f590b061e2900884eb15dc1cf80d1205e40cc81b901b0582136421480c303260a4c77a844f04ea2cc20dcc39f0372409c0f7c0171be106e60bc861501c20bac6f3900d203a40f481581ef04de0b2416781b885d705e430a80e106960bac6f18de11bde0f5613787650f4a1de21a5cde5002e406a175c2eb002a3e8c7d08fad059a07bc18e81d885d706bc00b9020858340bc80d80d305d63e92108d1a1073107de16c82ca81d70fb4160400d801a170c172917f099e03ac1a587fd186d071e00382110302071c0fb80830e1104162f5810515ad0b062f58ad70096041615e830b042d012e1c08005165e0414271804a8497048417b40d181a21a7c82542338b8a0b8c8bd82cb0dc6093a0d3c20505aa0b8c0e782cb034e2eda0a1c00b028505be028832c8283137426c85c3097e0f841ad804281a303440a0904302de13cc2d684a3094e0b8c2b182cb0dc61ac20b7c0d1208613847d48021000e05ba068d00f208603442e9901f018600747d484e1224a128c29584b50086005c6f483f1079e064c00d8ef881a3410c0a09045035e3ea4068821f09b213741ac88e10186005482380431bd200e41f89049115e161c22984451df20a6c816919307920d72068d043203e06bc06841e9888a0f420d7c4e109de44920a0d0430282407c2e5835905da0bc410f84dd0746034c2ea862f01ae2e3406180430916208422e818585be2aea0b7c0151bd1050682180d301a300747d44035806a06bc8074035806a405c068870720210346334801f1bc203c420284dd0072030e29089888073010c14783f117d100d62de90150c5610a4334867b006a00e420487d3100e0da43134039806a16f480a86690cf618ac21480391de208cc204874f20121f5413484630ff6053c80c81ed014b192435d85e0807316dc2d6863f0b7a19a400f8de1058200d480a867b0c5610a420085c30b5e01441c08e7508963d9c0b7876b13de12ac061901112a60ff42028128806b16f480a86690cf618fc3158429080216dc2e185af0b5a114c22b84551de20b041e883d5003e0f5c6f08e75089606141d5824306d2) (ReplayFast.packedGroup 6 0x2a4082c0171c0102a630980370a5a0e3444d87ff084a014c054810508a10c5e2e587fe861b1a7c84642a58d3e41ca125c01104960a2600d8f0c84970044116c01b0671070687d839f103208920cac69f21bd05e67098e33103238c20b9c69f1b9503a600280e880231094008412389b6048c085413b802e04b634f8dbc805f172c4644011825a00bc0fa805d0022184c00d817922e604ec47d827f01fd04b601781f5025a07c400d817306363c820b9c1f500ba45cc7218f29086e0652096c1f50c26006c0bc8f2680930014024402f8022172c017811f00ba04b400b84f7048a09fc34f8e3a825b005c34f8e36823f005c04740d98c2600dc296838d08ce226c18b812d079d023e34f8e18805f01740eb8613025e00bc029889b08ce0e3401b852d0152010c1fa83cf011e0c5c06c402f8b5a0174008802f0862047c213817303e2006c08e819504fe23ea0cace431e560cdc79441738b96006c07fc69f1e9d00be2e5805d005e03fc00d8f211c8a0a2479b40ff80363cca017c0110b96017424d81d7025e0414017800101d205cc0ca81f1003604740dd878b0f0e1d1c3ac912901fe393c72688191c850656255819481d30b74172917f085e03a4195830d049500be2e5805d070205cc25581c103e2006c08e81bb0f161e1c6c39129075e1a7c01791431e59070625585cb032b006c72586db1e9505ce350817300363b4408e827e82e7006c76c41058b9616b402e80290e06158c35882e5020a163c2928a0c820b1c0c01485cb00ba134423c85a10b220fd450683cf081e027c07d89b481ff12ac0ae80d500ca14f40654059826a01aa008c1050382173c2e5801100a601640b981948023173c309842501fe004444d8173845a05ca008c1f1084e004476090db153e09143c58747227a3e641c08073802e38ca008c22d079a004413f8245002e3682008c61323ee00dc296842703e23a9419b90d9088201cc1528010879b184c01b852d071a119c0eb812f0152010c1fa83cf09b60f2400e827f048a39aa1e4c01d1fad08b600d8f25045a09fa07fc5cb0b9e3af488990d7048a450c07f84271136065600d8f4481ff1e943a3913d1f2a0e043b88e2f005a43b2054c46707e2124c1e7822f09ae024c07f8195015201321a5ce491e8e0cde1268336838314bc08281d70c2614740e084a7094a000427e85cf029b44941e683cb09ba10740a681990986124c02382f8820b184c0bc8105069607d41e4801b084a3c921e4c1f500363d1413f8247076f45cc7a343a99d7a0bae12282eb037d0d2e31f829f8e1a1374297816d0c261d440a64289848a09fa082c05d03ea04140b9c01b1e9104160fa805d035e006c00e8eec81a3007c01a80d1053e1a7c2e7905c81a3041401a80d10d3e05cc2e9902882e7415c80c8173206e09fc1228e8281a3007c01a8289003e4044082904d03e203441d4834b209d0ea600f8105202200d42d680290e0606b42b1831d065e1ac481782cf08da39f214fc5cf20a10a262e99020850f138c1e7405180822cac1f680090966116402382a723921a2a00fc035003e0ea414483b7065a0144000832f053e272c10a8286853f0a7c80e43b78b9e174c11085b1065e00f41ae8b75059e39dc37c84170e0611a21d4c3a901a200d4082801f0b5a461c1ae832d00a20a241db829f077f006c77b43b7859e07c48978cb900360c041dd8efe875300d4082801f051216c42e783a9053e40ea1d4c32f007a0d7423a8b75059e00a437c8e7f082e414a144c5d30512402211bc0c30e0600a42548563096a1ac4167828d0486027c2f684910142010c2cb809483df091421582c4803f007c08280350b6216b406885d30b9e07bc80d9023204e08dc80e8355075240946f18e77073307ec19e4237876a409438180290ac61ac420d8273048a39da0f7c0d1006a173c00f81050b6216b411b839903de0ea4815903f04de0b4c1d1903c875312fc59541ef83de07c41d482d3002e379c1aa8dee875340ac1aa83be873340ec25f8b2b002e37b211bc0d1006a041400f85cf0752173c2d885ad076e07c41dd8399079208dc13f43c983e20efe819833d1cf10eee2d885ad0e0600a425485630d620b3c20d8955059a109c195809f136a0aec16c43b7a06241541da826f0746414a1d4c0171be237946f6827f048a36621b4c3bf0199007e01a801f0ba6402200fc10501a200d4809900b0b6216b42e7901704de007c6f083a3202a19ec1b48427085210c48064369a02a0da480543a38e0600a42b184b50d62106c166831d065608ac4df87a50ab62b7428883bb01420d6e20683f108a60f3a0b9c03d02e6014415ac01b1e050a7e2f4832c85130cb4028801b1de1088e19789c90079072e381841a820b172c01ac035020a167c11185c303961a7c7d780151be5088e08280350b3e088c7d585c3039600546f5419b833612e40664223841205020e8c27d169900d60e8803504460a7a0aac4ab02a906de0c68289036e20c2111c0d1056a088c01e434f849a47e215ac035020a0344470869f074507463838035820a034401a9039202245cc827877d205e464c0e88358851f148425e4035820a00d413cd193234206e410889bf04f20d3a01ad17306b60344082821f06b2136401a82b5207640ac81e8247018608440598ef7052e40fc0d2c28f03490e1617284c30751)) (q (ReplayFast.packedGroup 6 0x1bfc17b41db8022034402d81db065a0d7c0b7800d05410d7e0b7917f05ca16dc09988f70dc21adc34f84a90f6a43820edc05b03b60d7c02d801101a20ea40b7869f2196074c00b8e18875305bc25587b5026611aa1afc05b00220cb60b7806e83b705bc351419f82de3e0a07fc35f04a1029e1c08e2e80b7029c1d4801100b603440eb8323105247a430082cf05d2006c07f81f1037a1e143c5912303ba0cb40cf8f471e4a0d847a491870b9e1d942e18b60833f004402d80d10c020c8c34f8f2d033e23ec7a991870b9e076a07fc0ff1e890ea612983b886d30c8c86b8829059e0ea208eca190062156a053c369014e0e7c00d801100b60344300811d079a067c7a443cd80360474008805b01a223ec0cfc829059e09bc175819f1c9904760eb801100b60344191829323d23cac79480171b62060419a81d30aee22bc7908473089e0474130842909160f7c58a40a7814e0ee602d801101a247a419883838c0e1c0c5ba43698022016c068801b064620a40998f23059e3cfc12381bf0f0e44a48a1839f1e810d6e8c39112865b01c479d421788ae1022091c4b30689016e00b805a82173b9477583b51dc501d689284e10a56128c085807515320e241c1405b8036016c0918217054600746d442a389c201da10bc12f03ae065c28682f88247048c02d8215a2e201dc1c2917f05ca0a8a091c1230012085402d412386d2006c02d81d702460cb479982171e42007477281af07fa16c42e78f3701f20b4c1d18f34865b034c00e8ee482470da400d805b03ae0ee409183cd042f00f41ae8309065a000419780f11012274c1c5821682470ed409780c300720fec7a58f5103e209bc00e834b1dd60ba489284e103ba144429587950246010c56e835a87f7181c8b985bd07460eec137847c879b3c9c0f8801d1dc606bc89284e10b9e144425184a922920eec2148f2887730da400d805b079a01e41dc43cd876a04cc069801d1dd50ee6069801d1dc50da602d81110022006c02d836901e20c0a1b4cf2f1e460da479e81f1060606bc2e78f4104fe0eec1238f3e86d3034c181434b85920b34167831d037a454c115433f81a63fca18fc0d31ba9049e2e58126862f005c71c430789820da210bc2170b0903c62708475094500e68c3840501e2137401c42d18d3e38b213dc71305ed095634f910e846316fc21841db8eca170c24c406f8d3e4352031d1872211016e008806300b601bc00d8f3b1e8e392421680171b6e0fb40e98f4503e20d2c4e08f490f162fa456e8453101504ee00b8e2480df016c031801b120204ec0ed806f049a10b41ca87d30e821e0c03481bb013207b426a830683b70044038413b83a604ea02dc063002204bc01481ad01de0cbc1dc805b0005018e03181db00363cc20edc063003611fa031c0630462092c0ed801b1c91076e008844b03ae006c7238e4d0a3610a468683d7003a005c0ed8e3d00963652118c063002208c412a827a856b0cfc264427b825e006c00b8db70702460c02d4255802209520edc01b03ae172c47b839f0c2a0a4c39e811d04c22ba43c581db0375095628d812f0036005c8bf831d065e212c02d83811b61092e099842f05ca16f411dc703049d08c6008823b00363cea07bc0f7046108ee008801b00e31a7c7a140638022006c0388ed71c923cec03186db0c823d1c16786070b7a00a438186b111ee158a031c4a900c600a47a3913f190225b2031c5150a3210ac64a8c99095212b40148f47227e09343a187470e821e1c40687d3037e189c170880b05a2018a038c01b120208ec28d842b00e21afa11dc12f00223b5425586db1e7e08ec07bc0f701df03bc0d6423b802212ac36d8f3f002208c450c82530f8e0c741978f412252447c791423180520c7c0ac418b85ba062a0f9c607065e095413d823a82b32864077c6070b7a027c3818327065e08c2054c42b00e312ac8a4401180e2147400880710a5e006c00e91251dbd01c60ac801101de02a4038901082b30044077824b077e4042008c15900e2056428e801101de0564212902f1cfa184c12285db062e414413f904c82b30efc15a801101de05640f9801b1c7e0174122829f1e0209fc2e58efc83e700747d54159856a00440eb81f302b10ad61df801101de0ad42979124856b006c77d40ef877e03bc1e6870681df03bc15a807180e2476215ac3cd121203bc1e682b507f60914207827f0bb61a7c82e440f8d3e415a1fdc613062d0ad621283cd0da103be1df80ee82b310947d240ef82b20f34309805d056a006c71f8f01048a09fc0778efc856b0f342074159856a0fec02b85350b02184c19881590afa1bda0acd1e906622a5c0ac43fb856a0f3400d801d1db90efe02b83be856b0ad41e6841700ae0fea20bc3cd077e0fee00d80171b550efe0388002856b0f341df869f00ae0ad21dfc3cd077e000c20b807107020fec255841d084e0ebc3e387cb225232e400d837b1c7d10763098423084215c40918602882f0f34038869f084a40da1dfc00300e20efa207c01b084a3bd21fdc01b1d9d0f3624d80a8811b0fd404640a984960f3400881d7025e036405483ef802e37e2054c0d900ba02a21e6c01103ae04bc1e683ef07f3005c6fe43ef80ba0e9405443cd874a00440eb812f079a017400b80a91bfd0f8600e83d58d3e3f021e6c63f00220e940eb812f0d3e) (ReplayFast.packedGroup 6 0x461c1f6843116563b342a884c505a6064c06a8eca8243004402d80bf033a034414a8045023a1a7c2e19187222a09bc00b807317ae38da077c0ef0d3e06a47b240ef80b6004414a80ef023a1a7c0d48e60823b09140fe817904fe1e1c34f801704e62b74894840d08160944229842704d20ecc0bd8e3a81df011434f81a91f39023e04788a11236004402d80bf033a01140ca81f1002e1a7c70c83ed0b8606342188b2b21c61544262833d0326438406ac0d5079d023e450801703ae011404787d701d61a8a055c07900b6004405580ef017e0474027819d0fae005c6ea411d81de004402280d1065a005c0f3824503fa1e2c3a3913d084e0b442e1843081df00443cc80450022005c07781a91b8903be0eb87d701d61b0a055c079008a016c0088ea31faa433c0f880ab033a005c70883ed031a434c2e18b2b0862132c262842703260cdc1e790d101ab051408e40ab808a00440eb877101d6058a03cc0ab00f200441508675031607c433e80bf0d3e3acc24d805b002209140ce91590d3e034418e843f035a43ea055c07902420354055805b01de09ae34f8e7281df12ac05f849b00220a540ce869f2292109c21480ef1d95035609080d50022079a09cc379230d03560088045095602fc02d8245067e03540688829033a0b3c7f9837f0519035612284ab00da057436d8757059e0b2416582e9063a0ad40f881fd01aa1e143c583d707b20f6c89187470eda06340ee8a9b227a453c09c8d7504d610d428b862c856b196403142958a22146c0688331053104962b18cb2824312ac24d8121123612ac05f804500b6004421583af22921f2c28d8cb901a220a40ce82cf225e3f62090c04500b600447ea90cf03e23a8c05f819d01a21b6c86880290e0616f407785630d62109c501407980f20ec4090801700b60a546cf800523b2049214ac18b048a07c48c091588317011414a412180b63f4c09080171c1d0486002812123b2062a055c42b02f20d7c6c382b480f3005c03c80ab14260b5c09284f685af284c00880d10a360d7c047812583ae03a2055c0790156016c00882d701a2013c0ce81251eb50b5e28d835f0d4501e600b805b002201e40688a1305ad0cfe13f832d8d3e442a03cc0110d8604bc00881d70d3e03a47164045808a0c8c03c42558b9613741e2413d87ee095203cc0450c0201e40d48079027a016c022804f0fae16e4414848d033a0b3c00b831f003a365a18fc2eb003a377209ec05b008a013c03c87d7027a0c5e00b8e12827b005c03c805b008a013c3eb808e80f304f403c4175832205d209eca13008901e603c805b008a013c09e42d7833a3d7215ac49d075d084e2a884d0824b0914198842b056901e6022882905ca01e4022805b0426049402d8045033a0074735412580b601140ce8125003a399a092c05b008a067400882d7095600740c0813308a604943b042d780b601140ce83a88427067410982d7003a3f8a16bc19d0662013c21583c9048a0ad61af81790a221d1c5da81568427084c0ce8829059e00747e987f105d63fa2109c19d10520b3c2158213095647e400e8245049a04cc7ed4213803a3d6c3f882eb1ec501e6008805b00f201120cec3311052013c0c888e306a2477a03cc82905ca20a41678079033a079c75a419d859e1fc4099819d219a0bac881419d833a084c17590e88427091425591f905d610dc886419da18243442558437069d01e67c18e590fe20bac7c8404580b605bc03c8127008901ce12283a704a10166122805904510116008804500f206740e985b9091a01cc00b8e131b422c74099826f048a114c718842d167d06760e9819c82f31e943c5837a81af0b6401d86ff059101e602d80790183172c06180d703d101e603c8213018201140bc8275802e386a0bcc045073e04cc2e580171c620f4c0bc42138182011402d82130fe206041fb845304aa01e413a42558b960952018c6ed00621bd213ac5cb218643c4756824504de2cfc21680e121dd084e02d816f0182016c2e583f70426095606181e88427060422985cb00220344022821302660fcc0ed87dd0e621dfc20442138b963a94099842b08be436439e8731022a1e2c406876b0e9206fc17084f1227e0ad20edccb90e66209a0e0c1ef184a0d7a060c011008a03040cec017003a0c7c7124163802e3842060c05b02de0114008805b038206743f8801101a201140609103003a0cfa060c5cb01c209bc0ed8245228600743d2879d01821d1c6c38807086e06ac2c48629075e44f427881630991076e75a801d01a639a20e0d0cd01a600747ea419da1ca034c1ef40c1a202034c7f8404583b6016c06081c103ae005c1968045033a13d20e0c01101a2016c0e081d7065a146c1af8045002e13da0e0c1d7002e0cb41688045800a048439f82d7042602bc02240c1877209540ed81c104ea183406083fa84eb076c12a83b90266070400880d10a360fec58e84530d3e103418b80170fba091c13a8e3a87f71a7c00b8e22838304cc00880d103a6146c24d818108a61a7c2068ae703810f7e00e81d31fc10ee612a801107720f3600b82d08773074c33a43a9803a394a12ac01101a2076c12a851b06be0ea425587b50d3e04cc76543a98a3602ac1afc96d0fa61f743c1873306f5095600880d103ce04cc36184ab0db60952196c42f22fe16dc47b832b0dc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee47b8404b801a0a24006801d1f72012c03c800d00a2420c0b7906d04de45cc840867b08520fcc21c40798b5a0034028908302de41b413785d50022075c00b8dfd1d1610ac0558f6b033a034403c908107e61b9203cc7030052097c03c40ab81d200148ec404b801a014400e8fb920ea17e40068e8b0022023c068816f0baa075c00b8dfd07da00245958431009615447b5817102ba15448369083098a064c1e784e3039a0514506849121020fcc130867b13590146006805120da01ce0b7828880a30034144818d07ae11c40289187044218340068e8b08560eac3e391290bf607e4129826902be19e43ba406385b20b22028d187001a17e2022c4611649003600e806300e60034022805b0156032406a805101b639c40c687b707fe066c73340db80a2016c02280c9076a04e4738405183e2016c02286010192004406881d7038207f4122843f0f0e09cc8ac801722520c7412882cb04d20b3c18480db00a20c7a06dc60d0b9e11c413d867680a33fa4801830700a103567ff818d0f6e461c1ff819b1fca0ed411f40c982de3f747ec818d0f6e07c41eb83ff03363f4c732842b15f609341298fda8157004430080d1008a016c0d784e1224a16c42e784a3095203dc06480ab03e2035475880110c02034489281af0b62173c02d84e1094603dc06481f101aa0ed40f881af0b9e01141dd8ec881ab0704122843f21f209cc8ac82f3063a1d2c41640ab8b9e43d41da81ef0155032627084a301ee12a40d785cf224a05bc8648ea9017f14444ea40798ac632cc320400d80e601e4022805b0022003406891d9017e20a4198804f00b3064414c91df0a4e036c0bb400d80b6018c039800d00f2011402c80bf9ff6019623882b9230d016603c804500b602fc02c81f11d8218340c68471230e0f5c1bc82470376076c1398785100a0ba489185e303ba19e41f2405983e2011402d807903ae07f41228179087e1e143c391590e8e1d6400b8273224644a418e82e903ba0b2c13482cf00b2035403280ef0ee203ac0bd8e3280cb057403280c90132043c182803f1c6503be7cc82531f2d0356112825321dd01661af842b00b102fe889835b0b9e3af40bc82410eca169a006c05b02de01cc03180790022436c7eb818d08e20034068804f0322029e2448174801b016c0c683d702de01e402290d703e204bc053825321b23a9408a842d15f6003486140a787ae01e4022805b02de435c0f88f85002e384c75283ed02ba430c05f842b022a0e72039c01100e60344300801100e6034403c8045014e09bc41491e9059e0ba41b481f103ba06d43c740a7802201cc068806300b6013c03c804502de20a419890d71fae064414c80a702a2149c0bb407380e607c407780d481ef449429084e10b2a048a06ac0d500e6018c097807900b600440b7821501ee005c0908e6509c2128c08e8d9c8243005c02d8045042a05bc0f8812f0c7e075c19e815d02423f6c6e881251fa601462df8050824b0eec8b9412180b605bc0f8863f008a075c2709125094614842b18171023a08642868e191332265436286c113390476892852109c212d408e834481ef05bc7ad841309c21444290852b238212a472b81f1067a3e1c4ea83551f01035603981f101de01cc031805b03e201e4022816f1fae005c7098ea5067a436405f90c307da16fc1598009078605f42378286817f4364215825f0e52255438181250051029e02d816f00f207c4752833d04964362039c06300f2011402d816f01aa029c137804503ae02fc07b8f61002e376473681c100e63f9421680510b7e3ff207bce6d0382005c7f283071bb102fe137863f008a075c0d783fd024203dc05f801702c63abc0288da282c70ed42d88da307463b0a090d1250a421444270826f008a07041228a1108a60f3c1ff834507ce0fc400b8e1c81ef085472e40a780b6011403c806302de03541378ff7014e3e5400b8e2f1d7a01cc213842b085a43b41189110814f09bc0eb8ebd04a21e946c38017014e38bc075804b21da0f5c3d540d5a1ae3f6427091250946144425480171d4e385402089d52189018e03c805b0022018c06a816f024203dc068804f002e18047f68e250702067207bc12f002e03dc022801103ae062c0b18eb90b9e06bc734416383fa1e2c3b6816309c23fcc6ea80c30071062e0c58ff31eba37541478038831706bc27091250b9e128c2908f911c5612dc1a283f10095058e25384a30a2212a48a788030ead03de0f8807900b600448818e25031a0f5c1f68eb521ca07f41228afb0f1610dc6c380f7220104868668fd521a6173c0d740d580c601e4008804500b6035406888290c02048416782eb02de4332090c0790022180475a40d582de035208ec19307e20f3a06ac63f002e03540f880ef84de0d2c17481dd0f1e1e4c3c1912908aa06f206ac12f03e243347ea8e11224a06bc15184e10082148429591c1033e3a8c86084a90db60eec868406380f20044022805b1fde43fc0b784e107fa433c25180630952005c75b8e27048a010487382c505d610dc13982cf0476441a03cc01d00f102ae761837901ea3b12047c04f0ee2067203cc05b02de01e4055808f01de035413580ef01aa016c0088121023a005c28d869f01a2377c02787d6824303bc06a80450ab9035605f805b008a00440ce812106de1a7c00b85c31b4e) (ReplayFast.packedGroup 6 0x423c85090611d2a3dd41a1874702f10446200801f089609843438109015210ac08583010e92043c89e8b0f1ef219ec7be410f8492093482f410ba12e070483341098802007c2258261211e428474a8f7502d210b40ae812b1345035601985d3043e0d644e280b505e2166c06a82d909760c3a054ce931d3a0ed4742405980b202a203dc03308ce1f4403d40f188a60f5c5c640ef88560914369407b884200dc21e852900f502f628e803280b3016401981b10a62054c05a81e9231a1292054c0a90b6200cc0298467006e108429484d7092601ee03d84d9079e0fd405e40a98066014c23387ff115a16bc26e81090a3e12ec054841e816b13cc26e84d9006610540f4403980723802054c5570f9102562158b3912d900e60bd8e38806700cc05a803880eb16ec4c1403980720be42aa8032807300e402e810a80870b8c1ae4039812a00e403a804306063c62021c075012a010a03ac03300ea069c0cc4075803601d204ac0b5006501d601980390b8a0b8c8bd80b50596093c37091a50129016e00c8fea806700cc02e818902da1c3408586130a5e058c00084d9029900ce01c807500b602a4019409580323f1a03ac0390066173c0d780a9022100ce07780330072138410f906300363c2a019c0ef09c2087c01c8033001a42b2019c0ef09c2087c01c805b0c0200e407784e1043e003403a80f10066424203ac4e100e900ce270821f0072034c00690a9032e041c2a9809507fa0fc41e7803308a60a6c85540ef807203bc78580191f6d03be08780ee8223006407c40ef807203bc07c410f821e010e01c8ee7043e136410a8129008600546da410f807208242e9821f06b222bc08784d900323fcc7f78271042a23840948ff10086101c6ea410f80323f540dc9192821714bc30985d30e1a05b43a8803081f33edc0068fc680eb01dc03a40ef8032016e78c805b1e15033e7ab800d1eb1010600a8e228073010405a80410072075c010800705f1032e381804c816b034c11991248067181c09987030066013620d824e808300e40068041009a3b7c27081b5224a128c784851109522754720404d803a00e2020c01b007303bc01c85d3043e0d6426c8d350082459417182cb0dc22daa020c039043e13642e981af01de066c09480410087087c26e84d90422030c103804307e202d40264041807223840204079802a3862020c0390ba603bc0a080cb035e09e40208079019e042c76f40cf81f2043c7da80cf1ba63f4c1388406821f043c1da80131b99043e0098dd081f3004c6ed40798072174c13c80ef0282006403c80151b7503b617682f102a200ec1a9841a81d3091c14b40418072174c0d780ef008204740748fe5076a3eea074c03901de00640ca8f0e819700e4054c21f09b2084406181a48083174c0d780e8807303bc01c80a901da13840d783fd036a44942518bfb0b62173c78b909f2146144422b86eb0faa053c10a847500ea423c07c91b307460102054c039015200640cf40a99e2e044417c4039807203bc200818b0b5a16c40db819701523304270912505de128c08385110a5614841d084a9021e154c0218215046611d403a801f07e20f3c229844f0916222c149840d0faa1f4c0a79151228a44dc85b8f7b212e3c7485d80cb069a19341d682710262175c52140a9831616c42d6803901de02a43818029044612a42b184b50d620b3c171841b059a0c7419589bf05b2156c28880a10d2626d40918427048647e445c905e815300e40c585b101de02a41ae803d065e0b8c16f880907160dcc0ef41b78a662fec19891e9115e1bda0c5c03901de06bc8b98267015302a47e58ee11f9e3f347e1845704e219ec45840a9831602a41da801905f2155478240398b9e06bc061803905f1066e261807709b20e1421782e5106501e600a8079055a05ec6d94041a142066c0208fcc836b13841fe804117f6078c03a419f85f204447e2403389c244946608bfb06fa00cc37740ef81de069c07781998332034c17c419b9c16004c78e4147801e051a0ccc007038e000a077c20901dd06560bd8015003236ca077c133024e034c2e580ef1f8a3f347d88267076a3f0a077c195024e172c0698133033202a41da80ee8333099c0c5419580323c120c5c0191e2905ee2e9877c82ef0c2c22e417584420fca0b8c2ab05cd03562c780d482c7017414f415b8b420c520abc5d306b105468d083408273174c0db412f88820d92092c61906f1048e30385ec81bb10ec06e400d83660032090c4d904a9045e08b8b1c823b3c9c00c8fd881df006478b40eb802a3812074cf4b00323ff206dc0db01fa035431c40db87360974157820a81ab15340cc84a4819f388400a8fe881933f04055c0151c0102a600c8f1c80f3006437940659bbe004c77740598a462622028c04b0022014403c80d1009e20a419891d900b220a41678331009e09bc0068017003a37343eb83811cc63ed47ab842b00ca12ac28883af02ae1f2c0ad80ce80f3012c00681d70a36005c03c869f1c0202ac74880a91ee101e6025800d04da146c34f8e0100120fb42e183c10786109c25484cb098a102c0c987d9079e1f8c88d406592da27543ee84a90e6600a40fc8fbc80a3004402880d1009e20a419891d900b217540068065003a3efa028c04b001a005c186800d03ae173c34f8e0104a62d64055908b20f2)) (q (ReplayFast.packedGroup 6 0x26e004863f015900ae004802b02de08b2015c63f001200ac0b780ad20c203dc782809b08ae1dac07140ad8c2a0cbc056409b81361fca056c5d3234a0d5c04ecb750d520b2a015c09d0c7e026c015811b066500ae04e802b0672174c2cf801301f102760048615065e08d4199409b884a0022015cdf500263c12004c02b01364194144802b013a41ec04d90650166172c070908120da3dac0049075003a3ee40ce80d10e621d2406a409b8056174c2cf8fb90136174c2cf8fb9002a03246fe402b854a00ac028c22d01b500ae06d809d0fe60144190800901b609b41f0802b066a134c0c084530b96038406d826f013a1fcc14a840d14221f6405687e3093d036e199802b02420ccc064c5d300ff2714108402b8056005c145402b81920cca004c09d024e00ac0e980eb024e002406d402b8012049c08280f48013027403f8009020216b42188b2b0aa216c41f680310c7e00ac226410187da279c0ad84fa80ff0024093810520ca00747dc40318b26168427285948013049c04e800920ca41ec05981d307f1002631f808f013a04a42d685b1020a1f5c1f6800908622cac2a8807f03260f3c271814502fa00c41f486ab02020b2203fc4cd08ca136c03f810682530c44082c1270d3e04148344127813a18fc055811b024237f40098f0c824b004c700411b8ba60fb400489e70236161a08bc5d307d622a45728b1d09f615dc08b8a78815702ac085c09d0ba6167c7dc8003002a37f206ac3431d1502ae2e9859f013a0f54001869f01550276008809d01aa419204ec10b0ba6167c04e81218ba6167c1ea8019067103262e9859f0d3e0322085c0110c26042a03ec5d3030601f43f3411d8ba60bd41e391b519dd0446134808682171a5c06141098ba6058415f873a81fb2b744b640f98032373207bcf6909564182031c38900c503d60798f0c80c70e5c177806281e7006c83240eba0f641fc025906481b71a7c834801b1e25035634f801120d1034e19c8f0c819f014c19287f6819b0c3484140c386664192060c61503fd02fe00f8ead02f63afa05ec0bd0ad902e62b0813880ef10ac2e98076811742bc34f90a6808f00241f6821b098a011c24980b9072e0af45e482a6807f00241f6801f13ce0f442bb84fb0b4200fa041c69f1d3d00fe281859901e500ae2a884c500561c0c0be83cf0ade00c2001c00907da007c0bf85870aee056c00184e50116020c3908101007d02f656e880a8167012c006907e810f19ec1a3407786e20db2019c01f066a0fdc0c085ff118608340b28101010d007e019816f003e138425380d3046601da050cbd110ed01de00f83fd035e16c427084a70a42128c25a83450066064c1e78495091e222c1f883d7043e02f406987b700ee028400680171bf5028685490911c0e42b483182fb215501de019801f09c22fec253821f00ee148425184b503260d141e7848f07e20ff40d785b1092a222c07b84a90a2202f4050800d07de45244ea823d1d19028608489d50141025e00e8096803f007c0938601016616b400f80330bd212fc0618b5b019a111426e83cb09ae124c1de40b38282007a03cc0791fbd02c671680151fe902a600a8da6812f0054706401f8066007c04b85cb09e604840d384bb05b5025e00f803300b208cc25380330c0205bc01082e322f626c4061800105960dac081844505ee025c1cb829080b32f2c16a91a10076174c4c3401f803e05bc019401f80b2007c0068017003a3732048c0171bed016602c80c1006501ee2e5835905da05dc01d827d08c5016602c801f00f637d400a8fb080b30164048801f015202c403d8fc71f96373c1da83dd1f9a181c2de82368163007c04880a900f6005470381c11b3502a6054807b1f8902a6075807b80f600ca048c03301223f0c03dc5d300f6087a048c01f002a380c10f80331c06174c03dc359018602cc108401f806604f4048801f00f6003405f801d1f6e181c12985bd074609bc7df407b80f600ca00fc091015202c40eb80bd001a180400f80bf01aa0924067801d01f1033e21b81d706021d2400e913d042a033a06ac01d1f7902fe00e8fb281630244006801d1f6902a6048800d003a398a048c033027a0242050c0a91d2902460198091014201ee029860900f5028604880a1016242448318e97048a186438e825301a902c604880a101620e0405f80fd01ea18040e08607003e036c7b440f59ee61804303801f01b7094c2de87030052013425482c9059e190205fc0b1012202847498033024a03d4300860701861c0c01483a3009a12d413482cd0326080c04b40b18122028400080db01fa066c058802902b212a405f40fda11e418412286190c0e09cc33682530195036e000809101423a4c0928e8501ea066c058809f0486035630380b58e06013413940b1821a03f44d5844907e2011a050c0330ba6087c1ac8561138a1cec05a84dd05e2166c06d40918216035402c803321223a5c85590632136100c12482c50952128c25284d919aa148413980a1042a040c22280b107e215142d480908217100406a811107020474054842b02160c040878749025644f4094412b9ee60ed47b4411d88020474094c601003d044620080d500660004027801f033604440c683d7023a02a421583ab0f8e361c3a191290252043c04a913d073a04d41148f728253425c0bc9066823b) (ReplayFast.packedGroup 6 0x2ac031803b041e073c12182290f4a1d1c09d883f003e01f400b8dc71c6237ac1a18da0814b1554058811f014902f66e18e170f723792058c0b1014a02f40108007079902f617185c522f6093c37c82cb063a00840038001107e01f40eb80bd0486073c18588bf043a0af400b80b90126114c0b984ab0eee1a7c71c40bd874a08a43d2879d15ba201c17080171bde116c1ca40a58aaa26c405240b1817a003c05883fa817b007c007827501630b8c2e28007134202c40ea40b98d3e006a058c2b70595029600f80171c2638c47128e2f1b420294719400f801e0082056cab7056e25e2055c17705ee061c1cb82628153083c0e782590e0246f404940a785e60cac16640a5849210b418940a18c3627e41a1409d88ee05f2043c00103f210b440582690cde2ec2042c6070b661c0c014807f013e01940e48b6b0a0e13442cd854901f619542ad40818322063423880a680ff0434109407d8b8a050a03dc51b0c8d006e00d80171b7901de2c78591019d01ce1d280a080e3007c27d4031803e00c2032c607111501568328003800600ca028c06500a20152032c01f00ca00cc07940658066006c199405f83f220dc2194039865e07cc30687030dde1c4c0fb4033806600fc01c8055803e3c32019c039007e006402a82f5003e00cc2e7835880ab007c7dc4039807e0482019c03f01a601c402f803f0066042403980650136420c83a8e8b00720e0483d8055085641b40738243024605d2032c03f061a00fc004838100aa0474032407380e200fc03b809b00e6078203bc03f061a01c401f800900ca01ce17a8447078d01c601f8071002637f2038c03f0d3e0492032c01907a9017e01f80cd00b706a4004404593f60d8a01fc01f00be01140328f3b007e174c02d8f2502f60eda032c05f008a00fc00c80650ba6016c2cf8fd702f623847fc406580e63fb202fc05f00ca011401f80710d3e05ec4708f5280bf019434f8f2d00b7174c01e832f00b6185402f4065807e1a7c03b80650032174c0bd859f11c24012032c69f00ca174402d859f00323f7a03bc69f008a00642e9859f1fe9019634f80ad003204747ef405f813a464a022c05d0ba60194022803f00be167c774405f9e92174c2128f250c260d648d080ed072245cc4668f471e8a005403b8db6808b00fc032801900f6184c022805f1ff501162e9859f0c26469413888e10bca3fe42038035008a375a03dc0650032184c212805f1fad019602e8065007e174c30991a1084a167c1ac80ed07221a7c7778f551e5a23dc4708f4f1ea600546de8077808a082c21b811080cb00fc00c80770d3e174c2cf9007119a40044709005006a011403240778032109434f80731fbd017e1b391a480af0cbc19181ac808b020413b403f808a126402b85d30b3e3ba401f80151b6d015e2e9859f0f42015c01fc5d30b3e00fa02bc0150259011602285d101c2015c2cf805e80af174402b405ba3421834142832f010a23b2022c04500ee01ec2e6805a80f717342cf811680ef011403b85d30b3e01ec00c8fe91fc23f9422b829b11c23f9a03dc5d30b3e00640568fd280ef174c2cf912d00ee170c0f5807b00323fec7fb8fed01d23fe203dc5d30b3e006434f806480ef174c3aa85c30c2a07ac03b4079802a384a03bc5d30b3e004c29f4045808a174c02dc59f00b6017e00c8fe280b7174c02bc59f0d3e016a022c5d306350106051805f01a900e602b8380806b10dc1388086805b10ac2148e8c805709140168af08007238400185d303ea030401a80390056436488090ef00ee02fa015c035000600e405c80c10082436c86180c10ba607d48668429022a3a94160878b101a06fc3d682cf21ae00ac0a84041807200d400185d303ea02e4020817b21e2084413e802b08c643b40f6833d017d010688190e5042200ac4e290ff09da389201cc0350006030405c85d303ea41b483d908120ea420c04d859f02ae10a416e82f104c205d4225807b021205ac83f4035808203042358039006a000c020829d00ee0e4a020c5d300fe01042e980c10b3e1a7c03c4041806a000c01c85d30d3e05ec2cf8feb00fe010201cc0c90ba607d42cf80b0806b030415285d301721a7c8468009006a27148d0835905ba0cea01ac00320f2174c0fa87f30072167c00a83d4800700d4052807d018202e42e981f5000603ac02290d721b6436470981fb067a3a92022c03501d6174c0fa8003014a01f40228e310b3e00547fc4045848e174c0fa8003017215b44ee8747008a38bc6d08e33085a02f4034808708a60264134838f0305011605c85d303ea000c8d0859f0ada2b7412389dd008a02a40fd8a1503b21e1c18e912910021de4134846306ea2294229846f017a103438a8ec10a221fe437840a9802a3fda052c07d006a02e42e981f52202440c06090cd0006441471280eb21fe19ec17d81fb142a0f5c3c285870ff6053c22980a480fb042c01ac0c10156174c05c81f5000603ac2cf80b10d3e00d487190df1d5638641cc90e0806b174c0fa859f016200d471c8015200900d601a80a91ce500d62e981f501b602f401a845300f902c634f80b081eb2dd416340eb80560842071c24f0dc604da070c5d116b1036e216856d15ba0e52067c52d019d035609780fb0145026e004908280e7174c2cf402b8b9a0742004c01f001200ac04d807320c9))) (q (q (ReplayFast.packedGroup 6 0x3a6a01bca130056091c41483bf059e022c214804b23f100ae00f80231d31009e3c587a51401008e00f81b30c32004c0878437004600ac0458035004e02fc2e590b10f5a200401b40278c32008c015803501161a7c6a18d3f029205e424e80fc8047007c00980c1086e06cc009810f004e1d0c89488011762162411383630866200c3c6816710861ce401140278366004c0878027006f203c39981b30026043c3c38044804f1e1c0df81bb05fa10dc3e383ab0c4e009c0b84035803e004c060402b803e004c05e802b009a424a015c63f036600ac01b803e805710dc1388af1006a00ac07f81c503561e943ce82a90906361c3c183af037e13c417e811907c5004600f80110006017434f8037012a014400890be80a3004401a8e9e809b0044023c013010100de01d802f0c26226c1c68451003e07d42d686131136119c02980030022004c2488493006e08bc06f8092806f007c0018011006e0ccc0444037803e000c00880130182007c0088003002602f4130803b018a014402383bf0c2600440208273009a1be402f8077015e119c44d8037045e023408183ce80bf004c04a829304e2017c577867b1d35011e00f8011008d014600f80c500d6018c028406b803e02a2031c01f07ba010417d8047813642ca020c01f00fe42d201dc0110026184c2e180b1008200bc01d806b00d900ee00f8011000603640238095030a01bc165832b0076018c17f406f85b2029c17f406d803e00bc008801300820984058800301b2011c06e8293016e01ba035c81309021a5421d80e50781010605887030082028c0978691007901a600f804280030b8c1658021000245ec00785c512fa02e412786e30c2604da02bc0132129014685c869f2161012e255806c8093007c0078002807f00fc04a403d807a09741a481f6807b0e1c12d403980260034009801702de0142019c5d3003e00e2009c03300420004009803304020b540c7803b05020ca40f281c3047100e605985a100e100ce05280138066012c212808b0646034400980c5230600e43dc806c807300cc212801f00ae026a009c0130c22173c3aa4013806605bc04a80130c2a0d7401e85c308361aac34f8b2b1c1900ce00f8425011600cc01c84271d3210b48598049003e16fc218806a807300cc212808b0096007c02a8e9902de0d74197803d012a0b3c0098e0907da01a43e98783037e09348598039070501a6204821700d100ce0b7804b018a007c019801f084a01ea019c0331d3101ae0098e08809706cc043801f0092004c2aa8e08809305bc04a40338066021404a80490116012c3c58d8715ba0eac10b840907ae01a685a845317d101260198085012a014402e90b5084a0d84849824501fe089c01581ed0f4a1e7470487471b0e1e0c0358069075606fc552809907ae01247bb404b8066021404a80510802012c849835d065e0b3c0df824d019242ca025c24501ce42d42e780be8037006c02540478b86011a064c01d035901962de8064818f005c04540678e92019a043c16f00a202540098555010d031600f82b08063146c1a1842d0d010096012843100622ef459540bb8b9e02ea044c01f00a901fe34f90be803b031450985bd0c0e180441491e906460efc198801d0e061bbc1bb80c701120aec032807f0051031e31d863509221af2062c82923d2181c2df9187039501b600f806c80f701ec04540c18102424a05fc2c102f102f62c1824704ad022e00f808a803b0cc450c40198032007404a40718afe32a403840b985c608145db813f030d02ce20885d3109a11cc2c884430afd010e2e08143008502c62e78b58812b007c04a8f1a815b0bd48bd40ab8cf6092421b86c88153021c70440a5818200ca04ec00320bd026e34f90bc812b1a7c78f40878d3e3832040c69f213101ee2158e9880db3ddc027c69f1efd012e78f80131c1900b6006802d0023005c008402d8096013c34f801720fa01b400b808122fe0c7403d826f04561e9456e824b142600b41ca80d080f745fc18e80171d1e092c509908900f60342040c69f002e0024846406d8d3e005c83c805b2119013e025806d002e1a7c83e80170b9e03140168051031a0f5c1d587c70e8644a4395839501a200748ec804f01023ef40438e6280db012c00b869f0b9e2d6483c404b802e007c036809b210609bc00f801720f6005c00f81a920ea005c00f8e8b085602cc0998175009603c459f406d802e01440c683d70b9e007c83d809d20ea0314025c0172102014403682211d1610ac04a8b470abe057c0d5804b0225027600b8051031a007c83d83eb0165021600b800d00a101be10c82c280c319ec063404781ba10c459583ed004a0274023401780fa007c00b804385c6010c007883500020082021c2e30e062dac014883f0b8206b41958327008601fc04f814b00c21b5c04289a0808725e418c81a0802f005c21280170c2623dc4d8804305c6184c55b8979015a0a0c07a404385c61714309802122f60b2c00080e2802f010c00f80a501520b8c460831700de029403e801f015220fc17188c1001e0c5c00b80bd1c1d02a605280ab05c6230400b82d1014a0b8c46080ab028e23dc00b85bb09ea02e4010917b05962f2c1328001063a0cac37084a90dfe00ec10780a9039e114c121917d0eee116a055c01f014a0b8c46081d722f60b2c5e5831d0656) (ReplayFast.packedGroup 4 0x547eb855500f1005600f800d20da005c05690928027007c009800d20da003c86140138542170c006800f0026461c838401380b6003600f81b300060034008c0110106004a008c013008e004c122801b01161a7c00a82730162004430381330031004600890bc8037091402e801300221a7c3098273005e42f400cc5bd0195004e00f8019213a00448598013212606cc01484a91d3205e46c383af084e027c03282bb0079006600c808b036600ea00cc01f0032427400890b3003602ec85a401b803e3a6400f8019213a18fc00890b30b7e004c84982450c0e04cc05a4019803e004c84983a5003e004400a90b3018a097c00f840103660044859801d01a200647bb80ef1d31006600f8011049642ca00ac0c50366004404d801f08020074068851b030a03242de870300520cac06b84a92292109c04f82bb00c9004600a80110189005601a82470c3206cc00a869f0b8602c401d808b035201047bf80190046025400d8bd701cd008e045808f1d3e00c406840199fa200640128096802b008c2e1801f1f92186400a8019004a3822011c01f006a091c0d981a91eee02c401d90b50116009c3a38add1d3206cc1a1842d01a2085c047803e8023007c00980c10366091c01580370022022c068868d15ba009a008c02b004606cc30c802f0022)) (q (ReplayFast.packedGroup 3 0x2600b80090116007c00080170b8a010c171883f028642cc1658e9920423ddc18e80a080131554000801f002e38243098e9900d242cc124843700ba01d485a90b107ba0182003c005003e01540018332800b00b4000c039002a00341528021000e001400b80150d3e000484c4005800a175400681a3001212348384007802a003400582a4800b007c006800700160014048809c800f00540068007002e0a92003c01f001a027400380190003007c00a80130d3e3e24021883f000212ac87090370f6a435200cc01f001a027400a801300ae3dcc7018e93095605543e58043107e425c80d843700cd005600f800d20da) (q (ReplayFast.packedGroup 2 0x15542e289b108320bd40d38032801b45ec003400b800e0164004c009000e007c00b82b08013000400380170012002c063861300d21a7c43e85cf00fa003425580752172010485e80ab1d3d003600b804e8017001c03e8069001220fc00b82e305960c74025800100e645241d7851b0f8e409473b91290c35) (ReplayFast.packedGroup 1 0x2800300220002001c007003e000a003c1b30003000400f80070092003c01680c2800f003400580070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31070 : (runProg 6 (evenMask 217) (s31070,get4 s31070 0) p31070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h89 h99 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31070 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7386 u123 123),(R u65 Z20 65)⟩,⟨Z1016,Z5177,Z1016,Z1016⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨Z2679,(R Z6804 u123 123),Z2679,Z2679⟩⟩,⟨⟨Z329,Z4769,Z7547,Z329⟩,⟨Z1185,Z5293,Z1185,Z1185⟩,⟨(R u48 Z2047 48),Z6112,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2846,(R Z6941 u70 70),Z2846,Z2846⟩⟩,⟨⟨Z548,Z4926,Z7798,Z548⟩,⟨(R u32 Z1426 32),Z5459,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z6344 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3184 u58 58),Z7078,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z738,Z5067,Z738,Z738⟩,⟨(R u32 Z1629 32),Z5692,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z6648 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,Z7228,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3829,Z7416,(R u3 Z146 3)⟩,⟨Z1042,Z5203,Z1042,Z1042⟩,⟨(R Z1920 u97 97),Z5974,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2754,Z6844,Z2754,Z2754⟩⟩,⟨⟨Z359,Z4800,Z7592,Z359⟩,⟨(R u32 Z1209 32),Z5322,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,Z6156,Z2110,Z2110⟩,⟨(R u122 Z2984 122),(R Z6972 u70 70),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z593,Z4961,Z593,Z593⟩,⟨(R (R Z1489 u25 25) u61 61),Z5499,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u125 Z2327 125),(R Z6396 u123 123),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7108,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z5092,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5745,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6724 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,Z7293,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3876,(R Z7451 u123 123),Z186⟩,⟨(R Z1094 u81 81),Z5231,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1956,(R Z6024 u123 123),Z1956,Z1956⟩,⟨Z2795,(R Z6887 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z471,Z4850,Z7644,Z471⟩,⟨(R u96 Z1247 96),Z5366,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2171,(R Z6228 u123 123),Z2171,Z2171⟩,⟨Z3005,(R Z7018 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z647,Z5007,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5555,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),(R Z6442 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨Z920,Z5114,Z920,Z920⟩,⟨(R Z1761 u97 97),Z5794,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2555 113),Z6751,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,(R Z7318 u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z263,Z4749,Z7491,Z263⟩,⟨(R Z1144 u70 70),Z5260,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u99 Z2010 99),(R Z6064 u70 70),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2827,(R (R Z6915 u70 70) u123 123),Z2827,Z2827⟩⟩,⟨⟨Z505,Z4900,(R Z7680 u123 123),Z505⟩,⟨(R u89 Z1341 89),Z5414,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u99 Z2230 99),Z6296,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u125 Z3140 125),Z7055,(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z678,Z5045,Z678,Z678⟩,⟨(R u32 Z1578 32),Z5586,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z6540,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,Z7182,Z3434,Z3434⟩⟩,⟨⟨Z971,Z5151,Z971,Z971⟩,⟨(R Z1840 u35 35),Z5837,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6779,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3680,Z7354,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3811,Z7398,(R u65 Z65 65)⟩,⟨Z1022,Z5183,Z1022,Z1022⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5887,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6811,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z4779,Z7557,Z341⟩,⟨Z1190,Z5303,Z1190,Z1190⟩,⟨(R u112 Z2061 112),Z6122,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2866,(R Z6951 u70 70),Z2866,Z2866⟩⟩,⟨⟨(R Z561 u73 73),Z4932,Z7804,(R Z561 u73 73)⟩,⟨(R u96 Z1440 96),Z5474,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6356,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3228,Z7085,Z3228,Z3228⟩⟩,⟨⟨Z746,Z5071,Z746,Z746⟩,⟨(R u96 Z1644 96),Z5701,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R Z6666 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,(R Z7236 u123 123),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7421 u123 123),Z158⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5214,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1930,Z5984,Z1930,Z1930⟩,⟨(R (R Z2759 u50 50) u53 53),Z6858,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z4805,Z7606,Z377⟩,⟨(R u32 Z1218 32),Z5332,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z6176,Z2136,Z2136⟩,⟨(R u122 Z2990 122),(R Z6978 u70 70),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z614,Z4971,Z614,Z614⟩,⟨(R u89 Z1503 89),Z5504,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2332,Z6412,Z2332,Z2332⟩,⟨Z3318,Z7113,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5096,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5759,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6732,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3533,Z7299,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3880,Z7464,(R Z190 u67 67)⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R Z1972 u70 70),(R Z6036 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6894 u70 70),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4868,Z7648,(R (R Z480 u2 2) u9 9)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5386,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u122 Z2178 122),Z6246,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u57 Z3012 57),(R Z7027 u70 70),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z658,Z5016,Z658,Z658⟩,⟨(R u96 Z1547 96),Z5563,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),Z6456,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,Z7154,Z3380,Z3380⟩⟩,⟨⟨Z926,Z5133,Z926,Z926⟩,⟨(R u99 Z1797 99),Z5807,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,Z7325,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4753,(R Z7499 u123 123),(R (R Z270 u2 2) u5 5)⟩,⟨Z1148,Z5264,Z1148,Z1148⟩,⟨Z2018,(R Z6076 u70 70),Z2018,Z2018⟩,⟨Z2831,(R Z6924 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R Z509 u73 73),Z4906,Z7744,(R Z509 u73 73)⟩,⟨Z1360,Z5422,Z1360,Z1360⟩,⟨(R u48 Z2243 48),Z6304,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3147 125),Z7061,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z694,Z5055,Z694,Z694⟩,⟨(R u32 Z1582 32),Z5621,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R Z6564 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3441,Z7202,Z3441,Z3441⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5157,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u99 Z1846 99),Z5849,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2660,Z6785,Z2660,Z2660⟩,⟨Z3710,Z7358,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z3818,Z7404,(R Z87 u70 70)⟩,⟨Z1031,Z5189,Z1031,Z1031⟩,⟨Z1901,Z5934,Z1901,Z1901⟩,⟨(R u113 Z2720 113),Z6821,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4785,Z7570,(R Z348 u67 67)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨(R u112 Z2070 112),Z6138,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2879,(R (R Z6957 u70 70) u123 123),Z2879,Z2879⟩⟩,⟨⟨Z567,Z4940,Z7818,Z567⟩,⟨(R u96 Z1450 96),Z5478,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z6372,Z2295,Z2295⟩,⟨(R u125 Z3251 125),Z7090,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z761,Z5080,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z6694 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3500,Z7268,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z178,Z3862,Z7428,Z178⟩,⟨Z1076,Z5221,Z1076,Z1076⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨Z2777,Z6864,Z2777,Z2777⟩⟩,⟨⟨Z386,Z4812,Z7612,Z386⟩,⟨(R u96 Z1232 96),Z5337,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2162 u58 58),Z6188,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6997 u70 70),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z621,Z4993,Z621,Z621⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5523,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2339,Z6424,Z2339,Z2339⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5101,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6736,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,Z7307,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4733,Z7470,(R u65 Z232 65)⟩,⟨Z1121,Z5250,Z1121,Z1121⟩,⟨(R Z1976 u70 70),(R Z6044 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6899 u70 70) u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z497,Z4874,Z7662,Z497⟩,⟨Z1324,Z5395,Z1324,Z1324⟩,⟨Z2184,Z6264,Z2184,Z2184⟩,⟨Z3077,Z7041,Z3077,Z3077⟩⟩,⟨⟨(R Z665 u73 73),Z5022,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1557 96),Z5573,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z6468,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7163,Z3397,Z3397⟩⟩,⟨⟨(R Z932 u81 81),Z5140,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5813,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨(R u113 Z2614 113),Z6767,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3658,(R Z7330 u123 123),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4760,Z7508,(R u3 Z306 3)⟩,⟨Z1164,Z5272,Z1164,Z1164⟩,⟨(R u99 Z2022 99),(R Z6084 u70 70),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2836,(R Z6928 u70 70),Z2836,Z2836⟩⟩,⟨⟨Z518,Z4912,Z7750,Z518⟩,⟨(R u89 Z1397 89),Z5428,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2253 48),Z6324,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7068,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z719 u70 70),Z5059,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1602 96),Z5658,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z6610,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R Z7213 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z993,Z5163,Z993,Z993⟩,⟨(R u99 Z1851 99),Z5858,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2671,Z6789,Z2671,Z2671⟩,⟨Z3741,Z7372,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3825,(R Z7409 u123 123),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1038,Z5196,Z1038,Z1038⟩,⟨Z1911,Z5958,Z1911,Z1911⟩,⟨Z2734,(R Z6827 u123 123),Z2734,Z2734⟩⟩,⟨⟨Z353,Z4794,(R Z7576 u123 123),Z353⟩,⟨Z1200,Z5313,Z1200,Z1200⟩,⟨(R u112 Z2076 112),Z6143,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2890,(R Z6964 u70 70),Z2890,Z2890⟩⟩,⟨⟨Z581,Z4952,Z581,Z581⟩,⟨(R u96 Z1457 96),Z5487,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7099,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z5085,Z772,Z772⟩,⟨(R u96 Z1653 96),Z5733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6716 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3514,Z7274,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z182,Z3868,Z7446,Z182⟩,⟨(R Z1089 u81 81),Z5225,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1950,Z6010,Z1950,Z1950⟩,⟨Z2784,(R Z6876 u123 123),Z2784,Z2784⟩⟩,⟨⟨(R Z403 u70 70),Z4821,(R Z7621 u123 123),(R Z403 u70 70)⟩,⟨(R u96 Z1241 96),Z5357,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2167,Z6208,Z2167,Z2167⟩,⟨(R u122 Z2998 122),(R Z7012 u70 70),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4999,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5531,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z6432,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R Z7135 u123 123),Z3335,Z3335⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5107,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7313,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4741,Z7479,(R u65 Z239 65)⟩,⟨Z1134,Z5256,Z1134,Z1134⟩,⟨(R Z2002 u35 35),(R Z6052 u70 70),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2820,(R Z6909 u70 70),Z2820,Z2820⟩⟩,⟨⟨Z501,Z4883,Z7668,Z501⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5405,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u99 Z2217 99),Z6274,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3103 u123 123),Z7049,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z670 u73 73),Z5032,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5582,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),Z6476,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,Z7175,Z3418,Z3418⟩⟩,⟨⟨Z941,Z5145,Z941,Z941⟩,⟨Z1830,Z5817,Z1830,Z1830⟩,⟨Z2646,Z6773,Z2646,Z2646⟩,⟨Z3666,Z7337,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z310,Z4764,(R Z7529 u123 123),Z310⟩,⟨Z1175,Z5283,Z1175,Z1175⟩,⟨(R u48 Z2039 48),Z6102,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R Z6934 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u3 Z529 3),Z4917,Z7759,(R u3 Z529 3)⟩,⟨(R u32 Z1419 32),Z5450,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),Z6334,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7074,Z3158,Z3158⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5676,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),(R Z6624 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3458,Z7221,Z3458,Z3458⟩⟩,⟨⟨Z1004,Z5168,Z1004,Z1004⟩,⟨Z1856,Z5864,Z1856,Z1856⟩,⟨Z2675,Z6796,Z2675,Z2675⟩,⟨Z3760,Z7378,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3794,Z7388,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1018,Z5178,Z1018,Z1018⟩,⟨Z1873,Z5872,Z1873,Z1873⟩,⟨Z2680,Z6806,Z2680,Z2680⟩⟩,⟨⟨Z330,Z4773,Z7548,Z330⟩,⟨Z1186,Z5299,Z1186,Z1186⟩,⟨(R u48 Z2048 48),Z6114,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2847,(R (R Z6944 u70 70) u123 123),Z2847,Z2847⟩⟩,⟨⟨Z557,Z4927,Z7799,Z557⟩,⟨(R u32 Z1430 32),Z5464,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z6350,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 (R u122 Z3189 122) 125),(R Z7080 u123 123),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨Z739,Z5068,Z739,Z739⟩,⟨(R u32 Z1636 32),Z5694,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z6656,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7230,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3830,Z7417,(R u3 Z148 3)⟩,⟨Z1044,Z5208,Z1044,Z1044⟩,⟨(R Z1922 u97 97),Z5978,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6846 u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z360,Z4802,Z7593,Z360⟩,⟨(R u32 Z1210 32),Z5323,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6162 u123 123),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u122 Z2985 122),(R Z6974 u70 70),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z600,Z4962,Z600,Z600⟩,⟨(R Z1490 u61 61),Z5501,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2328,Z6402,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7110,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5093,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6725 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,Z7294,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z187,Z3877,Z7461,Z187⟩,⟨Z1095,Z5232,Z1095,Z1095⟩,⟨Z1958,(R Z6030 u70 70),Z1958,Z1958⟩,⟨Z2796,(R Z6889 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z472,Z4854,Z7645,Z472⟩,⟨Z1250,Z5368,Z1250,Z1250⟩,⟨(R u122 Z2172 122),Z6234,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3006,(R Z7022 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨(R u32 Z1534 32),Z5557,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),(R Z6443 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,(R Z7150 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z921,Z5116,Z921,Z921⟩,⟨(R Z1762 u97 97),Z5798,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6752,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3632,Z7320,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z267,Z4750,Z7493,Z267⟩,⟨(R Z1145 u70 70),Z5261,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u99 Z2014 99),(R Z6070 u70 70),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2828,(R Z6918 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R Z506 u73 73),Z4901,(R Z7683 u123 123),(R Z506 u73 73)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5415,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u99 Z2233 99),Z6298,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u125 Z3141 125),Z7056,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z679,Z5046,Z679,Z679⟩,⟨(R u32 Z1579 32),Z5597,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z6548,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,Z7184,Z3436,Z3436⟩⟩,⟨⟨Z980,Z5152,Z980,Z980⟩,⟨(R Z1843 u35 35),Z5841,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6780,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3703,Z7355,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3813,Z7399,(R u65 Z69 65)⟩,⟨Z1023,Z5184,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5895,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2714 113),Z6813,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z342,Z4780,(R Z7559 u123 123),Z342⟩,⟨Z1192,Z5304,Z1192,Z1192⟩,⟨(R u112 Z2064 112),Z6124,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2867,(R Z6952 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4933,(R Z7806 u123 123),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5475,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z6362,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3229,Z7087,Z3229,Z3229⟩⟩,⟨⟨Z747,Z5072,Z747,Z747⟩,⟨(R u96 Z1645 96),Z5702,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R Z6668 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3495,Z7250,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3859,Z7424,Z159⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5217,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨Z2764,Z6859,Z2764,Z2764⟩⟩,⟨⟨Z378,Z4806,Z7607,Z378⟩,⟨(R u32 Z1219 32),Z5333,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,Z6182,Z2145,Z2145⟩,⟨(R u122 Z2991 122),(R (R Z6980 u70 70) u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z616,Z4973,Z616,Z616⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5505,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u125 Z2333 125),Z6418,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3320,Z7114,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5097,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5760,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6733,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3536,Z7300,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3881,(R Z7466 u123 123),(R Z191 u67 67)⟩,⟨Z1111,Z5243,Z1111,Z1111⟩,⟨(R Z1973 u70 70),(R Z6038 u70 70),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6895 u70 70),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4869,(R Z7650 u123 123),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5388,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u122 Z2179 122),Z6248,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3018,(R (R Z7029 u70 70) u123 123),Z3018,Z3018⟩⟩,⟨⟨Z659,Z5017,Z659,Z659⟩,⟨(R u96 Z1548 96),Z5564,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z6462,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7158,Z3393,Z3393⟩⟩,⟨⟨Z927,Z5137,Z927,Z927⟩,⟨(R u99 Z1799 99),Z5809,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6762 u123 123),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3641,Z7326,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4754,Z7502,(R (R Z272 u2 2) u5 5)⟩,⟨Z1159,Z5265,Z1159,Z1159⟩,⟨Z2019,(R Z6078 u70 70),Z2019,Z2019⟩,⟨Z2833,(R Z6925 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R Z510 u73 73),Z4909,(R Z7746 u123 123),(R Z510 u73 73)⟩,⟨Z1380,Z5423,Z1380,Z1380⟩,⟨(R u48 Z2247 48),Z6310,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 Z3151 125),Z7063,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z695,Z5056,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5624,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z6604,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,Z7208,Z3446,Z3446⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5158,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u99 Z1847 99),Z5851,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,Z6786,Z2661,Z2661⟩,⟨Z3713,(R Z7360 u123 123),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3820,Z7405,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1034,Z5191,Z1034,Z1034⟩,⟨Z1905,(R Z5946 u123 123),Z1905,Z1905⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6822,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R Z349 u67 67),Z4789,Z7571,(R Z349 u67 67)⟩,⟨Z1197,Z5309,Z1197,Z1197⟩,⟨(R u112 Z2071 112),Z6140,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2882,(R Z6959 u70 70),Z2882,Z2882⟩⟩,⟨⟨Z569,Z4942,Z7819,Z569⟩,⟨(R u96 Z1451 96),Z5479,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2300,Z6374,Z2300,Z2300⟩,⟨(R u125 Z3252 125),(R Z7093 u123 123),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z765,Z5081,Z765,Z765⟩,⟨(R u96 Z1650 96),Z5713,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6696 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3501,(R Z7270 u123 123),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z179,Z3863,Z7429,Z179⟩,⟨Z1077,Z5222,Z1077,Z1077⟩,⟨Z1941,Z6004,Z1941,Z1941⟩,⟨Z2781,Z6865,Z2781,Z2781⟩⟩,⟨⟨Z389,Z4816,Z7613,Z389⟩,⟨(R u96 Z1235 96),Z5338,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2164,Z6196,Z2164,Z2164⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z6999 u70 70) u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z622,Z4994,Z622,Z622⟩,⟨(R u125 Z1512 125),Z5525,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u125 Z2340 125),Z6426,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩,⟨⟨Z883,Z5103,Z883,Z883⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6738,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3613,Z7308,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4735,Z7474,(R u65 Z233 65)⟩,⟨Z1122,Z5253,Z1122,Z1122⟩,⟨Z1977,(R Z6046 u70 70),Z1977,Z1977⟩,⟨Z2817,(R Z6901 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z498,Z4875,Z7663,Z498⟩,⟨(R Z1333 u58 58),Z5397,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R Z3078 u58 58),Z7043,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z666 u73 73),Z5025,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1558 96),Z5574,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z6470,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7165 u123 123),Z3399,Z3399⟩⟩,⟨⟨(R Z933 u81 81),Z5141,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5814,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6769,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3661,Z7333,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4761,(R Z7510 u123 123),(R u3 Z307 3)⟩,⟨Z1165,Z5277,Z1165,Z1165⟩,⟨Z2027,(R Z6088 u70 70),Z2027,Z2027⟩,⟨Z2837,(R (R Z6930 u70 70) u123 123),Z2837,Z2837⟩⟩,⟨⟨Z519,Z4914,Z7754,Z519⟩,⟨(R u89 Z1398 89),Z5429,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2254 48),Z6326,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3155 125),Z7069,(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨Z720,Z5060,Z720,Z720⟩,⟨(R u96 Z1603 96),Z5668,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z6612,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,Z7215,Z3454,Z3454⟩⟩,⟨⟨Z999,Z5164,Z999,Z999⟩,⟨(R u99 Z1852 99),Z5859,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2672,(R Z6791 u123 123),Z2672,Z2672⟩,⟨Z3756,Z7373,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3826,Z7411,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1039,Z5197,Z1039,Z1039⟩,⟨Z1912,Z5962,Z1912,Z1912⟩,⟨Z2748,Z6841,Z2748,Z2748⟩⟩,⟨⟨Z354,Z4795,Z7589,Z354⟩,⟨Z1201,Z5317,Z1201,Z1201⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨Z2891,(R Z6965 u70 70),Z2891,Z2891⟩⟩,⟨⟨Z588,Z4955,Z588,Z588⟩,⟨(R u96 Z1458 96),Z5488,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2313,Z6382,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7100,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z5086,Z773,Z773⟩,⟨(R u96 Z1654 96),Z5742,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R Z6718 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,Z7278,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z183,Z3873,Z7447,Z183⟩,⟨(R Z1090 u81 81),Z5227,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1951,Z6012,Z1951,Z1951⟩,⟨Z2785,(R Z6879 u123 123),Z2785,Z2785⟩⟩,⟨⟨Z404,Z4822,Z7623,Z404⟩,⟨(R u96 Z1242 96),Z5359,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u122 Z2168 122),Z6212,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u57 Z3000 57),(R (R Z7014 u70 70) u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5000,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5537,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z6434,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5109,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1757,Z5787,Z1757,Z1757⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,Z7314,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4742,(R Z7481 u123 123),(R Z244 u70 70)⟩,⟨Z1139,Z5257,Z1139,Z1139⟩,⟨(R u99 Z2004 99),(R Z6054 u70 70),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2821,(R Z6910 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z502,Z4885,Z7669,Z502⟩,⟨(R u89 Z1338 89),Z5406,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u99 Z2224 99),Z6276,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u125 Z3133 125),(R Z7051 u123 123),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z671,Z5036,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5583,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),Z6478,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩,⟨⟨(R u3 Z942 3),Z5146,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1832,Z5833,Z1832,Z1832⟩,⟨Z2647,Z6774,Z2647,Z2647⟩,⟨Z3668,Z7338,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4766,Z7539,(R u3 Z318 3)⟩,⟨Z1178,Z5287,Z1178,Z1178⟩,⟨(R u48 Z2041 48),Z6106,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2841,(R Z6938 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z531,Z4920,(R Z7761 u123 123),Z531⟩,⟨(R u32 Z1420 32),Z5453,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),Z6336,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7075,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5678,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),Z6632,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z7222,Z3460,Z3460⟩⟩,⟨⟨Z1005,Z5171,Z1005,Z1005⟩,⟨Z1857,Z5865,Z1857,Z1857⟩,⟨Z2676,Z6798,Z2676,Z2676⟩,⟨Z3761,Z7379,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3800,(R Z7390 u123 123),(R u65 Z63 65)⟩,⟨Z1019,Z5181,Z1019,Z1019⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5879 u70 70),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6808,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z335,Z4774,Z7552,Z335⟩,⟨Z1187,Z5301,Z1187,Z1187⟩,⟨(R u48 Z2050 48),Z6118,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2864,(R Z6946 u70 70),Z2864,Z2864⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4928,(R Z7801 u123 123),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5468,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6352,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 (R u122 Z3190 122) 125),Z7082,(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z740,Z5069,Z740,Z740⟩,⟨(R u32 Z1642 32),Z5695,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6658,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,Z7231,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3831,Z7418,(R u3 Z150 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5211,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1923 u97 97),Z5980,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6856,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z366,Z4803,(R Z7595 u123 123),Z366⟩,⟨(R u32 Z1215 32),Z5325,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6170,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u122 Z2988 122),(R Z6975 u70 70),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z612,Z4967,Z612,Z612⟩,⟨(R u89 Z1497 89),Z5502,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u125 Z2329 125),Z6404,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7111,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5094,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R Z6726 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,Z7295,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3878,Z7462,(R Z188 u67 67)⟩,⟨Z1101,Z5234,Z1101,Z1101⟩,⟨Z1962,(R Z6032 u70 70),Z1962,Z1962⟩,⟨Z2797,(R Z6891 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z475,Z4859,Z7646,Z475⟩,⟨(R u89 Z1281 89),Z5376,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u122 Z2176 122),Z6238,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3009,(R Z7023 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z653,Z5014,Z653,Z653⟩,⟨(R u32 Z1535 32),Z5561,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z6444 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3376,Z7152,Z3376,Z3376⟩⟩,⟨⟨Z922,Z5122,Z922,Z922⟩,⟨(R Z1763 u97 97),Z5800,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6756,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3633,Z7322,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4751,Z7494,(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1146 u70 70),Z5262,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u99 Z2015 99),(R Z6072 u70 70),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2829,(R Z6920 u70 70),Z2829,Z2829⟩⟩,⟨⟨(R Z507 u73 73),Z4903,Z7741,(R Z507 u73 73)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5416,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R Z2238 u123 123),Z6300,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u125 Z3145 125),Z7058,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z680,Z5052,Z680,Z680⟩,⟨(R u32 Z1580 32),Z5603,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),Z6552,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,(R Z7186 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5153,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1844,Z5842,Z1844,Z1844⟩,⟨(R (R Z2652 u50 50) u51 51),Z6781,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3707,Z7356,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3816,Z7401,(R u65 Z70 65)⟩,⟨Z1025,Z5185,Z1025,Z1025⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5907,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6816 u123 123),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z346,Z4783,(R Z7562 u123 123),Z346⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨(R u112 Z2065 112),Z6130,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2869,(R Z6954 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4935,Z7808,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5476,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6364,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3234 u61 61),Z7088,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z748,Z5073,Z748,Z748⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z6676,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,Z7252,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z160,Z3860,Z7426,Z160⟩,⟨Z1070,Z5218,Z1070,Z1070⟩,⟨Z1934,Z5998,Z1934,Z1934⟩,⟨Z2770,(R Z6861 u123 123),Z2770,Z2770⟩⟩,⟨⟨Z379,Z4808,Z7608,Z379⟩,⟨(R u32 Z1221 32),Z5334,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R u122 Z2992 122),(R Z6994 u70 70),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z617,Z4981,Z617,Z617⟩,⟨(R u89 Z1509 89),Z5506,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u125 Z2335 125),Z6420,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3322,(R Z7116 u123 123),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5098,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5768,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2506 113),Z6734,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7302,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3885,Z7468,(R Z192 u67 67)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R Z1974 u70 70),(R Z6040 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6896 u70 70),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4871,Z7660,(R (R Z483 u2 2) u9 9)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5389,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2180,Z6254,Z2180,Z2180⟩,⟨Z3052,(R (R Z7032 u70 70) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z660,Z5019,Z660,Z660⟩,⟨(R u96 Z1549 96),Z5565,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),Z6464,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7159,Z3394,Z3394⟩⟩,⟨⟨(R Z930 u81 81),Z5138,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u99 Z1808 99),Z5811,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2605 113),Z6765,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3653,Z7327,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z300,Z4757,Z7505,Z300⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨(R u99 Z2020 99),(R Z6080 u70 70),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2834,(R Z6926 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z512,Z4910,Z7748,Z512⟩,⟨(R u89 Z1388 89),Z5424,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2248 48),Z6318,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7064,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z697,Z5057,Z697,Z697⟩,⟨(R u96 Z1600 96),Z5648,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z6606,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,Z7209,Z3447,Z3447⟩⟩,⟨⟨Z989,Z5160,Z989,Z989⟩,⟨(R u99 Z1848 99),Z5852,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2664,Z6787,Z2664,Z2664⟩,⟨Z3733,Z7370,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3823,Z7406,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1036,Z5192,Z1036,Z1036⟩,⟨Z1906,(R Z5954 u70 70),Z1906,Z1906⟩,⟨(R u125 (R u113 Z2725 113) 125),Z6823,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨(R Z351 u67 67),Z4790,Z7572,(R Z351 u67 67)⟩,⟨Z1198,Z5311,Z1198,Z1198⟩,⟨(R u112 Z2073 112),Z6141,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2887,(R Z6961 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z579,Z4946,(R Z7838 u123 123),Z579⟩,⟨(R u96 Z1452 96),Z5480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2304,Z6376,Z2304,Z2304⟩,⟨(R Z3262 u123 123),Z7095,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z767,Z5082,Z767,Z767⟩,⟨(R u96 Z1651 96),Z5721,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6713 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z180,Z3864,Z7430,Z180⟩,⟨Z1078,Z5223,Z1078,Z1078⟩,⟨Z1942,Z6006,Z1942,Z1942⟩,⟨Z2782,Z6869,Z2782,Z2782⟩⟩,⟨⟨Z398,Z4817,Z7614,Z398⟩,⟨(R u96 Z1236 96),Z5339,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u122 Z2165 122),Z6202,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7009 u70 70),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z628,Z4996,Z628,Z628⟩,⟨(R u32 Z1520 32),Z5526,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2341 125),Z6428,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3331,Z7132,Z3331,Z3331⟩⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨Z1751,Z5784,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6740,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7310,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4736,Z7475,(R u65 Z237 65)⟩,⟨Z1125,Z5254,Z1125,Z1125⟩,⟨Z1980,(R Z6048 u70 70),Z1980,Z1980⟩,⟨Z2818,(R Z6903 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z499,Z4876,(R Z7665 u123 123),Z499⟩,⟨(R u89 Z1335 89),Z5401,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2205,Z6270,Z2205,Z2205⟩,⟨(R u122 Z3092 122),Z7045,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z667 u73 73),Z5028,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1559 96),Z5575,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),Z6472,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,(R Z7168 u123 123),Z3412,Z3412⟩⟩,⟨⟨(R Z934 u81 81),Z5143,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5815,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨Z2628,Z6771,Z2628,Z2628⟩,⟨Z3663,Z7335,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z308,Z4762,Z7524,Z308⟩,⟨Z1167,Z5278,Z1167,Z1167⟩,⟨(R u48 Z2035 48),(R (R Z6094 u70 70) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2838,(R Z6932 u70 70),Z2838,Z2838⟩⟩,⟨⟨(R u3 Z520 3),Z4915,Z7755,(R u3 Z520 3)⟩,⟨(R u89 Z1400 89),Z5430,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2255 48),Z6330,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7070,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R Z721 u70 70),Z5061,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1604 96),Z5669,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z6615,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7217,Z3455,Z3455⟩⟩,⟨⟨Z1002,Z5166,Z1002,Z1002⟩,⟨(R u99 Z1853 99),Z5862,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2673,Z6793,Z2673,Z2673⟩,⟨Z3758,(R Z7375 u123 123),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3827,Z7413,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1040,Z5198,Z1040,Z1040⟩,⟨(R Z1918 u97 97),Z5966,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2749,Z6842,Z2749,Z2749⟩⟩,⟨⟨Z356,Z4797,Z7590,Z356⟩,⟨(R u32 Z1203 32),Z5318,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u57 Z2089 57),Z6152,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2892,(R Z6966 u70 70),Z2892,Z2892⟩⟩,⟨⟨Z590,Z4957,Z590,Z590⟩,⟨Z1466,Z5493,Z1466,Z1466⟩,⟨(R Z2319 u61 61),Z6384,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7102,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z5087,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R Z6719 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,(R Z7281 u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z184,Z3874,Z7448,Z184⟩,⟨(R Z1091 u81 81),Z5229,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1953,Z6014,Z1953,Z1953⟩,⟨Z2786,(R Z6885 u70 70),Z2786,Z2786⟩⟩,⟨⟨(R Z405 u70 70),Z4825,(R Z7625 u123 123),(R Z405 u70 70)⟩,⟨(R u96 Z1244 96),Z5360,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2169,Z6216,Z2169,Z2169⟩,⟨(R u57 Z3002 57),(R Z7016 u70 70),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5001,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5547,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z6436,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5110,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z5788,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6746 u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3618,Z7315,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z261,Z4743,(R Z7484 u123 123),Z261⟩,⟨(R Z1142 u70 70),Z5258,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2007,(R Z6056 u70 70),Z2007,Z2007⟩,⟨Z2822,(R Z6911 u70 70),Z2822,Z2822⟩⟩,⟨⟨Z503,Z4887,Z7673,Z503⟩,⟨(R u89 Z1339 89),Z5412,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u99 Z2226 99),Z6278,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u125 Z3134 125),Z7053,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z676,Z5038,Z676,Z676⟩,⟨(R u32 Z1575 32),Z5584,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z6480,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7180,Z3432,Z3432⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5147,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,Z5834,Z1834,Z1834⟩,⟨Z2648,Z6775,Z2648,Z2648⟩,⟨Z3670,Z7339,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z320,Z4767,(R Z7544 u123 123),Z320⟩,⟨Z1180,Z5288,Z1180,Z1180⟩,⟨(R u48 Z2044 48),Z6108,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2843,(R Z6939 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z544,Z4921,(R Z7764 u123 123),Z544⟩,⟨(R u32 Z1424 32),Z5454,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),(R Z6341 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7076,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u96 Z1608 96),Z5679,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z6636,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7223,Z3462,Z3462⟩⟩,⟨⟨Z1014,Z5172,Z1014,Z1014⟩,⟨Z1860,Z5869,Z1860,Z1860⟩,⟨Z2677,Z6799,Z2677,Z2677⟩,⟨Z3762,Z7383,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7393 u123 123),(R u65 Z64 65)⟩,⟨Z1021,Z5182,Z1021,Z1021⟩,⟨(R (R Z1893 u5 5) u33 33),Z5883,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6810,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z336,Z4775,(R Z7555 u123 123),Z336⟩,⟨Z1189,Z5302,Z1189,Z1189⟩,⟨(R u112 Z2058 112),Z6120,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2865,(R Z6949 u70 70),Z2865,Z2865⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4929,Z7803,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5473,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z6354,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7083,Z3211,Z3211⟩⟩,⟨⟨Z745,Z5070,Z745,Z745⟩,⟨(R u96 Z1643 96),Z5697,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z6660,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3491,Z7233,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3832,Z7419,(R u3 Z151 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5213,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R (R Z2757 u50 50) u53 53),Z6857,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z375,Z4804,Z7605,Z375⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6174,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u122 Z2989 122),(R Z6976 u70 70),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z613,Z4969,Z613,Z613⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5503,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u125 Z2331 125),Z6410,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7112,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5095,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z5757,Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R (R Z6729 u70 70) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,Z7297,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3879,Z7463,(R Z189 u67 67)⟩,⟨Z1102,Z5236,Z1102,Z1102⟩,⟨Z1971,(R Z6034 u70 70),Z1971,Z1971⟩,⟨Z2807,(R Z6893 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z478,Z4861,Z7647,Z478⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5381,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2177,Z6242,Z2177,Z2177⟩,⟨(R u57 Z3011 57),(R (R Z7025 u70 70) u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5562,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z6454,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩,⟨⟨Z923,Z5132,Z923,Z923⟩,⟨(R u99 Z1796 99),Z5805,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2558 113),Z6757,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z7324,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4752,Z7496,(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1147 u70 70),Z5263,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u99 Z2016 99),(R Z6074 u70 70),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2830,(R Z6922 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R Z508 u73 73),Z4904,Z7742,(R Z508 u73 73)⟩,⟨(R u122 Z1353 122),Z5419,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u125 Z3146 125),Z7060,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z692,Z5053,Z692,Z692⟩,⟨(R u32 Z1581 32),Z5610,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z6556,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7188,Z3439,Z3439⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5156,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u99 Z1845 99),Z5848,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2659,Z6783,Z2659,Z2659⟩,⟨Z3708,Z7357,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3817,Z7403,(R u65 Z71 65)⟩,⟨Z1028,Z5186,Z1028,Z1028⟩,⟨Z1899,Z5922,Z1899,Z1899⟩,⟨(R u113 Z2719 113),Z6819,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4784,Z7568,(R Z347 u67 67)⟩,⟨Z1195,Z5306,Z1195,Z1195⟩,⟨(R u112 Z2067 112),Z6132,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2870,(R Z6955 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z565,Z4936,(R Z7810 u123 123),Z565⟩,⟨(R u96 Z1446 96),Z5477,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z6370,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3235 u61 61),Z7089,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z749,Z5078,Z749,Z749⟩,⟨(R u96 Z1647 96),Z5706,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z6684 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3498,(R Z7255 u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z7427,Z161⟩,⟨Z1071,Z5219,Z1071,Z1071⟩,⟨Z1936,Z6000,Z1936,Z1936⟩,⟨Z2771,Z6863,Z2771,Z2771⟩⟩,⟨⟨Z385,Z4809,(R Z7610 u123 123),Z385⟩,⟨(R u96 Z1229 96),Z5336,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2159 u58 58),Z6186,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6995 u70 70),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5508,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u125 Z2338 125),Z6422,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3324,Z7129,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5100,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5775,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7305 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3886,Z7469,(R u65 Z231 65)⟩,⟨Z1115,Z5249,Z1115,Z1115⟩,⟨(R Z1975 u70 70),(R Z6042 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2811 u53 53),(R Z6897 u70 70),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4872,Z7661,(R (R Z484 u2 2) u9 9)⟩,⟨Z1307,Z5393,Z1307,Z1307⟩,⟨(R u122 Z2182 122),Z6262,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3075 u58 58),Z7038,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z664,Z5020,Z664,Z664⟩,⟨(R u96 Z1556 96),Z5566,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),Z6466,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R Z7161 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R Z931 u81 81),Z5139,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5812,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6766,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3656,Z7328,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4758,Z7506,(R u3 Z305 3)⟩,⟨Z1161,Z5267,Z1161,Z1161⟩,⟨(R u99 Z2021 99),(R Z6082 u70 70),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2835,(R Z6927 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u3 Z517 3),Z4911,Z7749,(R u3 Z517 3)⟩,⟨(R u89 Z1389 89),Z5427,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2249 48),Z6320,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7066 u123 123),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z718 u70 70),Z5058,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1601 96),Z5649,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z6608,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z7210,Z3451,Z3451⟩⟩,⟨⟨Z992,Z5161,Z992,Z992⟩,⟨(R u99 Z1850 99),Z5857,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2670,Z6788,Z2670,Z2670⟩,⟨Z3735,Z7371,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3824,Z7407,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1037,Z5193,Z1037,Z1037⟩,⟨Z1907,(R Z5956 u70 70),Z1907,Z1907⟩,⟨(R u113 Z2726 113),Z6824,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4792,Z7573,(R Z352 u67 67)⟩,⟨Z1199,Z5312,Z1199,Z1199⟩,⟨(R u112 Z2074 112),Z6142,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2888,(R Z6963 u70 70),Z2888,Z2888⟩⟩,⟨⟨Z580,Z4948,Z580,Z580⟩,⟨(R u96 Z1456 96),Z5484,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,Z6378,Z2308,Z2308⟩,⟨Z3264,Z7097,Z3264,Z3264⟩⟩,⟨⟨Z771,Z5083,Z771,Z771⟩,⟨(R u96 Z1652 96),Z5723,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R Z6715 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3512,Z7273,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z181,Z3866,(R Z7432 u123 123),Z181⟩,⟨Z1083,Z5224,Z1083,Z1083⟩,⟨Z1943,Z6008,Z1943,Z1943⟩,⟨Z2783,(R Z6872 u123 123),Z2783,Z2783⟩⟩,⟨⟨(R Z401 u70 70),Z4818,Z7618,(R Z401 u70 70)⟩,⟨(R u96 Z1238 96),Z5353,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2166,Z6206,Z2166,Z2166⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7010 u70 70),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z634,Z4998,Z634,Z634⟩,⟨(R u32 Z1521 32),Z5528,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,Z6430,Z2343,Z2343⟩,⟨Z3333,Z7133,Z3333,Z3333⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5106,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1753,Z5785,Z1753,Z1753⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6741,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3615,Z7312,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4737,(R Z7477 u123 123),(R u65 Z238 65)⟩,⟨Z1128,Z5255,Z1128,Z1128⟩,⟨Z1993,(R Z6050 u70 70),Z1993,Z1993⟩,⟨Z2819,(R Z6905 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z500,Z4878,Z7667,Z500⟩,⟨(R u89 Z1336 89),Z5404,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2208,Z6272,Z2208,Z2208⟩,⟨(R u122 Z3093 122),Z7046,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R Z669 u73 73),Z5030,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1560 96),Z5581,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),Z6474,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7174,Z3417,Z3417⟩⟩,⟨⟨Z936,Z5144,Z936,Z936⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2645,Z6772,Z2645,Z2645⟩,⟨Z3665,Z7336,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z309,Z4763,Z7526,Z309⟩,⟨Z1173,Z5281,Z1173,Z1173⟩,⟨(R u48 Z2038 48),(R (R Z6096 u70 70) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2839,(R Z6933 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z522,Z4916,(R Z7757 u123 123),Z522⟩,⟨(R Z1411 u123 123),Z5433,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2259 48),Z6332,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7072,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R Z723 u70 70),Z5062,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1605 96),Z5671,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z6616,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩,⟨⟨Z1003,Z5167,Z1003,Z1003⟩,⟨(R u99 Z1854 99),Z5863,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2674,Z6794,Z2674,Z2674⟩,⟨Z3759,Z7377,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3828,Z7415,Z141⟩,⟨Z1041,Z5202,Z1041,Z1041⟩,⟨(R Z1919 u97 97),Z5970,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2750,Z6843,Z2750,Z2750⟩⟩,⟨⟨Z357,Z4799,Z7591,Z357⟩,⟨(R u32 Z1206 32),Z5320,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6154,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z6969 u70 70) u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z591,Z4960,Z591,Z591⟩,⟨Z1474,Z5497,Z1474,Z1474⟩,⟨Z2326,Z6388,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7105 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z5088,Z775,Z775⟩,⟨(R u96 Z1656 96),Z5744,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6721 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,(R Z7285 u123 123),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3875,Z7449,Z185⟩,⟨(R Z1093 u81 81),Z5230,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1955,(R Z6022 u123 123),Z1955,Z1955⟩,⟨Z2787,(R Z6886 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4848,(R Z7628 u123 123),Z459⟩,⟨(R u96 Z1245 96),Z5362,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u122 Z2170 122),Z6218,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u57 Z3003 57),(R Z7017 u70 70),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z646,Z5002,Z646,Z646⟩,⟨(R u32 Z1532 32),Z5548,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),(R Z6441 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7147,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5111,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z5792,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2554 113),Z6750,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z7316,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z262,Z4745,Z7489,Z262⟩,⟨Z1143,Z5259,Z1143,Z1143⟩,⟨(R u99 Z2009 99),(R Z6062 u70 70),(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2823,(R Z6912 u70 70),Z2823,Z2823⟩⟩,⟨⟨Z504,Z4892,(R Z7676 u123 123),Z504⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5413,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2228,Z6294,Z2228,Z2228⟩,⟨(R u125 Z3139 125),Z7054,(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z677,Z5043,Z677,Z677⟩,⟨(R u32 Z1576 32),Z5585,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R Z6488 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,Z7181,Z3433,Z3433⟩⟩,⟨⟨Z967,Z5148,Z967,Z967⟩,⟨(R Z1839 u35 35),Z5835,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6777 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3677,(R Z7341 u123 123),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z328,Z4768,Z7546,Z328⟩,⟨Z1181,Z5292,Z1181,Z1181⟩,⟨(R u48 Z2045 48),Z6110,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2844,(R Z6940 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z545,Z4923,Z7797,Z545⟩,⟨(R u32 Z1425 32),Z5455,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),(R Z6343 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3182 u61 61),Z7077,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u32 Z1628 32),Z5687,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z6640,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3464,(R Z7225 u123 123),Z3464,Z3464⟩⟩,⟨⟨Z1015,Z5173,Z1015,Z1015⟩,⟨Z1870,Z5870,Z1870,Z1870⟩,⟨Z2678,Z6802,Z2678,Z2678⟩,⟨Z3763,Z7384,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31070 ok31070)
