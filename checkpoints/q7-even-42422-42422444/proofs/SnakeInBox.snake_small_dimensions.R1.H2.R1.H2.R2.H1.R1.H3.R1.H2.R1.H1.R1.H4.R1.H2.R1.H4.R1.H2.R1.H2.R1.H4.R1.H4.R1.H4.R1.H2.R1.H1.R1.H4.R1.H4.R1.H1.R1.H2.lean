import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s32499 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3457325) (lf 8781596043866528170054) (lf 1138821)) (node (lf 160531650773029) (lf 9372026939125384740892) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521434181) (lf 88520216494094) (lf 178126521434181) (lf 178126521434181)) (node (lf 6375989279) (lf 78073513033742) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723173) (lf 8855337967672552390696) (lf 59927477723173) (lf 59927477723173)) (node (lf 129207314800843) (lf 891802896977936420) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992018976014504) (lf 8560036929110215540756) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161191059) (lf 9371720687753653223440) (lf 14161191059) (lf 14161191059)) (node (lf 102266796662930) (lf 9298239979323086733370) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436448841) (lf 1157555960211685458) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014928) (lf 1044946171204288534) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 102814874558611) (lf 9372080980121890029592) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074925) (lf 725156514947497992) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 891787501197901832) (lf 8120901717) (lf 8120901717)) (node (lf 69827243663455) (lf 7748542328248197529636) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 1071986461874438252) (lf 13221798021)) (node (lf 11678318759) (lf 6862999530218191224862) (lf 11678318759) (lf 11678318759)) (node (lf 5839118407) (lf 1157555956050935828) (lf 5839118407) (lf 5839118407)) (node (lf 1056857) (lf 7231925395697705566222) (lf 1056857) (lf 1056857))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 9371756731943835041836) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1044926379994693665) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868396) (lf 1071938083362816020) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 117108257235091) (lf 9372026932528314974224) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058197) (lf 9372081006510169096264) (lf 12685058197) (lf 12685058197)) (node (lf 8855378520966094717072) (lf 7305550239107557474312) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 15369674933) (lf 7453232287984164061210) (lf 15369674933) (lf 15369674933))) (node (node (lf 33537051025429) (lf 7379454319987958022172) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 945844441561317384) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 945832893064855564) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 882796794617561126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289447) (lf 9297996769550045495326) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 141300800765974) (lf 57729796874249) (lf 57729796874249)) (node (lf 1712289) (lf 909805198242299918) (lf 1712289) (lf 1712289))) (node (node (lf 43433863667727) (lf 3408255) (lf 43433863667727) (lf 43433863667727)) (node (lf 16040452239) (lf 9372080991117006307372) (lf 16040452239) (lf 16040452239)) (node (lf 8707854107422429315212) (lf 1157552659529269298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 945846087204503574) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957683957892) (lf 7527028270378879615000) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655833) (lf 9372081008709192351820) (lf 3825655833) (lf 3825655833)) (node (lf 51132995510293) (lf 891787497707847688) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756508728) (lf 7748542322750639390746) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 8117414157133615939724) (lf 6863008536317934354460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 747686058225090572) (lf 12819226783) (lf 12819226783)) (node (lf 999920078253867162) (lf 8781451896792614846476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457297) (lf 1071947978967466022) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12550791341) (lf 8855419026968287068190) (lf 12550791341) (lf 12550791341)) (node (lf 7969930299079227113608) (lf 891801247240732698) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1062930883167830036) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072136) (lf 1144052856904466556) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 8043618185729653817398) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 1157554859894734918) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773485263) (lf 1044932977064558614) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107194376) (lf 7896107267041817853976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 9298239996915272777818) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 8560036922513145774088) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727731871803) (lf 8781397866791225835556) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999887088878043278) (lf 9371846795140289593372) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105533) (lf 747686058359308302) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 7453151216593801478158) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 8560235103986494619698) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597579) (lf 3195187) (lf 1071965571153510470) (lf 1597579)) (node (lf 95119098552453) (lf 8043537107742221467678) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 1157509776561881108) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 8559982882616152113166) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 9298077839840896450600) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058124478159274122) (lf 1157554857613033508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 7748434233061047418900) (lf 16040960235) (lf 16040960235))) (node (node (lf 945853788618653843) (lf 8043618164838932889616) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11363464596172608782356) (lf 9372080998813587701818) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436416017) (lf 127554154348648) (lf 5436416017) (lf 5436416017)) (node (lf 9445818463007429755056) (lf 1044950569250865174) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008776339) (lf 6862900449926877265948) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107757) (lf 1157506477221642248) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 8781596009781667708936) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186097745982) (lf 945846089889234980) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 319497) (lf 3178821) (lf 319497) (lf 319497)) (node (lf 22542605918217) (lf 6863008537417445982238) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263121064130) (lf 141297579147286) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827033) (lf 8560090969007209201678) (lf 1827033) (lf 1827033))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 1157554857747251238) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873069) (lf 882790193923571734) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657349) (lf 5829873772398985314328) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796951) (lf 9298113888429124780108) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410953392339) (lf 639585922064695304) (lf 120410953392339) (lf 120410953392339)) (node (lf 136354744402100) (lf 7305712378589747757082) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 51129237020685) (lf 7527046286976412385308) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 1157554855733985288) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 693631316616495116) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 8707755006783841157158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 8043681222930297585694) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 141302814277654) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 945833995261329422) (lf 1925315) (lf 1925315))) (node (node (lf 783713206245908618) (lf 3539327) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288719405) (lf 9298077843139431333934) (lf 3288719405) (lf 3288719405)) (node (lf 43435743043599) (lf 141299190546482) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 882796790993436694) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47830836387863) (lf 7527046284777389129752) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 74774978150408) (lf 14564368595) (lf 14564368595)) (node (lf 2040041) (lf 8707809043382299934746) (lf 2040041) (lf 2040041))) (node (node (lf 52228882915351) (lf 7527109337371195686940) (lf 52228882915351) (lf 52228882915351)) (node (lf 499769) (lf 1157532865769537548) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 891789700221157388) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 882803391687327794) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 15772115117) (lf 9298239963929923944478) (lf 15772115117) (lf 15772115117)) (node (lf 8560262142083443753096) (lf 1157540563290570778) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 7748326146669990330388) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015049) (lf 5829873768000938803216) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686377) (lf 8043699252721969889338) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 141300532723782) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788374702) (lf 891820483057057814) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7969822190145161560200) (lf 8855355973274968883224) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67623924949019) (lf 9372081016405773746266) (lf 67623924949019) (lf 67623924949019)) (node (lf 47834326425623) (lf 7305712368694143107080) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 7453286336677250744356) (lf 8255135803) (lf 8255135803))) (node (node (lf 1318945) (lf 9298077833243826683932) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 882794047180668942) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 666610818363850766) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 1044932978272960562) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 10000343173) (lf 3391797) (lf 945866980610162762) (lf 10000343173)) (node (lf 125906229502117) (lf 8043555122140730982430) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1157522970701611028) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 7305649321597894688782) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3441009) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684992677) (lf 9298140890235679752232) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 801732003941990438) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958123) (lf 7748524305053594992660) (lf 1958123) (lf 1958123))) (node (node (lf 46732801155093) (lf 9150485859658302554128) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622771) (lf 9371900862525073948744) (lf 12416622771) (lf 12416622771)) (node (lf 16174948559) (lf 130852689231982) (lf 16174948559) (lf 16174948559)) (node (lf 203417839091762) (lf 1062977062656868374) (lf 203417839091762) (lf 203417839091762))) (node (node (lf 6862900449933387776138) (lf 7822131141761518780444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 738678858701897736) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 6567680478356856487948) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 7748434242956652068902) (lf 1056895) (lf 1056895)))) (node (node (node (lf 581647) (lf 3293509) (lf 581647) (lf 581647)) (node (lf 57727112224777) (lf 7379535385880762466334) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 141298384551958) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 7748515294555805351950) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 9371864818334892130348) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323533) (lf 882803394304573490) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 1044919782924828694) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 8043483061248158040088) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 9150566957436944203852) (lf 101717107957927) (lf 101717107957927)) (node (lf 981902380739748034) (lf 7305577260705321746440) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16711868599) (lf 8707664928194223816730) (lf 16711868599) (lf 16711868599))) (node (node (lf 85837127663781805736230924) (lf 9371720694350722990108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 725160913262510092) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 7748380185467472363532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 8560199068592405823526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111941) (lf 3359055) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 9298077834343338311710) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 10805526550) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 693635708220522516) (lf 15638241477) (lf 15638241477))) (node (node (lf 927837191354310794) (lf 981891931620196380) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7583703085) (lf 9298276001523035996206) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 1157552660737228868) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253582) (lf 1044926379994693654) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 3691241495) (lf 8043564126041450856472) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 8855401042256591503444) (lf 12416639129) (lf 12416639129)) (node (lf 14295916741) (lf 8781343808202534502408) (lf 14295916741) (lf 14295916741)) (node (lf 16712016089) (lf 1062934182642941978) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636696838159) (lf 8043618171436002656284) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 1157554856002420748) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 945832895749701644) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 8707755013380910923826) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 102266259734666) (lf 9371720700947792756776) (lf 102266259734666) (lf 102266259734666)) (node (lf 181424653697099) (lf 1157554856941944858) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621361843598065704) (lf 7748371182666264117268) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114908697043081) (lf 9371648630159615164432) (lf 114908697043081) (lf 114908697043081)) (node (lf 1378133375436881971) (lf 8043708259921224646714) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125297862) (lf 1157554860163170378) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 107760327360534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738724379) (lf 8855392002071987912728) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325107) (lf 9372081032898448162936) (lf 12819325107) (lf 12819325107)) (node (lf 14564384967) (lf 8781451894593591590920) (lf 14564384967) (lf 14564384967)) (node (lf 14020102025499227553852) (lf 801730901813116964) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270353) (lf 8855392004271011168284) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 1157536164438687758) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 801718802353143822) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 891820486546735172) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074117765) (lf 3350935) (lf 8781695129655400267858) (lf 11074117765)) (node (lf 1026919682631049348) (lf 6862972508620426952734) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 1157540562887917588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778329) (lf 6567788565847425204238) (lf 778329) (lf 778329))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906349229) (lf 9372026945722454507560) (lf 15906349229) (lf 15906349229)) (node (lf 100344237589254090412032012) (lf 1157533967026012198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 8781596016378737475604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243039680132481045) (lf 9371864802941729341456) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12148170901) (lf 9298239987019668127816) (lf 12148170901) (lf 12148170901)) (node (lf 14027432081) (lf 7748263089678137262088) (lf 14027432081) (lf 14027432081)) (node (lf 16711983285) (lf 6567779565245240213530) (lf 16711983285) (lf 16711983285))) (node (node (lf 8043618171440365453450) (lf 9150296715071022415900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091061) (lf 1157532865501102088) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 747674506507763724) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 801732001324744742) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 7896044219945569435678) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 141300398063638) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 891790799732785166) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 9298140892434703007788) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 909824992068845618) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 801730896981164054) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 7379409281792660979736) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292339) (lf 9298239989218691383372) (lf 12819292339) (lf 12819292339)) (node (lf 1744981) (lf 693629111150755848) (lf 1744981) (lf 1744981)) (node (lf 16644751542) (lf 882790197547794458) (lf 16644751542) (lf 16644751542))) (node (node (lf 121506572181645) (lf 8043564128240474112028) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 725164211797442572) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 7453286323483111211020) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 8781596026274342125606) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261243017) (lf 3277139) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 9371873817837565493278) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 1157516374034399258) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 891794094777614356) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 1144026468625399884) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702701) (lf 8043744285419708792884) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 141300398506052) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192090831) (lf 882803388063301654) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253401) (lf 7527091320773662916632) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9372081013107238862932) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 6567788562548890320904) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979483) (lf 7305658340891777351716) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 9371783744745506291740) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 141296773808142) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 5682263785514463297550) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 8560199075189475590194) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 128655344124042) (lf 8043618178033072422952) (lf 128655344124042) (lf 128655344124042)) (node (lf 129206509478091) (lf 747687708901818404) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789159081) (lf 7231871355800711905300) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252850312) (lf 6641584550441164013584) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 102816619585683) (lf 8855419042361449857082) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 1044950573076250706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 1062958370958917654) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270064576834289691) (lf 9150666008041444212760) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124085) (lf 141300800765985) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 882780301943144456) (lf 14967038151) (lf 14967038151)) (node (lf 16980484317) (lf 8781532974780047196196) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319057) (lf 9150566931048665137180) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 1157552657113350158) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 945833992576483342) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 1071964471641882692) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1204357) (lf 3506477) (lf 945864781586907206) (lf 1204357)) (node (lf 160532187643941) (lf 9372062967922403770396) (lf 160532187643941) (lf 160532187643941)) (node (lf 178126521466949) (lf 141296774627342) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523603999) (lf 6567734522651896659982) (lf 8523603999) (lf 8523603999))) (node (node (lf 1207006483456327693) (lf 3342701) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 59926403915789) (lf 9371846801737359360040) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 1157536165915082788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117020815994978472) (lf 8781397857995132813332) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12013756563) (lf 8043564121643404345360) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 9372026955618059157562) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 115459526443090) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107210014896) (lf 1062960569982205974) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120407060603027) (lf 6346391615862070296604) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074909) (lf 1157502079175065608) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 7748542312855034740744) (lf 5973385241) (lf 5973385241)) (node (lf 69827243663423) (lf 909817292870205476) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12215189671) (lf 7379508364282998194206) (lf 12215189671) (lf 12215189671)) (node (lf 1468220762757857351) (lf 88520619147284) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729121) (lf 7305712371992677990414) (lf 729121) (lf 729121))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 8043618180232095678508) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 1044926383820439590) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639371844329504812) (lf 738675003700232214) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 99516339626131) (lf 9298275985030361579536) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148056213) (lf 8043708269816829296716) (lf 12148056213) (lf 12148056213)) (node (lf 1728595) (lf 7748272096877392019464) (lf 1728595) (lf 1728595)) (node (lf 138555109966036) (lf 7748380193164053757978) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 51129237069845) (lf 8043537106642709839900) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 1157540562082611208) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 1062926485121318924) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 7453376409769309945894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335497) (lf 9371783745845017919518) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 115459526115350) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9445732885817342951584) (lf 8560235084195285319694) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 8043618181331607306286) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 1062947379399721010) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1044925280483049494) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957885309060) (lf 8043537104443686584344) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 8855419053356566134862) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731860) (lf 909801896485765128) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1693423836756377656) (lf 8560199061995336056858) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 8117414157133615890572) (lf 7379517370382741323804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 801729253753634828) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253801626) (lf 801717707673583628) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490065) (lf 7305793456577180106802) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652559497) (lf 3424599) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745468555) (lf 9150566932148176764958) (lf 11745468555) (lf 11745468555)) (node (lf 8560226109437932765320) (lf 909815645750247450) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 1071938082556788756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849055752) (lf 7379382255796850196496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 8855392018564662329398) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 108859839004705) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485231) (lf 1062947375842476054) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828750302635262088) (lf 8043681219631762702360) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624059232283) (lf 9372026973210245202010) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106587159) (lf 8707610875103090622472) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523833435) (lf 747687706284572708) (lf 8523833435) (lf 8523833435))) (node (node (lf 999903581619609754) (lf 7822338307344378200092) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515697) (lf 1157516373229092878) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 7748299121773691174926) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 8707809056576439468082) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597587) (lf 3277107) (lf 8560235117180634153034) (lf 1597587)) (node (lf 125905692598437) (lf 8855193846986918133790) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 747686058761961492) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 693632416128122894) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787531) (lf 3309935) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686309) (lf 9371864816135868874792) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 1157555957124677668) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 8560090972305744085012) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 7822320286348798918672) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608667668) (lf 9298077857433082495048) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965201) (lf 141302814425192) (lf 7583965201) (lf 7583965201)) (node (lf 1007699) (lf 1062964968028782614) (lf 1007699) (lf 1007699))) (node (node (lf 120407194820755) (lf 7379409283991684235292) (lf 120407194820755) (lf 120407194820755)) (node (lf 8389107741) (lf 88519813021704) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 945830696726446088) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002892771967038) (lf 7231925408891845099558) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 581641) (lf 3195205) (lf 581641) (lf 581641)) (node (lf 57727112241189) (lf 7379517371482252951582) (lf 57727112241189) (lf 57727112241189)) (node (lf 117661167575234) (lf 90170758299670) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 8707664921597154050062) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 8855355984270085161004) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849485) (lf 1157555957258895398) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127639725) (lf 891797393312530454) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339658901) (lf 6198808653873847435288) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307680279) (lf 9371900864724097204300) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211795902611) (lf 666607513118081032) (lf 118211795902611) (lf 118211795902611)) (node (lf 138553767657652) (lf 7453286331179692605466) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 85837127537679366701088780) (lf 8043555121041219354652) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 88519813840904) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 6567788564747913576460) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8781541983078813581350) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499205) (lf 3391821) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104984289445) (lf 9298059819944828796958) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502125765) (lf 129753177489430) (lf 119310502125765) (lf 119310502125765)) (node (lf 15705342146) (lf 1044913187063660558) (lf 15705342146) (lf 15705342146))) (node (node (lf 927828394321764490) (lf 981891930814890000) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288719377) (lf 9371864819434403758126) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 1157533969039278148) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574767) (lf 891803990382395414) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3691192343) (lf 8043555118842196099096) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 9372026966613175435342) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530389) (lf 6125012661583527231496) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040025) (lf 8781596019677272358938) (lf 2040025) (lf 2040025))) (node (node (lf 34636696870927) (lf 7600896313666168111132) (lf 34636696870927) (lf 34636696870927)) (node (lf 499761) (lf 945844441829752844) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 909804098730672140) (lf 6241869909) (lf 6241869909)) (node (lf 3375385) (lf 7453376416366379712562) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 15772000395) (lf 9372026940224896368670) (lf 15772000395) (lf 15772000395)) (node (lf 1663051) (lf 1044923634571608090) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098120) (lf 693635714663006228) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 114908697059465) (lf 6862891436130552741904) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686353) (lf 8855355991966666555450) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 945866983227408458) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913600174) (lf 945863679390810134) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1269787) (lf 9298077831044803428376) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091634) (lf 9298276037806919712880) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12617996333166656897046) (lf 7453286321284087955464) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2072701) (lf 7748434241857140441124) (lf 2072701) (lf 2072701))) (node (node (lf 270367) (lf 9371864809538799108124) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 1157532865903755278) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 693632409685639182) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 1062947376782475314) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 11074084997) (lf 3424565) (lf 1044946172412493898) (lf 11074084997)) (node (lf 1026919682631073957) (lf 8855211861385427648542) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907840311429) (lf 891801246838079508) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587343) (lf 7748371179367729233934) (lf 17114587343) (lf 17114587343))) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611185293) (lf 9371927866530652176424) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 882796797234806822) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925323) (lf 891794098267668500) (lf 1925323) (lf 1925323))) (node (node (lf 46732801187861) (lf 9298059812248247402512) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995749) (lf 8855419050058031251528) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448465) (lf 141303217078382) (lf 14027448465) (lf 14027448465)) (node (lf 16980582613) (lf 127551536955414) (lf 16980582613) (lf 16980582613))) (node (node (lf 8043492070650799079562) (lf 7895918118056491204636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091067) (lf 747686057956655112) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 7748272099076415275020) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 8560090982201348735014) (lf 1056893) (lf 1056893)))) (node (node (node (lf 319511) (lf 3342661) (lf 319511) (lf 319511)) (node (lf 89464347826477860678582280) (lf 7527109338470707314718) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933166964805) (lf 97867339808790) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 882783600478027790) (lf 1810641) (lf 1810641))) (node (node (lf 2080514063) (lf 3416479) (lf 2080514063) (lf 2080514063)) (node (lf 16040468655) (lf 8043708252224643252268) (lf 16040468655) (lf 16040468655)) (node (lf 130306960629957) (lf 1157532868319674418) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1062934181702746134) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626117) (lf 9371648634557661675544) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639155) (lf 9298140910026889052236) (lf 12416639155) (lf 12416639155)) (node (lf 963886882651390098) (lf 7453151213295266594824) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114521783) (lf 8781451904489196240922) (lf 17114521783) (lf 17114521783))) (node (node (lf 86322065875085) (lf 6715398554930970476572) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 1157506477490077708) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 8707610877302113878028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 909818392381833254) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 9371864810638310735902) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 17247977494) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 738671705165316116) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 878304192522305566) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 8043618184630142189620) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 1157554859760517188) (lf 61029271330831) (lf 61029271330831)) (node (lf 1648386740367253550) (lf 1062940778772611094) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 5838725143) (lf 7379508360984463310872) (lf 5838725143) (lf 5838725143)) (node (lf 16711622839) (lf 9298239993616737894484) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 6567779555349635563528) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712016057) (lf 1071941381897699354) (lf 16712016057) (lf 16712016057))) (node (node (lf 52228882882575) (lf 8855274910680699322396) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 88520082276364) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1062926486061547532) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 8781541989675883348018) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1269899) (lf 3514795) (lf 1269899) (lf 1269899)) (node (lf 128655344124076) (lf 8855220874082240544808) (lf 128655344124076) (lf 128655344124076)) (node (lf 181425459003467) (lf 1071945232335880218) (lf 181425459003467) (lf 181425459003467)) (node (lf 128108474212521) (lf 8781388850795878055956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6493974569610265067656) (lf 6862900443329807499280) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816619602099) (lf 8855364999165921312826) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 1157555959674814538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 909835981346619414) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 8043744270026546003992) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325083) (lf 141296371245064) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 801715508650328072) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227422780) (lf 7748515306650433257508) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 9371900838335818137628) (lf 1319071) (lf 1319071)) (node (lf 1630403) (lf 945844441963970574) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 882783596853772302) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 7748542345840383574084) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221601413) (lf 3375425) (lf 1044950570459005010) (lf 13221601413)) (node (lf 1368103) (lf 7379481342685233922078) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1157552657516003348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778321) (lf 7305658328797149446158) (lf 778321) (lf 778321))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 9298275998224501112872) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 1157536166049300518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 945837293796212756) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039680132513813) (lf 8043708236831480463376) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622757) (lf 9372026963314640552008) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 639585915353808904) (lf 16174948553) (lf 16174948553)) (node (lf 16711852213) (lf 738675009471676442) (lf 16711852213) (lf 16711852213))) (node (node (lf 8043618172539877081226) (lf 9297870667660967264284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 891801246032773128) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 801717702841516044) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 7305793449980110340134) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1677860873) (lf 3490121) (lf 1677860873) (lf 1677860873)) (node (lf 92919941079177) (lf 8043618172535514284062) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 108862456250390) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105561) (lf 7748542316153569624078) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3539325) (lf 43433863553039) (lf 43433863553039)) (node (lf 16040452263) (lf 9371927868729675431980) (lf 16040452263) (lf 16040452263)) (node (lf 8117504253868195217548) (lf 1157536166854606898) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 882795691481792534) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822122132367603810436) (lf 8043492068447412797464) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388647) (lf 9372026965513663807564) (lf 12282388647) (lf 12282388647)) (node (lf 51132995625029) (lf 747672307484508168) (lf 51132995625029) (lf 51132995625029)) (node (lf 17047404726) (lf 7453376403172240179226) (lf 17047404726) (lf 17047404726))) (node (node (lf 6936696433977169445004) (lf 6862999529118679597084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819292335) (lf 1157509776025010188) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 7748434228663000907788) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375377) (lf 945847189400862758) (lf 3375377) (lf 3375377)))) (node (node (node (lf 756688309946753156) (lf 3391829) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8560118005452542083208) (lf 8043735266125826129950) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 801729254693158938) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 909808493555531796) (lf 1876165) (lf 1876165))) (node (node (lf 44533509398537) (lf 981897981551394894) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702697) (lf 9298239976024551850036) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 1157536168196784198) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 891810587452260374) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13745439023113) (lf 7379535382582227583000) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 9372026971011221946454) (lf 12416524441) (lf 12416524441)) (node (lf 14295802005) (lf 7231871349203642138632) (lf 14295802005) (lf 14295802005)) (node (lf 69827377979451) (lf 7453232293481722200100) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014032031887) (lf 7527172387765978988572) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 725164211931660302) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 6051198666989325418510) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 8707773027779420438578) (lf 3293467) (lf 3293467)))) (node (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 9297996775047603634216) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 801730904430362660) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835670185) (lf 7305658332095684329492) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674638256168252833928) (lf 8855193839290336739344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102266796671155) (lf 9150566947541339553850) (lf 102266796671155) (lf 102266796671155)) (node (lf 8781650092016033906830) (lf 1157552661676752978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 1071965570347876374) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421711769747) (lf 9298239960631389061144) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124077) (lf 141302814277665) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 7453376393276635529224) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980484285) (lf 882795695105933348) (lf 16980484285) (lf 16980484285))) (node (node (lf 1351717) (lf 9298140883638609985564) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1157554856136638478) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 1044913185855029262) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 909835984567877702) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1597573) (lf 3359023) (lf 1044943973389238342) (lf 1597573)) (node (lf 160532187676709) (lf 9372080982320913285148) (lf 160532187676709) (lf 160532187676709)) (node (lf 117111747322053) (lf 88520618328084) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 7453178238191565750286) (lf 14967070935) (lf 14967070935))) (node (node (lf 1207006484530069517) (lf 3162479) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11068316686594672459788) (lf 8855355982071061905448) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634004080183119200394) (lf 1157540563961659428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621220008) (lf 747678910191550484) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14161240211) (lf 7379508356586416799760) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 9298276008120105762874) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 141301338030162) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 1071967769371164694) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102814874558603) (lf 6420178592157042720796) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107765) (lf 725157614459142152) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 8560235080896750436360) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577404478) (lf 8560235096289913225252) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 122889) (lf 3522881) (lf 122889) (lf 122889)) (node (lf 12215238823) (lf 8043591150937750011934) (lf 12215238823) (lf 12215238823)) (node (lf 118211393167559) (lf 141297177280532) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7453286324582622838798) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 9371783753541599313964) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 1044926381672955942) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441399271468) (lf 747682203089190934) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 117108525670547) (lf 9372062961325334003728) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 9298086866831360507980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 8559928836122088685576) (lf 6107619411) (lf 6107619411)) (node (lf 138555109966004) (lf 747682208726433818) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 33537051025421) (lf 9371702679952213475356) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 1044923633363648520) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 76974001405964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7748524314949199642662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3260747) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160359) (lf 7822320294045380313118) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 141301337702422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 8707809036785230168078) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 8043699246124900122670) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1157554858552557618) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 90168141053974) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080579607) (lf 8855193843688383250456) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 9298140911126400680014) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429617172) (lf 945830694041600008) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070709319761976) (lf 909811795312066586) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 17044242358287) (lf 8043600157037493141532) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 1157522970164740108) (lf 516153) (lf 516153)) (node (lf 990912328639266970) (lf 7748524300655548481548) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522833) (lf 7453367409167124955186) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3539287) (lf 9597722763) (lf 9597722763)) (node (lf 15772016813) (lf 9298140884738121613342) (lf 15772016813) (lf 15772016813)) (node (lf 8560262138234951729288) (lf 1157536165243994138) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 81372047917076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79724190736521) (lf 8043465042451602014224) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686381) (lf 8043744286519220420662) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 108862456676422) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 1071954575231434774) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878685320454292) (lf 9298059816646293913624) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67624193450035) (lf 9298276025712291807322) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232641470535) (lf 747672313121783816) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523833403) (lf 7231925407792333471780) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 8043699236229295472668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 801729253887852558) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 8559955861018387841038) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 8781596032871411892274) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 106662426919044) (lf 3309875) (lf 8707809069770579001418) (lf 106662426919044)) (node (lf 99517145063557) (lf 6862963501421172195358) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 1157516373631746068) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 6125057700878335901710) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293049483) (lf 3342703) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686285) (lf 8855419032465845207080) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710789) (lf 90170759004196) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941739) (lf 8781451901190661357588) (lf 1941739) (lf 1941739))) (node (node (lf 29139004497941) (lf 7896107262643771342864) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 9371864833728054919240) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448525) (lf 129753177604204) (lf 14027448525) (lf 14027448525)) (node (lf 1007667) (lf 1071972167417741334) (lf 1007667) (lf 1007667))) (node (node (lf 120409073901723) (lf 7526983236581629083676) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 725164211529007112) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 1044909888528777224) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708313116862) (lf 7305712385186817523750) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 188431) (lf 3227973) (lf 188431) (lf 188431)) (node (lf 57727112241161) (lf 7527091324072197799966) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661570228418) (lf 141298250317846) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105567) (lf 8781451897892126474254) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142112670088899641358) (lf 9150503889449974857772) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130305886871693) (lf 91270270631974) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 909811792090447894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525703317) (lf 6862891440528599253016) (lf 117108525703317) (lf 117108525703317)) (node (lf 30239992635415) (lf 9298122895628379537484) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 6124985639985762959368) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114800343) (lf 7748434236359582302234) (lf 17114800343) (lf 17114800343))) (node (node (lf 85837127663781805736280084) (lf 8855211860285916020764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 141296371974152) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 7231871351402665394188) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 891803993872318502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 8043699237328807100446) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 141303082745878) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1062927585573175310) (lf 15906709733) (lf 15906709733))) (node (node (lf 927837190414786698) (lf 878288799225069596) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3288703017) (lf 8043708253324154880046) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556239) (lf 1157536168062566468) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 909818389160312854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838675991) (lf 9371720692151699734552) (lf 5838675991) (lf 5838675991)) (node (lf 12416639157) (lf 9298276019115222040654) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 7305604282303086018568) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039993) (lf 945840592331096090) (lf 2039993) (lf 2039993))) (node (node (lf 52228882915343) (lf 7822257242551085383708) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056825) (lf 1157540562351046668) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 8707809035685718540300) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 7748524321546269409330) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10403045515) (lf 3408225) (lf 10403045515) (lf 10403045515)) (node (lf 15772115119) (lf 9372080983420424912926) (lf 15772115119) (lf 15772115119)) (node (lf 50033081294923) (lf 1157552657918656538) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 6125057704176870785044) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 114910844559503) (lf 7379400270195359711248) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 9298077849736501100602) (lf 1466419) (lf 1466419)) (node (lf 122609439662223) (lf 1157540566511796298) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788145326) (lf 1062957271447273494) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 32437673631771) (lf 9371864807339775852568) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107379) (lf 9372063014101892137072) (lf 12685107379) (lf 12685107379)) (node (lf 119311441748167) (lf 7748434226463977652232) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 8560090981101837107236) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270365) (lf 8043708243428550230044) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 891801246435426318) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 738668406630432782) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1071954576037232690) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 13221568645) (lf 3359031) (lf 1062960570922008650) (lf 13221568645)) (node (lf 1026915284316102788) (lf 9297933719155262193694) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172896167502018) (lf 909815645347594260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14966972575) (lf 8707601871202370748430) (lf 14966972575) (lf 14966972575))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218149) (lf 9150666016837537234984) (lf 15906218149) (lf 15906218149)) (node (lf 59929625468997) (lf 1157532867514368038) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 7748542319452104507412) (lf 1941613) (lf 1941613))) (node (node (lf 1243022086335823893) (lf 9371846788543219826704) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058227) (lf 9371927884122838220872) (lf 12685058227) (lf 12685058227)) (node (lf 14027432137) (lf 6124949611188743929864) (lf 14027432137) (lf 14027432137)) (node (lf 16980582581) (lf 129750560243734) (lf 16980582581) (lf 16980582581))) (node (node (lf 8043618172539944263826) (lf 8043492070646436053020) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12685058221) (lf 801729253485199368) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 639588121087950860) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 8707664934791293583398) (lf 1056889) (lf 1056889)))) (node (node (node (lf 581655) (lf 3162439) (lf 581655) (lf 581655)) (node (lf 89464347826477860678565896) (lf 7600896314765679738910) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259987013) (lf 141299189956630) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 7748524301755060109326) (lf 2105565) (lf 2105565))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 97318524477583) (lf 9371900847131911159852) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 891810593559330866) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 84670582833174) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670533) (lf 6715326495137909162008) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639143) (lf 9371927886321861476428) (lf 12416639143) (lf 12416639143)) (node (lf 981901281160872082) (lf 7748299118475156291592) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17047683286) (lf 801725404254978074) (lf 17047683286) (lf 17047683286))) (node (node (lf 121506572230797) (lf 6862972507520915324956) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 88520081457164) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 747674512145039372) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 8560235097389424853030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187435657) (lf 3162451) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 8043708244528061857822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 738678859909857306) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941733) (lf 747678904554274836) (lf 1941733) (lf 1941733))) (node (node (lf 9346855575561) (lf 981891931754414110) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703081) (lf 8855355988668131672116) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 1157555959272161348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648379043718479918) (lf 1071947978161569814) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447049751) (lf 7527082313574408159256) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 9372026969911710318676) (lf 12416622761) (lf 12416622761)) (node (lf 14295916693) (lf 7231862342004387381256) (lf 14295916693) (lf 14295916693)) (node (lf 16711884985) (lf 6567788577942053109796) (lf 16711884985) (lf 16711884985))) (node (node (lf 86441664369572614550798358) (lf 9150422815860589019164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 141296640409612) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1071933685316304908) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 891810590942085170) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 128654538801290) (lf 9371756729744811786280) (lf 128654538801290) (lf 128654538801290)) (node (lf 181425459019851) (lf 88521021800474) (lf 181425459019851) (lf 181425459019851)) (node (lf 136905372803273) (lf 738671710936793108) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674566190327676371080) (lf 7379409277394614468624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617462112403) (lf 8043735281518988918842) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781587041621250719886) (lf 111061479931978) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991998988336) (lf 945864778902454294) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1270064574955225115) (lf 8855419023669752184856) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12550824091) (lf 88520082333708) (lf 12550824091) (lf 12550824091)) (node (lf 14967038163) (lf 7305793433487435923464) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792889672121417788) (lf 8560172045895129923620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 8043744272225569259548) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 1157540562485264398) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 891790796242731022) (lf 6376087631) (lf 6376087631)) (node (lf 3326245) (lf 909834885056249924) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 11074183301) (lf 3408193) (lf 1062964968968519762) (lf 11074183301)) (node (lf 1324087980348211239) (lf 7600842271570151194654) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670172895966150788) (lf 1157554856539291668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 761945) (lf 7748380186566983991310) (lf 761945) (lf 761945))) (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 9372062974519473537064) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 945847192018108454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 8781695095570539806740) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 8855391997673941401616) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 9298276015816687157320) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 6124958618387998687240) (lf 14027399313) (lf 14027399313)) (node (lf 16980418773) (lf 6567788572444494970906) (lf 16980418773) (lf 16980418773))) (node (node (lf 1286173) (lf 9371657643955939688476) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 1157533965012746248) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 882782497342144524) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 7748515307749944885286) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2751602697) (lf 3539273) (lf 2751602697) (lf 2751602697)) (node (lf 128104447402149) (lf 8855274911780210950174) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 141300532297750) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 8560199055398266290190) (lf 1777825) (lf 1777825))) (node (node (lf 3154370575) (lf 3359103) (lf 3154370575) (lf 3154370575)) (node (lf 12819226767) (lf 9372026947921477763116) (lf 12819226767) (lf 12819226767)) (node (lf 8707800064226900869260) (lf 945853789087875122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 891802890870751254) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957885309074) (lf 6641584554839210524696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292327) (lf 9298276018015710412876) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 801715503818260488) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7748524308352129875994) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 7527082315773431414812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292319) (lf 738678858970333196) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867210) (lf 8560090967907697573900) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408145) (lf 1044926381203193894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900803498022609028) (lf 3424597) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8560118009301034123400) (lf 8855392005370522796062) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 1157522971104264218) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876133) (lf 945837291111366676) (lf 1876133) (lf 1876133))) (node (node (lf 82208726765350394861289480) (lf 1144046259834699888) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702673) (lf 9372026952319524274228) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 945864784204152902) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 909824986230177814) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107210772) (lf 8043618169236979400728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 9372081014206750490710) (lf 16711622825) (lf 16711622825)) (node (lf 8117540287063797563540) (lf 7305658325498614562824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615707) (lf 7748380198661611896868) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 8043681221830785957916) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 1157509776159227918) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 6124985643284297842702) (lf 8389369885) (lf 8389369885)) (node (lf 3326235) (lf 8781560004074392862770) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 9371783751342576058408) (lf 59926672416805) (lf 59926672416805)) (node (lf 129207314784459) (lf 1157522971775352868) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 7453232284685629177876) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10403094675) (lf 9371702673355143708688) (lf 10403094675) (lf 10403094675)) (node (lf 100067639189650) (lf 9298140900131284402234) (lf 100067639189650) (lf 100067639189650)) (node (lf 7583965263) (lf 1157554860700041298) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074417) (lf 108859839004694) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102815008792731) (lf 9372026936926361485336) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 141303082745889) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 7748524298456525225992) (lf 8120901719) (lf 8120901719)) (node (lf 16980353213) (lf 7748524313849688014884) (lf 16980353213) (lf 16980353213))) (node (node (lf 29140078370853) (lf 9371927859933582409756) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 1071945231530573838) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 1062927584632946702) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 8560235114981610897478) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1204363) (lf 3162419) (lf 1062958371898753094) (lf 1204363)) (node (lf 99517413531813) (lf 7379454321087469649950) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 141297176461332) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 7748326143371455447054) (lf 14967070927) (lf 14967070927))) (node (node (lf 1207006484530167821) (lf 3211631) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11068532865974057410572) (lf 9150503887250951602216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8634058123378647646346) (lf 1157552658589745188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150666052578913616040) (lf 7453286327881157722132) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161436819) (lf 7379517363785671557136) (lf 14161436819) (lf 14161436819)) (node (lf 11363464596172608782372) (lf 9372062984415078187066) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965257) (lf 1157554862176436328) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 111058862293014) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073885339) (lf 6641539521041959993372) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 725160912994074632) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 8707809033486695284744) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893577273406) (lf 8781596025174830497828) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 188425) (lf 3547567) (lf 188425) (lf 188425)) (node (lf 1384489) (lf 8855247890182446678046) (lf 1384489) (lf 1384489)) (node (lf 963883583378350274) (lf 88521021014038) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827037) (lf 7748434229762512535566) (lf 1827037) (lf 1827037))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 9371846803936382615596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1157552658723962918) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 801725399422943254) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283283) (lf 9372080975723843518480) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 8855392030659290234956) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 8781289765007005958152) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 138555109834932) (lf 7231925402294775332890) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 51129237069837) (lf 6862963500321660567580) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 1157552656710696968) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 6567734521552385032204) (lf 67626341195803) (lf 67626341195803)) (node (lf 3416479) (lf 8560181054193896308774) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 7896107270340352737310) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 127554154201110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 8781596013080202592270) (lf 1876163) (lf 1876163))) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 8855355985369596788782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 97867340398642) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 801731996492808214) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 9297915701458217795608) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 9371927887421373104206) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 1062924286098063368) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070709319761976) (lf 8560235090792355086362) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 34636696870935) (lf 7379535384781250838556) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 882794047046451212) (lf 516145) (lf 516145)) (node (lf 999919527894007962) (lf 8707754992490189996044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293461) (lf 7748515314347014651954) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3359067) (lf 10403029131) (lf 10403029131)) (node (lf 12550774923) (lf 9371927861033094037534) (lf 12550774923) (lf 12550774923)) (node (lf 8560262142083443769480) (lf 945844442769276954) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 6125012668180596998164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015053) (lf 9371630615761105649680) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 8043681238323460374586) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 108860309192774) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144046262788374734) (lf 97864722563094) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 972878685320454280) (lf 8043699234030272217112) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67624193450011) (lf 9372063002007264231514) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470487) (lf 7231925392399170682888) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243499579) (lf 7305712384087305895972) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999903581619609742) (lf 8855355975473992138780) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105529) (lf 1157522970298957838) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 8781316789903305113614) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 945853786470629426) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9463472261) (lf 3326259) (lf 8781596046065551425610) (lf 9463472261)) (node (lf 99517413499013) (lf 7527046288075924013086) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 801729254290505748) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587351) (lf 6567779558648170446862) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093899) (lf 3408241) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906250925) (lf 9150566937645734903848) (lf 15906250925) (lf 15906250925)) (node (lf 42336231399437) (lf 141298251022372) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 801722105720094740) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 8043681215233716191248) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 8855392028460266979400) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448521) (lf 141303082860652) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 115456908869654) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 7600770212876601507868) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1157509775756574728) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 639588114377064460) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 7453286337776762372134) (lf 2105473) (lf 2105473)))) (node (node (node (lf 319503) (lf 3260741) (lf 319503) (lf 319503)) (node (lf 57728185999397) (lf 8043600158137004769310) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 91270269943830) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 801718807185211406) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582788) (lf 3375485) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702695) (lf 9298077842039919706156) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 141298385240102) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 945840589646282774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 7379400274593406222360) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437260579666835947542) (lf 8855419052257054507084) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 120410953375891) (lf 6567707497755597504520) (lf 120410953375891) (lf 120410953375891)) (node (lf 17114800311) (lf 8560090975604278968346) (lf 17114800311) (lf 17114800311))) (node (node (lf 85837127663781805736280076) (lf 9297933718055750565916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 725157614727577612) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 7305658327697637818380) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 7748542329347709157414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3490125) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 8855355976573503766558) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 130852689133590) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908965) (lf 1071934784827932686) (lf 1908965) (lf 1908965))) (node (node (lf 927837191354318991) (lf 878304192388087836) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288702993) (lf 9372026949020989390894) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330887) (lf 1157540566109143108) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826438094895) (lf 945847186716147734) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 7379481339386699038744) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 9372081009808703979598) (lf 12416639145) (lf 12416639145)) (node (lf 14832804051) (lf 7748326140072920563720) (lf 14832804051) (lf 14832804051)) (node (lf 16711884985) (lf 1044919784133427226) (lf 16711884985) (lf 16711884985))) (node (node (lf 52231030431771) (lf 7896044218846057807900) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 1157552656979132428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 8781596011980690964492) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 8560181060790966075442) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171595) (lf 3440993) (lf 1171595) (lf 1171595)) (node (lf 15772115083) (lf 7527046293573482151976) (lf 15772115083) (lf 15772115083)) (node (lf 1486237360290627659) (lf 1062938033081122842) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 6567779561946705330196) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316510998665) (lf 8043483056850111528976) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421747) (lf 9371864826031473524794) (lf 3691421747) (lf 3691421747)) (node (lf 131405532684431) (lf 1157552661139882058) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1071964470836232214) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 8043708241229526974488) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107355) (lf 9372081028500401651824) (lf 12685107355) (lf 12685107355)) (node (lf 14564384979) (lf 8560090965708674318344) (lf 14564384979) (lf 14564384979)) (node (lf 14020102025499227553884) (lf 8707664933691781955620) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270361) (lf 8043735265026314502172) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 909815644944941070) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 747675606019391502) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 7748524331441874059332) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 10000375941) (lf 3359035) (lf 1071967770176766026) (lf 10000375941)) (node (lf 1026919682362613892) (lf 9371720695450234617886) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7822338331541218279556) (lf 945844442366623764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778333) (lf 738668412401909774) (lf 778333) (lf 778333))) (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992653) (lf 9298239969427482083368) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 891803996489564198) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 909808496777183252) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039678521868309) (lf 9298077826646756917264) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12148170917) (lf 9150666034429723279432) (lf 12148170917) (lf 12148170917)) (node (lf 16174948557) (lf 6567671468958578475016) (lf 16174948557) (lf 16174948557)) (node (lf 16711983317) (lf 130850071887894) (lf 16711983317) (lf 16711983317))) (node (node (lf 8043618172539944263818) (lf 8855148809891132719132) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685058205) (lf 882794046778015752) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 738667307118805004) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 8781451911086266007590) (lf 1056881) (lf 1056881)))) (node (node (node (lf 581671) (lf 3211591) (lf 581671) (lf 581671)) (node (lf 97318121824421) (lf 7822257243650597011486) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 107762944606230) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 8781541969884674048014) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 8855419034664868462636) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629901) (lf 1157533967831318578) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 747687700647411734) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 6862900447727854010392) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 9150666036628746534988) (lf 105015642841255) (lf 105015642841255)) (node (lf 981902380672499858) (lf 8781316786604770230280) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17047683254) (lf 7748515301152875118618) (lf 17047683254) (lf 17047683254))) (node (node (lf 121508719730843) (lf 7379481341585722294300) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325087) (lf 141296639590412) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 7305712370893166362636) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 8707809049979369701414) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261177481) (lf 3227987) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 8855364983772758523934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 747686059164614682) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 801722100888027156) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 981891933633462330) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703057) (lf 9371864822732938641460) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 107762945048644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 91267652698134) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838921751) (lf 7379517368183718068248) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 9298276022413756923988) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 7748371176069194350600) (lf 14564368581) (lf 14564368581)) (node (lf 8523849851) (lf 7231871364596804927524) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572614550798350) (lf 9297996768450533867548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 88520215674894) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 666610811652964366) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 7748542335944778924082) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1663115) (lf 3178857) (lf 1663115) (lf 1663115)) (node (lf 128655344107658) (lf 7379517376979811090472) (lf 128655344107658) (lf 128655344107658)) (node (lf 120410416455883) (lf 141297579933722) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 6567788569145960087572) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850316) (lf 8043492064049366286352) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816485367955) (lf 8043744288718243676218) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 141300801159242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 1044943972181000214) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1270064576834273307) (lf 9371927857734559154200) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 855787295844221082) (lf 88520216551438) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430134471) (lf 7748515291257270468616) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025498287898684) (lf 8707745998485074772004) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319065) (lf 8855419025868775440412) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 1044923633766301710) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 909805195020648462) (lf 8523604059) (lf 8523604059)) (node (lf 3162407) (lf 945863682075279428) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 13221666949) (lf 3440961) (lf 1071972168223277138) (lf 13221666949)) (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 1071945231933227028) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 747675611656667150) (lf 761937) (lf 761937))) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 9372080988917983051816) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 1157540564095877158) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441600868428) (lf 1044916485598543892) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 99516071190675) (lf 9371927853336512643088) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058213) (lf 9372062992111659581512) (lf 12685058213) (lf 12685058213)) (node (lf 16174948497) (lf 6567680476157833232392) (lf 16174948497) (lf 16174948497)) (node (lf 16980287669) (lf 7305658335394219212826) (lf 16980287669) (lf 16980287669))) (node (node (lf 15944730714125) (lf 6862945485923151052828) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 1157536164036034568) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626206978123) (lf 891789696731103244) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105585) (lf 8707745999584586399782) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4899086345) (lf 3162443) (lf 4899086345) (lf 4899086345)) (node (lf 97318121824393) (lf 9150422816960100646942) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 111061479538710) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 8781559984283183562766) (lf 2105553) (lf 2105553))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 16040583343) (lf 9372062976718496792620) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 1157540564901183538) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 909817289648668694) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230218758660702340) (lf 7379454317788934766616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855785096552530086) (lf 9372062994310682837068) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972254741) (lf 882780298318888968) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693423836756508760) (lf 891797396802551834) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 8117414157133615939732) (lf 8043591149838238384156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325175) (lf 1157515273583230988) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 8707664920497642422284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 1062940779712708646) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294115631236) (lf 3539285) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8560118009301034107016) (lf 8043744273325080887326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 882794047985975322) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1044916484389912596) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072140) (lf 1135043458626453624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686383) (lf 9372080995515052818484) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 1157552660871446598) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 945853783786012694) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210760) (lf 7822320290746845429784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9150666044325327929434) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 7748380183268449107976) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8707610890496253411364) (lf 8389615675) (lf 8389615675))) (node (node (lf 855771900802187406) (lf 8855337961075482624028) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548449) (lf 738678859104550926) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 6567707501054132387854) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 909824989451599922) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124849165) (lf 8043681228427855724584) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410282221707) (lf 882795697723179044) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621449384) (lf 7748380189865518874644) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 12013707411) (lf 7527046280379342618640) (lf 12013707411) (lf 12013707411)) (node (lf 102266662445202) (lf 9371927876426256826426) (lf 102266662445202) (lf 102266662445202)) (node (lf 5436465169) (lf 1071972170840522834) (lf 5436465169) (lf 5436465169)) (node (lf 132507191877809) (lf 945866977925742614) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407194837147) (lf 9298275989428408090648) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 10805583994) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 8707754990291166740488) (lf 5973401625) (lf 5973401625)) (node (lf 1153060608667254972) (lf 891802894360690724) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1315079681447624741) (lf 9298239962830412316700) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 1071934785297694734) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604047) (lf 1071934784021905422) (lf 8523604047) (lf 8523604047)) (node (lf 3391789) (lf 8707809067571555745862) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p32499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22843a143658f321e6c5a0878f2296294c0be817f15de2cd41b285cf0ee5452e3cc88d9074a061457751458f3a1e6459f83450f362d041c2879f16760b5c0f888d90f1e20741e78185001a2bbc0bd83a514a542663ce8799167e16241a2879b16820e143cf8b3b0a160b5c0f88c2100f207ec3c7862d07da0f6418588110f4e1ef43e6881d01be05741e780b103a2079c5294c2183f643743ce8799167e1e6c5a0879f167618ec31a83ed07d60f9c1f091450cc2198c3328b0d1516451c48c81f122960824103820b15ae0e148a781c313d6426412e816912da40a40868c210de2307284cc345007201644b68589021a058418590990f99453e3ce8799167e0d143cd8b41070a1e7c59d86651516198c58688d902160c2c40887a70f9a453c01c805912da16240b0514f8cc218fc31d84690ab61072814c6912051452e3cc879d167e1e7c59d91450cc62c343328a8b228e246486e879b168218d41f683e115621a645e8807b0cba27ac0e18323003a08628a3c63f07da0fac02b80faa28b45143cc914715ae194c3ce879f0c6a0fb41f08323038627ac8a5867ea29b05a44b6514b8f32451c56b914521ba1e6c5a0879f167618fc1f683eb040e08341288ab101f644d448c51498ca61e7c3ce823d0cfd451e3ce879b060645143298724a28b19741f090dd0f321e7c59d879b1682341c34c8ab1179e23643ce863507da412c6608725041e0c8c0e18c1b13d6067c63680730e1e33ec8a1c105001945061ff9103040144fe3ce879b0caa1c9289ec7e111661f32449c7ab11251b161a5910e8d831b1432286c0a2730fac1f09139041e44ee00782a6a27318fc1f683eb001a44dc103805f011201bc07b513787d60f8403482a6a26b067413d869900f602bc5e851338f3e1e743cd879916e22db455f869701362cfa5cecb9d173210d45d351318e8e111c4528839912a20e2897c021225b005412f512b87d60f9c12b825d0d0f004c00642118f3e1e7410882070d0d44a631d83ed07ce0592893c79d0f36449632d8722a247193c33f40a181420032890c64f223f1e743cd8722a23b056c626511b838201d400651198122003288bc2d70a16038a88ac5af19d9444e16b850b0df144461c28776a21f0e2c2ee87470eee443644f910b916622c2883d107080544261818724a20f20cc882c7a50409440e3f9883190d220c2880c6550c9543fe40988a311691f563d787d4a1fb1e743cc8736a1f717741c581aea1f3342c67785a919f543de2ad8722a1eb1d8463b50f38bba06c2878d079113d43be2028722a1db18d41f683e1038603f40e050eb80e60032874c3e107b20dda825c65d20952cc63cf879d16621a5c5af50e78e16343a872c66514dd438e31f863b0036003c234503b87ee40ea870c10521bf01b400650dd8caa1e7c3cd868d0d75436e17082072175436686c837f06f626ba86cc9a70712275a216c3f30859433628a90cca1af429c0d850d587b218b40f24185830a060400650d38c4a1e1c45e886a832f07d42f28196a1a307d41c883b307dd433e3298216a19b101423041978c0e190a0cac197000e0652384c79f0a361c225e4cbc717920fba865c4050bce12ea864c6730c95431e3cf8708a18b177c2f0841ca18711dc27950c18d221ba285fc81d079d42f637886d4a177089412a50b987e2106a85bc7872137426c1e750b5840e097a859c3f3001942c603380a4a15f1ebc43a50ad843e0cfa855c74521531ea445050a78c4a1f84459886ca14b22cc3ff50a38d1e192a850c1f50bde028c0e0509f9166216a438c7ad10e2189284ec5d90d3a0a2424e8803109f21cc427509b903622f645f88bca13322cc40850978f4e227c3a147d991361f625dfc65108352ef65df8bbd07dd32366468c8f07dd42560fb81670c760fba849c1b106161f8c4518812a1231934325508f872a0b841f7508d8cb2197c25c416383ee058a0efc1f303bd30362c98515080a11a2605cc0b181a0fba845c3f70aa214d2844c31705f5421e32d864aa10b0c5c17e416783ee059a841c38b20f54206348864aa0ff0fd43498488a0fb159c2b18624906f155429a47a3906e1e8c4208470902f22fc40b4e71820e03fc738446d88da1262213c3f3084d1e2e3c8878aa0f71e4c2ee83cf0362207483cc8b30fc141de3cb86f720eb0f3c4498895104141ce459888ea0e301a414980a4a0df19743254861917e2182428c8bf10a121ee455887aa0db0c8c10c506b8c5a0fb41ec818b03c541a600784c2a0cf0fac1f0802100360a9a832c0150019210e00e800c8feb226c42147a58f4a1fd2831c82910a9418609c8127001922260cf817690b3222442c505f8f3a1e641f383d9067e1cda82ec19f0235416e2a88722a0b30a548295057900e415645587eca0a71e743cd83e707c21c948278324a0a30c9439247b391561eca827c79d0f361554391480b9112202a826c0e500ca0332825c79d0f360c5c3925049a07e0ffa423c869108d411e2468472a08b006c81a5043891a41062398403207f20fc414c8ab105140f63ce87990aee1cd281dc551083940e61418491206f067c043503580ca0032819c48d080540c63ce879b0e4940be4568836a05b15ec39a502b8d361a745b04c3d806600dc61e50298f3e1e6415d86e8a04f0cec39b50258a0e0b5433386f6a04718fc31d842508bd) (ReplayFast.packedGroup 6 0x25c327830715af1e6c1f0879d07ce41424b6c30721ba1e643cf8b3b0f362d0448c8699156244dc04988d90f3a2cfc1f383e106960d144b68ad721fa003408f8b2b85ea0c9248ccb2b012e448486e83071912025c3ce879b0a7224646698bfb0606420e32787249233437448c8cc5060e32243cc8b7315ae0c142ad8c1c96e70f9c1f0855b0649246686e83071912024c04b879911b21e743cd89190c9e1c9439183030a722dcc1138bfb19a6116c20c4bfb88062dee881820296e7025c3278aef8f3a1e7c33f4919a1ba2ea456580930f3223641f583e707c20f646269095123225b4032815b001a03fc60e4919812e19843cf8799167618fc1f583ed01f2246416b878f0a161be444887a911421e7459f83e707c20f6484a896d0b120d2c3a34acb81260c1c86e879911b21e6c5a0879f167618d41f683eb07c20a9c5588acb123244d484c89ea95970c1c86e879f0f322cec3cd8b4107c20fac1538ab10d32024c46c863f0c5a0fb41ec80f700de003487689eb159603f407f8c7103c6294c0b690e915dd2c3615c822095971e6487689eb21ba1e7c59d879b16820f841f58307054e2ac434c8bd119120f9c60e819f18e2040c8a58cc48127025c18390dd0f321e6c5a0879f16761e7431a83ed07d60f840498acb054e2ac434c8bd1175200440e189eb00f62464024804b0d092b2e04980970cc243743ce8799167e1e6c5a0879f16761e3c31d83ed07ce01e4007801717522dcc0b4869912da2ac42c4834b012a1d1c48c88a905ae142c0718a8b8f5e1f12049c0970cc21e743cc8b3f0f362d043cf8b3b0f1e18ec1f683e700722dec00b816912da16241a58a8b123202540498ab113d61a648874a8b8f3a1e6459f83ed07ce00e431d8b7b002e05a44b6834b0b1207bc04b8b2b151619843cd8b410f3e2cec16b850b00862c343398bfb156202744f5838b012e19843cc88d90f3a2cfc3c787470c96228413282690f522b2c577881f07460f3a5fdc78f0d321be4855889096f700e41f383eb060e1e645958a8b04aa000486e879b16821e7c59d863f0c6a0fb41f082a701f62ac448c869917a201ec06a89eb17f6070415c827102fa0322595c79d044e025c3cf9122812f0c1c86e879d0f322cfc3cf8b3b07d60f8487582a716562a2c332809721c6003c04a8b0d174e011448c40978f32025c18390dd21d644dc46c800c812f1e743cc8b3f0f3e2cec5958a8b0cca2dec16a834921ba0f841f5830721d60a9c03c879b168218b41f683d9000643cc8a6810b01fa31b462481e314a6071c84189eb012e047448c805b12da45460208ba6a29b1e743cc8b3f0f3e2cec5958a8b0cca33041838c8707ce0f8460d914b864a4532879c0030f3a1e6459f879f16762cac5458665060e4374875913707c20fac15386350c5a0fb41ec80ff020644a460d81bf18da31240f1896d014e056c52990f3174d2cae18390dd21d644dc1f083eb054e1e6446c879d167e1e7c59d862d07da0f9c1ec825f001e00348a58b0d0cc645446368b2b198203fc8948c4903c6017452990f381ca435e0e28bf8965745443ce8799167e1e7c59d90eb060e0fac1f3825f22962c343318b7b0a0e161486e83e1054e003c89b88d9001a01e43cd8b410f1e18b41f683d905da43cc192811f0216049c091805d165627ac62481e301ca175c1c590d714a6074c5fc50f3860e43741f083eb21d60a9c03c83e704be1e743cc8b3f0f3e2cec8a58b0d0cc62dec6438585001e44dc46c800d0f362d043c78ad70e4e0e141a283050e8e306c44f81250f4e27ac3f090f2a2a30c1c3ce8799167e1e7c59d90eb07d60f9c12f914b161a198c64390dd07c20a9c007913711b2003407e810318360c94660914d860a2b5a8a5d0dd07c20fac18382a70f3201e401c879d167e1e7c59d878f00ae016448c896d03e20b5c28580e30b120d2c8a2d14b0f7d43ae18390dd0f3223643ce8b3f0f362d043cf8b3b0c6a0fb41f583e707c22ac434c8d070cc619945868a8b04be015c0288919226a27ac6109099a1da43ac0e04c2180d202a2183d0dd0f321e7459f879b16821e7c59d8c2100320c1c545866521322ac410a86990ca6341a84cc29318410d9632e8216860f308403c81fb0f321e7459f879b16821e7c59d878f060e2c34283866306ca2ac4839c207041640c21b2c2d10d320e2414486f920e61ffa183cc2100f207ec3cc879b16821e7c59d83650072015c48c81f105ae142c07187bd0f4e1ffc1838ad7040e2ac434c838905110c1e3cc836500b225b402b83071231424e31f83ed07d602bc056806501f10d96610801900f207ec3ce8799167e1e6c5a0863f0c760fb41f583e706ca246407c8065213227ac05685dd0716081c56b83452126042c086914ca12707b4849511d91461f8a84cc3ed1842006486e87990f362d043cf8b3b0c760f9c04b8ab10d322ea432e8219064605a460e911d12d90d9661080190c6a0fb41f080d306ca081c05780a900ce0c8c0df43658f3207c4610807903f61e7459f879b168218ec1f683e715ae0e141a2830712da05a4085830b10261ea43f1836521e627aa1b2c79d0f3604b439343078f3a1e6459f83450f362d041c2879f16760b5c0f88c21003207ec3c7863507da0f842c49099021604344f581bf00ce45143d3881111620c1c1b2914f879e207c8a5c7a9166b)) (q (ReplayFast.packedGroup 6 0x47c39350a78d2a1dda23fc79b0f321e7c5b7878f0c6a18b41f6847b00f20244047806500ce022c0358abd1402435449083890bba29ac284847f2133170c5b1502d84be1ef401c80e288ff07b40b785f9214e06ba23dc79f0f3218fc31a83ed07d60f8425d847f00e201d423d8b6301ee070486a8b4b1242280453580b902de2f72811c78f0c7e18d43f088b1173a1ddc03c8695098533ce1a5874302c2229c670c8730fa5332e038800c9977199c86d4cb38f3e1e6416286e8973b0e2c0d84b11820214ca3d0c79d0f36195487b879d0f3218fc31d846113d623643d08b1e91b323645ce8ccb087233423d0c9eb0caa1e841f583e722a61e6431d863f08c22c442aa89eb22b22e646608c7d8e1e33ea35dc79d0d752e663cf87991732198c8aa4b998f3e1e648798b1a96fb0fac1f390b494e319948a8496d8f3e1e6c32a86bc9233174c43548358c6a0fb41f0911b02751fb631287cf114621ba3e0c12500191eae3d587c08f431e7429c86bb8f36195439145d3917e1f9a267c63b0c5a04042bd41ff8216024c3cf879d0f361e643c7863f0c7618b484c81ff00221aec3938303064624644b686550c9e2e646698b7d1912341c5388ce108be10d45888b1f16362c842e985810a06199410187ed0f4220d42678aa7198a040481644cf85a20e243bb88b1116a1e9c3d4886d111e217431286f50a86133c2b2842294e32e6481e8a70973325b432a86bb12321e6c3ce872706320c8c84c81ff002200e408580930f3218b41f683eb07c20f6404b827b198a0a9c89b80fd024a047c03c80a703c644cc5cc81eb19661a5c63e8981140a2d642c1834b02c2176c3e7911d035532ce3cf879b0f322dbc5aa8a0112fa17642c0838b0696058489e81b098fb024c3cd87990d2e28140b690e916112e663cf879b0f3229b434b8a6a94e325b432a86bb0f361e743938319150525b635d911e92331e743cd86470e451aee049879f0f361e642aa89190c8e192446e88e122b21aec34b8a829233437487c8b9914e2155429c909903fe0044049879d0f361e641f583e121fe025c13d896d198a44dc15380fd024a049c09080a720521c9407291330c8a193c39a855f12320184811848518fa32cc246910299670f6431683ed03c61e7c3cc8bf119de33cc6328c41038a1bc45354c7d9966123465d49198126025c13d863f0c5a089c02b8429123213dc243859d226a149c387885518fa1e843f68200a26b0f6431683ed03c61e7c3cc8cfb188a31a45fa8663038a29aa890c23b06c943fe2aa8a82a1f329c418c80ff14eb0cec17e4a71a13207fc008810b01261e743cd87990f1e0fac1f3905f05da412c18c80ff22b244fc662864f012e095c6838ca9191208ac54e8a9f14ea29c42ec8381068a1ddc87f830892db1e743cd896ca157019c86a4cc5a26e0032642c3e707b20cfa61cc3eb07c20a9c89b80a69733155458ac79d0f3218ec316902c950733f43878cc483ff024c3cf879d0f361e6431f863b0c6a18b41f583e703fe11844f58b9911b22c6c58f8c390caa44fc35d868b0646097c8278a830b7a199487c8b14987318ec31f8461123227ac3ce879b07d60f9c8a6913491b32e7421f88d8973307fc4f5863b0c7e1184049879f0f3a1e641f583e71732332c668843916362c7c48c866519a62a0c890913e93d7193c85549198f3e1e6c3cc8b210d2e2c6a0ffd14b0c9e1e7c3ce867f0cfa10bc64283f303fe2e640138c38812f1e7c3cd8799012e27ac5b741ff87d6089c32780930f3a1e6c3cc863f07da1c943918ab106060c8c29c8139024e003489b909301f624646448bd103fe020403f88f092330fac1f082a7012e24628acc79d0f360c643924c85844e1e7c3ce879b0d8244fc13d830306460c6482787230a72321463e81ff1965321688181ff0e1e3212881c70f199d07fe0ff91030801455e07d8920a297024c1f583e707c20f6486e9095229544d631f863b08d21e7c3ce8799226a341c5b68b1b22ab19a454c51538f3a1e6c8a6514b8f3a1e6c1f583e7229645364b6825ea29718fc31d84690f3a1e6c3cc8307226a1a5c5b88b211302011e54f8663008d44d631f863b08d21e743cc8d0719a62ea421f90f3163d4486191825ea1e7199454150eb8f3a1e6c096812b0e4d436e0228ba6a0a31e6c3cc879d16e21e7c5b7863f0c7611a45908b3f8cc6010c5d34ab18f3a1e6c39281370e4510ce3cd87990c5a0f641f681e714da1e745b8878f0c7e18ec22f8bf919a2337c6248b2103a610cc529c6250e8e42a443749eb8d362b024b6c3230cba1c9248cc79b0f321e7c5b7863f07da0fac1f080fb054e249c560807f0d362f4204bc79f0f32025a46cc43719bd0c1e3cf879d0d0a1e645b6897d15322c6c3348047808e2e9a04bc6970d3a2af2049c79f0f361e6459d8b4111b24374183809312321a645589137001a4144085896d159601e404b86610f3a1e6459f879b16821e3c31683ed07b203f40f18a5303d604944f585dd071606c43f087a7113e1d02092c79d0f3604940918726a1571e7c3ce863f0c76118433e50998ab6449a828c0970c9e1e7c3ce867f01260c1c86e87990f3e2cec3cd8b4112321a64558913711b2003404b864f07c20fac565879d0c7e18ec31a83ed07ce414408181070e4a1c8c0df82f50aba029c20c845b01f2095415c90daa0a3) (ReplayFast.packedGroup 6 0x20440fd830b15ba11fc49080f7116223743c787770d2a1f04108820722722e640938c1a8f831e6c3cc879f16de0e2c09787a7116217743c787770d2a0c1c3ce8b6d102207ec1858add00260b2446e863f0c6a025c56584bf00e200340938c0688ff1e7c3cc80d300f611fc55e430b868a0c2a23fc013040e017a183c79f0f3204bc3d3909d16aa18fc1f583ed059203ec49088b10fc21e6c5b7838b0bba1e3c31d83e70eee1a54888810b02d225f40868add060e11fc2348405012601f404b8b83040e010454c43078f321e7c1f683e70c76042c0b4897d021a2b7431f83eb059203ec4908b1b060e1f04103807b157944463cc879f0c7e0fac1f682c901f624843cd8b6f0bba07b431a8b9d00fa2b2c26184051636156c874c7990f3e18fc1f583ed059203ec490863b07ce05a45c4804312f942763cc879f0c7e0fac1f682c901f62484458885b0fc21e6c5b7838b0bba07b43ce8b6d0f1e18d42c087770d2a12645ce854500fa0fe42618aca89331e7c3cc863b07da0f9c085810f09311f063cc879f0c7e0fac1f682c901f624843cd8b6f071617740f6863b07ce06c45c1810b008612660b4897c88ff1e643cf863f07d60fb416480fb124204bc3d3884b0fc21e6c5b7838b0bba07b431a862d08fe0fe4202809300fa14140d7849902d611ac5ea85c321d111fe32987990f3e18fc1f583ed059203ec490812f0f4e22c43cd8b6f0bba1e743c786350cfe2edc03d807d157a2b2c10384c315ba1a54888412f8f361e643cf8b6f071607b4164879d16da1e3c31f863b07da0fac3e6889f025e2b7423f897d0b120d2c0af815d0072043c07d8b55124201040218a9916361f040fd8207157a01ec84e911d08d1427616783f9080a024c282909c8f831e3c1f583e7223a097a23fc7990f3e04bc56e889f11ba1e745b6879b0c760fb41f583e707c20f640b29095023e00440988b5503fe16043e083491532016458d800d224a11fa3e0c7990f3a1e7c87d8b6c825f1f343cc879f0f3a2db43e0897d224616045aa915f05921e7c3cc88dd0c760fb41f38165025e07fc23dc55b08f600328afc63b07da0f9c0908164a29718ec1f683e702d20484097800ca2471e643cf879d16da0d1444f90fb8f1e1d0a85ac7990f3e2374049841900fa015449047c1868a07b42c4810d02b90b263cd87990f3e2dbc3ce8b6d05922b7487d90b512fa0d2c2c4807911ba1e3c3a1889f0f4e1f848918a010f82019c0d9800d020a457c32d8724a24707bc2ee810d17391f063cc879f21f6237431a83ed07c206fc3e0808f03fd0b268a59023059143d60b790f4a0471e743cc902685931e7c3ce82c92246408a878c8950ff9408e81190f10cb60b2487d9166a0470b2481190fb0c7e18ec1f383e108d200e48b283250cba459e1498214a2cb1e643ce879f16da42d44be858903de1e3c0858cf2a04743ec85a8061060d0b26164810b0f321e7c3ce8b6d216a25f41a5858903de1e6c5b7878f07d60f9c19181ff21e21d0c679889f00721e9c12f864f156228042ee838b204543c63ce879b0cb62dcc39142c98f321e7c1f383e1064a081c55e82c921f9416e3ce879b20b50b263cd87990f3e2dbc1c490f114d6452c3ce8b6d216a25f41a5858903de1e3c164516380ce0032164c21f159e0eb4164914ea28b0f3c0af881f0f9f228c3e750fb87d60f9c1f08019002e003c8a2825f0c9e40c419287990f3a1e7c5b690b512fa00641a585890f1e0fac00783e7228a097c330874711421ea440f864f2062458c87e50f18f3e1e6446e90ab21e24584006801721561e643cf88dd21e2458487d800ca2c318b41f683d90206078a87dd16121e2412c3cc879d0f3e2db485a897d069616243c7862d07da0fac1f383d90006003c8a2825f0cc21d1c44f88a10f4e1ea43f0881f22c60c040f187990f3e42d44be81ef00f21e6c5b7816b02fa43ec5005163a2961e643ce879f16da42d44be834b03de1e6c5b7878f05e6087c5818acf06fe0e8c1e782cb0592248404a8abca28b003c85a879f0f3a45128b0d0f1209642ac85a879f0f3223743ce879b0c7618d41f583e70e4e1c94327865b0aba041c006800f21c6097c18350f1a1561e643cf88dd0c7e18ec31683ed07ce0f841ec81e703c6456c878800d208a0064007832522be40f42308b1b13d623628afc79d0f3618ec31a915d8aba1c9a878c7990f3e237485583d90c5a0fb40f1915b02d61e745b690b512fa0d2c2c481ef00f21e6c5b7878f22a628042ee838b035e43c43a1515b802e03f40065155903e0f3a855c3ed00ca42aa8a9c63507da0f840bd81bea2a30da4581514ba29645361f383d9209645328a5c7990f3e01a446e914b001a45448a9879d0f3618ec31a87270e4a196c2ae810720bd454e1f383e1064a0bd487e515187ce0f6407f914d867e43f28a5c79f216a1e741f583e70032003c12a9145860e448c871513f8ca219f2860c79f0f32430289ac4ef0dd944ce8a280e2a23b19843a2511b83de058407191038f9e228c3df50ff83de228445387a90f5a1efc40f87d301be0f3c0e8815ca1f318fc31d83eb07ce09742338306a09f18fc31a81ff209e1954879c65b097143a62d78b62902b22fc40a50db8c760fb41f38017001e05a285ac3eb07ce0f841ec9095001e1e7c3cc88dd00d200341f683e70c7605943cd879d0242))) (q (q (ReplayFast.packedGroup 6 0x3f483581650aba29ac4be865b02922d6c2bd864b089e11f420c430981ae1e7c3cc818f16c616ec0b588dd0c7618d423f8b55061203f42ae86198cb616ce349864a86131e7c3cc80d702d611fc1848b5488ff1e643ce879f16da0fac1ec83e107ce42544be834b0b1218fc1f682c901f624843cd8b6f071617740f6878f0c76043c84e81ad0f4e1f8c3e6889f0f5205843a3885d008619842a28b1b07f211a2184c7990f3e035c03a88dd001a1e643cf83eb07b20f841f3909512fa18fc1f682c901f6248406b818f16c616ec1848b1b00862eb43858ba2881718ec31684290af50c263ce879b0c7e18ec31a840d08d2157409c9082831f035c03a879b0f321e7c5b7838b033a23743ce8b6d0f1e18ec31683ed07d60f9c1f083d90b3a063c30c861b0bea17e42f98b4b14d62d6c0f380b10186031c2728921159e15ec16581050332003420582ed204611fc84a897d21f20d2c33087450e6e227c17987a715ba2044086830888ff07b43cc879d0f3e2db43c7863b07da0f9c01c801101c205943df897d0f520d2c59a440b8f3e1e640c785f316b618ec31685f516960f641f685f914d6079c272857b01ae031c46e859d020a01d43498275090e11fc35b9058831f1e6c3cc879f16de102c5818761031d102e2ce80d706ea102a23fc0d700ea0b243cf879911ba18fc31a8487098611fc006440b81ae01d40b5819d05921e7c3cc88dd0c5a0fb41f583e107b21a4c83f85b3081603f40c981e7018e139413a800d003a00443d082a688170b243cf87990c760fb41f381651766102c4be45b38f3e1e6446e863b07da0f9c1f0810b02ca25f40868add20de0c920c7c0d702d611ac3cd87990f3e2dbc1c585dd0f1e16cc43387b1115e1dca06bc46b05921e7c3cc862d07da0f640f18a6b01ae2d8c0b785f91776063c4be90fd0816043456e8c770f361e643cf8b6f07c20f643b08b030fbf0bcc1bb440b8f321e743cf8b6d069616243cd8b6f071617740f682c90f1e18fc1f683eb035a1f843d387cd10da0584312803901b2455a0c7c7990f3e0f6431683ed03c629ac2fc816f0f362dbc1c585dd03da0b243c7863f0c7618d41f383e102ca042c0d687df0fca07fc3d887ad10ce22e42d987770ec21a5458184c306ee196c8ac40d78f361e643cf8b6f071617740f682c90f1e18fc31d863507da0f9c06b840b12fa059408581ad0fca07fc3d688b9031e1dda205c7990f3e1e745b6858901ae1e6c5b7838b0bba07b43e08b55021e06b4604872706321f8c62e87a90e1e21742a140d78f321e7c46e840b00ee035c00647c18f321e7c1ec862d025e0fb40f18a6b0c6a1f0242dc38b0bba216a205c7990f3e0f6431683ed03c629ac0b68b0307c2102c1bb485b8ee6207684b88b081af1e643cf83d90c5a04bc1f681e314d607240e381ed0f3a2db43c7863b07ce216c5aa8581103a059406b897d0072043c679481d8f321e743cf8b6d0b021e6c5b7838b0bba07b4164878f0c7e0fb41f583e707c20f64085801101f6425484e892112fa1e9c1a587cd103a21b40b083cf01b6189242dc2c90f3a1e6c31f863510b604e400f81ff0e4a2e2632a84c290b71e643cf83d90c5a0fb40f18a6b0c7618d41f3816512fa1f060a48b5b0a52170224cc5290ab9035e3cc879d0f3e2db41f683e70c7605944be834b0c7e0fac16480fb12421e6c5b7838b03da1e3c84e84990f4e2ecc5c4881d01ae0f3a23fc79f0f32007c00a840908222c6c5aa849921d1102e17c90fc831f1a5426186350c5a196c82d85c0825f1e6c3cc879f16de0e2c2ee878f025e1e9c45890a7176e102c3cc879f05920f841f5818f054e2af41418c2c88171e643cf812f0f4e22c43cd8b6f071617743c78776831f04bc3d388b10f361e643cf8b6f071617743c790a7031d0c1e083800c831f063c09787a710b61e6c3cc879f16de1774164879d16da18fc31a830709860fe42028b550b0211fc2a24307860e004c09787a70c7618d404987c108162edc85a8c0703fe1572603c101020a301c0cf8c28976f0b245db511180ee003285ac2c90f3e1e6446e863f07da0fac03e892101ee2a66037800c88170c1c0c7812f0f4e1f04205801311621f843cd87990f3e2dbc1c585dd0f3a2db43c78773222242d44be8589153144463cd87990f3e2dbc1c585dd03da0b241f083d9035e05ac825837722a22f1254cc7990f3e1e3c0c7840b060e004c01c81ed0f3a2db485a897d0696057c3e987ad114e1d0a3e0c09311621e6c3cc879f16de0e2c2ee879d16da1e3c5aa85810eee1f0442d87e10bba07b45ce84970a891f063cf879908ff043c3e0418f860e004c09787a711621e6c3cc879f16de0e2c2ee82c911ba1e743c7863f0c6a063c3bb86950ffe130c04980970e4e081c23f47ff8cbe106a108c4bf012e024a0c7c7990f3e084423f818f15ba04343e0c97d07da0f9c085863b02c911fe3cf87990f3a2db45cc86851891063e108810b060e004c0fd812f0f4e22c43ff879b0f321e7c5b7838b0bba0b2446e878f0c7e18ec31a83ed07ce0f841ec8207157a11fc82587770d2a025c565806f097e0034349827504ee0ddc0c781650912031402e447f8f361e643cf8b6f07160b2431f83ed07d603dc490807b059e0a12108c3070c7e0fac1f682c90f321e7c3cd8b6f0bba07b409787a70fc22e743ce8b6d0716) (ReplayFast.packedGroup 6 0x196c87b40d58f3e1e6c1088092812f0c94393407f87c218d41f681c3026a04dc06a83f30d8a01fc4088835012e2f343878bc4812f18d431f813507c20fb40e186c500fe0fcc87e83e701aa04dc4088835190a1f343ce87990e6a196c3cd8723080a102c23c84bf0d2a0fac3928b730822085411d80fb0f3e19f43d0863b02ca025c131885d00f6204c0218aa690bb035c3ce879914062cfc4f042638f32240413188f0906b196c3ce879b02061c8c208800c902704d41f0863507da070c362807f102243f409b80d507e6035c3ce879907ce2afc4d8810d021e2a8455a840508222a9c006866302062e9c19291491909025e4a6893300f6239a03fc3ed07ce18ec0b283e10c6a070c3cf879b0f3218fc1f580930d82025c60e8c4d17a201fc409865b103a03ec5d4815b11cd20761f98015089e1062409c09719fa30743cc863b0c6a1574669853d13e6020455a46c5826a04dc06a879f0f3618b41f683d9020a1fac40880930d82025c5e88cd3091e33c42dd81930d8a079a408c63f0c6a12ec261868b12d91fae32d905a8f4330443878c188d5b14e4391461981fa210a168c8b9031f21cc3f24135826a412c0c7905e84ff113c030418f826a1ec41f9879d0f361c94325820704ca088209ac3e10f620fac09a82a70d5a1eb209bc3f307c20f643d08377209618d41f083ed0382035c3cf879d0f361e643c787c1026e1b0404981ff0a06025c0c78bd11912280c50289b100fe09fc2ec82d111e218643bb47cd8c7e18d44b6864b0cb6130a3d3c6f11951186645887a7111e1be43328663134a451c4f041378c7e18d43e08137097e186426147c18f6209a432542c9859227f44ec817313390b261648a4302de2bfa3d0c7a10c6a0f841f681c10f3218fc3e0868d0d2612fc04981ff0f9a025c638818f1a1e33c42d789fc8f9b1f04346879d0f36191439283e107d609941538207044245323e0c0d507e609dc32587b187d60f8432e8655054d1e8606a863f0c6a18b42e1869304ee1e843d8865b17111ec631a862d0b861ebe34987ad87e6192a3d4cbcf18da067c60d47a187e641bc09a46c587e61e743cd863f0c6a139424184890c8a1a2c21487230a8b101426140d580de035223dc7af0fd5098e06b879d0f361e643c7863b07da0f9c131816900f62494493891511ce198c2c286c486171e6c3cc8ac1142e2aec87a8aa484c718ec1f683e702ca017206ac07301aa01dc31f83eb07da03dc31a83e103821e6409b84bf012607fc04b818f17a201fc478418f98e22f440cf8c1c826f1e7c3cd86550d1a1af2097d0750df1035603983ed0c7e0fac07b863507c2070400080d70f3a1e6431683e700ee098c13390c109ee063c8a682a7026a195425d813720b6095c185812f08f603545018665134911ee06b879d0f32249433288fc8617113c02f40d58c6a18b42df83ed21aa1e64097830905922eec5ee80d5171d0c2606b879d0f322c1c3328a7c859305c40b68a66826f0fcc3cf879d0cfe10a42268136831f01dc131826b07e6088484381378c7e18d425d9073026b0fac1f090dd054d01fe03e807f136104be31686350b7a18fc1f583ed01ee1e645e78cef174e2fe467d8d0b01aa16a448f40d7825e0b243cc879f01ae280487683e10c6a0fb40e1879b11ba1e74099813508f61c9a09ac7990f3e035c50083e1059218d41f681c3026643ac09790ed11ba18fc09b88350d7612fa099c79d0f3604cc09a8726825f1e643cf83ed059218d41f080d7140207fc0e140d785921e643cf863f07da0fac1f383e107b204bc0c780fb212a24844be80d7012601f45c1815b03fe2eca108c6c1012e2f4206bc63f0592035c31a84bf0d2a1e643ce879f16da0fac1ec83e107ce063c84a897d069616243cd8b6f071617743c787a0831f035c3cd87990f3e2dbc1c585dd05921e745b6878f0c7e18d401c818f16aa08444be858906960c2456587a9097d0c260f6879b0f321e7c5b785dd071600e40c78b55061215140d7821112fa1e745b6858906960c2c0868add059218fc1f683eb07c201f40408921157a03dc3d682a7040e2c348a647ad8f321e7c3cd8b6f0bba0e2c01c818f16aa08444be879d16da16241a5878f0f531a543d0c81d0eed15163f087a7113e1e643cf8039031e2d54108897d0f3a2db42c4834b21f50c2e0f687b084230c2406b879b0f321e7c5b7838b0bba07b4164879d16da1e3c31f863b0c6a0fb41f583e707c20594098810b15ba06b43f187e50f521eb440988b906161ddc0fd8695054e0842184c0d70f3e1e6431d86350c5a0fb41f383d902d6078c535816f16c616fc3e0897d209e05920c7c0d70f321e7c31a862d07da0f640c7816b03c629ac0b79098831f1e643ce879f16da16043cd8b6f01ae0e2c2ee81ed059218fc31d863507da0f9c3e6897d02ca042c0d687e30f5221742a283f9097607fa06bc79b0f321e7c5b7838b0bba1e745b6863b07da0f9c06b816b061200e40c78b550f9a25f40b280fd0f411f362c081ed0696043c3d8c161227a06b23d0c7990f3e0c2406b807511ba11fe008800c831f0c2406b879f0f32063c5b185bb00ea05ac097879b16de0e2c2ee81ed05921e3c31f863b0c6a11fc3d0855d021607fc0d684c30fca1a543d688b90eed1e863cf879911ba419223fc5bb0f3e1e6446e863b0c6a18b41f683e70006)) (q (ReplayFast.packedGroup 6 0x229c5ac88730fa6057c029800f01120034082852d03c631b45b4816f14d902263cd87992156019c0328a6d21ae31b2029c0890f361e643ce8b7103fe0d2c50281ed012201540908cd11836014c56f88e10c7e18ec1f383e100fe1ea45e7845f19be04140d48b21086210cc036912b0476409c19240898f361e643ce8b7103fe0d2c2c4878f0e8e229444a87fd1142228c448809100aa048466881590072014c56f80d70c7e18ec31a83e707c22a7c16a823503f60c94083808900fe2f3c22f8cdf164210c437c8695092e130c5a040898f361e64470879f001e016c006808901162b0436080d483ff1e6c3cc809107da18ec1f381ab82ca2602090c79b0f3218ec31a855d02422d6202ac7990f3602443ce8b7101ae1e3c1fc80551642141c3318585035600e4223883b10e6229c39f41ab81ae1e6c3cc879d16e2198c60d83ed0c760f9c0b48ba703fe260202ac7990f36014c56f8a0501221e745b880d707da18fc31d83e700aa05a4233898100fe006c0d5909316fa2a7c33282a398362e9c0ffc15b189106ae023879d0f3643ba02ac79b0f321e745b8805506920d2c54f80591301015601c879b0f321e745b880d70f1e01544c085890356199454f8057124e1d0c06b850b05ae1e6c3cc879d16e216240f688a1114e228c43987bf0fa6038c0b0807d021e2d042028b5883571e6c3cc879d16e201544c08589089e00e43f581ed0122035c3c7863b0c5a306c67d8747021e22844538b59114621cc202886f0fa62d040af85030bb641f4093c57b16b9015601c81ed008e1e6c3cc879d16e2035c3c7805500b2249c54f82d70a1619943a088a10e46228c20287bf168201f407140818a0e198c2c2913080a7011c3ce879b2211011e3cd879911c21e7432e86550c9e049c04080470356014c5608cc50a561cd2029c7990f3606ac3908adf0cba193c0408047024e196c04888e107da18d41f081ff00a606fc108c067228507fe3cd87990f3a2dc431f863b07d60f9c12f8469153e2e640ff405381021974327804704f6195432d863f0c6a035425c806b014a1e6c3cc8a0503561c8456f80910f3a2dc406b82111642198c6438c1b03fa043454f8053130106ae32e864f0102011c0d542118cba193c04080470f361e643ce8b7101ae015c0d58a9f0e42199456f81ff83fa321a06ac27b0f361e643ce8b7101ae2d0484980af0d36341c33186651642015c54f40818cb602443cd879907da18d41f087b11022070c5608b4101aa020450240478f361e643ce8b7101ae0fac1f390e321b6003c590898104be011a0d5c12707c202441f3865d0f361e743938325020e193c32a865b0f322dc447080d70c7e18ec662800d158206ac22f8b210cc6321c683828300d22f3a0d5c1270f361e6447083e101220f9c32e879d0e4e0c9408385350c6a18b403f806b00ce170a093c64f0cba196c048879b0f321e745b880d70c7e18ec31a83e707c215745ac8727064a0484331866516422a7c22f846900b2015c01c8981124e014416b80d70a161e6c3cc879d16e20d2c2c0809111c20fb431a83e100fe01e488d810f140a06fc03381030019048660d8cd10a7a33ea048c79b0f321e745b888e101ae18fc31d863503fe024410881210c8a196c32a864f0f9a12e422f801700d62c8400686630202133c66f8cfb189215a45ae412181224564090801105a2414c15186610f361e64470809103fe049c408813500f2042c3ce86350c5a11e4558806b2156022c50285bf14da249c0d58b6885471e6c3cc8091024e4564108879d16e2035c31f863b08be2c843318cc1223e155463e41278f361e7487b4121812208443cd879911c218fc31d812108ce2c8446c855b003e106a090c09104221e6c3ce90f713d5024604887b103fe1e6c3cc88e10f3a18fc31a81210ab612ec03b8478824302443d8911e812307fc085879b0f321e745b888e101ae0fb431683d900f2005c048809b0146249c50282d70a160a8c253830b001a078c5368693081604845ac87270b02047c4c0834b20a200e488d412181ae142c16b810b0f361e643ce8b710f1e049c0908adf13020d141c1858921fe1d0a23cc72520c21c8a205c64f0c950c2e3cc879b03fe0244470915a85471e643cd81ff0136249c0518a050122005c03c88e10546456c205830a85471e743cd863f0c6a0a8c19184b90ab61c9a205c79b0f322384205800c8357035c28582d703e21e6c3cc878f0c7e18b42e8816f035631943f287e110e622cc44b87bd0dee037c36384cd016213dc5a7440b8c9e45643cd879907da18d431683d9020216fc0f18b6914da05bc634870f18b90c2e06b850b05ae07c4085879b0f321e745b888e107da18d431683eb07ce0f6400681010b7e078c5b48a6d0ba205bc0d58c6d0fc21994459902d153d084603f806904210b4632e906c84230fcc03f8135002e1e6431a862d07da0f841ec800d024a040407f81e304220b444d883770b820c2a168c0d70f361e645418699140a1e6c3cc83d90c5a0fb40f180d70d3229b43ce81ff0c6a1cdc642840b0e1e31a4622816f038a2da41688bf488171e6c3cc83d90c5a0fb40f180d70d3229b431a8c5d186a05bc0e28b6917ce0b462df847704c70ae406842118f3a1e6c32a86bb20c21c9209bc5dd173a0b443bb413580ce456a03fc79d0f3604d403f81ff1022) (ReplayFast.packedGroup 6 0x207c45187fa8f4f0f3c31290af10491d1e40d83ce89f70f3c413882489eb13bc216446d80ca0394054440f89f618ac27a41c3962a103c2368747162a103c0e1846da292408c236864520a51d0645f880488db2c541fb840b081d0fb61f6862d07b211b2207c40f19d230f464c90230e8111b61ba81e2881f30f442e863f0c5a2c54207868d0d2613c4236905f0f4e0fdc1f6863f0c5a0fac1f383d900de0ae41318221019a078c082800d0092097c00c80fa88db1e7c31a862d204632ac6538caf1952326c37884c7113e1f841ba85c31685098e0378262881f2c54207905f08da1e9e01a803117b111b61fb864b07d60f9c1f083d900de0ae4090827504420ddc10581050f82097a090c06f0241103e58a8c3d10ba0fb431f862d07d60f648118107195632bc618840f09f20b1c5f181e709a211b40e28c590e7f01cc1ba8278881f2c5461e885d1956329c1fb864b00de44ac207873f0eae1bdc32a87a6881f18fc31d845f081e0032473c3f50912063406847c1801a003c3e048e1802a119a46ec68d053609da46cc3ed0c5a0fac1f383d9057209d4006820b03c6097c02480c891670ae411245b387ea16ca458c70f199122863858cec913f035c3cf879b15e61d6c5a4489180de0342443c6f1151921763cc879f0d221ba41609029187a2f8c0188c98906f1e7441b484b8e16344a41ec6651a1520de3d88a8f0cc629fa41ac3ed0c760f9c008816500c5204e04a82a69023204488a8c68902316b42d48c648ffb1e743cc80d716ce199454947e78c6a18b42e181050b791f963cf879b01ae2d843ad8af88fc31e7c3cd80d70eb22d223e9c70b19f51f36683848d19a1070e01b81c28f8b1a5c04947c38b5e11d2094d0db07da18d41f081288f631e7c3ce8b1316be19a454647a98e1a1c2c65f47a199921c3c68246f78f3e1e743cd86f68e7f1e743cc80d717321cfc3338b1e838700d461841298252070a3a3cc3d19311d063868cb68e7f1e743cc8b9915391c7645688868def2dac54b866916311b3e3b38761008d1b363b2875f008d1b165988b648d77412c66446578eae2bf2283c79b01262bb43ac8ae88a071fac67644fd886a0ffa267cbd50922343a253c6cf0d9a035a23cc7eb1a09030605d88f70182240a05dc0b90176287a236c79f0f32296452b86cb143911965998b2f0d322aa2231c1ed021e0d1c0b044478e3a192a219c2e301ed10c636a8471108e222a20dc4630c72119220bc50d2185103628a85e10c850d163cb86f6861707d40e142d5820e14da0a1c38b0ee904f60a18003027905661a881588547189c31584be846b1634306850f0c8507fe312891903b1075600e90ce835707b41c3807b036106a628680a3097d05a61fb8101106d05662c88164824f105c20d8657097d048615c827881ab113c12f40918f3e1e74226913e8113005c034800c80ff0d2411a4055894e01ac05340538b12142c16b81f10cc6010c07184470f8a209c41e404f90e61f0a026c2d70a16037a023c0530cc2011c048879b0f321e745b8879f0f1e0fb431a83e100fe013402a804f0386281406a8981069616243a388a111461efc4488089228e19fa044c1ed0072198406b879b0f321e3c1f583e1124e016c16b850b2226094404480e281ab0244894404f81221e6c3cc83ed0c760f9c0d5807900fe00e402986610f361e643ce8b7101ae1e3c0f7834b0b121d1c45088a30f7e013c88b8926809f1e7403f805300aa011c3cf80570cfd013603f803900a6198402380910f361e643ce8b7111c2035c3cf878f07da18d41f08003001e40c40e18a0503da013c59086850a0e161402680491302249c1a582d70e8e228445187bf1122038c889807b0d2a44e4560404f8f361e641f080910c6a0fb400781c3140a07b4009803900a619843ce8b7101ae1e3c1f5804f00962604493834b0b120b5c28587471142228c3df889101c6444c044c07b0d2a0a9c560407f80aa18fc31d808900fe1184045c40d224d01fe04483e70122014c02383eb07c201fc577801920620c948118254811301543cd87990f3a2dc41f683e7012218ec0b489810696014c330878f0b121d1c45088a310de07bc02388e101ae18d41f0808900fe11340408425169e13f4391855d0a5214ac5b4800d0bea019c31281bf0ba22812044c0550c7618fc31684610fd615ec040c79d0f321cd202ac79d00a6011c3cf867c80a702443cd87990f3a2dc406b83ed0c760f9c02a8169130202243cd87990f3a2dc41f683e7012218ec02a8169130216241a583e10c6a014c0e18079037e019c02388e101ae1e3c31f846908ce438c1fc800d03062da43a187230e6a227c202842511662d045a7884b0a061734236405587c2024431a83ed00a6070c0df806702d6011c3cd87990f3a2dc447080d70f1e18ec31683e70072003c0068185020a454c0c18b0914da2da40b283a503d617e44c0834b0b121d0c391889d0aba22fc1fc87e7010207545908149089e049a029c7990f3602443ce8b7101ae0fb431f863b07ce0154029816908d22604044cb210cc60a8a029c0550f321e6c50281ed0f3a2dc406b878f0c7e18ec01c81ff0696162402986630cca2c8454f845f00ae01fc493807905ae142c89940538f361e643ce8b7103fe16241a5803900aa28140f6809111c21e3c1f6862d07b2306c0908747021e)))) (q (q (q (ReplayFast.packedGroup 6 0x1892366cbcd16c1049e33186cd024d2afe811825691bf005420c46cd8f3a1e640e183f30a061a6436687570c962c1c1348abe8a07070c1fdcc650e1640f467e412787f6198c2178c59024e140c3f2d03d0385140e632879d0f3618d43168cfd0b7a16a45b241278f3a1e6c3308c650f3218fc31a86f10a062cf425c8127179a2d943f287348a07122c246850317461062281ccd50f361e7446f908087f7198c217866118ca1e743cd863f0c6a140c5ee8ccd09720fcc21f8b9f08562cc459e83fb16ae1f945e68b6496633194678879d0f361a6434b8aad01261d6459887e70fca44e43934ba387d60f9c897412787e22e8c09345038e16140a632c1c318bb0fcc60e4c59885e1e743cd86f70cce198c54d4c4d84760852624c3f118392c163ce879b0c7618d4392872320c214ac2ae4b01853612ea548c1c3207a18d431685bc8ffb087c39b47e58c6a18b429485bc8d9f1a2432543098fca0c2436787fc94f7000c0e183f30c6a0f841ec818506ee03fc0df47e58f3e1e743cd87e50d9e1d645808b050cca29ea3f2c79b0fca31243328a910eb629e2624c79d0f362d943ad8afa987b1a343254c3598a630c60168c02985b09ec1004c29997e408c64f4c1d8d1a440246cc279044208941f9864b0c7e18b41f083d9183a13dc1bb82f911b130761f983e107b210a4028800d05f20dda60dc68d053601a413a4c1987e64402608c4250e691aee81e8d050e1e1aea604d03d0b79301e001820f05fd2fe6885886a9143228467b41278c7e18d41f583e70ffe44b40934bf580da078a5f5c03719352f9e24586c097c708ec1104bdd99de336c21a8ccc97b333a466c84351a152f363ae8763008d2f2e21a9140978b19643254bbf87d60f9c12f800f01ca0174053800d019204748a94bbb8d1612125dbc17b03c52ece1c881c09753008420c4ba785be1c120f2c3c103c92e8e00d90b8973b2fa45f586429733131c2384b8f9892311c1f74b898f7221225bec0ff1cfd2dc63b9910b217d2dbe246840308e614e42ce853496db194c12884571622085421482e51575287613d8a1c84230fdc1084b6987ee43825b3c39505b20fba5b1cbcd17960fba5afcc6918ce0fba5aec517218d2d6e31b864103ea07e425c80a696b312442468dac96ab16540b24b4f85ca1c125a5cee1086a3b625a0c5e7097d2cfe2888428966b08f41104b21a1361e1258fc7f508e52c6e28c84329627006481a4b118ca6094422b8680961310bc2af842a9607041c1804af39ce23daa40dc45b103502be20185390a6902ae057800101552bbe08382fe95bf196c81d48a3885e228a55ecabd0a692b7600d8418959f196c20c4acb8aa22b062998abd8006107255dc5110e092ad6378866e95630904110408587fe0214552c7b910652a7e216842b098a10bc54ed04908e12a4e00a844f21712a3e1a587a6951b11242144a83889a10a253fc2290401206e00a881a94fb131c2114a6d8fd20f3a535c44d085529661f886510c9528761138214940b0c9c113822291bb237411d831f0442088c1dd83ee94071dac3524a01863608e41b248998cbe226218ec31d043127ae885877293b308dc11049a5896a1072451c8a308512676246853d08052606118820092db157c493c4c5085924961628220924310a448fc42f07fd24662628428922b20b443b86a491cf019c00d83f1001922fe1f9906e915b21c446348ab8cbe008420e48a3898a11c244dc10305fd22660108218912b113c02e487f8606081243cc07511cd049e1f8812690b71e4c42d413783da04da439c793221d21a60f6907a88c7160c231427f802a09fa0d4c5ef0351050e3c9814290770d548474789869e42b23a2c7950e8906be0f681ae835b07b40d641b183da06c23c3c7910f0d1e163c8878883e31e443c240dd83e203723a1c7950e851dc63c9877081c707c407140df83e2037a37cc7970df105860f7816082bb07bc0ae415f83de057a3b9c7930ee51dde3c987768edf1e4c3b747758f261dd237ac7970de92066439883a8fd321cc3f4480f9032203a3eec8190fb91f2640c87c88f7320643dc47db90d21f6a3e3c8690f8d1ede43487b690a72254429484d912a2132400c89510011c46451871090c7228c4314867917e219a43bc89b10fd1ed644d87b490eb22b443c486f915621da388c8990e21189643a862490db21bc312486b90da1892411c86b0c490f3e41183ce904320841e7490387e241120ebc1eb03ad03860f880e083b307ac0ec44178c0e105a219c1f90865015600d805485ab0fdc16a47ff80421ffa168c01d05a101360f8804c91fb1e5c88948dd8026448244fc3f7162121761f890c4904f164c86648258a2a432a40fc01920e1206e1f88bbe81f707e407d40f583f203d2079c1f901e503e60fc80f8837f07d40df441987e2106207bc1f901ed06f60fa81bc837707d40dd41c183ea0702242c3f50909079e0f981e683c707cc0f147078f3e1c1a382c79f0e091c0e3cf87028e031e7c380441d87e21072299c3f70a6514c61fb8530900b1e5c812441587e21052215c3f3085510a61f984288a6b0fdc29a453787ee14da244c3f5091105960fb816489070fd4241448787ea121a0f0c1f303c107960f981e48f1b1e643c6477f8f361dfa3fdc06911b905660fb81588fc30e6c85047c180ee41fa119c233079e) (ReplayFast.packedGroup 6 0x7f43398c6507ce0fac12f805700a20d24323879d0f3618ec31a83e1054e331461c8125037e0844081855d012d07f602287e518ca18fc31a8443041607f425c864f094d07f6022844304160f841f58c6503860a9c32383e70ca2097c22281fc8887070c3f280450c8a18fc316865d08860fac1f3864f04ad11b6007846c894f01143f2863f0c5a129c0e184f70851129e63283e107d60a9c89b83e704ae191c15c8bbe892b1e743cd8b3d0d322ab2222c135002a1f9431f863b0c5a0f9c21484f701ca059402e4443885213dc5ec841380de09d20fec04507d60f9c12b825f0fca19140e1806908522f6446c4045928a129c02287eb0de21ec4246864f0cb63342022c1fd092a070c3ce879b0f3201141a48c1116490d263f28c650c7e18d420384b8808b07f402387eb094e1b2c24a87e518ca1e7c3ce879b0c7e18d43168685008a2d3459e8a9b15a22c7427b84b90826031402f8cbb124501160fe87e518ca1e6c31f8635008a43cc58540458fd6251425386f103fa011c36586f3092a070c20f87e50b0a011440c88a70cb61f94632879b0c7e18d425c8a8906921d12022cc650f3618fc31a862d088611141fc84b9164a2b2454484f7018a011448b44a783fa12540e1841f128a1f94632879f0f3a1e6c3cc863f0c6a2dac5a48a9706921cd4212868516321bdc2c28cef0e8a229441c84a721e62ce2253c501091a110a0fec7eb128a07f4378864f0d2e18fc3f2863518ca196c25c86a1012507f63d8865b092a070c4a2865d01ae193c31f87e50c6a319425c879f0c5a40f42de81fd19a2342c2468759165d07f631a87e50c5a40f42de87990f3a1cd406b863f18ca12e43cf84a70eb233643668c8f166e2a140fe866907fd129e3cf84a716851ec60e187e50b0340f445044a7884a1ec224ac65b0fd61f94632879f0f3618fc31a84b9092a024c25386c916711256327863f0fca18d463284b90fd6125426684c50386251432e86470c7618b41f583e707c20f642468491173a2f24214806521c611a400680e50152032c5db8c38894f1fac4a2863f0fca18d463284b90f8a035c32e864f092a133425384c503861e7c5428ac7085210bc53985810eae323a2c0c63f0fca18d463284b90f3e1e7459b80d70c7618b411581fd07fe2e7415c8c9483fb0d2441688770d461d5c1c481fd15aa1c8459385d50b021dcc886874294e7035c350c7571a1512563f584c50386251432e87e50f3e1e6c5bc8c8314e6011c36485ff152e10a42178b05199a1e7c3cd863f0fca18d463284b91672124c24a879d16d60d245ab85390e42100456d882d03fa21dc3504b578f361e743cf8b6b0f1e2d4c2c08b1590e2229c3a14b058fca19442278cef04622e7a539c65b128a1fac3f28c650c7e18d425c8a730f8b1b243e24a7381ae1f943ab8cf690971e7c3ce879b16722a243328b3c8fd7070c42581a88fcb29cc3f241b3802e06cc07e81408fcb1fac3f2870d185200cc6224add90ee1a8a539c70b0fd5290e06b8697008d1fae3f587c10386139461a47eb8fca18d43168d050b8222c403a87e50206408c58a8caf0fd600bc60147eb8c8e1914632863f0c6a13943f584849417040c1ba819a928b31943f290e719f924663278d0a91f701dc2434837947228a40a78936906b1d6452147eb801a10a420984c30a57193c871447b80ee09da050c0a1054d11e6297842c888301dc13c41a9a07a3402061c0c30fd5049e664870f08f1030e81e842f123210bc2158127018610bc23d8441085214ac42288591a0a18d431685bd19ee1e743cd855f035231dc2d586ad8d5a149a0d4c62d07b2040c0398375033606640f38c651a1e1e7c3ce84ef018e344c13886f103522cda295c47119ed11ee67b8c651a1e122c3668add099d110609387a087db0a4c00c821481870fb406141318916207436640c382621fac1f9866301ae20dc2fb86610cd21614093842f0f3e1e3c31f83eb07ce095c62c85cf16ae02c4037842b085220d45b28b051662452c4a281ef19ee2eb422080430c4a23ec23d80fb018a030c4818a73141614ac1d781d70b5634125b2cc651a1d20d621781310cc20fac1f3825716ca20d402f4b658fd62d5c0938c650c7e18d407284bf103a2c146874b578fd60fcc217863f0c5a10a484084f6960b04c433083eb07ce095c334866318ca1e7c31f863509722d5c54249eb93d621aa1f6c7eb024e1aea098c1310fd610bc2148661024e0fac1f38bd904421aec12f41318fd610bc214842b07e6319431f862d07d60f845b2813120522f6427b822100de2c14007801100920a9c064827107da2b5a582c63f085218b481484f700de0fcc2158c650c6a017454c80e5097e20745824131885e1fac2148131044a2f6631f862d20520ae427b4131885e1fac215879d0f361c940ac879d0f3604c43914b6598ca2d9411d8013042a085c1119139023e056241bc8370fd71984093879d0f3218ec316873517b21fac2bd4bdd8e860ebc44e8b73917a1e1a5b2c0130476018255fc013189920de3ce879b0e4640f409388371a0a456445848378f3a40f43348127085e19843cd863b0c6a18b41f583e70aba1c942de86bb106e2afc5b94b57824e1b3667b848d19b1049e09380d70eae1b32598cc650c7e18d485c8415003612fa366c1270f3e1e6c31a862d0fca16f43664b0788f6)) (q (ReplayFast.packedGroup 6 0x2b5a023c62d07b2078c0f3806d008e0144049812300a6062c04e80510386110c0228c651522063c048801b0116342c26780c313b5063e0b5894500a21e7c31d8635069233644f389e50d3217dc2e789a90ee622bc43385b10a4604cc612855d0a7a278a099c1c307e631941f583e1002e1864153409d8c5a0f640f381e300da014c0c5894500a21e7c31a83e1025204cc1858903001e02746128349175a056c4b486991291062e632863f0c6a12fc48184b8824718b41ec81e301af458408287a0812718b41ec81e302d6014431d83e70bba024c06b81648127177431683d903c605ac4a2805108860114632879f0f3a18fc31a83eb07c2024c25f81230ee622e40c781ad035e043c089849112d2255434c8949054e081c33f883d1281048e091812d80a21aec0e141238c5a0f640f181e700da024c0918c650c7e18d425f85dd02d601440e183f307d60f9c1f082a70ee622e40c781ad035e12541818325020600342218945092201446478283040a25243f9815b10622eb4201801519b1048e2ee816b00a2035e08581d70359024e2ee862d07b2078c0b5805100f207aa029d0b30385011e31683d9008e04b409181e703c6014c1c581fc80a7319431f8635128a024c25f81b1016212e41fc801b00f2035c023869900a2070c1f984430f321e3c1fd80a3126606a428181ef0b12062c082850b00a601344fe8465151634142d1862487f71e644d89153120507f6632863f0c6a251404984bf02d601e4023805103f906c6632863f0c6a251404984bf03860fcc09a412d8c7e18d46328945012612e425f801b00f2035c023869900a2070c1f980450f3218ec1f583e707c20f6484a8165089e042c598915f025a06a41c585dd03ae06c20d4d1191361048e632863f0c6a251404984bf00f2011c0288799024606a422283fb1265111601684448a0726c404d88f088cb17742ea89e1080a27ca222c1a9024616241a5863f0c6a31944a28093097e01e406b84450136140c02684650f7d140e2c4834b0c7e18d46328945012612fc03c80470f3223c41c585dd035e1f8c232d0a90e85111631f863518ca251404984bf00f2035c023869900a21e644d883fb871607f62ee81eb835e075e0c788b90ee506a631f863518ca251404984b907f212fc03c80d7008e1a64022879d0f361e640518099129a240402990ef154d048e31f863518ca251404984b9097e006c03c80d7008e1a640e183f30f321e3c1f0816b035206fc04787e10132285c4a68901001a07ac0e281c706960b5c0268123009e2a841c283ce835305ac31a804700a2070c22187990c5a40f42df81a90b5627f44bb834b0b12216a0d4cd0500a3070c1fd863f0c6a31940e18465012212e4022879f0f3a19f422b83eb07ce19fc221862d0a0609540d48051207a16f422285a90526082a0d4c1a90c7e18d463281c308ca024425c862d03ae30240fe41d78a0606a431f863518ca070c23280910972024c3c187810d8e01143cf879d0cfa110c3cd878f07d60f642cf85af0eb22ce459e86cb0de61b245648b25058e031c21280b114a22cb40f581d70afa2c1a281c1c3207a408c3d440939486024a105c79f0f36129c5548ab90d2e2ada0fec79f012607f41058b2f04c21b2c56244a784f61e7c3cd902b03f906a631f863518ca070c2328091097201143cf879d0cfa10bc33f822708ae110c31683eb07ce140c25382550a0e12348148c8b0352450429185a904f616f40fe45078f3a1e7c02284650cfe0fac33e81c308ae0f9c2538255012240a466a44a788ca45248a64495808a40c2232c1c3207a1f4c232870b03860fcc02290811a0111965e686350c5a16f4632879f0f361c2c67e86f101ae1d5c5b0444598ca33f42468cce8423003c10844438b02070a184c79f0f3244d204fcc650c7e18d404f84be812f2bf40b689fa808b1f9404b86450f3e1e6402286e706122fc42778cb317d6336a184c7e5012e00b46204097812e19143cf8799008a1ba41608c03205200bc6574097812e01a43f286450c7e18d4184908d00320a4c222827686130fac022902907ce025c232800f04aa005c32d844300d219143cf87990dd20b040e186e70fca31943ce879b0c7618d431683d903ce125421286850e6e40f4548833f0aba282c393881105e60c241054495812e11940e1852b08550c2618487cc88cb01148148647012e01a400687990386196c3ce879b0c7618d41f383d90e6e40f419f82f501fe4572222c09700d219143cf8799008a1ba43238261015a29ec00644438fca319431f863521e50d2663286cd1a1d09ce24a8b3684171e6c0498b330eb6141a0fec79f0f36119204bc0970cb6014204bc7e518ca18fc31a84bf01260f841f5865d054e1e6c04b89190c9e341c6438bcf05061d5c557409798ca0f841f5865d054e1f9431f8635097e01143cf879d07ce0f6433081fd012e343c6468bd5050640a45558aad04ae43920fec66107d60f9c425902904ad025e3f28c650c7e18d425f8757012501461f583e707c20f6402884911792123402840458cba0112028cc6519a6123c5e8404583fa0f9c02283eb0ce6095c81181fd07ce01141f5867304be070c227805104ae19143ce879907c20f6404b807306ee1ff4139409783fa0f9c02283eb0ce6097c0e1844f00a2095c322879d0f321ff413a4051808a) (ReplayFast.packedGroup 6 0x1a8a350c2950cb21b0a321c01905260fb4316864304311a7603982768d370aa413a466984ee09d410a82190c760e343344643871a190a342c69104e919ce349844504ea19a61da864385b6035231fc5ef061517ae2f5830a8c7708641aa82148c6b1ee4441424d8026093410b462d852600641f683550431188e3ee88488c33146c38345bf858a08922d8c5e701ad168e11e8222898301dc24244bd898218cc25e459f8522207c00c83970431166e309878c8b0b01bc15c8691094b1294090458184f20e3c13a457d855e0ba4110452b848e0882283c5b501ad140e2c68130892b088424a8278899f128c22580d6894f01dc3498441094b088424ac275076611ee1a7844288cb0ef430881e6888b1a4c23d40d381a60332221c2e1071e0352206c1f903ee004c206441383e607d41ba8190881b08ec02d43fb83f207cc1f7c2b901910fae387870b198d04ee00f813a87cf144436f82df0e0d0f8635e85170e0d0f6615d82248693146c38043098c1a035a147c48d08e109ce1db860b031a078a133c2e3102508d603280e5001e11b4053820f873606fa07ac0fb01ea0b74209420b8c3a1884311875b074e2dc20fed0a5050d07ae06780cd0c220ef45fa41d7894a2eea0e1c39d0d721dfa0d8c31505f506b62cd816483530e643bf419780d209d41da8276831f1bec375418b8bca17ac29a417b815a029c17180f88273091419a8222808b01145b34133808a2372098c045081904b60228234825301140cb4127808a20ea092c04521a1035e022864281ab01141f740c38e0e1c0416f809d851e09d2049c04504ea0884112828f069e0fba048c09714c9011e0b789d6808b011c02285b2811b2dec20040818cde287435140538476088a028c4e50911011e023805118a5011e029848b008e251402881c307e6110c0228c650f3a1e6c31d86350c5a0f9c1a484cf0262006c0b38bad083a02040ad8c25026a154c63b85c31a0a16ac36240818f3e1e743cd89790d2e25fa029c12d008e014c046863f0c6a319425c801b03860fcc034800d0386024402880450126089c040844f04fe457c5984093808a070c04880511a16030c02389450f3e1e741f583e70126344c3788a9501aa2c5a049c1c307e60114840408d808e251402881c3008a1e7c3ce879b166e2cf434c8c8f011a19fc33e8091044e10bc8a08cd8811b01444a280470f3e1e7459b8c8f0f362cf434c81c3008a023440e8cd91a16030c37891411a2608ac8148cae811b0fac023879d00a20f9c12f8a870103342c5d68231191d014e4a28c650f3e1e7431f863507d60f8425f82a704e5011e0e18c650c7e18ec31a83eb07ce011c0408091003e419c00d80150042014c0b284bf01f60234049894500a22f541418c8e81271e7c4a488ff155629c4537408d808e020400a801b0886251424880271705020604080468117180c1d887a68103070c81e80450f3a1e6c31d86350e461c9409c855c80a702445d14047838640f404981c307e60034023808d00a2341402981031161014e0288443008a1e743cd8c770b56014c040855f0d59014e0e183f3001a1f9c221894500a2011442b88550fea4154239848b069204c405684a701222eb41498d0b1302323a023c08d0126319431f8635097e014c02380510386110c26787e7011631dc04e809f0b5640f4682409f93ca29340b68ae8813b014463b87e7128a070c1f98443008a0f841ec8377020e341432585ab04d2082a049c047011a024c632863f0c6a12fc4a2805108861e7c3cd862d00e631dc2e184cf00de300c0e2898d149a293c52881710d3228cc1338a0e812701440328c30811f260c50881711419023631a83e1011606fc0e0808f011a024a047c63501160f840e081bf00a231dc02389450f36027404f812500a601940478c03038a285434d8a50813f027431a808b07c207040df805118ee011c4a286970d32024c032808f18060714507409d8c6a022c1f081c1037e014463b8047128a1e7c3cd809300ca023c60181c514d2293c34e8a1281270494029408b80a201cc029810502061e82023c1c307e618b41ec81e703c601b4023808b02f60034028879b0c6a0f8404f8129013a0d24049896b061630940ad800f1759027631a83e1003e006c185408b811618b41ec81e303ce01b40e183f3013a03f400f800c813b022c023862d07b2079c028863b07ce059461280d702b62eb400a809c8247039402e40d7808a070c04880511a16030c4a2879f0f360fac1f3897b12ca1994378844f128e344c12e82c506110276028808b0c5a0f640f181e700da014c8b081268117022c023862d07b2078c0f3806d00a231943cd863f0c7618d41f384b9013a014c07e810502ca30942ae834912d6043c594409d8c7e18d463284b9008e18b41ec81e303ce01b44a280510f3618ec1f3834919b2024c0b28c2512d6043c0ad8403175a20b4007801310ee2f5464782830d49024e4a2805103860fcc3cd80170c3204cc5ea8c8f05062aba045c04700a231943cd863f0c6a022c25c834913d1022e023862d07b2078c0f3806d00a2035c3cf879b13fe25140e183f318ca00340c5906713d21a6c4d740478c5a0f640f181e700da25140288c650f3e011c1c283890716048c029809d0316022c83389a90d2e26b2045c051008a2a441a48199135226f4099820f06ea))) (q (q (ReplayFast.packedGroup 6 0x7cc0fa81f7127605b449849a58f2a26861a5858914a5260e36381f903e607a40fa81f71476242457e89d112ba2bec3c985dd069616243a288a5114e224c4088af90db62bc430084ff10e119de32083e90cee431a32bc1f303ea195c164498181c21eac41046578c6e0f7c3bf897b0eb2195a4bfc147068229b40ec497b83e607d43b3875b01211d660f981f50eb2011e0238a4092f318bc320806f00ee13da4b5c1f903ea0f7c1f482a700d2006c053496998c62ee42488c6e92cb1c6432547a3848e088c030868306a206b2263c4c721721074217848b0f4629f24b0c7d301ad044e089840292bf0b64153495b86da0bfc003827692af00cc01b80291a811e0e4a4878292ab1a4437549538c22078a260c69309810b8e17180fa929f155c2ac80d6929b1a441608278929310ac287842c928f0e541924945890e14342444941887e08c44c0866f10ea1fba49fc44f085524e61ba84449267004c54c492f857a0ac406a4923803626921acc72306b21caa48cc10305fe0d34180418180060604056491784f60d8413b447b8766086423d83649227112c85c49118d1e1222487c00f20692436199831105f5242e22686510d01241e1418200920b1c2c6724901862e0d9247fc2bb0dd523d631e81f90c8207dc02d8063002a117a478c1f903e623b627280ca8827040c20948e38aee10b246ec40b1945236666e8437116308a48a048a183f207cc0fa8003014e11dc065403d886e00f242bcb8b045230aa42ac3e503f20fa40fb800f00b6017412bd0c904ad20f63a487248fc733d43868cb88e432f4c3868bc289331c34656420d8fea11ba0d7c3170e5502d60fc81f3019100f60fc81f303ea07dc0008003107a02d400c8017001e00f447688e311ea0834087810d1216241438d871f0e422444489834b0b120e2c2ee88550932064c487816f035e317c5c68c550fc6023485482310e8921560fc81f311ea07dc47181f511da0f941ef83e907ae24340a48c2b171630dc046822704621a0c5c7420d816a005c1068c0485e71f3c8aa420d807a07e40f988f503ee0514471403d816a005c01e800f170e009c602414b87161dca01ec0b5107a052c0fb81f3127207d4497800f0006000401e819112b605b4106403d8002000c00c8017001e07dc0f9893903ea24bc002803d0326258c0b7820d971a009c613403d83ee07cc49c81f5125e0834089895f09322584179893f02a600f45c542f383ee07cc49c83e503f20fa412a825f0c9e192c179821f0192253c05b87bd970a009c5eb42f387ca0fa413690ba841b0f941ef83e903ee254c19282f3041a30ac5c587bd04be42ec327826d0c951ef60fb893f0452088c617420d83ee255c0f981511271052e05a800f107a052c5cb815b186d052e00080b50032003c42a814b008202d40078b8a829702d40008019002e003c1068857021a043c20088330f4a08141c3885505a6010441e83e503e60f7c0a2814b005a05345228a2314560374523871f064a0bcc3de8499149628c48858a490bba1d843b94857800202d400c800f10aa01040f981f510ae262a3dfc74521521efa42bc1451715215610683e503e607d41f4808d1316268412a8855043e270c0a3803b171521560fa81f3131607e406489b7016e2e140ad8bd6841b2e440ad8c2a816b07e40f988b111ea07d44c5820d10ae28ac42a88a1140e087c50d8001019202d45d748b190aa05145da484b8c9e212a450c1f903ee089c0208063170121560fc81f303ea07dc471892f1272083442b885512ae253c10f8063127e00f45c04867898a032a42bcbb5029707cc0fb8151029624e2046c10f021a0232106c1f903ee2f04106806300522e0242ac00103f207cc42b484b8e921a0a24cc63d0c6e126241dc1f903ee29dc4ab8041120d08365e08005000618bc1f283e907ae212c5d8883b064e2ed41968bc305fa083412b864f08161d2439b867d0dae1e3241dc227000207e40f981f71076238c49c885510af0aa405b80c9175d215641e8bc707ca0f7c1f483d700522e040098bbd043a1fe43fb883120aa100408982029077089c41e8bc707ca0f7c1f483d7021e04340468bbd002620ec5c0484b87ca0fa400e801104a920f600a801b1702009c5da483b82b62ed2366c5130d9920e61aa834d044520660c885e50615204e22b8428810b123c042481185ae142c1a247ff869616240af910301c11ff605b83ad03b11fae1a782db043e09723f3c34b0e851f9601780251ab91f76112822305fa0c041da82db06aa0c5406a47d38b26162c21547cd8b8a170c303857308590a86313863309ed0a7614e82a101a91f163458bc48f6301c427284848d870fcc21286c31752179c3ff47a98c322cfc38347098e122cfc86343e785be0f9c30c84288f431a3c27584848f3f17c40df479d8a221c023cdc22307760d3402247998cbe085a37bc6f71c511e3e1a882228f0711a421542658c8a099410947818bc61dfa37dc20d04411bde3788e2a8de709dc13c829105161ba615b80d48c870a4c32146e78e3a21f2321c27504ee065c32141c38bda070a366c2dd018a03da365c293052a130a364c69307760ecc22046c58042197c03b86930c76086410a8277071a19ca0e1c1c30efe0e4c13b46c3825a18343ff858b01ad1af634984c10f821aee214842d0a07181428146ad8de2) (ReplayFast.packedGroup 6 0x5760fb807f12ba055457d82d303ea27440fc890903e628ec0f483df0c6e1d0c3bf8096809b073c28582d70f4e0f3c0d181a7009e338402681c502b9073e16b81cf039a07241e7804f19c2260a0aac2d300fe07dc4ae81f503f224240f98a3b01b61efc0aa834706820d0c53c8ae115a619dc3978af90592142c30181f712ba07d44e881f3147607a438d871515ea025c2eb858313d50b4e06d8b7e82ab01fc3e887bf02aa07dc4ae81f513a207e448481f31476036c0f483cf217e3384885874714f2010423182d315e91d1e03f87d10f7e05540fc890901b619dc3a3850b15f11f460f98a3b03ea0ec41d482c90e5e2b823dfc1f500fe27440f98a3b07060e2c5698715012d1d1e0fb895d03ea27440f98a3b03d20f3c85f8ce122160b4c57a85d70b06043c3d381c902b91886670804f0b0e20da169c713012e17743b9415583f2242416982d714f219dc57c407f81b607e40f981e9135205540b6837d11ee01fc310861d0b06161c2c48a5b1492298c17986570cca13ec16982d714122184530466583e60d0c38d8a248caf07cc45d871310c50bce0f981f507420e9c517872f059101fe0f9815502da07e447b837d1352036c0f481f505e6282402082d3068e195c164885b14c21e5c28581f1074228bc3978a630cca01fc3df80e280ff0d1c169804103e607d41ef83e900f201ec0cf808f02c20a9c3e881fb21e201fa0f8c34705a601041e781f1009e1d1a42dc1f903e623dc0f4864107d21c1436d85ff14aa033c50f84ff01760e8c5bb89808caf26a41a381f903e605b447b82d300820df40f4864107d21e441d381f109f60f3c0cf88c9009e038c30d850b0f0a2984363870485e707cc0aa816d03f223dc4d480db03d207d432b82f3078a0d041a58343145e298c512867714c2142c39782c90e62297c2fd8787118e21c438a89ac85e705540b681f301b607d417983a1074e28bc164886514ca07cc397885b14c5227631783d70f1921961ef86370efd17fe32083e90dba1c12179c15502da195c0fc81f311ee036c0f481f507be190431b83e905e60b2c16b8a1f14c21c1443086c70dbe1b745248a55059214242ff877f0f0a26b445642f382aa05b40f982f3144a26a40fc88f703d2195c1be91550f9e13ec45d88650e3e21b452d42f383d205540b6865706fa45543e789a9021a0bcc0b0486d821e00ec0b0486582aa0df40b680db03e626b4431c77314c9218632083e90cf2431a41bc0430a121db60b08747833e038a32bc1f30f2e1e54530867714c50bce0aa81f302da26a40fc803b11ed07c602082d305e605820aac63707be07d40aa877f13f505560f981f5132a0e944d4837f02aa27e41a5858903e117f62c487e683e31e4c0fa81f911de036c0f981e90c8217f43308745113a22a445e84fb059e0b2c16b89ab137227dc5a786dd0d8e07c416445fd8f2607d40fc88ef03d219041f490c7114a27da2b5c10706021ccc16a415586fe1e4c0f981f5132a0e940fc88ef1352036c0f4864107d205541648d0d0ad6431c68489f70de20b5c0f888c11192442c27d8773068617544df85a78e3627ba2b5c0db1a1a07d40fc88ef03e615ac4fb86970d32027c4d585a11756010c02089dd0cf6268a2d0c1f90c8218dc0fb85a10cf6116c834805a8b4307e41ef83e903ee018c02e8251227515ae0fa81f911de07dc33b867513460cbe0318041175505560f981f5132a26a406d872f138a053e0a38c5081b718bc0fa83d70cae1e34197872f0e5a036c2b583691352053c0b688d113ea27140aa85a0829f07cc46a8a2f14be053c2d0cc3305f61a444b2456b83e607dc31b83df0efe07e40f481f50c820fa451d890915fa27444ae8af715c21e4c2ee838b0afe17f41a083a90e92431c57c82d70a161e9a06dc62f07ae1e3431b83df0efe07cc0f481f70b4216b42d389af06c6011c3c980db02de24b441b8a390afe21b4431856a81b71e4c0f981f903d207d44c488eb1382273c0a38341075215fc2b58c4b10ca21843b687d50e8e208c06d815e935f07cc0fa89b0865f195c31b83df0efe07cc0fa832f135e26c60b981710ec2266a4d7c62f07ae1e340fc81f5126e26bc496816f11d6142c27f89d30db6272a4d7c3630b120d2c31b83df0efe011c3c985a70b4207a458a49a583f207cc47982d7147924de0f981f5147e05bc4ea404783e607d4023492d83f207cc479850b09fe28f436d8a3486c707cc0fa81f7125a05bc49b432f8c6e0f7c3bf81f903e607a432083e903ee0cbc86389a506c628ec4848afd12ba2bec57c87930e870e2c1a5858905ae1d0c54587d509f6072c0e38983809a067c0ae436383f207cc0f4836306ce26a40b68a6314ca23dc4c18a60934b07e40f481f503ee27444fd89f911de24c44fb836306ce260e3c9834b0b12229616b914e8e8722a43a1432f8c5e0f5c32b878d0c6e0f7c3bf81f303ea19844c1836906c60d9c4d7832f102b27e40b68a62865f26a40fc81e903ea1e541a585890e8a227445288a9102a224c27d89b1134a26dc0b686010bfa072447789ed13ea0cbc16586e50e6626ca4dbc6c703f207cc47b88110596298436e8a1e93631b1c0fc81f3136205b447b881109fe298436d8a5493631b1c0fc81f511de204427f89f70db627b24d7c63707be1dfc0f981f5135a2344348840a935b05b42ee8a649353)) (q (ReplayFast.packedGroup 6 0xaec62b82c1005e2f6a04bc07f03e607d40ca868d0c5e0f5c639878d012e036c4bc82770242318c1fa84870d6e30f403f412183e607d40ca807f0d1a31cc31783d70f1a025c06d8c7507ca0f7c32083e908d613dc090838502a9036e0f981f5032a01fc3fd8bb918ea07e43e08c630752133406d43a980fe07e40fa891b168e2bc44f6875b00f601f45a28ab30d722c8a1c2c62f07ca19041eb84f10aee1cec16a833e812f07cc0fa819518ea025c60e807e868f07e40f98a55123602dc566434580fe1a3413c800922010cbe344910085a71a2484842cb89d624420d4c2d70de9025e1f283df07d20f5c1fa83f7012d05762c48a8e829f01ac256848681b72f6c03780ca80ff07cc0fa819500fe053c06d8c7502ba06a43af875d15d1082e32787490cf907fe32787490cfd06a6432807f03e607d40ca8c7502ba053c06d8aed0ed22cca0aec1f303ea065403f8c7503ea07cc0ca807f02ba1c3462d415d8c6e053c32084b903ea12fc00d81f900d2029413d81f3032a01fc637881f18aa036c0ae86a503e607d40ca83e507be0fa41eb870b0ebe1d743ab8b5f0ad62bfa0aec8830f4a21fc1f283df07d20f5c57781558e162d7a0a7c1f303ea065403f87c100ee1a4c243814f18de31cc245844504f61a4c22082a9098a0fd4325864f18d61bc485e86e70d45053e3498077090e122c222827b08821f041fa81f303ea065403f84e30576318462b864b0cba196c3278c5518be31ac1158bca81b7318c63781f903ea122c4b4848d0156207c4b58c5e819f033c3b0875b14cd033e41a8a3a812f2d7c2d48c6280ff053c0fa807f012e05cc0fc81f302e223a406789970a160b5c3cb81f71252036c0f488651336173c1bf8773117221c42c1857f0b1226444c989990e361cb44c382c90686082a0a7c07f03ea07cc31783d70bee0b243c681f500fe025c0b8817303e618dc0a7837f06f2266c0d48986829f025c03f817302e207cc0fa85f7059217d44c786e5130a0e8c36381f7125217cc4c9872d13320d2c0fc88e9019e265c28582d701b607a483b8663131610943998ce5044a00dc65640cf80fe025c0b8817303e607d432083e90e0a033c2fb85f505921b6c4c740cf80fe025c0b98171029e033c0f981f510ca266c1bf85cf0f26036c0f489ea829f07cc0fb81f51252161c2c4898b029e2662067c09703e601fc0b9817103ea19041f4870510ca266c1bf87930d8e07e447481f71252036c0f4861b09fe14244c7898b02aa1b7c0a782c9130a26641d382cb06962c8204bc07f01b607e40f981e903ea0f7c320863707d20d8c04b898911e60b4c06789370696057430d850b09fe28f451a870502aa1b7c3bf86c70592286402383af05960e2c590415d83e6025c03f836303ea262406789370b120b4c2e881e902ba0b242fb81cf90e2229c3f3415d80fe0d8c06789370b120d2c16981f303ea025c4c485d103d2057458a41cb8faa2a2c3b6415d80fe07cc04b80db0b4a17d451a889d0dc21b942208cf482ab19041f486db0e09033e16981f3012e01fc0fa815502ba033c2f985f714721cb4164415d83e6025c0fa898900fe0d8c2c1857f0b0e28dc51c8a310e5a0b240a789a502ba1c6c3988713144228a40238385021a0d0c1d5886882bb07cc0fc88f303ea2624320863700f201f42a28a32829f19041f4814e82ab07cc0fc88f30c820fa42858509147a28c40a7c675218d033e03f81f303ea025c4c485d103d221c431288b90faa01fc0f981f5012e26242e8836301b607cc0fc88f303ea26240a58a410e261c5451b8a21068621b204bc3df0c6e1dfc04b81f903ea01fc0b788eb029e274c28581f3019e0b243c885f906c6036c0f480470b9e343468886990d2e1bc44d389c91a1205544d0893682ab07e40fa88eb0b422eac0218041138e19ec4cf409783f207d403f816f11d6053c4e9850b03e6033c1648791012e17e41b180db03d20f7c31b86c70f0a231c3bf80470b9e21c42c489371182442c46381e903ea173c3b98871070a160c4dd871b1399053e0f981f5019e0b2404b81f900fe05bc47585f906c6036c32083e903ee1c1486386c70cc21e1446190a9029e24dc33b8675065e267a0a7c34b0b121d12067c1f903ea01fc0b788eb01b607cc32083e9029e274c38285ff0db626d406780b71801053e0fa807f02de0d8c06d815502ba24dc397814f138105760fc81f502de23ac4da850b0f2e17e41b181e90b12057441185d3028a1ff20aec1f507be18dc2e7877f13ad055604b807f0c5e0f5c3c681f903ea05bc475850b0f2e17e41b181e90d8e1b8c37289cb017205740aa89370e5e1cb44e089cf028e15fc0ff41558b1205520aec1f5119e173c2e589d7088e27320aac1f903ea23ac28582d70f2e18f40f4864110e2208c312889710a22a2c1a284d701c21984331841f0072119c4e3409783f207d403f816f11d60d8c0f983c70762072c0e383ad07520b244da89c10bfe1cbc4e989370a1600ec3ff407f83e607d403f8a3b02ba2be404b83b1075a0b242ff8ac2812f07d403f89d103e628ec32083e902ba2be43828865012e0e2c2ee86c703ee25740aa8afb0b120d2c16981f91212036c0f481cf0592180c3c288c7119221c427d84ff05962bc436f8ac2839f19041f4870503f224240f98a3b03d217fc36d8ac315e20b2c30084ff0f4d) (q (ReplayFast.packedGroup 6 0x1f60fb81f5009a24c438a8713137e27bc09e8446809f07d40fc804d11de01f407087bb117a013c4e881f3132a0e940fb8931012e02441a287ff028e05240e489c513ea1e1c39982c8812302340fa804d13a207cc4ca83a503d2027c5bf83cf06f2024204fc1f703ea0134498834301231c544df408d83ea01340f98995012e027c164808d0176185c4e8809106fe0e9403f869509fd027e0fa81f3009a26540fc88ef019e27b404f80b713720376372889c813f01340fa80cf13da024404685d513de07cc04b85d9013e185c4e8837f0f2601f44ca83a503ee24c40fc88ef03d225fc4e2872f068a0d2c41083cf0f561fa407081d90072010c0a489dd13ea109441340cf83ea0134048808d0baa27bc0f980970bb2027c30b89d106fe1e4c03e8995074a07dc49881f911de07a405c897f138a1cbc1a2834b10421eac42980e101be00e4021807913ba2094413846b083e135205dc09103e607d402689d111a2025c03f862f07ae1d6c1c282c8811b07d402689d101220dfc3c9807d03e626541d281f7126207e4477809703d202343ad82c9017627b405c860112fe05744e2872f068902ee31783d703e607d404b8091009a27443ad82c90f1a234403f86e1220102360fa804d13a20dfc3c9807d03e626541d281f71262025c03f869503d21dd445c88bb09f60d041a58343138a0d144df872f0592180c43885830b4d01f60fa804d13a207cc0fc88ef11a2025c03f85050a16027c1e386a72201013604b807f0d2a07e40f9804d135205b447b80bb021e02341e2836705e60d142c4807d012226b40a188b5116e1f3c3d580cf02c2057c0cf802d01b9033e04b804d02da07cc0fc88f7135202ec087808d078a01fc34a836700fa26b404881431172188452488b711260e8c50f83a1145e00e40208a090fd6198433c88fd078d01f604b804d135205b405d810f011a0bcc1a2858903e607d41d382c90746287c1d08a2f03f223dc1be807f0d2a18bc0f48641019e0f1c28580e3011e1ae4526807d0bb604bc44b804f109e21c406f849b099602c42358a550dca13da097c1f903e623dc285862f07ae04dc0d440e38a1601ec1438803214a013c44780e30df200e402086610fd62822067c62f07ae033a087c1f903e6025c026816d11ee01fc0fa87970f260f1c53286b10d662934055807d16e9033e36e878c817707e40f98097009a05b447b82d7078e01fc0fa82cf011e1abc35488d50c9502360f98097009a05b41be89a903d207d4046861d0afe160c2c48a5f14b60d143968665059213ec32b871312f502360f98097009a05b44d4807f0d2a07d4046834106960d0c5178345144a1cbc1648715012226b44bd8143115e22f43c385fb0e62297a046c1f903e6025c026816d11ee0df44d4807f0d2a18f40f481f50c82208427d90bf079e20044268893117641e467086211492043c0f88155011a1e9c4d685db0346175c04f816114b61ac401c8405078e11a4330812e811b025c026816d03e6282452481f911ee0df403f86950c820fa430b81a50dea0f1c33c8707011a02443ba80cf0db61b7405d8a54811b07e40f98097009a05b447b837d135201fc34a81f50d661ac40478a4d00f60a240d5808d0939069605881f3012e01340b6862f03ea19041eb86c709a6295427c842514be17ec3c682c882ab07a4026837d217e043c27d88bb1042224c3d581f903e6025c0b688f700fe1a5431781f507ae069c06f861700f601f4047809f0d721ad404883c70eea06a406781378d8e1e32087c1f903e6025c026816d11ee0df403f869503ea1414285809f078e1ad4047807b03f9013604b807f03f207cc0f481f50c820fa40fb88d71476257448481a5021e04dc1a287950b1219540a782c90762013457c81550cc20eaa0d3c8210f4e1eac0d380de82ab1e5434a88730e8a2bf445486b309f60b3c5514137812e1f4408781a503f224240fb895d03e628ec46b807f0d2a07a40fa8655029e0b243c8813715f20b5c02684fb0c3a160c45d8af50eee1c4c57e413780fe195446b83ac821f06940fc890903ee25740f98a3b012e01fc34a81e903ea0f341a0834b068605541a28ad30e5e0b2430187150e36024457a85dd0b06043c3bb8137117201ec03e88711546027c28586b515f1069604b807f07920f2c1c381a5070606841c58aa315a62bf43598af909ae07e4484850b03ee257488d85830b122bd438d834489af2a8c03f86ab15a607e448481f712ba235c1f283e9007201040218a7915ce081e10390c904bd118e3bb850517f104be16b850b025d053e31783d70d9e1e32088c6b10eb1036604b846306c601fc34a81f903e607a40fa81f7119e23ac4c483a90bf20b243c884d70e261c5409e89cd1376172c2c183430222308c2d785ad182a150c345814f10be427c5d887d510d603640b044d783e607d44c483b10bf2011c3ac85cf09ae1dba231c07f012e1a540f981f502e205cc46683a905921d9c2fb83a708c6266c1bf84ff8ee2135e5b988ae88c707cc0fb81f512521c4c38a813d1322261c223c11118450f1e0f981f513ee05b453043ad8c820fa43a483ab8d9e1c1a1d4c62f07ae0e16197878c868b025c1a28afa8123025c0f981f501210d160f981f51029055604b81f303ea2b84514816f13810486035848681b7117c02e409783e607d40ca8097068a) (ReplayFast.packedGroup 6 0x431c37545a7820e16862d08f7d0b4b00d476045a18b421c2c7bf45a18e16162601a8ec48b0f039482680cb0b0b0f040f145838b562674285c48d163e20b2284c1070cb6142c284857f9c621c2c7194509820e142471a856b806a37e2284c6550c9e1c2c71c856b086a03fc284882b080214f46f4450990ea00d46fe8bd70a120cec6ff8223044e2ad22b5c0351bf5151601a8dec8a17142c70d8543806637d2285c035006e37ba282c4c50a09142615d83cd06620892282c4890b3a149a051c1bf0146141204cc1bf013214162f2812089ff058c0b2859900bd13ee322829712b5135e31386310af5135605280a90bde06fa25bc4b701ad134e1c68276899f01ac14380d709b21212265c50d0971129e322837106020eec13c449d86da0e5413b449b8912121430285e10b811256270828680c3000c22b806088f716440b3446383ea07e40524447890a181c2e0444184820352209c395071a1112152c3710549101610286a507f721dc3f843ef8b3a14bc493847487870f0c39b43cf84ee0f3c1e284b901590f3e13b83c5015a146405243cd800e19141c582bb04b2089413c83cb87660352143c4a1050d0f261238222841f01ac25084850a26029c10780a8870f14bc2448945070d0eae035852f0ade121c25583aa878f0ecc1d443c5872206fa1d8c6c1015a0e4c3cf43ad8ada1f4c29943ab80d60c26244894506110ea61da8224874f035419a82430445078630581e0854b01a415243a38782079a1c5c2bb0b010a961b6838b055e035214fc2a5053e03521d0c51309f10e2e1b68275051a03521c3c60d09f10e160838a74870716ac23943818e721cdc2c5860f0af50dfe271837d89121aec242437b820e0bf21b3c36115dd0d8e2ef85e7090d0d7e0808dd68697005c09f434580d6136c2508484868309ec34d42f38bbe035a16bc45708550b3e1ba889a8593040404442899bee12346fe42878956035a12dc5030911096614682b304e9024e346809281171e4404540dd8cb20372103c65d08f507f632f86c283e301dc33941e98892133a0ecc495044901fe286807e839f001c4504181800e06020e6c2b7044103d617180f48397129c11241af855e2762091c00f024506b632d8aca829717740a541ab8cba06ba0d4c65b003e156c85c41a784b60f8c12c41a580621f920d1c69111fd063e03888ec82e71a240c7417186a205920b7c5850b7d058603783fa82bb01bc1f7415587761e220a7c69311f505261dc804082870ef44a9413780de2532097c07111e104460398412821f041c29940e386be06b2070c6930881037e32f8ba881bb1a3414a821304320004001801304ea1fac17e40d9887e1002067c223044a08e411b86e881770db418982fa813f08540008276812f0d6c0b24091873a023e2f4877e811b197418f821280ff143c567407d8aa214cc00190b8809f0f541f1833e809b0db449740478b8e189c2e240418c121e3201dc1f303ea025c02382c9008200ec0b9817100fe23341d44047809a025c020803b02e207cc0fb81f502e624a41a5858903f223a43ca807f0d2a07a43b385f7074e011c4cd85cf06fe1dd445c88bb10e213ec282850b059e26344cb86b5011d011e01d83a7008217dc3b3804d012e05c40f981f703ea05cc494834b03f223a43ca807f03d2011c2e6898d0d621ae44cb808f05ae0dec85b404780fe025c020803b02e205cc02383a70bee1d9c02681f303ee07d449485890f2a07a4869404783ea07e40f988e90a0a142c4c686b1132d00ee02081f303ea025c03f8655008e05bc469814f059217dc0fc88f30ba201341b185890f2a07a401d8505039d00ee0208097008e05bc0f981f500fe1954469814f059217dc2e8804d06c60d2c2c48795146600ec02786a70c95013e0f981f911e607a451e89a50a1601f201dc1f303f200ec4794047812e01041b181f903ea23ac01d81f303ea025c03f8655119e053c1648041131217e40fc88eb009a0d8c1a585890f2a1a540f48091013e274c02783cb059e269c35a86b31392118c023404f83ea07a41b181f911d607cc4c485f9013e274c1d8804f0a0a023408889c8813f0b5c285804e812307cc0fa8989012e01fc32a88cf029e0b241d8804103f223ac1b1804d0f2a07a42e785cd0b96024402389c9139a274c35c871f05ae269c4dd8381028a027a048c1f50b9e173402386b11391013e027862515160382046c1f903ea23ac34a81e90c3e14144e486b50d62436402384fb11761dd203ec1cb0c4901360268097008205c40b7807f03e6234c60e404d8082025c06c81f303ea24dc0b98998808301fc0268041012e07d44e881f911de0b5c1e382cf13561abc35488d10c95013e0e281cd0fda057a020c1f303ea01344ca81f7126207e447789d111a2025c03f83e507d2023402781c500fa0f241bd8379135626fc3558715068a1624048815f0072010402189a3040e2772048c1f5009a013c0f9899503f223bc05b89b9017227b406e89d1012e0b2404881cd074a2dcc3e5409f8b120d2c8a2407d80fa02460fa804d03e6025c4e888d1012201fa027c1f5009a274404b81f311a201fc02780918caa053c3b282c8809f07d402681f7126207e4477803b009d01f60fb81f5009a24c4046807d068a0d2c3ca89d103e626541d281e922aa42a40fb81f5009a24c403e85fd0689)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e32e864f0cfd048604c865d0c3a169204cc5c50cba0eac04c80a38202107c3228007024212142ec80a30b7202c41d0409981320eac08281c30b8a1954327865d083e128438084170c02198c0d3841b03c2083c01a8eec841f1bc42e880351a7d078601a8eee838b00b476c41b989a2193c32a8701083e1bc438681b903c211dc7788f39038a295a0dcc64509f2122204cc3ab020204142e2865d0c3a107c32280070996048424281b9013216e42da820e8997197420f8037099600c42eb86010ccf00d476344cb8386122c27e8037105621d42e28655086a0eac082865d083e00c42eb86010cc614bc3338ab50462132a333c0351da514be01a8ed487630c1410143ab882e180430e85f2839f1c3480f412d8e961cd206cc4ab0c8a001c06c848909d204b20e1c3b10d12197420f8417016218042ec86630cba107c05885d9020219543228007075616e40e7852f0a5a0a1c0e1874b0e4e1ce4209834d06490eae32e841f016217643228007091213a4015864f0c8a2e9414383ab0ccd198e06c8645000e122427484ab0cba002c42a812d850e15242988591025913e629884f90e2e184c39a43b18c9e18741d844178cba107c331420f8006105c27c80f1041d1a26327861d020a0ec2202c76b0809162638685888cff00d476145c5883e197401885d7000e171233bc64f0cd519d67b5870d1f11036e322800704b2193c32e8003079a0aec0fb81f90c7a036c2fa46738e1a3fda335cfe10e1a406a333c5490a610836018820c8ccb00d476c46638062172a32bc003000e12ac09085e50159180600386008b8b19141a284eb0b8918960818ea88bf317e4244461d8cba1872029c33b00a5188607280a48c3b107c018861c879b0f3415d861f866a089230ec0c30c3700d430bc70f0c071c2c773460182c217f22ffcc1f1d0617f632285fb8572129625288b28bf304dc160827301a117662eb85d90373193c0038645090a06e42b481010146031407385f5005600dc2fbc0351a7517d61108225069e097a265c70d1ac906e60038645090a0484303800301ca132c05380a3037204042e045f3806e17be01a8ece8bbb3db41168f548bb3175c06185d90e1e176e01580351a79176629180070c8a121409086070006039426580a7014606e42e045d78186172c71185d58e1a38e21fdc43f046245020c1c05d00b610bc113914081f30fec35140998006001c09084850146144c07c817b07ba060c04c45d38e1a38ca27fc27704460d8408ec32705e103c6001800701e213fc08e80a68b97030c2d385c98e1a00d470045a7806a37c22c1ce270a171c3472440a38006001c26580a9014e0e6c05145098e161c3c71744ff800603c4287805c8997000c00381210306029a06cc4770acd030e083850901860834265864f0cb6195406c84ad1de9036608180ff09fe142c06c80271cb1036608180d9004e3aaa06cc5ab004e3ba477b80d91df1142e6ba8d311a9a160c6bf44ff9af6009c77940d98a7a142c06c44cb8186040c07f8645046a196c32a84ca841b1424061810301fe041c27f82350ad203fc0818509018613fc11a865b0caa169c01a802b1a5634e469f8d47041a16ac29e848d0842172a2d3c0350ac71c2c783445f806a3afa203c53d080108d62c386270c5618a411a8123080e117c32684b882470394001812289ff030c08180ff020e191427f865b0caa132c2b444ff8caa1314061810301fe191432d84cb0056083601a8d471a7e34ac6a18d39133a12342d5820d1059132e00384cb0c2a078c1db80c704f1048e0918097812e017a265c00701ca03241608341099608d21a0c6270c6613c2061c103020e001c32283410ac63bd406184890ace12b60138d7c870313fc02d40c38ac60d0408384eb200213a426e85a70206000c003864501863ffc327865b1ffa3fbc37883810242170425685e501ca02b46be827b12810e06083864509d6137406184e919ba001c1c04567800e159a2e3cadd105915a601580351a890e060e18287000e19143a5838104f209dc4868297125d0e0608382f705f20e043934565845608c46af45638682041c01b803509ae3b3a256c103020e000c00384770b82179405343b1806a3c22061c10301fe000c00386450c9a12b414d87fb01860ec21a0c5650682158a2b3c0e50b0e182c06545638cb61c2c7f843418aca0d040038645090a12ac2448103020e170430580cb01ca1c2c280cefd004e36021a0c70b0681135e19d88b2868315941a0412d825a048a1a0c4eb09d2137432a865b0c9e040c07f8107000e401438084c50c8a401c6718ce71dfa3a4c804853d0de2135c243848b080620ac416871d10ee42f41a086a289af11dc2e085c90c620d8c26b85e50bc6117c5938b5113e22d4c58785010ace158c5fc814a8acb196c2d3870b0aca15a42e345d1887208c45404587800e161a2e7c6a30cce08022b4c0070c8a1214250848b0912167438586550c9e001c2e28569086a13f44158875006a3c5c78a8ab5044e08ac5868ed68ad303fc7898e9f0ad214f42e5c40320c6149a2b2c70b0aca172a2e6c0371d91172e32d85c7806a3bc22b2c70b01fe159429e80351cc9159627584c50e16195401a8f150c9e3c5c78984350de21004415902f10ea1c742118ab50cd642f436885610aca08bc5ee45c58caa193c32282c104b2) (ReplayFast.packedGroup 6 0x7ac02b84288e6704dc16084ef0312224224ac489092a121a22ac57108aa10aa397c12f04b51cb6272812f0d79050e00384f5058a16fc277814301a106e60018007079a2d6c0dc47098c8a001c271849b0859068e1e684e307d21c240d1471f800e13bc09b84f5058203441db89528bf3001c27585f884e709cc448471b8c9e3e9a06dc3cd0372190406d46c38c8a001c36147178e721c561df859a8df31d54393445388a61ba62b8842a8d870d8c4b0455d8c8a001c1b187d30ab9096e3d884e50852096c21644cb8ae204b2255ced9020e3baa166c2cd020e03fc74a42cd9fae040474342358b56411a04cc65d0131057e76081071d71026611a80350132057c0838284841f12ac08386e8813300d411a86c30caa08d401a84cb07f2057c08180991e063acc210820f0cc20b32210c82d105e1fd442c84208997057c07f86551cc1108629e85ab0a4e108423a415f82be132632a8ee288471be472b42358132107c11a8715020e03fc08180351d82394c75f8ea30b56132c23a84730992123424880c30845132e41f8829133a132a38ac23502be1a22380c49120722e2423946f981fa3a9a11ac65b04691bd60728007209a032413c86150c4b0edc0f1461d9e5e04147f04235806a08d431281070c3a198e3858ef08c4b057c01a82351db10de63128ed88687198c08281071d4d08d60af841f046a12341bc810706861bd42e884ab09fa00c441680c30f6a40e46d046f586f203fc24685ab08e620fc414899d09fa193c72f437982be0de2374c4ab0202395a1a1c15f006200dc1a144078c9e101a371c6e30db91b9e3278fb08dc704140838f2a8dbb3f5c0818f408db73b040828ea28d87196c32a8eec8d773b3c0808e548b9b3c240808e5e82bf196c35d803502be173235dc65b006a057c30080311be51ae632a8f9e8d671acc08080fd1e451ace73f81051ccd1aa63008bef079a38fa352ce7d0c0237822bec57d0e050f361e681b88bb31c3c32e83a08baf402c0828f4288bf40fc27e42cd8caa0b320f7cf09020a3ac20f6c1ed03de04520bac65502e90a2614481010bb10e8672981011d8105d673081011e15057e32a815f006a00dc0188174859b193c78842899ca205ac08285d8846b00dc354415f8cba117c085815f05121234018816b0132107c01b802b006a0b3427e882d10621ed43fa8471098a0e8435590391bde34ec11a8d9888bf1c3c2eb845f006200dc01a835f1cfd117e10d86010062378c01a835e85131974166870f0d4a026422f8289006e0264358c0351d990a2634a80990c021aac41884fd006a00c414446ab860a1fcc34b8a0507611a9635285d78202175a352c0990d491aa604c8031006a37dc3008ecc8d4f00cc27c46a5806a396a34bc645000e1fcc4068205122e0bc20afc697006200dc01a815e8d3338143008f208d2f041438785d6859b00c401b80350c9e0b32344c0351d71026632e8099006200dc01a83a08baf00d42eb467f9eba180470944ab9dbe03fc72e4387954a021a142c6551e1508365be8f90813300d404c810706f202641428035006200dc327865b0caa05d414182cd06be0c1410287f3106208341c3435f820212ac1af46639d5e040c76f461d8cb63baa2f9c283220917763868f0e813300d404c85d68bb3397407e8eae8baf00c46fc86010be517463278f088b9736840838d9a8b8b3edc3008e448ac318540f1414b829603fc07e8f2c8a4b04140818dba8a0b040407e8e070c023c8a27ccdd90c02399a268c4970506021a265c65b0cba3aea211cd970cbe367204cc0350132196c1c3c031006e0e1a1d2c6011ea90de6018803709f10dae71586011f2902ee19d80bb019d045e14185ce8133193c3878099022e03fc01a8d9b07f23b845a580310cba195475c8ee30506125c8a0822b09f1045e327811682eb37f43008ed2822f1c3c3228285006a132c29e84d1086a1004415882d106620bc81787d90f9221640188037005605d408b834389f2040c0afcdeb0c023a9208bc525033e4174444811706f20d0c0af4175800e1414211415f833e1c2c2b0852502be05d444487cb074a205c1b545a59e3a180470144f99d8e18046f844d1806200dc1664407880e38a2265c031006e375c255c6011ca910e66ef86011ced0a1604c8035006200dc14244179b5618046c844078c023e4a0ddc1bb07220f161cd82768373191400381b8875704dc16084eb10f10e8675b86011bd90e2e70a86011ebd083e776820f1e210e1e76486011be50b3676886011bf50a166c786011b31083e21a8406841b125c27e41e19d0218046f241c39bd2180474241b985760e2c13a822105c20a9a04cc65b0131052e74481031cd1048601a8eb681b30c14102905705e1028e32b85c08133197420f820d0132171432a864f0cba107c090810501461284380814b1eea31fc7bb8f790de206e430080d91eae106c0d38d55087208b454041b98b8a026432e814b1ef219547bb864f1eea3d9409080a30942041420f8645000e172c1c381b88297171432786550cba048405184a10e0212ac2458101020a026403c841f000e070c21a80310bae1804331841b09fa20ac416887510ee07840a58f6f1aa6177455a414b8caa19740a580371ebd052e32286f1156a1a8c34f870d04f60b341c48277050a0f1440089df116e052a0f0c0371ec1)) (q (ReplayFast.packedGroup 6 0x413406484ed03c5022e019808b005a19541b583f9038e03c40b581fb011600b432a8677034204b43b68007039212342e28027110207843008d591f2e1bc421886a3098a0a0c21684170ae6161a0f0c48d0b8a222c44086610c8a001c70c8be51c5a076437b82a90d3e1b4c3ab8e2e839319dc04581a1038e00b40e4812d8caa19840fd8645000e1d9c1d281a317ca076435e82b709c2136436185770a62166c2da812d01ad07263ae8f8e838f022c04c8f8d0c0200b471141a1811600b4203408b8066022a0bcc3870245022e04581790caa1c347df4179811600b432a86010e1a39320b6c48d01b315dc54f408b81e219dc2fc802d03c20364045816d02f20c140d081c70392077e24685c483931c347d941c78c8a001c3f9888b040a09ec13a82a90eea42f20d0c70d1f8105e6373848d004e17143278ca1194a0c143f9869707620814195832904fa0a04119416d82d61c7c0a8408b81b203c433b85f9005a07841828695020205ac0fd83f90c8a001c355860103721f1c41888470c9e15f40bc843d087605b437881150342022c51341a18c8a001c41c8325128e134a0b6c1fb0d2a1aac418884702da1aa20bcce3d02db40cc1f7877081b317e401680d9074a05463868e1e81b317e40788677005a078408081fb0232036208ac1f303be0adc0ec40d98d5620c43e383a50d2a07ec013864f0346141c2be843d0876022c35587db074a0c140b58115044e073406c81df0de2289a08cc41310720c9208ac3b10fde21d406c8ab5085e15dc21540d9874a19140038bfd06fa138426c86c301b205e42ce876e81b30da4727408b860a07b43228007038e07240a88145023204542a081a102da0bc406c8809100e09ec13e871d20aa09d41d882a9045e1e9c04587970da62ffa21dc43b09260ffa283c3a50c8a001c5fb8d2506fa138426c86c308ab15dc22a85070a610786080816b000e193c0f087770d4a1e246ee871f0f0a17fa3c4c695020207ec1fc80070c0206e46f387858eea10c23bbc101074a1c346f44775898a238a3a1c70d200d17e601680990e1a17e47d6467781e205ac06d8109021619dc3a18747806608323a1c0db005a1d0a33bc03301e2036c33b87750eee1e143a347878af213b4216478582d6036c0168027091a1a540fd8007079a1bc428586011abe10c4262842d085215e4217858707fe36c4416828315b910c6378848d0c8a10c423882a9107e09d413d81c2879b0f34300871f1f710f3670e8bf3079a391a3bbc77501b600b43bb8faf0c0238ea3bbc0db074a142a3bac0db01323e9406d8099005a180471a467781b619da34cc64f1c8516963278ffc81e300cc07885a51e3a1c3479245a581b60414282cf9109f31c347dd425b805a3872078c69901e21a6412d8505005a1694246870d0eea040427c85770d5610ac418891e8eeb026479f45058d32036c084802d0a091d1e016853e8b8b20c442388a307fd14fe32a85c4887b10f429f84008e8b19547ff4699820a036c01686990e8718047134699805a1c3408280db0e8503c6078870d0caa3d4212dc25b0e8a1a643a38f2a8d33096c3a2870d005a1a641d28e0a8ee314e43b7c5770a611d1604c86f59e521c3479f425b8dea041406d8645005a1d1412d474b8caa40341d28e448e8b1c3408287438c02392237ac10501b60264293cfcd0e1a400a12dc007197a1b8c12d8e26870f10942c340db8caa036c3858033005a3efc3008e4c87070abc1c340f18caa3cc206dc02d01b61234078899d105a1fd41c1870b0e1e149c705860100663c92293c1030a4e18040198f988a4f040c71743a788de25b429340db81b61c2c0198fb30c023902121c28304850e1e15b83a68487125c0cf83870805036e37a802d01b61c2c12183a50066387a121c70b0a4605ac384864f01e20e9434a857d1c9e1d0c378870b0a46042c08483a507f2157429e8645000e300401386bd03b20cec69484e103ca088c5718455048629740a3816512e11d0e3278e4a8deb1bd406d83a5005a1c2c70546f581b60e94081874a81b7197406d870f01e21bd429e870b005a030c04c864f0bf21d0c0198fab1eb236bc37884970506171e2e384028e8700cc7d345f98132180471c40db8cba1a541fc80db013219142fc802d0066386a37ac0990d4f1c2c7ea45cf891a16ac1c1883f108a20a442c83fd87fa2c2429343a58c8a001c39740f18cba03c41d280ff0e1639d21d2c0f10e1e00b47078033074916fe38784398e163cd20e1c82907fe21ec82a85ce81e300b4385803301e203fc0e140f18b7e1d1424686a7070620fc41483ff085e10a4215860d098a21ec82a8743022e210438e8027006605ac016846b0e1e1a541fc86450872105c3b680f10c023e5c6ac90bd05521bd2078cd1f09ee1434078476d83721c7c70c46a7805a1db407f81030d4d1db6016870f087203f401985a4887300b4387803308711d96396802d1c1d1d162df874501fe1d9438787698e163f7a3b3c645000e324412d8e188ecb1914003872f0e951d860198f1c8e8f1914003872f0e8d1d7e0198f8e8ebb18043acc02d1c491d2e01685088e8f00b470145bf8e8a03fc38785be8e8b00cc385802d03851d0e387874301fe00b401984068e87193c016803303c116fe04c802d0066388c3008f8c858b09ec50141eb89ea13bc16285bf124a) (ReplayFast.packedGroup 6 0x864113827b0d4621f44408875106219b4819873d0a721ca2051c0a3091a07240f582d906fb022c005908085b305d401380331b12014c7dc41eb9dbe3f9404c8027006600b46b68f9103d60ca20e4c48d0de202042178429098a11c4420883f0e3a20a443d86d120661a8c34f854107121d5c3b987111169028e08381050145068e0df815f0152068c7b58033005a3d7426b8e1283471234082810701323c62054c1bf039202a47eb8eff0006240401380331b0608ec7d740a981521b8a056c4f50eb102a6083810b02d6068c215842f1972022c005864b0cc2000c00386911fba1bc4040848b092e36e414983ed0c5a02a4056821905ce015c1cb80d504ba0cf406741c99ed2041c7c041bf837e0722099ca0102650206045800301010266085816b013104ce55f8be305b204ca1afc16b021107960168e40837f1c3417681bf014604147878d030006009c6c5803303ca3eea0dfc1bf020a40420f2c1af140204ca0dfc10b0cc2022c00580030c9640443488577202e10ac378842f037e02061ff882b105a21d443b8080837f10ac0458003000e0fe424584971b960a4c1f680ad0432308418f8057037e18c43c141c98e1a072478d81051f11028e24680a283931c340f28f828147042c04cc0d90211022e04c81c90146022c0838ef50e163bf20e4c0990392028c0458eda850b16ac82141c98146022c04c81198e1a3bf205ec42301fe040c72840a3823203fc05e808b0146083c3858e64823302f404580a30c06083a051c0a30116046408180bd068606e63858eb48233028c05e808b0c060d0a051c11901461954045870b1e290466051835f020e022c14240a3814606e4045870b0c9e3c4a051c35f020e05ac0e487090372022c05180b2817f0cec1c1836d036102ce3858f16814704641be802f07f21a54330835f020e05ac0e48709021615740dc853d01161bc4385837f0afa02fc52e8c510d7a072c05186cd01662472051c6f10d7a072c26282a9217a221482a887b01450dfe0458ed686fb07241d281b901160cae3858e00839306e4195808b0ac506e61af81070116174404580bd0c8a001c1af8107188606e41bf8175074a37e40178ecf000e19141be84c507f20464378810b020e157405e808b03960aa485e888b110a1edc82a887b0146172c0cf84d083730d7c083816b0116174408c808b017a1a5408381fb07f207240ba871f1bf200bc0dc8ece8393198408c808b017a036c0ef8881091a1a54083800707f21bc4351827b0506368421881c9099a37e21afc0bd011613240b5810b02121914003835f070e11e42444387811602f461983a51be2138426c86c3004a115469e435f8a4602f4045816d01b50bbe75681031db90bae77081071e11046608c870b0cba022c7624119817a022c08c41759dca041c78641198cba057a06dcedd020e3bfa05ec70f017a1c340458eb5020a3c3a05ec38703f60bac05e846b0116001c1fc870f02ea036c34a81df0fe61fe417786bb0c0206e408c8431099a0d7c6fc42ef8c8a08ac101820105de09ec34d821c870f0bac04585d885d71954175808b06d71c3478a432b8a7a173a175c0bd03cb123454f810b02d60bb40d1c577021102f605e808b0e1a195478a41159a8a040469540bd8e1e02f408a41199e1a0404731411581161c3473281011e1d036e32785cc817b197405e40bf874a191400381f30d7a076427081e4817b0cac06d83a502161a540b582ed01161914003870d1d8a0bac1828ed7023204541b5864f034615f47898f170de2289c05f80bd21790dae1828645000e22144469055101e0ec4102822704f613fa195c08b05e31c3478340db82d60bb40858109011619740b5802f0c9e1c3417580db1e010bae1d28e0081b73afc6fb822b0e3e15dc1d88f0508561fbc378842f10ea19ba045c65d0116036c04c803305d63d6206dc03301b61974045802d0caa0e2a06dc0db006605b417840db8066036a194c329020a041c70143299c0e040c71342f78e1a3dfa178c65d05e2022c04c8f591eb60e940168e0c85e3197417880db01160bdc01686010e1a385a17bc1070eca3da2178c65d01160264175c007190217f40168e10854b34d407f8d6c84673f9407f8e98845f378c07f8e2683db000c381834905d608fc02f41e1898a2482096c7330e3d036e04580db005a197433f40c3896212da045c12d01b6022c0168033018611ac081810703f60fe4003853f0d2a12340ef864f079a22040f086011f6a1bc4351827b050607246d841e1911622043228e1d17e61a640ec86f105521a7c36987571c91045e0198f228187040c07f810703f602640618f3d1d22371424785a50e8a40e43da87b70fe220b4440811707fd04b6019812c8393040c07f86450006001c13b8275079e0db4318863309aa03940628469085104b606d808b039200b4083874b0d2a040c0fd8007079a04b471d8ceb0bfa3eba096c10701fe0fe43228007074a157470e8bf30d32072c1be86f10552131436a888520aa21ec0518d93092e0a0c0e140a3800e19141be84e103960abc15b812d0916121c051827b052e098410280d506060cc417d40a38206041c05141c98116041c06d8099005a38d401986011f49071e32a8dcc834319547db412d8d7a138432280070d461a7c13d876b04ee195c17b82a50df2133a078c0e5000e))) (q (q (ReplayFast.packedGroup 6 0x12241af848d0116000c2d58235107e2114414887b10b20ff429c81aa86bf1c3c385835e8913000c0458133004e11e638784238e1635ca20bc3a701fe1c2c74243a78e1e07263858f98817702040458003017604cc0e480ff004e34ca0e4c003011604cc38780271ad504ce2068132817739f407f870f1f1d020629e8081017612344ce8285105a20bc3fa8859074e16a40e4848d0a7a267441687f5105e21641d385a9050a001c20b810318ea02b47a944178116002c840848d0a7a267441687f5105e21641d385a9051f1c3c7f641c982860bb415d41438e1e3e6205dc70f0e1602ec7ef4081851e123429e899d105a1fd44178859074e16a414286c70d2a022c38782bb0286123404081031e9e1bc40e440818116000c6638fe902661bc40408d7285773c940818f988287000c0a1428f8a461c3c38582c5021605ac08480bb9f6633d405d40ad85761a440ec406180a60a3c0308053015a040c3858f1a815b014c29e80ad091a2674416882f0fea21641d385a90e1e3dc2030c061051e014a209c8b3161a0ae419e878d03c6057417380570e6a19ec2fa428f8e1e0a3a030c0530a7a0a1403041ef814607ba1e7c70f079b1c2c1be42ef8e1e1c2c77380ff1cc906d63a4872882f706d40bd41ef80a600cc0f782ef017b1c3c05e42ef85de0e864ce882d0fea123429e882f10b20e9c2d483878e1e0df675a81031dcd0bbe38782ee83df00cc0f7805306fa022c001870f0e160e1c24685ab046a20fc422882910f621641fe853903563b9a1c3cedd01fe396a1bec53d050a158a1afc35f01fe040c735435f9d1e03f479a42f58016102c36c86e104161d2460842c59fbe040c7a241ab862e06ac1628218851f1c2c73a80ff1ee109463858f7083df00cc02981158e163b12056c70f1ed101863858f8280a704540f780ad00a6022c0018251051e018435d8c43074901860458003004e018420b428f8116000c20985cc84a304540f780ad00a61a54045800307423e147ae80271aae204c22b8247023e088436f8680823f115c12382210d02017c28f8ba6822b07bc08a82ed0066083a030c25108ae047c1be8060822b07bc0568053022a1b1c1478033079e17320eac5af08e5047e12881d5023e018208ac1ef00a61a54001828f006617345b6802902290a3e0f78033074107be0458053015a0e1c1e682f5000611e4211835f03de1b6c1478ece86bf042c056835e884740647c38cff074a3ee21e6c479070e02b4029842305da05d4784802f005237e41e68d448847108c23c8387015a014c1e78f0885eb0bb40af8f0905ea3b3a23cc4790d8e0e1c05680530d2a022c00184231e12050c7674479870e02b402984231e121a54363800316da00a46a244558e1a4042211c387015a3b021c3c0ad00a60e1c211803308aa1a54045800308f23ee401680271c3a0f346af4479851e050a22ac003011600cc20943cf88aa022c005864b079e11e438680291ad911e60148d8a88ab1a540018b6d0052362217ac003047a088c17a8216887b1d2410c80918e520244392442380a602b421183868877009c6af4413804e104a218c0d5125e0dcc13844238d8e1a5404580030066009c2098b6d082f2e841d28d5e882733e47da81331b09101e1b7829704e10e1e05680531f0a042c045800300663d741bf80271aad0dfe22b87a286fb038c3414143847a0e9410a8641169e07fa056c0a3011602b408080530d2a000c0a183a1180a397c1d286bb005204545b6800b079e192a0a1c37d015a0404082805306fe0e1c0a1828f0202022c00580270066192c1e78d2c828700b40198ddb028639b21c3c695000639cc5b680271a6d0dfe74e802d006637940a18e8086fb1b1c0568101020e014c34a800306fa39bc7458b6d004e34ba1bec16d00a60dfa056c0a300a6041c1c38105015a0df41a18f331e321874147876086fb02b4082837d07db1c3475a437d870e02b40458053001615dc325842d06fa0fb437083ef8e921cd21f6c0530aee04141be82d7004e35421bec1a30bad02b61be838701590f3e40986d916210f362778812851f08f4147437d80a61c34083808b0016192c04c869106f90e9659a823d042e1e6c10a438781461b1c1c3805302da1b8c386837c870f014c1c3438b907201121c3c107070e0264363810705b23f621c3c10701320dfe38686c706fb404c16cc7490aee0b3639c87350e2a10b2147c2bb04410a267a581031fc908ce12d8ece83c30a3c24681e083d73b040168e12837f002c32540ad820e15dc04c8fdd015a3b720d1c48d153d02662468098810310fc04040a980660d0a029c0530147022c2d94053814602a416681a315e6014c1be823280a71234045800305b2083c0138e891a6a014c3a341a3814602a41668101020e39bc08381010116002c32581a30d223a320d1c6f1037d02a605180a9034607ac045800b05121c343258691203d0a260f5838701161234176837f01fa305c144808b0006009c0198d3502661aca1bfc00306fd0e2674d80fd1e990e1e045848d05da000c0b5837f82120b66378832305a2085c13d82270d4621f44408875108e228c55a41eb837e1bc4045800b0c96040438686911d4106fe2bb848d085610bc04041a38e1a3e240808e7481531c34808870d02023a5a051c1bf0152028c0d141c9891a022c00183171202) (ReplayFast.packedGroup 6 0x1914034849d09f50c3e199830f05f904b6037812d00190afe19d87dc85670afc159453f80421e6229dc0770d261bca28fc5750a6d028e0518fbb1e4616bc7d740a3814616b42d48f208147028c7924507820e14d2184c363061113fe28886df174d13b634686a089b3178423b85c289a701dc3498274899f17842e144b7862e12da252c4a5008d1326007800c896f197410944b186761cea1e2c073078a0642252c5c10bc2130224ac291062609dc322821900060bfa244c0c90ac2033223cc2a70d1a09e20e0c5f1038111461ba807304e1081e10382fe8883154429943098b160c22218c5df0b16181406b4413882642e2210c48f08e50d4e1a683530e49104e20e85030a69101e85c84190b1616c2202c451167e19f21b2c32306c90ffe036843081e3193c078428f80320a3a1e7c06b09290eae34783aa879b193c41e427d8c9e09f21d8c067080d020600e8080823f196408f407d8cb601f212cc06904b10ebe00a8894845f01cc11743458d1e0d120b7c16102dd017e00780e500bd0e961fa911086fb01bc006864906f90e861f99034873b039403284f509de032c82686110b090ace15980d4871301242fa438782c201bc2fd437f8582306c6d7437d85720584252435f852a0b42194c0770c8a0b04275827512aa13041728b5c8643115c3414245961a0584144824508810ab60b082ac863b194c1d242f980d2190a177c3f308fd0b160378276855b01bc2fe420d9026115c123801104190a961fa8cca85331394216425b80e21cba107c371041d08d612d870b046a0e1a147c217043208e414e4289867a0b0c112428185d21c1211ac0350469096e11a808b00161c3c325825b006a0bba12dc2350e16096c34686931fbe3fac210899c846b1c2c12d82350e1e3f5213ec7490e45096e385810305da08d412d8f3f006a0df212dc25b006a09f438580ff046a022c749853d050a16cc7fd427d84b600d4385823500163074803425b8e16022c177853d04b63c5414285b31e0d096e0058c1c846b148c0bc80530116002c385864b0d1a3fac78a8033005a3efc26b8e4c845f1a3414c836f04ed083e19c9088841b0884366805e8363123c6d94179811606c40bc41e5805a39220f0c70d1a0506c60058c3c823f1a3408f41798e1e014c386901c82971c346c541238e1a3d3208fc003000e0a5433440d9804a3592051c5ab1f65014e0518052813300bc72484e503da10b2029c05301b20264083811f1dba086c3af411f8e1a014c06c823480a7036404c8107023e3e3c04c810701b23b74045800b0c96041402981fb0d22122208fc70d0116002c32580d90132041402981fb1e0e3ecc34883a103c903e611383b081b3123406c8098817f03e41004099823e026477f80bf00663eba078c2bb102502fe08f809919d603c47eb808b0016192c19d822504460b6c15b826d03610266029814b03c21ee40d1811f01e205ac2b88579013200cc0178029041e37e46a2810b207205e42e5409980a6052c078811f034615c40f087a50f7212340b5808b04fa009c01682810b5e41042398539107e20a41ff842f041a042c04c90390246096c5f98d23082602fc112412385f2357c0918db0841b083411782a505f20ae40b088b3161a042430f833d0e6208fc06a83210e510a067dd8e4905f23f9a13ecedf18863b3c17c833b1bf2089401280bf1a8908d60198f06823f08d4019814b01e2047c2b142358016022c0a580f1023e1c2c7ef864b1f660cec112822305b60adc1368cf5036324340d880d4823f0a1429e811f00660bba08fc1df11162204142853b0a7a08d441f848d0e1605ac1778027005a047c07f8e851bd2104c459411f8116002c325869100a620a41ff842f08521314385869500063e64147847904fa047c7f4427d8de2070c85e869f0da20a0413e8773075e22bc3a082ac81e31c3c38690110e1e1c340d180f103db00cc18e40f180a6052c0f087a503461c3c386816b03da009c0168fbb1c92362c4598b0d05720cf411380f104020a0c6e841ed8e1e1c3418e414b829607b4054814b03da00cc1e641ed829600cc249414b879e052c0f68061080907b61e7814b03131c343878fba82970e240c4802d065222cc19d8189071200b419488b3161a0d3c15c816101161a541fe814b0216000c00381091fce1e1c19e878d03da0dfc15d82410852033406a8451080e03ea0f6c14b0216042414486dd091a1a541fc80070c3a1bc40138d6d03da08fc06a836f080e09c425e839d15d62cec3ad8b3883130e24029870b06be0b14085899d005a20cc3d2818902060be470541898e16001c0848cc70a1222cc58682b9067a0cd4113820104f609c41b7818901aa0b9c0ae438980a61c343878455071200b47248b0d044e0ec40ef87f2879f124c1e7834289271c343878f0e89130e843ac44178c1e1e3217cc00711662c3415c82f9044e30b41384413867604220f0c833109207821d0c5770f0e0e82202cf2302063e421fec6910f590e86209842a84b700cc12d4389871204040828e6a863b15dc78742bb817a1d2421281ef8e2e1cd20d5c303080902f63a4820b0d060ba455d40bb8e163d8a029c0a300a50206148831c80c31c2c15d405383de014c0308081017606ac1d080bc8357014c0f78061017608d441f8829133a020417740bb8ac6020605d8081082e)) (q (ReplayFast.packedGroup 6 0x1540b0814e88c701c43d0414f88de015601e80c10c5e18dc0a784c10b8200b402a803d005a18bc1eb84e30f1a12c4231446f825e19f20f0c03d03f207cc34c815d03c1118e0198be080f3337403c8c60882300f41f5c0350cae2e6a196c02d00790aa60168bee83c300cc6494191807618bc0f981f50c6e17042de81030321030610080c1038601e43f141c387d6078465e40c1855203040e1848d0e4207e40fa80ab0536330c3868d0c838707e40f981c2855307e40f980c1091e070e154815d03861a5a154c3e507ae0cfc154867b007a0cb424c42a9807a07cc0fb8a2d028a2562060c0c1196108061eb83df06ee18bc31b803b0b8600f40fc81f3040200b45f2815d025e1042100c70d007a07e40f9802d180205740198cac838700f43868193805a30020bbc043004e2e32060c70d19ad015601a8bec807b00f406086a8807b00f461f8055091607e40fa8c37091e12345da8c4b053602aa060c03d187e015424581f903ea0fc432d80c102ee312c4b58491038505de01e8c3f07e2196c060827b18a216a40fc81f302ba30bc03783e507be0fa41eb868d052a30ac52c8b8f045608043f9884710ce11d2060c06f00aa122c0fc81f50c820fa40558bb50922312c34686bf04ea0b042058706807b00f4043c65b0b6500f601e8bb500aa30dc24b8113189501560608c3f0d26015203cc1050325015603c8bd7010e030461f807917ae312c02a80310d420e9461d8053186d01e60fc81f302ba030403c8c3e80ab030461f81f903e601545eb815d00f304bc33f4055818230fc0018055176a0f941ef80251716004c00a80111856301403c8c33064a0c140bb8c27032618720bbc1f50c8218dc0cf89bd0986044e32a85b280f3030461f8025171600446028015186e004c61586930222309c08980790a7a310a03cc0c1187e1a4c0128b8b002630ac00a8c37002230140888c27022614e402a83f507be0fa403c8361088a3074153411380aa2ed41218c4b010f00c432a87ad187501e60608c3f000600945c58011180a01545da8111184e067c0098c2b0a6a16740bb87d70f66021c2d982830caa312a02ac0c1187e00f60fc81f500f201540358c3700862e2c154803d02250aa60fc81f508c5010e00780430c01044e61d812f0cd103060898bd701821a920e1c81f1769030606085a918a1030608984f308e620fc0608c4b08d60f940fc81f507be190431b83e907ae193c32e865b171e30ac61b84b9038609ec14180ab176903065eb846b0c5e19041fe84f707e618bc31b864b085a15dc2de803b04da0302089c4f3189607e40f9806f18a216a433681130196032462784c5055211bc420871d217a311c15dc64f057519b6037846b09e113ce2798bd7183a01bc1f9866c89e731442d4846b0c5e07e40f986410c6e02c435585c3183a0fcc46a88cb09e602e446d46ab98a204443868c328b5316742d785a9184e310c08283468d531a845eb46a5806230ea09dc101027512c62bb84b08c9b193461e419383e607d40c94463814e010e0218462807b2ed461b800f007a2e2a350c1f903ee00940188b8b075e30ea0c9c5bb00ea064a34dc10321bd1a665f4802d186d1a5e619802d17c915f614a857c8823104465a467d8cfa19fe61d8037185d19f60198035192d19ee6198033192119de0fc81f7002a116c02e466f87e6102a336c3f509e1195e0138c3a89e318bc0fc81f30c8213c4065462d993a1c2c656460183f207d400780a689e3032416084f0830707cc0fa81828bfb14f412144378aa2141a01ec63d0c82107c01e4411806e324201ec46100790d1e0f981f500e6064a09dc1f503ee154c09d4257882214d20c8c075032108b639b86d70cf9060e0368192822707e40f984ef019503060fc81f301820d1a050c62f03e607d431b85bd0325010e24586410c6e0fe4365862d014209ec1fa869303060fe431e83e50c820fa41eb865704aa180419f8043172230ac63d825718f20cb40978461190210dc41d404387d20f9412a81f907be17f40808325045a2e2c6178857186630144588113060a010c47c45fd846a19b45d0422d87ca0f7c1f483d7064a08b45c38c0b116210fc21b85fc845b08b40198b92845b0f941f4825507ea08b40ad88dd022707d40fb822914fe24ac49e87f31062044a336c235193a32f40bc88d88c0308d408386008caf07e40f9815d0cae2e2c334c02517ad195e0fc81f302ba10fe01680271709095e32b8b908307000c0fc81f303ee017402d81831856095c0ae802d17bd095e1f283e904ad028605085b30c5902861fc86410c6e1b2c316807707ea0f7c1f486b7014108b621f822d2281195e0128bde8c872e843878b948c5b0fe43208637160212e230ecc430e163142116c231045a31e2300cc43004e2e822ffc7bd004a00b45c545fd825e304a0c1c1f903ee060a2fdc35d04bb0b8412e45f98472088a2f8c63308cd17a632886828783173c11283c101a9176618b865d0e51175e24790408ba30cec2e7c22305b608922e6c78109f61dfa2cac35706f516462c885950a6516c617380fa8b4b162c2f480d68b0f01ac006457d8cb208522b9c2db00b515c632f82148ac30b7413a455d873609c22a0c069052609c2124c28b04920852103c317040d0e5e22781a886170e5c18544fb8a9e14d223dc35108f50f2e1a683ca893b) (q (ReplayFast.packedGroup 6 0x1c3476b461d8622186619982fc8c030fdc2ffcecf0bf71c2c76b45f982060dd42184055858201bc13a8055019916a603280e50911169602a85b10a3a1062172c2e503fd0a3e226828e8b3f1c2c6dd45858e16370a065c0cb0b0a03322c5c3f70d9d15ee0038001050f196c14345718e163dea2b0c3bd016d154e081803a8a8f163428a857504fa17b405c41d38042074a29dc82d0fea2e62296c0010c0e182c06842558e921914105868305d2095228bc517160514a619182d106ca17ec39444178e721cdc1dc84168a2f173c11288390759144e24b8283122a100a0c3c529030e04f225fc515097d143e22480b88a0742e4105851702ad13ce39c871905f913c626e8484851f19442158429051e19440fc40c78c2a031c1d142578cb6154420a82572171138e2f380b889770c6417e44b98c0a170a258c59f09a91266083803a86630cc42fc405180e20142239c00308df15dc05a446d885a252430385df0fa602e21c8c42d0e76184c1dc86e10f1907061c8818703810276346809c83d30e340f444438c0e143405c41f98c1a07e221fc651002a0b5c40d881d1026162c2f3860d051e02e221bc65f026510c617f84310601061629a85330b6a15bc05c401f8cb61cac1f8801f01fe0bfc0a08393030a0702219c4e3024d10c61a680e1088a1b240224365803a0d92209c6490c8e09dc13a82190c760b6c1d64411891e2a720a3c429085614340a340af8b3a02ba05ac0b50a6d103616a81f50a0d101e08182ff123201121ffc34f016d0fae1c683b30fbd0fa62a683e58cb62af21efc41d11c210521ebc58d01710f3e1c980b6807700ec84243cb8aaa227a1e2c2e90cf218621e0c75101710ebe32287228737145405c40558a320152053c00f00ca11b41cd80a6875b0e341da80b687530ea409d438b8506124405fc6f1017d08060108221044614fc2b883bb04010e0e03980ac86e7151c05c41f3835e02dc1b981f2868f144c2d8431d87ba0f4413b82710d220b1a184c5970a1e02e217cc57908590bce1828f8a85971554299426f8202007c2a9826e857f10b44a4860701710ace305861105a90abe348878c85530dd4180429f86de0f1214ec28d055e09c2147c50d08b21062143c55104df09bc299420786020bf41e3838d016d00ee01d820684df00ec209420180760e2a0fec03b056507e601d840683ef00ec2d241f580760c220f9c03b0a7507c601d843083d300ec1e541e180760afa0ecc03b0781075e01d828e818700ec06141d380760c72056c03b0159047e01d811e83a300ec1ff41cb80760be20e1c03b0705064e01d83ce830700ec143416180760a7a0abc03b129d033e01d80ce809b00ec026415580760a720a9c03b125d053601d8502828f00ec0fe4145807607c209dc03b088504c601d86c4825f00ec0f4412780761af2088c03b0395043601d81d8812700ec04940458076011206bc03b0261035601d8126817300ec06b40b78076035205ac03b085a181c4a48533075a0bca050c4e503ad01e603882ca80ab026c1714043801e458a01ec0f70866158201dc0b50222070c05a803d020a0d1c2ce80350076010c01e81f903e607dc0a98157029a24d402a83af0551015601e802d016a010c1f881f903e610445f680150cee23d403680c90d36055201dc0b502d600ec02a890500f1015601d804303f207dc02a403b807a00ec09781f7008607e41d785fe80f7113420a403b816a01b427880b5007604141f58042807702d431783e503f207cc0fa83df0c6e0fa41eb81f70b7a00ec086893111ca028403681830192000c13090b1129601ec5e9870b16c50286086862f0c7a02842bd86370b7a05840fc81f711ca07cc49d8043075e00f431783e50c820fa40e981d1017202dc4b78951084a13dc4b186c70dbe1b944ba89770f1623144498811100a19844a181e104bd04360fb804303f218bc31e80a10af60ebc31b85bd016a043408181830bfd04360fb804303f218bc31e80a10af60ebc05a803d00e604ec0a2815b0c85028631786370b7a02d401e83e503e607d41ef83d703ee25cc52f89f5028e2b940c9833f00e604ec050814502b6043456c8643081a2caa0c9c1110169064600a82a480ab0ebc02a40b58402010c1f8843f086e0644325826d04de02d40c944378402010c21b843f0c5e18dc2d985c2887f196c02142578006095a1f5c57708810cb6001852d083904ee021813b01fa02820f0c0430cbe0fc4840417781fa437a097c02d17d9015609785fe808705dc021868b18320cb2021c177065a04bc02a81e10c8218dc261806b008617fa196c17700aa078401e86410c6e0cb4261806b00860faa196c11302ef05dc154c03d03f207cc01980270bfe05745c941778c6e190402a84bb03c201a4021414f8aaa0c643954145982e1c3c60740c187ee41ba02ac03d0c5e07e40f981f50c6e07840a280c102d601542e1803b029e02ac034804304c2032421f414f807a07e40f9802d175e05740198bc0818305140f080c1007a04445dc806902ed051602a814f018207840a281f903e6057431786370b860aa401e80330c590aa60fc81f302ba041c29b85770cf9051601e8145091e0aa20c9c32d02c330043858bf2828b00f4154862f0c6e170c01e81f303ee05841968bdb0b5e29340a2896682c3064c01e414f8222030202ac0c10222) (ReplayFast.packedGroup 6 0x321e0c06909910c86123832084af0f04792870b04ad005e00b800c84af3c8c12b8f2505aa1c3478e42d385a60b6212bc2571e3d007e1f880ff0112007a288c70b1ea5133e32d81f8893b18c431485c30905113631985c2887f10fc226822c878312741e044b3806a3cfa24ec70b00663ad2236c70d1e4d10160348259093a129c05b43c39ea21c3479843c187820f0c0a3846f00663ad4386834287a708ac33843c385aa0f0a1d0c01707410f0e0198eae878300cc01b8eaa816b15dc05a41ab891a06ac29c86af220e1dac18183cc84af00d4752407d8aa2095c03e84150c0a133a1dcc48f0b890b7e1fb864c84bf0fdc60e41479e9a1c3479640df828e037a120c46d0e163d12112c33b07e2081c11185d103f2192c12f883906ba0ee417d41578e92194453582df080a04e42bc8241044a055c1cc42df950629ac306844d0cb60884485868305be13fc36f85110782055c259841484ab081c32542258bca02dc1e1822480b30c8c16881a900b203f203fc00300fe10aa116c3f10e92102c12a85e907a60d3c3078737045a1e321dcc60f077103f6010855b01fa22aa374c04504f10276026837101391b9e009803a8933197409943ef802612620d6c42900fa06b41f7860901ad11b6756846d006a3cea0dac399064a06d204bc01507ee025a372c015050d15b62a7845d01710ee639b83b9055d110e2bb8429035a15b4221842c8dc71f34298446d88da3cac3868f44816b014c05a446d9e820b562bb810f08da0b5235bc5e30b85072e32e81ca86530fcc029800c83ff08845d381fe860f1adc19440978af60c1a02ec09700b9138e28684e2847f03bc11f805a8dbb182439d43d78c0a0f5a36dc70d1f591b6619287288daf15240c246d580563562369c02f1c5d1b3e0198ee683eb14d40fa85368d9b08d402981791fc50b1614a82c48d97357c6c2822b1aad06160c285b90a69023e1c9808e89d3137427445938b26163408743e98b6a0fa220cc003011610622f3c68f090a121c26d83be86e7179c1b945d3820e10c2214c5510a610ba617483c5157610a209dc13b08610d8e05c8363030904ee2e9836d06e204ec0a246c9a0aa241a1cdc01b0cb6154456f854d073642e22a6c54d124507f605b81fd0dfe1baa363c41d029a42e2362c003011642e225fc3e5097e095a2cac1710b2a0592278c07109e11b0e3d885e100a10f3e42483ce8d7f1c2c79c45538aa61422254c301071a0bf21dfc5b9077d127e254849f017111e61dd83b307aa0f4423c8270846f08dc11c80b683af08dc11c865d03ae0c7c05b46bd87e60ab461e41ab836a06ac13e462586320bfa15ec371016d011615882bd008a0eb416242b38566189207ac04b01e903a605b815300de03a4244409d86da01bc04e80b68d7701dc20646b789d61aaa0bbc01102ed1ace04586470d0d071e32a81c71b8e195401a8da28a2f022c23741c78116145c23781c68a2f19543878dbf040e145a357d033091a245200fc319003d0f6619d83d882ef191c0bb46ab8c8a01bc16082750d5e1baa2c3c00f0b0d06f6045864500e6129c203418b831606f2352c1070a661a941bd46a98caa041c18c8169079615541bd82ff0c821a963988726879f20cc5b743b5876a0f3a350c29700d20c7204dc09b1635034603680d0829325540a445d3869e0d541bd45cf87aa174a2c3c3f50b0d081e19d85cf0116081c41c82fc89d313a405c44838a9215bc298412f8cf6022c001800708520be409780b910ba120a2b6c44b0ada10aa0b1c35b02c5022e32d808a8d3700b476d4699804e37c22e9c2e709110d262e980330691174e2e98def0052346a2e9c02f005a174a33dc44b0dd10d6e1ad878e8b5b16b47f385af1fad16b62d585ad1fbd174e0128d3a869300b40138d1c838b0d243ce8428811707142e9808b0cf61a6401684aa8d331c340e285d3011619f60168ef08cf7022c33181c5005a174a0e2c2ad011619ec33e81c5020e04fa33dc699011619f433d469981161a5e385867f80663bc21bcc03306f119f6386808b1de200cc1568fa08ba7022c33e85d3038919f604581070afd0716045867d038a388233ec08b055a3e2c0198ed88cf700cc25546799f8e19de3858fc88cdb0adc05b43b7876e0322067c5e5019d04fe7ce870b1f4103f609f813d01fa1f821dfc5b5017101063a483ef0e720efc02046698bc20a8c2e144618e92193c0ff86830a3611820fcc015127e113c03fc07f03f210a203fc07f151908b6322822c80ab1a4402a40bd8c9e02f2209c0090825007e2ad801e830f04040c343e58aa20f9221bc015086d0a76034829c8553040c15440a180e2028232bc3f521450c3e07f830e8493004c124449586da1252099c013026506d632781b48c8713bc214464187261e02221c5e108850966348825887331d243278723073206d2307c7390c1e1cda1f3c3e70441181e08f800c8a07004c1d2428180060a3a105c4190a06082c3a4862b050217a216ec0070159065e16e8197058d136612f81a7069e089223bc5e10c0e11dc2de810509b118f62c6851d017118ee01b8d688a2f368c0198db287830f043834385870a0cec28b440780e60dd439f840704ed179619e8335016d0d2e1888315016d0b2e00783a0830f0c6417f82cb0aaa05a409e834b030e17945d946378bfe041c317cec70c5b))))) (q (q (q (ReplayFast.packedGroup 6 0x165c1f98c3d08de041c003847316d20b64221878302660ad408e816d0c5e1c3417a867e856b0f6419483c2823b02d4471857709ea145c0f7874d055e10ac3c383090a9e14c42f1872b063e054c181859d05b2165c2218783026611bc080847316d20c4c1f9864b020e001c2628475107e21143d9880b023a00cc19a411d8e1a0474138803304f636d47d082f11d090abe05a857708561e1c47184f50a2e07bc18483f30c9611bc0838101000e1d342a785310bc61cac192894707a20e3415782710e760ae419f411d86c204741c8416186620cdc0b0420d910210620acc2b509460882062c2470a5608340ac80c4866b02d40378ec71f160cd419ec0271ab10cd61f980130652181c7ca432181d6032a189c01300de0a4c07284b085e3123c81b42d58c9e0c8212ec48f20921082062c0c500c5079e18b836682cf0d6c0b340b5888602d206dc07705dd01d62dd8075081902d616a80b503ce11bc045825d1c42014c06d8e2a84bb148c045802d0956014c06d8ee283cf079c05a846f0e1a022c778805301b63c520f3c0b5005a11bc386808b1c66014c72680db8d161eb205ac46f016a148c0f382f101b5079e05a802d1c4a1c3472041d983ce11941e881d8842f085c12e821885eb014c1b541b38cba420205ac2d5016a06cc231416d9db205b477141b3836602d4386823f806638020d9c02f016905c62aa81b282c306bc05b831306da2bba0a8c69107cd02d616a80b4825b387c0168ed6816b04b417a846b0aee11bc471851708560414262842f02a2029c22183c502c21f0c386883f1c4220a405a840109ee38aa0b0c577085611ac471894907e6145c32584690e6a165c39d833508861e0c237810102e20cf421784c51c66104405a8d951c9a08fc0b0858b0f5217943bd8be715390f16235844302a20f1428e85b7805a3b9a28ec46b08de041405385170aee10ac21788e3098a148c3e1883f005a20a425580b508023b8c27bc5390b160a8437143c588861c3433e857708d6238c4a483f30a2e192c234873508561cec19a833d08de041421784c5016a2a74247848b09ee162c15083c50dc61c4c3608161005a369227bc02d1e2911a630986e109ed054623781050aee252421585170266110c24e8468825b0544016862d025913ce00c803a83ab123c0ea41fd8d2207f2169c6a905a501fe045807e80fb196c03e44a385b6173a0fbc62703ed10fe3468386880b022c20243738d1a0dca0abc157087d03f607e82d081eb147407a4365811613ca162c68d0589016602c8364847f003c11f413b820e04ea1f4c4a307d114a634a81c68a371a4c35d4413800a104a0a7c6a9029d0cb6045832c894f022c25344bb81fe12ea27dc0ff0c4910f6329843c880f1974294404b8d22012a0a8c1511c310bd623788e305ea0b621f3c2a9080e0eec39f43c5878a0f9a0fbc5e303ee141a277c02d1d6d0b8e08285b709f504b670c802d1d8d025604a8d1f005a34f204ac0250d31012e1f9812d09de190c03782c112aa033413a851b0096025417144df89be2a32383c10108fd1c160148d828dff36dc4878d688dfb30747f146f9811607e237bcdbd121e35ba37acedb020e3bd2379cfdb00a63f12376c03700663b6a374c0370ca11b7e01486d18066351235fcfcd059636ea357c0331dd51a7e37e82a68d0b0d2c05b835305f9116e0148d7685cb00cc77c425384a60b92105c64f08b60054105419b9032066a341c3f120c91a060168ef48ce30fdc205465180663bca307c0ef09a913261f984c88c1b123c29e90408bd300cc6f645d180663b02231c02f006637c202ac4eb00aa118a2dfc0331d7915e611589068a870fd42054197832e09d229dc22b09ff125c05f414982921bb2266c02f1c4d02fe14180be897300bc71a44b380663bd2236c02f0a8511760148d2288330a0c35643ed80de0b0434243d988da3ce2169c107029e05a431282d30c810dce037809d0dd22bba169c14f02d20f2c3bc84b884af00dc0158d4a83730a245868093057201bc2e784890bea012402b80e501d60df420c8b410d89048e58682ad057201bc0fc85cf0be9029e053812305da0fb401a86f48247029c09181b90e1612ca091c0a704ae048c16980351e510b4e0538257070a00d479e41239d4e0e1475740a7814e095c169870f02450b4e1128f350e16110c79642a38cb609ba112c22505020782091c443024509061518372814f029c35f80a7046a090412b401780ca005a120c1e10b7d024e34682b900de22cc60d858108f2024a0a3c2b51561038e123852b08ae204c32784ff0d01029e12b80a701c63cf40a384d70062381a071c0a71e6e095c0718f470482051c1f983d909ae081c7a58e07187a3d347a486f10999038e0a3833b07923abc0138d4e814f095c0538f39070a11b2061c53b09f9029e169845d04ae183412086f508de02d42bb847311c6022c08083c308562524262858b085e1044166859701c611a4061870d1d6a36a4016874d047e029c70540c39d4e369c016874d047e380c053c2890f0e039405b80c3014d11761c2825683ff11740ff42d38af2041c16985e9020e1742169c3f70dea02d416983c28af3095c2378579070a18362e885e98e1a00d475a45d1806a3a9a2bcc3850de9133624684cd03be2204445869f0eae1b421c4c15d057201bc58682e70712) (ReplayFast.packedGroup 6 0x44402f816f00f6056c6b880271dc9056e03d82b901aa0124088816f0e1e02f4807407b81aa01241f9807b071201bc15c82210222017c26c82e104e206340b782890f0e1e340b186bd05d20cdc1ad8edf1fc23f9c7448fe31ada1bc40ad897d0ec625d21adc33701aa012415c811100be0d6a19bc0d500920ae408880c7039f1c3c22a407b81aa012403790b30f0e0ae4088805f055a091416a83b10b7a008c2f085df00f5035606a806f057222cc586861f066e128c05b836d05fe0e54138404981f60df41b58b0d00de0ae41448489009215a429340fb82de0dac0e7836b06fa00142d082d706ee0e1c07d868d161a089c3868fcd1fae3f847f1802b071635b41e08dba86ef0df4002900320220e1c07d868d161a406c80e822700560e2c6c583c11ba10dae30d82f481f72c3403782b902de09140a3824705aa0ec429680fb0b790d9e387835b8e160d166b980271dcd0d063878fde866b00d4783405b81ca003c02d4329805600d46a443138e1a40220e7c1cf1fc90c263868ff085f3149c17ac70f0d4d07fe01a81de83d7091c0ff884a81f718cc1a080fb0199077e2ee8ede822b045405a812105ea04541c281de822b045417c811503be135c0f5425587e6095217cc5d11eb9045617c81150e1600cc7b142f98b42077c0f08235044a15c217ac5bf1eb1094631581e283bf048412880b503bd0bc62d784210c46222216cc1f9011606420c0c0bd1f0101fe00d828f11ce01cc15c85f503de01fc14e828d181a0602157c65b124609f41cc877e83df42cc04590b91226248c3c3850e83bf3dfc3868f668243107c09081de80e3146c2dc85b500e207bc1b940d585720aa41678451066e03545864121855e048214cc4a109e1048613f86890532135c09042d78d260e1a153c73f12be24e2070c95f054e03841ea837685ab01bc15c824506de15740cc42c780e6419215ac69300ee0f441ee82c70b010abe1c285890d11094633a870f04a10a7e2ba80b8853300c42a2427f8e1a1c3c7c4422f8e92105a090c037024108361ba87fa83df19542a483110eaa1ca2035c68f00d60d140fa86d7077d07b61df854b030907962dd81052115077e0bd85bf006e05ea038c68b00e213a424f848483870ccc188837a82f704847ac40678036019c25a817a818f1c3c05ec70d08d60bb406380bd004e02d4787417786de09c207bcd5f01c7009c76740bd816a362a02fc05f016a038c054c7691fad017e05480c501521be405e80e3014e02a400a805f016a0fcc006806d099a1c2c36940a980be038c05e80f706f208d405440f781ee004c02f80e3017a0fcc0068177038601b4009802f0aa5070e07180bd087105de1f98013001a02d4796806d099903de07180f702ee02f407180f70152017a086c70b1fd103de071805f017a029c07b870b0d9d03de05a8fc7016a0fcc02180f701e23f8207bc0b51ed636ec24783f3045617143f989070df9017e267805f01ee038c24c81c880bf03dc02f8235021905de11a8676821b038c33b405f817a029c07b80e3021a0fcc02181c90096017c586843f044e1c2c7f68dc31fd23fac1c58f70821b03dc071829881ef038c05e80b51e5a3e447e380f7026601cc35940f781c602f405a8f2d07e603dc6dd80430d9a043435e8e26821b02f405a80e307e63cb407b8dbb008600b41a140f7891e02d40718f6b017a3cb41c18fe50b8a22040bb810d1fc210647f140f187e63174327908101e1038e38780c701c5017600a844f072e155c02e851901ee0f8c1738b5504fd031e267870f018e02d438680331e1d068e0178e0883431c343878ff6818f031c07cc70f016a13e2063c70f018e04cc05a870d1f1202d40f78179017a04cc053870d07e6010c0d1848f0b8a1fcc0d0806d05de02d458680f91d35068605a81e51e1d05de16b83c90e620b52086c073045e1a340e1810c818f1c3c04580bd016a0fcc06382cb03be01b40bb800d00260ab47ce8db11cfe3d7424783050b8a1fcc10282830341077e04583f31266029a063c65d014e02d4119808b0c8a01cc08681c3053e0e8c06382f8817b07b405e876903bd07b638781df817a02d47eb80e3816a1152062c65f03f102f6267816d01c602f4321842f018a19dc11a82cb0b5609742c240c582da02f4321842f01c605ac05a8fc7018a16b412e40c5816a0e746dd40bd82da07b405e80b507e624cc0ef86cc817b07b4071816d017a08d403782ef059616ac3858dc30c1a3a3a05ec3f3018a115c409864d0179031605a80e31fca07b47b5816d07e6107c7f0820d1f2208ac60e8fe30d9a0312106c0b5083e1af45868fe30d9a089c062c38b0d7d017e22b824700be03120f6c0e3016a19e2071c70f01c5077e08f893281c7317407141a3816a3742062c2d708ae204c06283c881c705b407180b507e6068c0bc89328347038c24c80b50d5e3e72071c16d0096038c0b680b503de05e416580f1016a1c3480e866b034607b424680b51eba3ee46d881df0419038e0b6816b016a0fcc07187870512078c0f78179071107be05a867282db07bc0b682998e1616dc717416d816a05b20f7c70f016a142c38680b5005a3c3a0d8c70f0ced05b6713802d1dbd04765ac81b0816b02d41f9857708de145c14c8107023a110c61e86f30e1a40540298ff4823b0abc05a85770856238c27a851703de)) (q (ReplayFast.packedGroup 6 0x1c8a04cc70f0cd5024608f83f50f8a04f40488098827b083c048824b06b60244009811f016a0684164802f054a04f202ec81d15260b6402e424b8cba02440fc835a823f047c048824b00be02d438786de823f092c048805f005202441bb406580ca047a127c6031dbd08be0f4822e849b0a1c56f85510a9a0414257836b2171092e1be820e849316e4128421780260bd2107c0910dd907be032862082ab00640aa411f83de15641744091862e0244125820f052a047c34684b712b60bfc12782bc841f0c5c048820f000610f2107c24b062e197484282ff06e20db405b83530ea6023c2ec4091862e0b3c10d80dd0122083c11a803b05fe00041b8836d0c3a02dc14584b705b60b9c1a4420f87121b7c06ec3170cba004c124824d04320a4410780b681230c5c06e83890436024422d821b062e037418680918cba008444c853f042e0d74048433986ea040c037849512320ce21d1c3750d390ce619c815308a10d26244834885530dd415489190ac106661ba810300e6066219cc28b04d20ce405b43a18e1600dc1bc439d806e00bc71c42d7806e0b5a1ccc70b072d0c3638580291af1076e0ed80c8849b0c341264397805200cc6a4433986720c021c9c5eb0c7e10721c8c317059d092e145824b096d06ce1fb81b283cf079c178425d8b5e09721c4c3ef006e00cc01480b51a8102661ad837d00be02d4386870f01310e0e01785d486fb00dc386837980663bf21bbc63b016a07fa1b5c46706cf18a42c685c308510d7e010828686b700dc014834703fe02d46b4434782961c3405a8d808647167c6e14041808214da040c65d010204041af85cd064507b608081ec86471554191872a868b0fdc3254341816a0fdc8408fd2866f1c0c2078520866b00bc0148d28865700dc25c40af815e108217ac2950afa104c30341c7891a123c0e34215805e349a0aac155042901662ad8059080d0b5e0148d80803f0a8c00f42a7806e11b20e7c693054d02a60e780a8803f007c16b803303bd0b5e00f82d7006e0bd216bc01f0e1e0e5c16b432980de42ca174c7870cf6137c05c42d7805207fa0f7c01b03dd04761fc811c85ab012436541a1834219e2033c63300cd034601a80d083ef18cc0fb40938126051a07ec32301f90b2605a86cc858f01247ae4017802e051a0bcc0b502f101260248146832f01a40cb42bb8e1635f2137c26f028e17a470642af89c602aa137c147005e13ba131c65b07f909561fb908684a3139c3e042458aa20aba103cec1016a3af20c0c62b0985051e0ac8385030209146fc8035048a06040a381591c6a0fcc10381e100a630f47224245806206043408181028e0564016825503c2014c3468f0a844b1c2c7fd4181828e08d40f08158828f051c0c080310ad506060a38031006a0caa0a3c147030238d43858e388303051c0c0857e828f0894340870b028d08960ac82ed03c208940168663095506061128159830209140c085c902b109162d3815882ff0fc40bf422187ea0cba0ffc4231ad907d63a48723073217320a5c70f029507b60f681f483d7193c32b41e38c8a09ba0dcc3f7059106c60158d1a830300c40acc16d026a05b40ac85d482ff041416341638ade11820adc6930a8505660b6870d028f00b477e413d9c5e1c2c71341399ada08d46b341358d36388a091c4970506134431a86ac824317cc1e74111804a350206dc0db00bd034601680271a4100e605a8118802f012400b8105022203441448523057200d401c85ca822305bc09040398b52176a00bc16f01a204e40888121026a034402483f700de00e400b847f027900e6091848d007201241fb890f01a2176a01cc04907ee2a6415c80d11b82008c06180390a561bda091c0d10cc9048608880d1026a04840688122827304840688903022204e40378683027b00ac68b4139824604d601a843f1dc5048e01a84911dca2e64586883f044e1b22088c0d1006a0b5c76e40d182de1c3402483f701a2041409a8139057200d41448f07022216a40914139809203440828135000e0a2415c88b3161a06e4295824501f60a5c138839307d60f3209ac0d1025f022c2d940d182de1c3402483f701aa243c06882d7066a00d4091cda51e2e3bc424780c31e2630740f541118056352206ac70d065103463728048818f1c347fd4089804e35a203fcd69004e3b6a024c4d70572031c02480d10d7a0444366807f02d6022406a8fc681130a04091407f818e034415c8111027a017c110822700921af4366816f014e02247e38fe51fae3f8c140807f1fc20e2c2924089818e034415c81110e1a022206ac0bd02f23fca068c0c703fe149a063c4d700920344385804901aa04bc04581f9044a0d040638344825f137c272812e81ab135c1b540d1846a06c2044d011017a3f9a024c0d1009201bc06a808911662c3423f847901f701bc15c8489068e16c4128826281a30784024813902de0ae406a813501f61af41108111044e04f406881471fae36ec7f28fe107163f8a0a3c0bd08a904f60c08f6a82730124036836b05de0d9a068c78700da0bbc1d082b901a21cb416a824508a616f40c6817f02ce177c138839502790356324838681a301b406880c9068e088203dc289028e04e41cc80b680930354024807b0572044402f806f02b217d435e816f0f0e0a2415d81e304c501ee06a80490572) (ReplayFast.packedGroup 6 0x3be32d8551016a0f9422683de81af01f406b86b707c9035e0a685ed097d013e12f8087093a01f432d8551012e0a8c05a844108522b04001847710ba077c06b824d0ace182404d804f0efe1904350404f86b21cac39d804f067e0eec0f483d10a820c9204bc087023e03bc2a88507021e181404b80b500fa170c24e85f081df0e14083835f012e196c116874903ed032e13080cb0dca0d7c05a8385002e1402065c26103de15ec32d8551016a0fc400181070d8a2b7c06581d3002e03bc7bf41d38a2a074c1178466819715443628105019618c41b340cb8aa20fa412a80cb00061b1456f851508fa14c42c6829e819709540f283e904c215ec32d8551211614cc1af847d0b7212040a380cb082909860f7823f816a08ee1128fac8137051c55f823b1402026a0d2c0b50349085e73d83051f19032e31e80ca83df00dc05a837883bf0414334832c83ab0054263852e818b05ac01a8027047e3e946af8013018a0424152805e818b009c6af80351f4a03147ce86e7000e014c10b8fb6837f123c81b8b8903a9043613d828307461a347db40998cd60264086411b8a7a046a0b8c0b702570a340df400980120f02092c02501cd0396072808f1f5d03be840805681cb1c2c7d940a582e20502047c0b50d623e8a02dc009121d01360928fae808b00d47d2400f80ae05ea004c00907ee098400783f305e9003e004803307ee185c0ef40098012099402d808f001e029407282890912002c3248045009a0bfa052c3f3054d003e132808f00160c0425482fd001219240078371016e03bc14684d5014a09d40958572811f0c44005861880b7016c1fb8261011d016e14b826500b60f541ee83e302a616a2092c48d1f6d016e005829d05fa04941a8834f00b504961d9800f024a02dc1c781ee853b0394004838d053a0eb41db80b6853b0d5c1aa805a852f002c17f830104ca0fdc1308601047e0d340728289052e16a2144c00905110a5e324804485130eec1de80c8811f039c1f9808e84f300c40734273866602da132c64907cd098632381330091091e6af82cb1b6109061f980910d0e357a11fc02d0066039a11ec23d04ca2cd2111c43300bd07c6198833b05fa088c17d800301160ea410c41e1857e07c43634187800607840c340e781ce38743858e1e845f1acc0994229801e01a4083836d06e20dd42e68685051a183a0fbc1070aa2110484584590e4607dc1eb41618452039c0a3810702c24212114c0b5054d08460dc8140823f196c08384410aa231241ba811e83db024424c80e683af1c34711409f847a06bc14a868d013e168c0f4821281cf02d407341b181a206c46fa404b80960dfa06fc0b501be01220a4c26109821f0435a814882ab006432e8a0103ae05520f1c3b503bb08e418d8212831f196414a83e109d904ee03b840d0b7204ec0c786390bce035c28c806303da16520c7c077081a00f40c783be839310341df810705b21d3c1998738831f04ec08385930b22018a07ac037005e38dc05a8e4680a301bc36184e500a217e424d85c1084e182c07a818e837f134c0268444836b01bc04e8279008a0bfa0c6c08b037d05fe1c3814682fb3ea41418dae82df015c08a416982de051a04dc09b07010576017823e82b308ac1148d8c82af02440ab4079858204dc275827300f104f60138d5c820300ac2fb40eb811e039e70d80351bdd024e08085550c9e07d2047c031005a3b2a03dc447090d015e0fd81c90092005c0ac82b9070e02d41568b0d01261a4c113805706823b6c7e88fcb011e36dc1c58fcf0a56022202bc159161a22cc1c3869303f60124156809305120ae403d81e3011e015c07d81050c3e012405a8551027a11042fa873107ba1b6202bc2ad00de0ae40bf80150912015c07588df048242e203dc159070e1a4c0fd8049012602d400b808f00f60574073874282bb07ec02480b5062501ee0fd804901262c34459838705120ae407d8b69004601242aa83cb02d201ec39885f5075e0f743c040e783f6012405a8b0d044e091c186870d200a0e2c6e4408f83f6056402482b9051208440dc861f012622cc03780e70bca17d414b81b504e2023c11783cc81cf2c3403782b901ce128c170829d02ba0334082818d03ba05f429a8483055d084610885a8861b07ec02480b5018d072607c82f5016a07247c842f581f2199c7c642e98e163592173c70b01b103e607c825685b70fdc38342d3806a3b22105c0351da104f62a8865b041607d4001813c84af1b6c3868225806a3b5a0fec2571e3d036606c8e1e82e707f4112865701160b6c0488657011610c41b6817305a508960fe8037044907f6374865701160b6c32b808b08620db404881730656092432b808b08620db403b84a70d22061430e81fc85b7187420242d98ade0d8a0c2c1850a920d8a0f6c657011610c41b68077094e1a4418781ed03fb136c0fe41738d220fb416084eb02e60c1a169c70b073905ce0b9869f0dd50af6017870b047d083e4ab890f054d0706291820e830f14242c14141897605040c383cb002211ea0b1c1630081053e6ea870b1b9d050627d831901fe053c2aa8169038205020b8c31902e20b4a143ce450e163932125c24b1ffd0946385900884971c2c803420f812200dc0198206827b196c2a88adf21722da428a849d08ce151c0d6411f96062bbc39883150b9a))) (q (q (ReplayFast.packedGroup 6 0x212441980ae802308ec008865b03f20262008cfbb00223e8400e8e850a7a00ec0fd82251f5a01140a1403b9ec600ec7dd401d813606247cc4011844a3eb405a8fbb00b23e84029853d1d0a004400e8f6308660282008c003054a0042050c09b00ad004606c80031f5a02d47dd80591f42014c29e8e8500220e9202cc059014201746b240a1824a000c2198fc100b236d415284e5014200845418fbf1ec63ef411880bf09161302035c00300d5027e001858680a73eb40298fad08663f0402c8db502263efc24b82830a26171c883876b0de20c0c1e68fbc80a7014c7b1404580b236d405a80e50bae0114051409b80063b5c30e84fb09760ecc1b68375025a009c0748d64807700ec04ccd65004e3b5a01dc0130075022e346818e81130a2c059405d8cb60172041c14b03fd019603980d080c3196404f40098006002201dc0030e1e00ec7cc405980063b5c096802700b63592029c00307e63b5c096802712663592022cf63091e175c201859d105a1ed40cc8c5d1f7e06742684017802e011405d800300de0e9c24a8317210a12dc17f82cf0766128c1ff404581760e9c1f988bf000609ac1348c070019005e13780e7004a005c07280030a060ba200bc01701ba0b9a00bc46b00be1c3c6ac400b800613ca003c0b5027d000e001870f000d000e00382350a4601140d0800b002e0114001828f05ea00dc0058003051e020a005c0450016001c2918098802f001c29181028017005c02280070a46014c0458065046a3d9400580cb0266009c09c405381fe01940058661008a014c7aa8059008a001c291810902d60182029c083000e148c02940658016001c291804503f6012407f8f8d008a001c291800b03f601240658017011607e419e400b806e001c291804505f2024408a8045000e148c11a81a1045604bc0038523008a022c005870b183a02a41fe8fed1fd605741c580650645020e00385230105001e00b8033000d019e0278d5a800f005c0338007006a02d4022809b1f1a3d9c05a8045002e022c0998088813702d417b809b01aa02d438681071b01026e05a86da800f026c0228007015a015a04dc0df00ce011400b80b50135037e03380b504ad019e033804501be03f47c880911ed5041e013801681fb019c06f80ff020e05e407e801701163e740fc843a81bf03fc02281111f9a037c62e82c8822303fc02282f902f2037a083cf7d01223e9207ec09101fa3dca081c0490006022c067c1af0166086418f806d835e033a033c0ff00ce012400b808b026612b2033c049002e022c0998053004e019a029c049008a01b4029810880cf01146b681791aed014e100823900a6019a07ec09101fa013c13f40fd81be03f402780b5061203fe01a801681fb037c05a8017008a013c01a8fc281bf07ec02480df1f3a07ec02480170116009c01a8d5f03f23e9206fc033002d020e02282f8807f067c01f808281ab022c099406d886e03f40d4859902cd019e10080b5008a042403383c706de08da033c04500be080405a810900da035411c82dd0116000c06f862700ce0a8421681d9032a06dc1c940df81aa037c224844b0116000c05c80ff032a040c14882930725040e0458003000e0864138830b056e055207fc6150c2210b206ac0df0892112c045800310ba0782036c239035e022c00180070572034411b81d100da0a4c2d240d1852205da029c131052207ca00bc01700a502ce14880ce816302c40d84053892601141274017809e011400b8053046a02cc0bc811880a7005c022805281673b7c05a8eda80a73b64774870f016a3baa00bc045011600dc31b80170266011406a85da808b011402983a1022d011604587af020e040c07f804700a607ec02280a70ac6014c11a80450cc6014c2d5808b0016192c346811101fe045c0fd804501a2000c14781f9038a069c38580b31e2a3c4c0ac888680a7044407f811703f601140688103020e0bb4045800b00060d0c787817502be1bd432586930d1a3bfc0238f0b0b5e014c255828f03f20bac0e281a70456221a0afc037022f011406881070bfd03fe08a8091008a03442fd804501a2041c1768ecf0122057a062cc5d1f49011609781170302034407f8107008a02440624045822200cc0c0804501a2041c7dc82c70206022c3d680a3008e1a347db80531f3a0a040fc8fb5038a069c2b28886808b03440198181020e011208bc181020e040c068811683031c2c01980d1046a3e8404580271aca07e401a8fac82231a440c640d1820e012418b81f0817b02d405e8f90816302c401880d102210536261807a812b02c40188025068e025209ec4c1094a17840c0410f8cba16ca082c0810e163e92077cecb020e016c09e40d7858e02d47ac40cb9f2208d47c5406d80da0b0c0ed409b806a3e3204bc5db1f19023e0188f8c809f196c0278105016a0fc4840835f022a1b9404b895700ad01f616f81f4809f021c2a8849d009e06b416f827d0aea091406b404f8aa2025c0658087093a01f432d83f1210202d412f804f0abe15d41cd80d70e461cc4077851508ce026c459808f022a015c38686ec811f025c065865b0aa202d4048808f03aa047a04dc0b50196021c03e849d009e15d4077851508ce10242a8865b04be0e6c06b872b06b2025c2bd82a30136043c192809103da00c408fc70d1f19043e1ca838d0639) (ReplayFast.packedGroup 6 0x2c2000c00d000e002c002823d00da005c0508213003a02d400080ad0026008400c8011035e012415c826d043e003c01380b905c61df406f839e804f03442ba86dc800b001400b864a804b001c00683db00d900760038001015a003400b81af0049002e00e800a804b01843468295011609d40f18276803b0004003800d035e0cc424a80b7056e0dc40e6820904e1002e00680130032001c036808907a2023404a8187001603ea00bc65d001900460068011001a01b4003401185220b42007c4bd01e6106c19b400d800e051c26b816902dd002e0d782ad057201940ee81d0800f00ec00585ef0076002c119800b000e01bc08180f6800f0124072800f001a02f400582c707e6001c791801100de028c76780271abe04c40628e7f0e0230747db4011801608ca003c0070016005c0088ece802f002c02480e5009a123c1068db080230dd4005804901ca00b407380990606171401387f302620434102400f801a07ec00b800b0092003c073806f01c604fa007c0251abe037402f400d801600ec7d2400b809e02d407580b5001a3e6c024806f001e0074005801105b6357401580ef00ad00ae07280b51f5212340be83fb01263e9a008c00b016a0034008800f0092039473d805701de36bc0be802b037e3c7a015c00d016a01240728fa91b5e044418182cf042d002e05a800d1f52004402480e5091a0fdc7ac80bb1aba03e47c6802b1cf6002c6d780fd0f7200c478f833907cd00c601f825c8057003405a8104803b02d4006801d05be3e9a00ec68d016a00347cd806f07ee148c02480e5005609dc3fd82c504f636bc06b848f003a0fec3d28d5d040a03fc1818aef042d00ae05a800d0022047c0e1809c801f01bc00680b507ee148c02480e50d2204dc1f6836104f606cc06b800f0096123c16f8fa707f6357407f8e7b00560f9c78f82f1002100ae05a800d001e012c29181b301ae0fb413d804901ca085c10287a50039003e1f68137071e02d40068fa901aa0124072848d0366148c06b827b0d2201bc07e87b90f4a0814181800f042e0b6c2aa8d5d0e560fec38d400f801a02d402480a507ce03bc73d8f1f206e36ba006c02b04f2003c1fb800d0176019a006c00f00ce0124072806f0206003c02d8f5707ee03fc73c80af001a0fb413d8137071e0b043489081065e1ae41338b59019a03242628471107e415401882f3040900c61f382b2801f003c00686910ce1003e01a84c5041600ac02480e50062039c037800d05820fb413d83f7086a010c00784fd105a21dc02c805b0536358c35186ef12a9016609b83ed071e0b0403786911a2a02ec05780cd04ce1aac325404381a60212007c3ed00920394247800f053614a42c540358062039c00683ed0092039401580351ac210d40218411001e0a6c68a4035806a00ac01880e7001a0124072805b1da2010c00781c70b15010e22f8470801b14bc008870d0019003e246811d00b6358a006c04f00b2003c169804f016a05ec00683e70d1a0b3c181804901ca00ac0218d63091a03f406187a51ac2080c1138124808700341f3868d059e0c541ba890d0092029403983f701ca00c401a804301ce047408c815301860aa4768825308a1003e05a800f00b3003403983f7026600341c886d4801b01ac00680b507ee00c40fe80bb01cd00361fb800d07ee01c402480e5005600c4073806f017601640598d2d00220da4178407187ee012407280310056039c0088081017601646ac81e71a5901ae05a817b0092029c00880570092029407280351caa00c407385af0202070c02d83731b321c04769400d806200ac073806f017600340108d5a80b300ac0658d148093016402480710a3616e434980750ba601dc035837106da01e407481c909ba0c8203cc0b501d501c602c8049016a01f400780710092025c02c801103d60c1c073870d016a023a038c049012e01ac03b80710a36174c03c84a70c8209640a1854906961a9203cc69300f204ea03ec12100d71a4c03e81cb00fa016402480710d26045403580c101ce0a6402b851b0ba60efc32083710a9202a42c7872706960c4409540c180b20694024406b80fa01ac024409780921a4c1a2407d80fa012405f804f00461a4c060407d809201f40a081550092016400880b50e1a025a0aac049029701dc16d414380ee09240c185e680fb06e40244003800601f209fc003048104e600181b48267000c34341318006091a097c003041d04b60018184824b000c0b141218006140a08cc003033501060018040822f000c19440db8006036a088c0030241043e001861c8213000c37f410780061322081c0030d0503fe001847e81fb000c1e740df8006062a021c00300850366001819081ab000c2e640d18006147a065c0031625031600182ee817f000c1d240bb800624ca02dc00300b502ce0018842815f000c54c40a9800614ca006c0030019026600182fe8093012402c869301323e9412d82328133012402c85ee80e3012402c80710bde0312038c0b5013201c4110805680e302d402c807101d5028600185490e52163c2994099813201640bd409b8ba60dc4139837a8133097c14a8099000601dc24a84b70c3a051204cc0490a0a01662d986930cba05fa024c0490075014e1048291039a02da024c523021e0122022c003086100ee3858011847e004200ec003091e)) (q (ReplayFast.packedGroup 5 0xcc000401783820002009c001006e02d400986510001004e0098211016a000400981730019004e05a8013018e3f2a009c0b50026003400b814b00fd005e006807707ee03fc00583468027004c00080b5005e075c1ce4013800202441f6813705820eac2758055071e052482680e08023001c000853d0e1616ac01785d7050a004400980171c72092c087868d0271005e08383968027374c62e8dc8802301a40378d94801b044c0008091001a1cb4137800d0e5a0044009800100520852009c693001a027c00c83e7016a017400880070026005c0a7870b1ff217f4810401781ea0002009c5111e95004600680b5003201dc34980010122086c00b80870026027c05f8051056a073c00886310c6600f400e80450cde1eb4087837102ca02dc011806300420aac705870b1c0d008e1708144804310bc21282cd06ca1cf419380210fee21bc1e981a2804300bc10e822b1c11007609e87c080270034396801d0002086c15a800d016a006403b8693008a0f9c1b88013021e02dc1468197024e13842cd84cb0326060c09480aa803b00040438091004602fa00bc087002e0004006872d003a027c0178001016a1c2c22e401d801a005c00380210e5a1a4c05a870b050e38c46c9866f033e048c7214017800e003405a80870e5a005c04f80211c66393472485fd1b29005e19a8000801b0064007801d002e09440069000802f001c00780190002024408a801d004a009c34983f5005600b40188017033e1c2c7f7840b02463ff200bc0450e16005c6e240318002036401482ba805b00040168ff101b20b5a016d003008a14f41218dc9002f043c00b402b80320074006c5d306da0dc4015800d0696026a015c51b0b7201dc349812c804f0b940004025804a007400c800f00ee1a4c013804506e20db43858f3d0a3616e4087812d001a02da013c5f90031009600c800f0bf23cfa00ec00f003a008471c401d8e16003c00c802102c238d200cc00f003200740128383000100960078019003a04d2010c02f000100760b68019801e000404881150d26096c000802902b60fd400080191fa235a47e78fd30212036411584ff1f850066000815b05f20d1c386804f00b6401480490071fe214ec6e4401786da0dc40b840138c66128403d400d8c72146c2da80ed0019004603b869300f60534286813d1289003e01b8000801b01dc15884e90199002e0148000800f000401b8033000a02d472c40059cca1c2c72e40018002005c00680cf000d000600580050001002e0128007001a06bc0294005804a001c00681af0df60c7c33640018016003400380130032005c109806d07a2000403280fb016a) (q (ReplayFast.packedGroup 4 0x440d38013001636246c28d8b1a320b542d7819f0716268c6c3868d0375004e00187048023055c0004009800200bc00180191bf100160058023000600a400080370026009c0048033002e024400282071b420ee43f980f118ba3c242bc801c800b00240088003000200dc009802f00661c2c0028e0100de0312008c003000200dc0198091021614f43858da5091e175c00880a7080616740cc82cf1066067418187c9023500a600080170066000c783870b1dfd005e0138001002e01dc062800c804f00041cc80030da20002012c0030dbe0002006c4330019008600580208047002c001802180020084041802300be005a011c00d01b6003e00780128043000400b80030446020a00ec00300323c2a00bc0370027004c00184b30001004e1d080008007000401b8003003200e2001c019016a000c76d80190002004c2358091016a00740538017014a396200bc0170032004c05a804f1dd2000477e83f7054e04bc08783731b3e3be414181be803b0fdc0de8151187a005c00c8001002602d41fb8efb1df23bdc115838b025e367a001c6710d22191400c80b51db60b7c00c8001002e004c23580b51df2013c052801d00063ba41138539091a06ac5fd82830606367c4ab82290131007602780b5024a193c0208003109615d42b7856c8033) (ReplayFast.packedGroup 2 0x600840018007000a000400c8eea8003001c00080050d2d001e007800700120e64000400980020fcc00a80af0579001e0078001003e00340488007014e06f40fc8024800f003c13180030012045c00d806f0206000400f8007012204540b580470436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32499 : (runProg 6 (evenMask 217) (s32499,get4 s32499 0) p32499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h75 h85 h115 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32499 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7778,(R u65 Z20 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5189,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6166 u125 125),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z7067 u75 75) u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨Z1113,Z5378,Z1113,Z1113⟩,⟨Z1911,Z6366,Z1911,Z1911⟩,⟨(R Z2677 u115 115),Z7221,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u65 Z441 65),Z4812,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5748,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2041 48),Z6640,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2887,(R Z7371 u75 75),Z2887,Z2887⟩⟩,⟨⟨Z650,Z5056,Z650,Z650⟩,⟨(R u32 Z1530 32),Z5954,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),(R Z6855 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3225,Z7539,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7845 u125 125),(R u65 Z71 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5236,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u3 Z1783 3),Z6220,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2466 48),Z7118,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨Z1138,Z5442,Z1138,Z1138⟩,⟨Z1954,Z6425,Z1954,Z1954⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7289 u125 125),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z489,Z4900,Z489,Z489⟩,⟨(R u122 Z1352 122),Z5788,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2079,Z6739,Z2079,Z2079⟩,⟨(R u122 Z2992 122),Z7415,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z677,Z5078,Z677,Z677⟩,⟨(R u32 Z1573 32),Z6002,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R Z6925 u75 75),Z2305,Z2305⟩,⟨Z3318,(R Z7596 u125 125),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3663,Z158,Z158⟩,⟨Z1022,Z5266,Z1022,Z1022⟩,⟨Z1837,(R Z6264 u75 75),Z1837,Z1837⟩,⟨(R u112 Z2485 112),(R Z7151 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z320,Z3882,Z320,Z320⟩,⟨(R u85 Z1190 85),Z5508,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,⟨Z2784,(R Z7313 u75 75),Z2784,Z2784⟩⟩,⟨⟨Z510,Z4943,Z510,Z510⟩,⟨(R u32 Z1419 32),Z5816,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2154,(R Z6770 u75 75),Z2154,Z2154⟩,⟨(R (R Z3074 u58 58) u59 59),Z7461,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z721,Z5127,Z721,Z721⟩,⟨(R u96 Z1606 96),Z6050,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2344 u125 125),Z6988,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3395,(R Z7629 u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3716,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1070 85),Z5303,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1866,Z6314,Z1866,Z1866⟩,⟨Z2628,(R Z7183 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z378,Z4732,Z378,Z378⟩,⟨(R u96 Z1238 96),Z5658,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6584,Z2014,Z2014⟩,⟨Z2827,(R Z7347 u75 75),Z2827,Z2827⟩⟩,⟨⟨Z591,Z5015,Z591,Z591⟩,⟨Z1466,Z5864,Z1466,Z1466⟩,⟨Z2191,Z6812,Z2191,Z2191⟩,⟨Z3115,Z7497,Z3115,Z3115⟩⟩,⟨⟨(R Z772 u75 75),Z5156,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1651 96),Z6118,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z7045,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3452,Z7712,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7793 u125 125),(R u65 Z30 65)⟩,⟨Z921,Z5203,Z921,Z921⟩,⟨Z1751,Z6176,Z1751,Z1751⟩,⟨(R u112 Z2430 112),Z7076,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1121,Z5388,Z1121,Z1121⟩,⟨Z1923,Z6384,Z1923,Z1923⟩,⟨(R u113 Z2708 113),Z7241,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z455 u75 75),Z4854,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R Z1330 u58 58),Z5752,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2048 48),(R Z6670 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2892,(R Z7377 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z656,Z5062,Z656,Z656⟩,⟨(R u32 Z1534 32),Z5964,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6865,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3235,(R Z7551 u125 125),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3632,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z992,Z5247,Z992,Z992⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6236 u75 75),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z7122,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨Z1148,Z5476,Z1148,Z1148⟩,⟨Z1958,Z6432,Z1958,Z1958⟩,⟨Z2764,(R Z7297 u75 75),Z2764,Z2764⟩⟩,⟨⟨Z496,Z4904,Z496,Z496⟩,⟨Z1363,Z5800,Z1363,Z1363⟩,⟨Z2110,(R Z6747 u125 125),Z2110,Z2110⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7435,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z689,Z5093,Z689,Z689⟩,⟨(R u32 Z1578 32),Z6012,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R Z6945 u125 125),Z2312,Z2312⟩,⟨Z3333,Z7600,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z179,Z3670,Z179,Z179⟩,⟨Z1027,Z5272,Z1027,Z1027⟩,⟨Z1845,(R Z6272 u75 75),Z1845,Z1845⟩,⟨(R u113 Z2516 113),(R Z7157 u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3886,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1203 32),Z5557,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1990,(R Z6532 u125 125),Z1990,Z1990⟩,⟨Z2795,(R Z7322 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z519,Z4957,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2165 122),(R (R Z6778 u75 75) u125 125),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7469,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z737,Z5139,Z737,Z737⟩,⟨(R u32 Z1632 32),Z6064,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z7008 u125 125),Z2348,Z2348⟩,⟨Z3420,(R Z7696 u125 125),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3756,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1077 85),Z5308,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1870,Z6324,Z1870,Z1870⟩,⟨Z2648,Z7195,Z2648,Z2648⟩⟩,⟨⟨Z385,Z4751,Z385,Z385⟩,⟨(R u96 Z1245 96),Z5720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R Z6600 u125 125),Z2018,Z2018⟩,⟨(R Z2835 u115 115),(R Z7353 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z617,Z5025,Z617,Z617⟩,⟨Z1485,Z5868,Z1485,Z1485⟩,⟨Z2204,Z6830,Z2204,Z2204⟩,⟨(R u57 Z3124 57),Z7514,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z777,Z5163,Z777,Z777⟩,⟨(R u96 Z1655 96),Z6130,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R Z7052 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,(R Z7722 u125 125),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3564,(R Z7802 u125 125),(R u65 Z63 65)⟩,⟨Z927,Z5217,Z927,Z927⟩,⟨Z1756,Z6192,Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z7086,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z283,Z3828,Z283,Z283⟩,⟨(R u85 Z1126 85),Z5410,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,Z6406,Z1934,Z1934⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7258,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z475,Z4865,Z475,Z475⟩,⟨(R u122 Z1337 122),Z5773,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R u112 Z2064 112),(R Z6698 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R u57 Z2916 57) u58 58) u59 59),(R Z7383 u75 75),(R (R (R u57 Z2916 57) u58 58) u59 59),(R (R (R u57 Z2916 57) u58 58) u59 59)⟩⟩,⟨⟨Z665,Z5066,Z665,Z665⟩,⟨(R u96 Z1548 96),Z5974,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6890,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7581,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3639,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1005,Z5258,Z1005,Z1005⟩,⟨Z1819,(R Z6244 u75 75),Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z7130,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u85 Z1177 85),Z5480,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1966,Z6494,Z1966,Z1966⟩,⟨Z2774,(R Z7301 u75 75),Z2774,Z2774⟩⟩,⟨⟨Z501,Z4916,Z501,Z501⟩,⟨Z1388,Z5808,Z1388,Z1388⟩,⟨(R Z2130 u121 121),Z6755,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u123 Z3035 123),Z7439,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z697,Z5101,Z697,Z697⟩,⟨(R u32 Z1582 32),Z6034,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,Z6964,Z2318,Z2318⟩,⟨Z3341,Z7606,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z183,Z3680,Z183,Z183⟩,⟨Z1031,Z5283,Z1031,Z1031⟩,⟨Z1850,(R (R Z6290 u75 75) u125 125),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z7173 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4172,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1216 32),Z5584,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z6548,Z1996,Z1996⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7326 u75 75),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u3 Z529 3),Z4974,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1445 96),Z5839,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2170 122),Z6789,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3092 122),(R Z7482 u125 125),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z741,Z5143,Z741,Z741⟩,⟨(R u96 Z1643 96),Z6084,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z7021 u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,Z7700,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5326,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6332,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7208,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z392,Z4767,Z392,Z392⟩,⟨(R (R Z1275 u9 9) u17 17),Z5727,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2024,Z6612,Z2024,Z2024⟩,⟨Z2841,(R (R Z7361 u75 75) u125 125),Z2841,Z2841⟩⟩,⟨⟨Z628,Z5038,Z628,Z628⟩,⟨(R u85 Z1503 85),Z5872,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u123 Z2223 123),Z6835,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3180 u58 58),(R Z7521 u125 125),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5174,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6140,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),(R Z7057 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3491,(R Z7740 u125 125),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3613,Z7819,(R u65 Z67 65)⟩,⟨(R Z934 u81 81),Z5224,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1761,Z6208,Z1761,Z1761⟩,⟨(R u48 Z2457 48),Z7096,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R u85 Z1130 85),Z5414,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1946,Z6416,Z1946,Z1946⟩,⟨Z2749,Z7274,Z2749,Z2749⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4875,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u122 Z1343 122),Z5784,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u112 Z2071 112),Z6724,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2987 122),Z7400,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z669,Z5070,Z669,Z669⟩,⟨(R u96 Z1558 96),Z5992,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),(R Z6919 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7587 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z1017,Z5262,Z1017,Z1017⟩,⟨Z1828,(R Z6256 u75 75),Z1828,Z1828⟩,⟨(R u112 Z2481 112),(R Z7144 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,⟨(R u85 Z1186 85),Z5501,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨Z2780,(R Z7309 u75 75),Z2780,Z2780⟩⟩,⟨⟨Z505,Z4927,Z505,Z505⟩,⟨(R u123 Z1399 123),Z5812,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2136,(R Z6764 u75 75),Z2136,Z2136⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7452 u125 125),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z715,Z5110,Z715,Z715⟩,⟨(R u96 Z1602 96),Z6042,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,Z6984,Z2332,Z2332⟩,⟨Z3380,Z7614,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z187,Z3703,Z187,Z187⟩,⟨Z1038,Z5291,Z1038,Z1038⟩,⟨Z1856,Z6300,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R Z7179 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z4620,Z366,Z366⟩,⟨(R u96 Z1229 96),Z5638,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,(R Z6568 u125 125),Z2004,Z2004⟩,⟨Z2816,(R Z7343 u75 75),Z2816,Z2816⟩⟩,⟨⟨Z565,Z4993,Z565,Z565⟩,⟨(R u96 Z1452 96),Z5852,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2179 122),Z6807,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3108,Z7492,Z3108,Z3108⟩⟩,⟨⟨Z749,Z5147,Z749,Z749⟩,⟨(R u96 Z1647 96),(R Z6108 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z7038,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,Z7706,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5368,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1900,Z6350,Z1900,Z1900⟩,⟨Z2673,Z7217,Z2673,Z2673⟩⟩,⟨⟨Z404,Z4786,Z404,Z404⟩,⟨Z1292,Z5743,Z1292,Z1292⟩,⟨Z2028,Z6630,Z2028,Z2028⟩,⟨Z2866,(R Z7365 u75 75),Z2866,Z2866⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5051,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5922,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2232 123),(R Z6847 u125 125),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u122 Z3201 122),Z7527,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5184,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R Z7061 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7765 u125 125),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R Z7781 u125 125),(R u65 Z21 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5191,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6168 u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z7071,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3817,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1114,Z5381,Z1114,Z1114⟩,⟨Z1919,Z6372,Z1919,Z1919⟩,⟨(R Z2678 u115 115),Z7223,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u65 Z449 65),Z4821,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z5749,Z1307,Z1307⟩,⟨(R u48 Z2044 48),(R Z6650 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2888,(R Z7372 u75 75),Z2888,Z2888⟩⟩,⟨⟨Z651,Z5058,Z651,Z651⟩,⟨(R u32 Z1531 32),Z5956,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6856,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3226,(R Z7545 u125 125),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z87,Z3618,Z87,Z87⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5237,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6230 u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z7119,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z1140,Z5459,Z1140,Z1140⟩,⟨Z1955,Z6426,Z1955,Z1955⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7293 u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z491,Z4901,Z491,Z491⟩,⟨(R u122 Z1353 122),Z5791,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7416,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z678,Z5083,Z678,Z678⟩,⟨(R u32 Z1574 32),Z6004,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,(R Z6927 u75 75),Z2306,Z2306⟩,⟨Z3320,Z7597,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3665,Z159,Z159⟩,⟨Z1023,Z5267,Z1023,Z1023⟩,⟨Z1839,(R Z6266 u75 75),Z1839,Z1839⟩,⟨(R u112 Z2487 112),Z7152,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨Z1191,Z5537,Z1191,Z1191⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,⟨Z2785,(R Z7314 u75 75),Z2785,Z2785⟩⟩,⟨⟨Z511,Z4947,Z511,Z511⟩,⟨(R u32 Z1425 32),Z5828,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u58 58),(R Z6771 u75 75),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7462,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z723,Z5128,Z723,Z723⟩,⟨(R u96 Z1607 96),Z6058,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2345 u125 125),(R Z6991 u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3397,Z7688,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3719,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1071 85),Z5304,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1867,Z6318,Z1867,Z1867⟩,⟨Z2645,(R Z7184 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z379,Z4741,Z379,Z379⟩,⟨(R u96 Z1241 96),Z5689,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,(R Z6597 u125 125),Z2015,Z2015⟩,⟨Z2828,(R Z7348 u75 75),Z2828,Z2828⟩⟩,⟨⟨(R Z612 u75 75),Z5016,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1476,Z5865,Z1476,Z1476⟩,⟨Z2193,Z6813,Z2193,Z2193⟩,⟨(R u57 Z3117 57),(R Z7500 u125 125),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z773 u75 75),Z5158,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1652 96),Z6120,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z7046,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3454,Z7713,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3559,Z7797,(R u65 Z32 65)⟩,⟨Z922,Z5204,Z922,Z922⟩,⟨Z1752,Z6182,Z1752,Z1752⟩,⟨(R u112 Z2431 112),(R Z7081 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z277,Z3824,Z277,Z277⟩,⟨(R u85 Z1122 85),Z5389,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z6388,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z7242,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4861,Z459,Z459⟩,⟨(R Z1333 u58 58),Z5759,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2050 48),(R Z6672 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7378 u75 75),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z657,Z5063,Z657,Z657⟩,⟨(R u32 Z1535 32),(R Z5966 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R Z6868 u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3236 u59 59),Z7578,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3633,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z993,Z5248,Z993,Z993⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6238 u75 75),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z7123,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨Z1167,Z5477,Z1167,Z1167⟩,⟨Z1959,Z6436,Z1959,Z1959⟩,⟨Z2769,(R Z7298 u75 75),Z2769,Z2769⟩⟩,⟨⟨Z497,Z4905,Z497,Z497⟩,⟨Z1372,Z5801,Z1372,Z1372⟩,⟨Z2113,(R Z6748 u75 75),Z2113,Z2113⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7436,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z693,Z5097,Z693,Z693⟩,⟨(R u32 Z1579 32),(R Z6026 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z6960,Z2313,Z2313⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z180,Z3672,Z180,Z180⟩,⟨Z1028,Z5275,Z1028,Z1028⟩,⟨Z1846,(R Z6274 u75 75),Z1846,Z1846⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7162 u125 125),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨(R Z348 u67 67),Z4032,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1209 32),Z5558,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,Z6536,Z1992,Z1992⟩,⟨Z2796,(R Z7323 u75 75),Z2796,Z2796⟩⟩,⟨⟨(R u3 Z520 3),Z4961,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1432 32),Z5834,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2166,Z6780,Z2166,Z2166⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7470,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z738,Z5140,Z738,Z738⟩,⟨(R u32 Z1633 32),Z6074,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R Z7015 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3432,Z7697,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1078 85),Z5309,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7201 u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z386,Z4757,Z386,Z386⟩,⟨(R u96 Z1247 96),Z5721,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z6602,Z2019,Z2019⟩,⟨(R Z2836 u115 115),(R Z7355 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z618,Z5027,Z618,Z618⟩,⟨(R Z1488 u21 21),Z5869,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2212 u59 59),Z6831,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3158,Z7515,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5164,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z6132,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),(R Z7053 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3467,(R Z7726 u125 125),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3566,(R Z7807 u125 125),(R u65 Z64 65)⟩,⟨(R Z931 u81 81),Z5218,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1757,Z6198,Z1757,Z1757⟩,⟨(R u112 Z2435 112),Z7088,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,⟨(R u85 Z1127 85),Z5411,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1936,Z6410,Z1936,Z1936⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7264 u125 125),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z478,Z4866,Z478,Z478⟩,⟨Z1338,Z5779,Z1338,Z1338⟩,⟨(R u112 Z2065 112),(R Z6700 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2984 122),(R (R Z7387 u75 75) u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z666,Z5067,Z666,Z666⟩,⟨(R u96 Z1549 96),Z5978,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6894,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7582,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3641,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1014,Z5259,Z1014,Z1014⟩,⟨Z1820,(R Z6250 u75 75),Z1820,Z1820⟩,⟨(R u112 Z2478 112),(R Z7136 u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3875,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u85 Z1178 85),Z5483,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1967,Z6496,Z1967,Z1967⟩,⟨Z2775,(R Z7302 u75 75),Z2775,Z2775⟩⟩,⟨⟨Z502,Z4920,Z502,Z502⟩,⟨(R u123 Z1390 123),Z5809,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R Z2133 u121 121),Z6756,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u123 Z3044 123),Z7440,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z702,Z5103,Z702,Z702⟩,⟨(R u96 Z1599 96),Z6036,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z6966,Z2319,Z2319⟩,⟨Z3372,(R Z7611 u125 125),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3684,Z184,Z184⟩,⟨Z1034,Z5284,Z1034,Z1034⟩,⟨Z1852,(R (R Z6292 u75 75) u125 125),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z7174 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z4212,Z353,Z353⟩,⟨(R u32 Z1218 32),Z5603,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,Z6552,Z1997,Z1997⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7327 u75 75),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u3 Z530 3),Z4981,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1446 96),Z5848,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2171,Z6795,Z2171,Z2171⟩,⟨(R u122 Z3093 122),(R Z7485 u125 125),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z742,Z5144,Z742,Z742⟩,⟨(R u96 Z1644 96),(R Z6098 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R Z7030 u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,Z7701,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3763,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5336,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6334,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2670,Z7211,Z2670,Z2670⟩⟩,⟨⟨Z400,Z4773,Z400,Z400⟩,⟨Z1281,Z5728,Z1281,Z1281⟩,⟨Z2025,Z6616,Z2025,Z2025⟩,⟨Z2843,(R Z7362 u75 75),Z2843,Z2843⟩⟩,⟨⟨Z634,Z5042,Z634,Z634⟩,⟨(R u85 Z1506 85),Z5874,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2226,(R Z6838 u125 125),Z2226,Z2226⟩,⟨(R Z3181 u58 58),Z7524,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5177,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R Z7058 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,Z7741,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7822 u125 125),(R u65 Z68 65)⟩,⟨Z936,Z5225,Z936,Z936⟩,⟨Z1762,Z6212,Z1762,Z1762⟩,⟨(R u48 Z2458 48),Z7098,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u85 Z1131 85),Z5415,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1948,Z6420,Z1948,Z1948⟩,⟨Z2750,(R Z7277 u125 125),Z2750,Z2750⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4878,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u122 Z1348 122),Z5785,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2073 112),(R Z6732 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2988 122),(R Z7410 u125 125),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z670,Z5071,Z670,Z670⟩,⟨(R u96 Z1559 96),Z5994,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),(R Z6921 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7588,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3658,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1018,Z5263,Z1018,Z1018⟩,⟨Z1830,(R Z6258 u75 75),Z1830,Z1830⟩,⟨(R u112 Z2482 112),Z7145,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3879,Z310,Z310⟩,⟨(R u85 Z1187 85),Z5502,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1972,Z6504,Z1972,Z1972⟩,⟨Z2781,(R Z7310 u75 75),Z2781,Z2781⟩⟩,⟨⟨Z507,Z4932,Z507,Z507⟩,⟨(R u123 Z1401 123),Z5813,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2141,(R Z6766 u75 75),Z2141,Z2141⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7453,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z718,Z5116,Z718,Z718⟩,⟨(R u96 Z1603 96),Z6044,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,Z6985,Z2339,Z2339⟩,⟨Z3392,(R Z7617 u125 125),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3708,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1039,Z5293,Z1039,Z1039⟩,⟨Z1860,Z6306,Z1860,Z1860⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7180 u75 75),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z372,Z4632,Z372,Z372⟩,⟨(R u96 Z1232 96),Z5648,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2006,Z6572,Z2006,Z2006⟩,⟨Z2821,(R Z7344 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z567,Z5002,Z567,Z567⟩,⟨(R u96 Z1456 96),Z5859,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2182 122),Z6808,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3109,Z7493,Z3109,Z3109⟩⟩,⟨⟨Z764,Z5148,Z764,Z764⟩,⟨(R u96 Z1648 96),Z6110,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z7039,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3447,Z7707,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z261,Z3810,Z261,Z261⟩,⟨Z1095,Z5371,Z1095,Z1095⟩,⟨Z1901,Z6358,Z1901,Z1901⟩,⟨Z2674,Z7218,Z2674,Z2674⟩⟩,⟨⟨Z405,Z4795,Z405,Z405⟩,⟨(R (R Z1302 u81 81) u121 121),Z5744,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2029,Z6632,Z2029,Z2029⟩,⟨Z2867,(R Z7366 u75 75),Z2867,Z2867⟩⟩,⟨⟨Z645,Z5052,Z645,Z645⟩,⟨(R u32 Z1521 32),Z5930,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2237 u75 75),Z6848,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u122 Z3202 122),(R Z7530 u125 125),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z883,Z5185,Z883,Z883⟩,⟨Z1723,Z6152,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R Z7062 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,(R Z7775 u125 125),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7786 u125 125),(R u65 Z23 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5192,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1749,(R Z6170 u75 75),Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z7074,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3818,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1116 u21 21),Z5386,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1920,Z6376,Z1920,Z1920⟩,⟨(R Z2679 u115 115),(R Z7226 u125 125),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z4828,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1315,Z5750,Z1315,Z1315⟩,⟨(R u48 Z2045 48),(R Z6652 u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2890,(R Z7373 u75 75),Z2890,Z2890⟩⟩,⟨⟨Z652,Z5059,Z652,Z652⟩,⟨(R u32 Z1532 32),Z5958,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6863,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3233 u59 59),Z7546,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3619,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5242,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1796,(R Z6232 u125 125),Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z7120,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨Z1141,Z5463,Z1141,Z1141⟩,⟨Z1956,Z6427,Z1956,Z1956⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7294 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z492,Z4902,Z492,Z492⟩,⟨Z1354,Z5794,Z1354,Z1354⟩,⟨(R u57 Z2095 57),Z6742,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7422 u125 125),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z679,Z5087,Z679,Z679⟩,⟨(R u32 Z1575 32),Z6006,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,(R (R Z6931 u75 75) u125 125),Z2310,Z2310⟩,⟨Z3328,Z7598,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3666,Z160,Z160⟩,⟨Z1024,Z5270,Z1024,Z1024⟩,⟨Z1843,(R Z6268 u75 75),Z1843,Z1843⟩,⟨(R u113 Z2507 113),Z7153,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3884,Z336,Z336⟩,⟨Z1193,Z5554,Z1193,Z1193⟩,⟨Z1977,Z6516,Z1977,Z1977⟩,⟨Z2786,(R (R Z7319 u75 75) u125 125),Z2786,Z2786⟩⟩,⟨⟨(R u3 Z517 3),Z4948,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1426 32),Z5830,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u58 58),(R Z6772 u75 75),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3077 u59 59),(R Z7467 u125 125),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z735,Z5133,Z735,Z735⟩,⟨(R u32 Z1628 32),Z6060,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2346 u125 125),Z7002,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3399,Z7689,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1072 85),Z5305,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1868,Z6320,Z1868,Z1868⟩,⟨Z2646,(R (R Z7187 u75 75) u125 125),Z2646,Z2646⟩⟩,⟨⟨Z380,Z4746,Z380,Z380⟩,⟨(R u96 Z1242 96),Z5693,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,(R Z6598 u125 125),Z2016,Z2016⟩,⟨Z2833,(R Z7349 u75 75),Z2833,Z2833⟩⟩,⟨⟨(R Z614 u75 75),Z5019,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1479,Z5866,Z1479,Z1479⟩,⟨Z2200,(R Z6817 u125 125),Z2200,Z2200⟩,⟨(R u57 Z3118 57),Z7512,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z774,Z5160,Z774,Z774⟩,⟨(R u96 Z1653 96),Z6126,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z7047,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3456,Z7714,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3560,Z7798,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z923,Z5211,Z923,Z923⟩,⟨Z1753,Z6184,Z1753,Z1753⟩,⟨(R u112 Z2432 112),Z7082,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z281,Z3825,Z281,Z281⟩,⟨(R u85 Z1124 85),Z5408,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1930,(R Z6398 u125 125),Z1930,Z1930⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7244,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z471,Z4862,Z471,Z471⟩,⟨Z1335,Z5760,Z1335,Z1335⟩,⟨(R u112 Z2058 112),(R Z6686 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7379 u75 75),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z660,Z5064,Z660,Z660⟩,⟨(R u96 Z1546 96),Z5970,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R Z6873 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3261 u125 125),Z7579,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3635,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z999,Z5249,Z999,Z999⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6240 u75 75),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z7124,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R Z1169 u21 21),Z5478,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1960,(R Z6446 u125 125),Z1960,Z1960⟩,⟨Z2770,(R Z7299 u75 75),Z2770,Z2770⟩⟩,⟨⟨Z498,Z4910,Z498,Z498⟩,⟨Z1374,Z5805,Z1374,Z1374⟩,⟨Z2116,Z6751,Z2116,Z2116⟩,⟨(R u123 Z3031 123),Z7437,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z694,Z5098,Z694,Z694⟩,⟨(R u32 Z1580 32),(R Z6028 u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z6961,Z2314,Z2314⟩,⟨Z3337,(R Z7604 u125 125),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z181,Z3675,Z181,Z181⟩,⟨Z1029,Z5280,Z1029,Z1029⟩,⟨Z1847,(R Z6276 u75 75),Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z7166 u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4124,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1212 32),Z5561,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1993,Z6540,Z1993,Z1993⟩,⟨Z2797,(R Z7324 u75 75),Z2797,Z2797⟩⟩,⟨⟨(R u3 Z521 3),Z4965,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1440 96),Z5835,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z6784,Z2167,Z2167⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7473 u125 125),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z739,Z5141,Z739,Z739⟩,⟨(R u32 Z1638 32),Z6076,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z7017,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7698,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3759,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1083 85),Z5312,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1873,Z6328,Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),Z7202,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z389,Z4758,Z389,Z389⟩,⟨Z1254,Z5723,Z1254,Z1254⟩,⟨Z2021,Z6604,Z2021,Z2021⟩,⟨(R Z2838 u115 115),(R Z7357 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z621,Z5028,Z621,Z621⟩,⟨(R u85 Z1497 85),Z5870,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2217,Z6832,Z2217,Z2217⟩,⟨Z3167,Z7516,Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5167,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z6134,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R Z7054 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3488,(R Z7729 u125 125),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7811 u125 125),(R u65 Z65 65)⟩,⟨(R Z932 u81 81),Z5220,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1759,Z6202,Z1759,Z1759⟩,⟨(R u112 Z2436 112),Z7090,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨(R u85 Z1128 85),Z5412,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1941,Z6412,Z1941,Z1941⟩,⟨Z2734,Z7265,Z2734,Z2734⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4867,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u122 Z1340 122),Z5782,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u112 Z2067 112),Z6718,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2985 122),(R (R Z7391 u75 75) u125 125),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z667,Z5068,Z667,Z667⟩,⟨(R u96 Z1556 96),Z5986,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),(R Z6900 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7583,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3642,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1015,Z5260,Z1015,Z1015⟩,⟨Z1821,(R Z6252 u75 75),Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z7138,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3876,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1180,Z5493,Z1180,Z1180⟩,⟨Z1968,Z6498,Z1968,Z1968⟩,⟨Z2776,(R (R Z7306 u75 75) u125 125),Z2776,Z2776⟩⟩,⟨⟨Z503,Z4925,Z503,Z503⟩,⟨(R u123 Z1395 123),Z5810,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2134 u121 121),Z6757,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7443 u125 125),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z706,Z5104,Z706,Z706⟩,⟨(R u96 Z1600 96),(R Z6038 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z6970 u125 125),Z2326,Z2326⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z185,Z3697,Z185,Z185⟩,⟨Z1036,Z5287,Z1036,Z1036⟩,⟨Z1853,Z6294,Z1853,Z1853⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7175 u75 75),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z354,Z4236,Z354,Z354⟩,⟨(R u32 Z1219 32),Z5621,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1999,Z6556,Z1999,Z1999⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7328 u75 75),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4982,Z531,Z531⟩,⟨(R u96 Z1450 96),Z5849,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2172 122),Z6796,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3094 122),Z7490,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z747,Z5145,Z747,Z747⟩,⟨(R u96 Z1645 96),(R Z6100 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z7033 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3439,(R Z7704 u125 125),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5351,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6346 u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2671,(R Z7214 u125 125),Z2671,Z2671⟩⟩,⟨⟨Z401,Z4774,Z401,Z401⟩,⟨Z1283,Z5733,Z1283,Z1283⟩,⟨Z2026,(R Z6626 u125 125),Z2026,Z2026⟩,⟨Z2864,(R Z7363 u75 75),Z2864,Z2864⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5047,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u85 Z1509 85),Z5879,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u123 Z2227 123),Z6839,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3182,Z7525,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5178,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R Z7059 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3496,(R Z7747 u125 125),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7826 u125 125),(R u65 Z69 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5227,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1763,Z6216,Z1763,Z1763⟩,⟨(R u48 Z2461 48),Z7100,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z290,Z3858,Z290,Z290⟩,⟨Z1133,Z5416,Z1133,Z1133⟩,⟨Z1950,Z6422,Z1950,Z1950⟩,⟨Z2754,Z7279,Z2754,Z2754⟩⟩,⟨⟨Z486,Z4885,Z486,Z486⟩,⟨Z1350,Z5786,Z1350,Z1350⟩,⟨(R u112 Z2074 112),Z6735,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2989 122),Z7412,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5996,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R Z6922 u75 75),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7590,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3660,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1019,Z5264,Z1019,Z1019⟩,⟨Z1832,(R Z6260 u75 75),Z1832,Z1832⟩,⟨(R u112 Z2483 112),Z7146,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u3 Z317 3),Z3880,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u85 Z1188 85),Z5505,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1973,Z6506,Z1973,Z1973⟩,⟨Z2782,(R Z7311 u75 75),Z2782,Z2782⟩⟩,⟨⟨Z508,Z4939,Z508,Z508⟩,⟨(R u123 Z1404 123),Z5814,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2145,(R Z6768 u75 75),Z2145,Z2145⟩,⟨Z3052,Z7454,Z3052,Z3052⟩⟩,⟨⟨Z719,Z5118,Z719,Z719⟩,⟨(R u96 Z1604 96),Z6046,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2342 u125 125),Z6986,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3393,(R Z7622 u125 125),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3710,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1040,Z5294,Z1040,Z1040⟩,⟨Z1863,Z6308,Z1863,Z1863⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7181 u75 75),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z374,Z4720,Z374,Z374⟩,⟨(R u96 Z1235 96),Z5649,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z6574,Z2007,Z2007⟩,⟨Z2822,(R Z7345 u75 75),Z2822,Z2822⟩⟩,⟨⟨Z588,Z5007,Z588,Z588⟩,⟨(R u96 Z1457 96),Z5862,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2184,Z6809,Z2184,Z2184⟩,⟨(R u57 Z3111 57),Z7494,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,Z5152,Z765,Z765⟩,⟨(R u96 Z1649 96),Z6112,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z7040,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3449,Z7708,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z262,Z3811,Z262,Z262⟩,⟨Z1108,Z5372,Z1108,Z1108⟩,⟨Z1905,Z6360,Z1905,Z1905⟩,⟨(R Z2675 u115 115),Z7219,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u65 Z437 65),Z4798,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5745,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2038 48),Z6636,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2873,(R (R Z7369 u75 75) u125 125),Z2873,Z2873⟩⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5934,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),Z6849,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u122 Z3203 122),Z7532,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z894,Z5186,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z6154,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z7063 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,Z7776,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7790 u125 125),(R u65 Z28 65)⟩,⟨Z920,Z5198,Z920,Z920⟩,⟨Z1750,(R Z6172 u75 75),Z1750,Z1750⟩,⟨(R u112 Z2429 112),Z7075,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3820,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1119 u21 21),Z5387,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1922,Z6380,Z1922,Z1922⟩,⟨Z2680,Z7240,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z452 65),Z4839,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1329 u58 58),Z5751,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2047 48),Z6656,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,(R (R Z7376 u75 75) u125 125),Z2891,Z2891⟩⟩,⟨⟨Z654,Z5060,Z654,Z654⟩,⟨(R u32 Z1533 32),Z5962,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6864,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3234 u59 59),Z7548,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3620,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z989,Z5243,Z989,Z989⟩,⟨(R Z1812 u115 115),(R Z6234 u75 75),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2472 112),Z7121,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨Z1147,Z5472,Z1147,Z1147⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨Z2763,(R Z7296 u75 75),Z2763,Z2763⟩⟩,⟨⟨Z495,Z4903,Z495,Z495⟩,⟨Z1360,Z5798,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z6744,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7434,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z680,Z5091,Z680,Z680⟩,⟨(R u32 Z1576 32),Z6008,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,Z6935,Z2311,Z2311⟩,⟨Z3331,Z7599,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z161,Z3668,Z161,Z161⟩,⟨Z1025,Z5271,Z1025,Z1025⟩,⟨Z1844,(R Z6270 u75 75),Z1844,Z1844⟩,⟨(R u113 Z2509 113),Z7154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,⟨Z1199,Z5555,Z1199,Z1199⟩,⟨Z1989,(R Z6530 u125 125),Z1989,Z1989⟩,⟨Z2787,(R Z7321 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z518,Z4950,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5831,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,(R Z6774 u75 75),Z2164,Z2164⟩,⟨(R Z3078 u58 58),Z7468,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z736,Z5138,Z736,Z736⟩,⟨(R u32 Z1629 32),Z6062,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2347 u125 125),Z7004,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3418,Z7690,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3733,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1076 85),Z5306,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1869,Z6322,Z1869,Z1869⟩,⟨Z2647,Z7189,Z2647,Z2647⟩⟩,⟨⟨Z382,Z4750,Z382,Z382⟩,⟨(R u96 Z1244 96),Z5712,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,(R Z6599 u125 125),Z2017,Z2017⟩,⟨(R Z2834 u115 115),(R (R Z7352 u75 75) u125 125),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z616 u75 75),Z5024,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1482,Z5867,Z1482,Z1482⟩,⟨Z2202,Z6829,Z2202,Z2202⟩,⟨Z3121,Z7513,Z3121,Z3121⟩⟩,⟨⟨(R Z775 u75 75),Z5161,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1654 96),Z6128,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z7049,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,(R Z7717 u125 125),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3561,Z7799,(R u65 Z62 65)⟩,⟨Z926,Z5213,Z926,Z926⟩,⟨Z1754,Z6190,Z1754,Z1754⟩,⟨(R u112 Z2433 112),Z7084,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z282,Z3827,Z282,Z282⟩,⟨(R u85 Z1125 85),Z5409,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1931,(R Z6400 u125 125),Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z7247 u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4863,Z472,Z472⟩,⟨Z1336,Z5770,Z1336,Z1336⟩,⟨(R u112 Z2061 112),(R Z6688 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R Z7382 u75 75) u125 125),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z663,Z5065,Z663,Z663⟩,⟨(R u96 Z1547 96),Z5972,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),(R Z6885 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,Z7580,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3637,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1004,Z5253,Z1004,Z1004⟩,⟨Z1818,(R Z6242 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z7127 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z299,Z3873,Z299,Z299⟩,⟨(R u85 Z1175 85),Z5479,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1963,(R Z6448 u125 125),Z1963,Z1963⟩,⟨Z2773,(R Z7300 u75 75),Z2773,Z2773⟩⟩,⟨⟨Z500,Z4911,Z500,Z500⟩,⟨(R Z1383 u59 59),Z5807,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2122,Z6753,Z2122,Z2122⟩,⟨(R u123 Z3032 123),Z7438,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z695,Z5100,Z695,Z695⟩,⟨(R u32 Z1581 32),Z6030,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z6962,Z2315,Z2315⟩,⟨Z3339,Z7605,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z182,Z3677,Z182,Z182⟩,⟨Z1030,Z5281,Z1030,Z1030⟩,⟨Z1848,(R Z6278 u75 75),Z1848,Z1848⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7169 u125 125),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z351 u67 67),Z4148,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1215 32),Z5583,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1994,Z6544,Z1994,Z1994⟩,⟨Z2807,(R Z7325 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z522,Z4969,Z522,Z522⟩,⟨(R u96 Z1444 96),Z5837,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2168 122),Z6786,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 Z3088 123),(R Z7478 u125 125),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z740,Z5142,Z740,Z740⟩,⟨(R u32 Z1642 32),Z6080,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z7018,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,Z7699,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3760,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1088 85),Z5318,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6330,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7204,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z391,Z4763,Z391,Z391⟩,⟨(R u57 Z1258 57),Z5724,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2022,Z6608,Z2022,Z2022⟩,⟨Z2840,(R Z7358 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z622,Z5031,Z622,Z622⟩,⟨(R u85 Z1500 85),Z5871,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u123 Z2218 123),Z6833,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3179 u58 58),Z7517,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5173,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z6138,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R Z7055 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3489,Z7734,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7814 u125 125),(R u65 Z66 65)⟩,⟨(R Z933 u81 81),Z5221,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1760,Z6206,Z1760,Z1760⟩,⟨(R u48 Z2456 48),(R Z7094 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z287,Z3831,Z287,Z287⟩,⟨(R u85 Z1129 85),Z5413,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨Z2748,(R Z7271 u125 125),Z2748,Z2748⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4874,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u122 Z1342 122),Z5783,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u112 Z2070 112),Z6720,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2986 122),(R (R Z7394 u75 75) u125 125),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z668,Z5069,Z668,Z668⟩,⟨(R u96 Z1557 96),Z5990,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),(R Z6918 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7584,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3644,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1016,Z5261,Z1016,Z1016⟩,⟨Z1822,(R Z6254 u75 75),Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z7141,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,⟨(R u85 Z1185 85),Z5499,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1970,Z6500,Z1970,Z1970⟩,⟨Z2779,(R Z7307 u75 75),Z2779,Z2779⟩⟩,⟨⟨Z504,Z4926,Z504,Z504⟩,⟨Z1397,Z5811,Z1397,Z1397⟩,⟨(R Z2135 u121 121),Z6760,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7446,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z707,Z5105,Z707,Z707⟩,⟨(R u96 Z1601 96),(R Z6040 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,Z6983,Z2328,Z2328⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z186,Z3701,Z186,Z186⟩,⟨Z1037,Z5288,Z1037,Z1037⟩,⟨Z1854,Z6298,Z1854,Z1854⟩,⟨(R u113 Z2554 113),(R Z7177 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,Z4536,Z365,Z365⟩,⟨(R u32 Z1221 32),Z5624,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2002,(R Z6566 u125 125),Z2002,Z2002⟩,⟨Z2815,(R (R Z7331 u75 75) u125 125),Z2815,Z2815⟩⟩,⟨⟨(R u3 Z532 3),Z4992,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1451 96),Z5850,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2176 122),Z6799,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u57 Z3106 57),Z7491,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z748,Z5146,Z748,Z748⟩,⟨(R u96 Z1646 96),(R Z6106 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z7037 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3441,Z7705,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3793,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5353,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1899,(R Z6348 u125 125),Z1899,Z1899⟩,⟨Z2672,Z7216,Z2672,Z2672⟩⟩,⟨⟨Z403,Z4779,Z403,Z403⟩,⟨Z1286,Z5738,Z1286,Z1286⟩,⟨Z2027,(R Z6628 u125 125),Z2027,Z2027⟩,⟨Z2865,(R Z7364 u75 75),Z2865,Z2865⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5050,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1515 u125 125),Z5883,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u123 Z2229 123),Z6841,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3184 u58 58),Z7526,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5183,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R Z7060 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3498,(R Z7753 u125 125),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7829 u125 125),(R u65 Z70 65)⟩,⟨Z967,Z5230,Z967,Z967⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R Z7106 u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,⟨Z1137,Z5417,Z1137,Z1137⟩,⟨Z1953,Z6424,Z1953,Z1953⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7282 u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z488,Z4897,Z488,Z488⟩,⟨(R u122 Z1351 122),Z5787,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2076 112),Z6737,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2991 122),Z7414,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z676,Z5077,Z676,Z676⟩,⟨Z1570,Z6000,Z1570,Z1570⟩,⟨Z2303,(R Z6923 u75 75),Z2303,Z2303⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7592,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3661,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1021,Z5265,Z1021,Z1021⟩,⟨Z1834,(R Z6262 u75 75),Z1834,Z1834⟩,⟨(R u112 Z2484 112),Z7148,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u3 Z318 3),Z3881,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u85 Z1189 85),Z5507,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1974,Z6508,Z1974,Z1974⟩,⟨Z2783,(R Z7312 u75 75),Z2783,Z2783⟩⟩,⟨⟨Z509,Z4942,Z509,Z509⟩,⟨(R Z1407 u75 75),Z5815,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2151,(R Z6769 u75 75),Z2151,Z2151⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7460 u125 125),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z720,Z5122,Z720,Z720⟩,⟨(R u96 Z1605 96),Z6048,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,Z6987,Z2343,Z2343⟩,⟨Z3394,(R Z7626 u125 125),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3715,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1041,Z5298,Z1041,Z1041⟩,⟨Z1865,Z6310,Z1865,Z1865⟩,⟨(R u113 Z2558 113),(R Z7182 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z377,Z4724,Z377,Z377⟩,⟨(R u96 Z1236 96),Z5652,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z6580,Z2010,Z2010⟩,⟨Z2823,(R Z7346 u75 75),Z2823,Z2823⟩⟩,⟨⟨Z590,Z5014,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5863,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,⟨(R u57 Z3112 57),Z7496,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z771 u75 75),Z5153,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1650 96),Z6114,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z7042,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3451,(R Z7711 u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1112,Z5377,Z1112,Z1112⟩,⟨Z1906,Z6362,Z1906,Z1906⟩,⟨(R Z2676 u115 115),Z7220,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u65 Z440 65),Z4804,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5746,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2039 48),Z6638,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2876,(R Z7370 u75 75),Z2876,Z2876⟩⟩,⟨⟨Z648,Z5054,Z648,Z648⟩,⟨(R u32 Z1523 32),(R Z5951 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z6851,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u125 125),(R Z7538 u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5188,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6155,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z7064 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3528,Z7777,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32499 ok32499)
