import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 7895963151853741735960) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819656) (lf 7379535399074901999670) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 194620672196642) (lf 91270471270436) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 112711552835723) (lf 3457387) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703087) (lf 9298239960631389061144) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 127552476479496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788145326) (lf 115462009143366) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14295670931) (lf 1080950779504255006) (lf 14295670931) (lf 14295670931)) (node (lf 101717107859607) (lf 7895963155152276619294) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 9076689873965052117004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13946306041455445884986) (lf 127556905664586) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 120409073885339) (lf 7895909104260166680592) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 7600896320263237877800) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 97866601611286) (lf 120410684874907) (lf 120410684874907)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 7895990173451506008088) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 9372062982216054931510) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098088) (lf 111061680865316) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7822176177757792567324) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 8781541966586139164680) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 134154512400466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087519273092) (lf 954858784151855150) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3825655861) (lf 9297978755151535980574) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 9002749776382260445198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050138345532) (lf 137454926381166) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1279072875734867980) (lf 9297978747454954586128) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12819325111) (lf 9298086847040151207976) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 9076599807470062682134) (lf 8389369933) (lf 8389369933)) (lf 3522841))) (node (node (node (lf 9740205152083657170948) (lf 3342675) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941055082509) (lf 8855256894083166552088) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 7896161339924160348238) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960523) (lf 130853024677926) (lf 7449960523) (lf 7449960523))) (node (node (lf 927837191354318991) (lf 3473789) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987412517) (lf 9297978754052024352796) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 6125012663782550487052) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 137455463252086) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419859607) (lf 1135009369000796218) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622825) (lf 8855392005370522796062) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 135249460641806) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889967) (lf 9076870052035007725642) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 122606218076311) (lf 6715317487938654404632) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 7822320301741961707564) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 9224443976037650251798) (lf 8523604059) (lf 8523604059)) (lf 3260709))) (node (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 7600977376260437671960) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 76974940848136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 115460666966066) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248239752) (lf 927825091357073432) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772796951) (lf 9371900838335818137628) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368595) (lf 108861046964236) (lf 14564368595) (lf 14564368595)) (node (lf 13872496543862660726840) (lf 9076707909254282559538) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 32437673615371) (lf 1144030862041055299) (lf 32437673615371) (lf 32437673615371)) (node (lf 1126004373065261210) (lf 6715425583125804515368) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 9076707889463073259534) (lf 67626072694811) (lf 67626072694811)) (lf 3252619)) (node (node (lf 29139809902597) (lf 7822131139562495524888) (lf 29139809902597) (lf 29139809902597)) (node (lf 14430101703) (lf 8855337970971087274030) (lf 14430101703) (lf 14430101703)) (node (lf 17114587295) (lf 129752707727386) (lf 17114587295) (lf 17114587295)) (lf 3522863)))) (node (node (node (node (lf 1161964990027087876) (lf 3227975) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 100067236446375) (lf 9297915701458217795608) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 1908903) (lf 1343524) (lf 1908903) (lf 1908903))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703081) (lf 6715326497336932417564) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 135249057988616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488242360368) (lf 134153707094086) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147957893) (lf 837761894164414504) (lf 12147957893) (lf 12147957893)) (node (lf 135801968418983) (lf 9297915704756752678942) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 82472901722126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067032763) (lf 127557442535506) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073868947) (lf 7822131135164449013776) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091061) (lf 7527172394363048755240) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 115458787917846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9371729699350954491928) (lf 128104984289445) (lf 128104984289445)) (node (lf 113263389532298) (lf 8043681238323460374586) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175145129) (lf 135250937036836) (lf 16175145129) (lf 16175145129))) (node (node (lf 9961448981879765196810) (lf 3424633) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1378133375302656034) (lf 7379472334386467536924) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027432137) (lf 8781559980984648679432) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 130857453863016) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447000599) (lf 1135002771931029550) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 7600959365160463040542) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 91268994875406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067180221) (lf 8560199086184591867974) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861581) (lf 8855337954478412857360) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 9298113868637915480104) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 127553416003606) (lf 14832853197) (lf 14832853197)) (lf 3293467))) (node (node (node (lf 756688309946753156) (lf 3473749) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 90673421238059478307602444) (lf 7379535382582227583000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989769868) (lf 9298239990318203011150) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930637) (lf 97867675353126) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622771) (lf 7822320292945868685340) (lf 12416622771) (lf 12416622771)) (node (lf 117661972979858) (lf 9076491715581447454732) (lf 117661972979858) (lf 117661972979858)) (node (lf 1684415537923154006) (lf 127555295051826) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10330573028832560988168) (lf 1080973869248479299) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 67623924949019) (lf 9298239963929923944478) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 7453286324582622838798) (lf 14564384921) (lf 14564384921)) (node (lf 140204578824383) (lf 9003083092232709718120) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014031999119) (lf 7895909108658213191704) (lf 105014031999119) (lf 105014031999119)) (node (lf 104466222612656) (lf 7379508373079091216430) (lf 104466222612656) (lf 104466222612656)) (node (lf 8523604047) (lf 7305649328194964455450) (lf 8523604047) (lf 8523604047)) (lf 3211559))) (node (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 8855364980474223640600) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 78074452492296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 135251876560946) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1728659) (lf 927827290380328988) (lf 1728659) (lf 1728659)) (node (lf 34638307680279) (lf 9298239962830412316700) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443449557) (lf 130851279847436) (lf 16443449557) (lf 16443449557)) (node (lf 136905641107641) (lf 8781695112063214223410) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10404224882845128286218) (lf 1144050653250650179) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124085) (lf 7896017203845363302440) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 9003056021156922195982) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 9150296712871999160344) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745223) (lf 9371873826633658515502) (lf 57730333745223) (lf 57730333745223)) (node (lf 761937) (lf 137449289236506) (lf 761937) (lf 761937)) (lf 3309875)))) (node (node (node (node (lf 9799024772) (lf 3424585) (lf 9799024772) (lf 9799024772)) (node (lf 57727649128487) (lf 7600833261072361553944) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829174300683) (lf 9298086854736732602422) (lf 58829174300683) (lf 58829174300683)) (node (lf 2023623) (lf 127554355527716) (lf 2023623) (lf 2023623))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 7895918118056491204636) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 8781451894593591590920) (lf 5436465225) (lf 5436465225)) (node (lf 132507192074449) (lf 127556905664586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295474309) (lf 918828887084392492) (lf 14295474309) (lf 14295474309)) (node (lf 135801968320663) (lf 7600842271570151194654) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 9076473702282449567758) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663316666) (lf 135254024044626) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8043618172539944263818) (lf 7895963147455695224848) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 8043681228427855724584) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 134150485868566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833))) (node (node (node (lf 40133852209157) (lf 3440975) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289417) (lf 7896017195049270280216) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710733) (lf 7822347338732888768584) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803273) (lf 9076870031144286797860) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 100067639189650) (lf 9297942725255005323292) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027399313) (lf 9003056017858387312648) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 134156257230956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047979033067543) (lf 900822184887869498) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 8855337962174994251806) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 97866064740366) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054572732) (lf 8781695123058330501190) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 17044242358287) (lf 8855391997673941401616) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 9150548923247225389096) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 137449020801046) (lf 16980353237) (lf 16980353237)) (lf 3473693))) (node (node (node (lf 900812294652559497) (lf 3424599) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915460010125) (lf 7600959361861928157208) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 9298239993616737894484) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429734148749316948012) (lf 127554489745446) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10035389090457605734408) (lf 3506559) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16443154611) (lf 9298059818845317169180) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610195) (lf 90169349013516) (lf 64327403610195) (lf 64327403610195)) (node (lf 17114800375) (lf 137450899849266) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 1135019264605519939) (lf 14563877015) (lf 14563877015)) (node (lf 138001394393267) (lf 7600833269868454576168) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 9076599803072016171022) (lf 16711885001) (lf 16711885001)) (node (lf 1148555360443547838) (lf 9076897093423981297774) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999886538786652302) (lf 6346391613663047041048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 7896044228741662457902) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 7305658335394219212826) (lf 14967070927) (lf 14967070927)) (lf 3326247))) (node (node (node (lf 24740152582155) (lf 3228003) (lf 24740152582155) (lf 24740152582155)) (node (lf 855780697969049742) (lf 7896161310237346398232) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 90169080578056) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541573198) (lf 1720402) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12013756563) (lf 783713201077731358) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 6420223629252828135454) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 97865930522636) (lf 48934106587159) (lf 48934106587159)) (node (lf 1121530463204868280) (lf 115462009143366) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 87421711769747) (lf 7379382255796850196496) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074925) (lf 7822239234749645635624) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 9224443971639603740686) (lf 121510733373595) (lf 121510733373595)) (lf 3416479)) (node (node (lf 98967322140804) (lf 6420223625954293252120) (lf 98967322140804) (lf 98967322140804)) (node (lf 12101460473106039095304) (lf 9371900848231422787630) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827033) (lf 127553684439066) (lf 1827033) (lf 1827033)) (lf 3359031)))) (node (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 7379481339386699038744) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99740291233316286277107722) (lf 9298113876334496874550) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1908841) (lf 137449960325156) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 6420223628153316507676) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 134149546344456) (lf 5436448785) (lf 5436448785)) (node (lf 1085498367919587504) (lf 135253487173706) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954848893111255172) (lf 837765192699297838) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 84671925010446) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084845) (lf 137454523727976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069837) (lf 7822203192758487072784) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 7822347321140702724136) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 7305712376390724501526) (lf 6241869853) (lf 6241869853)) (lf 3326231))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 7600878297068635340824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323595) (lf 9298113886230101524552) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 1359910) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638579237) (lf 7822239228152575868956) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618231379) (lf 9076437672385918910476) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105268) (lf 135255903092846) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782210711) (lf 963872580610580538) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 9150512888952648220702) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 115458251046926) (lf 8120901717) (lf 8120901717)) (node (lf 69827243729007) (lf 9003083073541012045894) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10551960982613777399830) (lf 9298239956233342550032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 466993) (lf 9298239969427482083368) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 9224281846451064619030) (lf 16980353181) (lf 16980353181)) (lf 3490079))) (node (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 846773498580074636) (lf 8855337958876459368472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61029271330891) (lf 9372026971011221946454) (lf 61029271330891) (lf 61029271330891)) (node (lf 138554573168844) (lf 9076870032243798425638) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 97316510998665) (lf 837748700024881168) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443154597) (lf 8855364982673246896156) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 91268860657676) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 9002902918560800620594) (lf 2039929) (lf 2039929))) (node (node (lf 14563877001) (lf 1117005965339246659) (lf 14563877001) (lf 14563877001)) (node (lf 138001528610971) (lf 7822203205952626606120) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 130851414065166) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 303139) (lf 6862900447727854010392) (lf 303139) (lf 303139)) (node (lf 1468220762757849154) (lf 7600959373956556062766) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587351) (lf 108861986488346) (lf 17114587351) (lf 17114587351)) (lf 3440941))) (node (node (node (lf 86321394720907) (lf 3178857) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 8855401009271242670104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 97865662087176) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175194319) (lf 1998964) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147957907) (lf 918821190502998046) (lf 12147957907) (lf 12147957907)) (node (lf 93696104730989123407757334) (lf 7379454321087469649950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 127552744914956) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 134153707094086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102814874558611) (lf 9297843639466133225488) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 9150404808059149271080) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 90170020102166) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 10846928735012546469922) (lf 7379454317788934766616) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 128107668906183) (lf 7379517383576880857140) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 137449289236506) (lf 1777873) (lf 1777873)) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 8043537104443686584344) (lf 11745435815) (lf 11745435815)) (node (lf 1044953874296258696) (lf 7822320307239519846454) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1958121) (lf 9076545771971115532324) (lf 1958121) (lf 1958121))) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 9372026936926361485336) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 129751499767816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385))) (node (node (lf 10537345157) (lf 1116979577060089886) (lf 10537345157) (lf 10537345157)) (node (lf 105015642841255) (lf 8043537107742221467678) (lf 105015642841255) (lf 105015642841255)) (node (lf 103366625961301253300994070) (lf 9076870017950147264524) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13946297033705294348346) (lf 130855440597066) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 102815008776331) (lf 8855139796094808195088) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 7822257249148155150376) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 1228822) (lf 138003407855771) (lf 138003407855771)) (lf 3293453))) (node (node (node (lf 1155205) (lf 3342667) (lf 1155205) (lf 1155205)) (node (lf 97318121824393) (lf 8043564126041450856472) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416439435) (lf 9372080996614564446262) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621357445551554600) (lf 127554355527716) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43432789794827) (lf 3309943) (lf 43432789794827) (lf 43432789794827)) (node (lf 32439284441139) (lf 7895963154052764991516) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 9002902895471056437256) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 135254024044626) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 963865983540813870) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 9371765731446508404766) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 9076536752677232869390) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088509751603462204) (lf 135256305746036) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10537361549) (lf 7600959357463881646096) (lf 10537361549) (lf 10537361549)) (node (lf 12819325103) (lf 9371873823335123632168) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 108861718052886) (lf 6241755165) (lf 6241755165)) (lf 3195163))) (node (node (node (lf 84122371432581) (lf 3375445) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124849165) (lf 9150404799263056248856) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 8855392031758801862734) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255266891) (lf 134151559610406) (lf 8255266891) (lf 8255266891))) (node (node (lf 927837191354310794) (lf 3506557) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11363464596172608782372) (lf 9371765730346996776988) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 120410953375891) (lf 84671790792716) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511223) (lf 108863597101106) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419851410) (lf 1144016568389754938) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622809) (lf 9298113863140357341214) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 137448483930126) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 8781695129655400267858) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 105014032031887) (lf 7379400274593406222360) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 7896107278036934131756) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 6125057707475405668378) (lf 6376054863) (lf 6376054863)) (lf 3309861))) (node (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 7822347312344609701912) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 5534662808028219293704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574827) (lf 127555295051826) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237139) (lf 1116976278525206552) (lf 1237139) (lf 1237139)) (node (lf 31339772698647) (lf 8855401011470265925660) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 111060070252556) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554793) (lf 8560235103986494619698) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50029859659787) (lf 1144034160575987779) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126003273486450842) (lf 7379508369780556333096) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072629275) (lf 9224281842053018107918) (lf 67626072629275) (lf 67626072629275)) (lf 3260675)) (node (node (lf 10773132750418941878306) (lf 7895918115857467949080) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 117661570236615) (lf 9150485876150976970798) (lf 117661570236615) (lf 117661570236615)) (node (lf 778333) (lf 130852219371546) (lf 778333) (lf 778333)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9298059833138968330294) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023663) (lf 108862657576996) (lf 2023663) (lf 2023663))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 7379409283991684235292) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 137448081276936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312604388730732592) (lf 135253218738246) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295441541) (lf 1080956277062393896) (lf 14295441541) (lf 14295441541)) (node (lf 135801968418967) (lf 7379472335485979164702) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 8559964868217642598414) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 129756465823826) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6862900449933387776138) (lf 9297870661063897497616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 7600959370658021179432) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 127553416003606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913))) (node (node (node (lf 13745036271621) (lf 3490125) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168319113) (lf 6715425574329711493144) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860459298954) (lf 9150485882748046737466) (lf 119860459298954) (lf 119860459298954)) (node (lf 16712016073) (lf 137449960325156) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961593097067841052682) (lf 3449251) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1378133375436873762) (lf 7600842270470639566876) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948557) (lf 9076707886164538376200) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 135255500439656) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447049751) (lf 1144009971319988270) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 7822320294045380313118) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 8781397854696597929998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 8781560015069509140550) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14832345229) (lf 9298059812248247402512) (lf 14832345229) (lf 14832345229)) (node (lf 12819292319) (lf 9371900844932887904296) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 130851950936086) (lf 16980353243) (lf 16980353243)) (lf 3375389))) (node (node (node (lf 900803498022609028) (lf 3490133) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 7600896311467144855576) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298815628) (lf 8855401042256591503444) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727060930605) (lf 108862791794726) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058227) (lf 7896107269240841109532) (lf 12685058227) (lf 12685058227)) (node (lf 119860996235410) (lf 6125057699778824273932) (lf 119860996235410) (lf 119860996235410)) (node (lf 1684415537923153974) (lf 130853829984306) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1261056277933662216) (lf 1117002666804314179) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 11585104751533025091634) (lf 9372026940224896368670) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368585) (lf 7748434229762512535566) (lf 14564368585) (lf 14564368585)) (node (lf 140204578693311) (lf 9076870068527682142312) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122606218043535) (lf 8855139800492854706200) (lf 122606218043535) (lf 122606218043535)) (node (lf 581699) (lf 6863008546213539004462) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 9076536759274302636058) (lf 6375989279) (lf 6375989279)) (lf 3227943))) (node (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 9150512885654113337368) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 82472499068936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 137450899849266) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403111059) (lf 1080949679992627228) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 9372026939125384740892) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482325) (lf 134149814779916) (lf 16443482325) (lf 16443482325)) (node (lf 1121531563521933528) (lf 9076870038840868192306) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10404368998033204142090) (lf 5756068777307456864272) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124077) (lf 8043591156435308150824) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 9076842997451894620174) (lf 121510733439179) (lf 121510733439179)) (lf 3326211)) (node (node (lf 99517413531813) (lf 9297870665461944008728) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 7896161322331974303790) (lf 48933166964745) (lf 48933166964745)) (node (lf 729169) (lf 97866870046746) (lf 729169) (lf 729169)) (lf 3326259)))) (node (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 6641611576436974796824) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979607051) (lf 9371873831031705026614) (lf 58829979607051) (lf 58829979607051)) (node (lf 2023591) (lf 129753378816036) (lf 2023591) (lf 2023591))) (node (node (lf 7527046286980976582794) (lf 3506545) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 8855148809891132719132) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 111059801817096) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856721) (lf 129755928952906) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670941) (lf 927836086473351212) (lf 14295670941) (lf 14295670941)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 9224047654872394416142) (lf 119311441649815) (lf 119311441649815)) (node (lf 138555311210682) (lf 130857453863016) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8043618171440365453450) (lf 8855193839290336739344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 8855337967672552390696) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 135249997512726) (lf 1810525) (lf 1810525)) (lf 3211543))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 6863008534118911098904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249124504285802504266) (lf 8855365006862502707272) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789159081) (lf 9224443983734231646244) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938927759) (lf 3244411) (lf 96217938927759) (lf 96217938927759)) (node (lf 102266662445202) (lf 9371729701549977747484) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948497) (lf 8781713103371979554824) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 135255768875116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033116695) (lf 918836583665786938) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 9150485867354883948574) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 1163278) (lf 8120901719) (lf 8120901719)) (node (lf 1139548160517701820) (lf 9003056051943247773766) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52228882915351) (lf 9298113855443775946768) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 9298122875837170237480) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 8781541974282720559126) (lf 14832803997) (lf 14832803997)) (lf 3490077))) (node (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 7822320290746845429784) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104534087) (lf 9372026969911710318676) (lf 52232104534087) (lf 52232104534087)) (node (lf 13429788191944845393964) (lf 129753513033766) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622757) (lf 9371846795140289593372) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045651) (lf 7748371178268217606156) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 7453376416366379712562) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462601) (lf 1144026463994478659) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393243) (lf 6641611585233067819048) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 108861181181966) (lf 14564270233) (lf 14564270233)) (node (lf 1148555359906676926) (lf 9224471046013926146158) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581552459926) (lf 6420178589958019465240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47834058006599) (lf 9297996778346138517550) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587355) (lf 8781397861293667696666) (lf 17114587355) (lf 17114587355)) (lf 3522857))) (node (node (node (lf 24740957921293) (lf 3260771) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731410598) (lf 9298113859841822457880) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 90169080578056) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503521126143666798638) (lf 1900648) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161240211) (lf 819741998096760862) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161687) (lf 6641584558137745408030) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 108861046964236) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 127556637229126) (lf 2056315) (lf 2056315))) (node (node (lf 87421711769739) (lf 7600743184681767469072) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094074909) (lf 7896026211044618059816) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139035) (lf 9076897040647423164430) (lf 138003542139035) (lf 138003542139035)) (lf 3449251)) (node (node (lf 98967590576260) (lf 6641584554839210524696) (lf 98967590576260) (lf 98967590576260)) (node (lf 99135754527527676485877768) (lf 9298122879135705120814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827025) (lf 130852219371546) (lf 1827025) (lf 1827025)) (lf 3424567)))) (node (node (node (node (lf 1170955695131000837) (lf 3195211) (lf 1170955695131000837) (lf 1170955695131000837)) (node (lf 97318121824421) (lf 7527055291976643887128) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291233317385788735498) (lf 9371900852629469298742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 97867541135396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25840603766799) (lf 3211639) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 6715371533333206204444) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 135249057988616) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367650955440) (lf 137452510462026) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954862087519273106) (lf 900815587818102830) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9076653869361651826838) (lf 7600878300367170224158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 90169483231246) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731888189) (lf 135255768875116) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1279055281468424204) (lf 9297942718657935556624) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4228243487) (lf 7896134297435675148328) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 7748434234160559046678) (lf 6241820749) (lf 6241820749)) (lf 3375385))) (node (node (node (lf 9740061028098951421956) (lf 3227987) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8560118009301034123400) (lf 7822239225953552613400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 8855401035659521736776) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255283307) (lf 108862791794726) (lf 8255283307) (lf 8255283307))) (node (node (lf 783713206245908618) (lf 3391869) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864371) (lf 7896026204447548293148) (lf 64325255864371) (lf 64325255864371)) (node (lf 1522263958689046594) (lf 82472767504396) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136355885252788) (lf 137454926381166) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 819742003801809042) (lf 981886979388497978) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416622745) (lf 9298086841542593069086) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 127552879132686) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902398014) (lf 9076870049835984470086) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777367054) (lf 5829873772398985314328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441185969646010416) (lf 9372026945722454507560) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1826911) (lf 8560235088593331830806) (lf 1826911) (lf 1826911)) (lf 3522847))) (node (node (node (lf 1812062219) (lf 3490139) (lf 1812062219) (lf 1812062219)) (node (lf 1062952877965025444) (lf 9150485864056349065240) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556239) (lf 9372081014206750490710) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554573168812) (lf 1458226) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 114908697043081) (lf 927820693310562320) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 9298086840443081441308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287651155091538) (lf 9076545758776975998988) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 66528440393833) (lf 9076689894855773044786) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972878684850667656) (lf 1144027563506122819) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001260109979) (lf 7895990182247599030312) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626341195803) (lf 135249460641806) (lf 67626341195803) (lf 67626341195803)) (lf 3195139)) (node (node (lf 319523) (lf 7379409281792660979736) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 7822320302841473335342) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 111061009776666) (lf 14967038111) (lf 14967038111)) (lf 3457325))) (node (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 9150548914451132366872) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 1114120) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194287) (lf 2015350) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295441555) (lf 927828389891956766) (lf 14295441555) (lf 14295441555)) (node (lf 101717107957927) (lf 7527028273677414498334) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 134149814779916) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243630683) (lf 135253218738246) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 120407060603027) (lf 7379400270195359711248) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 9297978760649094119464) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 9076536757075279380502) (lf 138003676356811) (lf 138003676356811)) (lf 3383707)) (node (node (lf 1324083581899038754) (lf 7527028270378879615000) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 119310502125705) (lf 7822320306140008218676) (lf 119310502125705) (lf 119310502125705)) (node (lf 122060556402896) (lf 8781541976481743814682) (lf 122060556402896) (lf 122060556402896)) (lf 3408193))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 12282306727) (lf 8855193843688383250456) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443769480) (lf 7896107283534492270646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023657) (lf 9224119724561060380708) (lf 2023657) (lf 2023657))) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703085) (lf 9372080980121890029592) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 130851011411976) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856946281) (lf 129755660517446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147990681) (lf 1134993975838007326) (lf 12147990681) (lf 12147990681)) (node (lf 105015642841239) (lf 8855193846986918133790) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 6124994650483552600078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946306040904549089338) (lf 135253487173706) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120407194820747) (lf 9297861653864642740240) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 7896044225443127574568) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 108861718052886) (lf 138003407790235) (lf 138003407790235)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 8855220865286147522584) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860593524939) (lf 7822320309438543102010) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361843598065704) (lf 130852890460196) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863536651) (lf 3342711) (lf 43433863536651) (lf 43433863536651)) (node (lf 11289668611578937106466) (lf 9297915703657241051164) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16174948559) (lf 9076689871766028861448) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 137453047332946) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650343447) (lf 1080959575597277230) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 7379535385880762466334) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 9224110705267177717774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245805) (lf 137455329034356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12684861595) (lf 7822320286348798918672) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 7896161319033439420456) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 111060741341206) (lf 8389369885) (lf 8389369885)) (lf 3244315))) (node (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 9297978751853001097240) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 9371909873022863589454) (lf 130306960629901) (lf 130306960629901)) (node (lf 13355992209000642732106) (lf 135251071254566) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136868) (lf 7379535384781250838556) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119861130461395) (lf 6567734521552385032204) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440148023) (lf 111062620389426) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 927851479636181059) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9298122870339612098590) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 97866064740366) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 9076843034835289964626) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 122606218076303) (lf 7600761203478323494936) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 7896161321232462676012) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 90170288537626) (lf 8523604055) (lf 8523604055)) (lf 3326245))) (node (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 7896134288639582126104) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364581849158054887438) (lf 5682236760618164142088) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856929871) (lf 129754318340146) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269907) (lf 1143997876692082712) (lf 1269907) (lf 1269907)) (node (lf 65424767508503) (lf 9298122869240100470812) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804051) (lf 115458116829196) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554777) (lf 8781596032871411892274) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738740763) (lf 1117024657037197379) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 7600869298665473605672) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357961290) (lf 8560235084195285319694) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3285391)) (node (node (lf 10773096719422698307588) (lf 8043492068447412797464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 9298059828740921819182) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 134150754304026) (lf 778329) (lf 778329)) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 6420241640352802766872) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 7822347328837284118582) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958087) (lf 111061680865316) (lf 1958087) (lf 1958087))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 7600770212876601507868) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 97865662087176) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 137452242026566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295670937) (lf 783720897659125804) (lf 14295670937) (lf 14295670937)) (node (lf 105015642742935) (lf 6715398556030482104350) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415315) (lf 8781325797102559870990) (lf 135804250415315) (lf 135804250415315)) (node (lf 139654890217690) (lf 130855977467986) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 8043492070650799079562) (lf 7379454313390888255504) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091053) (lf 7822320299542938452008) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 129752439291926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297))) (node (node (node (lf 22541129293829) (lf 3359055) (lf 22541129293829) (lf 22541129293829)) (node (lf 128105521160357) (lf 7379508360984463310872) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860593516682) (lf 9298059835337991585850) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712016041) (lf 8781596025174830497828) (lf 16712016041) (lf 16712016041))) (node (node (lf 9961593105863934074890) (lf 3187075) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 102816619602099) (lf 7822203199355556839452) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 8781596009781667708936) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 137454523727976) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252030385236410391) (lf 837769590745808950) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 9076545759876487626766) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 9076707920249398837318) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990895282651873420) (lf 7822347307946563190800) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325175) (lf 8043744278822639026216) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 134150485868566) (lf 14832853149) (lf 14832853149)) (lf 3391773))) (node (node (node (lf 900812294115631236) (lf 3539285) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304007577765) (lf 7896044216647034552344) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 9298122900026426048596) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 111061815083046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605750796) (lf 3441023) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12148170917) (lf 8855337961075482624028) (lf 12148170917) (lf 12148170917)) (node (lf 119861130453138) (lf 90169349013516) (lf 119861130453138) (lf 119861130453138)) (node (lf 1684412239320891446) (lf 134152364916786) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10268893321) (lf 1144024264971190339) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 9372080983420424912926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 8560090969007209201678) (lf 16711885013) (lf 16711885013)) (node (lf 1148555360443678942) (lf 9224444021117626990696) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122608365592719) (lf 9371648634557661675544) (lf 122608365592719) (lf 122608365592719)) (node (lf 614467) (lf 7822239238048180518958) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 91269800181786) (lf 8523603999) (lf 8523603999)) (lf 3260711))) (node (node (node (lf 909811796654784651) (lf 3162467) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 105015105872015) (lf 9298086838244058185752) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 82472499068936) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438324303) (lf 1622086) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 1116978477548462108) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 9372080982320913285148) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716114) (lf 135249326424076) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1121531563521933496) (lf 9224443991430813040690) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404369013426366930954) (lf 5829855753602429288464) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124061) (lf 7379517376979811090472) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 8781713106670514438158) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 810742502202318980) (lf 9371657641756916432920) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 8855392014166615818286) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585318752055656528) (lf 108861986488346) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3391797)))) (node (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 6715398552731947221016) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 7896161326730020814902) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630375) (lf 130852890460196) (lf 1630375) (lf 1630375))) (node (node (lf 7527046286980775231620) (lf 3539313) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 9297870667660967264284) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 127552476479496) (lf 5436465169) (lf 5436465169)) (node (lf 132507057856689) (lf 130855440597066) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295670917) (lf 1080958476085649452) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651925158) (lf 9371729702649489375262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 6125012664882062114830) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654822838458) (lf 134155988795496) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8043618172539877081226) (lf 9297915697060171284496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228309039) (lf 9150485872852442087464) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 137449020801046) (lf 6241869909) (lf 6241869909)) (lf 3277079))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123428) (lf 7379517368183718068248) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249052440094493458444) (lf 9298086864632337252424) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835670185) (lf 9224480012531250675748) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 3277179) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266796662930) (lf 7379517370382741323804) (lf 102266796662930) (lf 102266796662930)) (node (lf 8855378520966094717072) (lf 9003083039456151584776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 137454792163436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 927843783054745658) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 9298059819944828796958) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 108861181181966) (lf 5973401625) (lf 5973401625)) (node (lf 1139544861982818492) (lf 9076843028238220197958) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 34636696838159) (lf 9371900831738748370960) (lf 34636696838159) (lf 34636696838159)) (node (lf 9371806279240076607646) (lf 9371909852132142661672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 8560199059796312801302) (lf 16980353229) (lf 16980353229)) (lf 3359007))) (node (node (node (lf 1006739467) (lf 3539287) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 7896107267041817853976) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 9372081013107238862932) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091597) (lf 135251071254566) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015053) (lf 711647910458277904) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058213) (lf 7822347314543632957468) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230546) (lf 9076536751577721241612) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712130743) (lf 7748524321546269409330) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507017) (lf 963883575726948419) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276699) (lf 6715398561528040243240) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 115458251046926) (lf 16711884953) (lf 16711884953)) (node (lf 1148553160883421374) (lf 9224480053213180903534) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999903581552459918) (lf 6641539518842936737816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1468216364308684866) (lf 9371783754641110941742) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070879) (lf 97866870046746) (lf 14967070879) (lf 14967070879)) (lf 3375405))) (node (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071953480082833550) (lf 9371900836136794882072) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439695047) (lf 8781388844198808289288) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503584176538449985582) (lf 1933420) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161436819) (lf 837756396606275614) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 6715371534432717832222) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 111060070252556) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979483) (lf 129755660517446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008792731) (lf 7822104113566684741648) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 8043600163634562908200) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 84672461881366) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 1368103) (lf 6715371531134182948888) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593320968) (lf 9298239972726016966702) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810649) (lf 134150754304026) (lf 1810649) (lf 1810649)) (lf 3359035)))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 7600842268271616311320) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 9298239977124063477814) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 9076599815166644076580) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3228023) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 7379454319987958022172) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 137448081276936) (lf 5436416017) (lf 5436416017)) (node (lf 1085497268139327664) (lf 127557442535506) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954862087250788484) (lf 918829986596020270) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9076653868811560468630) (lf 7822239229252087496734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8560027918612425900046) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 134156391448686) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654468620) (lf 9371729694952907980816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8523341871) (lf 8855364989270316662824) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 8560090973405255712790) (lf 8389369941) (lf 8389369941)) (lf 3408153))) (node (node (node (lf 9740205143287027277828) (lf 3277139) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8560118009301034107016) (lf 7896026202248525037592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629963) (lf 9298122893429356281928) (lf 130306960629963) (lf 130306960629963)) (node (lf 7315742795) (lf 111061815083046) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394321764490) (lf 3416479) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538661834789) (lf 8855256896282189807644) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157712302146) (lf 82472767504396) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 138554908508340) (lf 135256305746036) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 963857191877664914) (lf 1080966172667043898) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622837) (lf 9371873817837565493278) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 129751902421006) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544365527102) (lf 9076897071433748742214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87421577519247) (lf 6198808653873847435288) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 9003056025554968707094) (lf 6376087639) (lf 6376087639)) (lf 3178789))) (node (node (node (lf 5033287691) (lf 3318163) (lf 5033287691) (lf 5033287691)) (node (lf 1062952877965025420) (lf 9298059816646293913624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 9372081028500401651824) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957301805228) (lf 108863597101106) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 936845489248256140) (lf 783709902542848024) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 1531287651155116117) (lf 97865930522636) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 13872496543863466164312) (lf 8560199075189475590194) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1080980466318344259) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 9297942731852075089960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626072694859) (lf 137448483930126) (lf 67626072694859) (lf 67626072694859)) (lf 3219847)) (node (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 7896107279136445759534) (lf 13893181639) (lf 13893181639)) (node (lf 17114587343) (lf 115459056353306) (lf 17114587343) (lf 17114587343)) (lf 3506477))) (node (node (node (lf 95118293049483) (lf 3309929) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 9298122867041077215256) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 108860778528776) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718415) (lf 2048122) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147990675) (lf 954849988058832926) (lf 12147990675) (lf 12147990675)) (node (lf 101717107957911) (lf 7600815249972386922526) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907479) (lf 135249326424076) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827243499579) (lf 137452242026566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102814874558603) (lf 7600761199080276983824) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107381) (lf 9371765736944066543656) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 91269531746326) (lf 138003676356763) (lf 138003676356763)) (lf 3178761)) (node (node (lf 1324087979945549858) (lf 7600815246673852039192) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107132035209) (lf 7896107282434980642868) (lf 128107132035209) (lf 128107132035209)) (node (lf 876611) (lf 9076843004048964386842) (lf 876611) (lf 876611)) (lf 3440961))))) (node (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 9150341748868272947224) (lf 12282355879) (lf 12282355879)) (node (lf 1044953874766045320) (lf 8043681236124437119030) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1908935) (lf 97867541135396) (lf 1908935) (lf 1908935))) (node (node (lf 112711552868493) (lf 3244399) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 6198817663272125448220) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 134149546344456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 130855172161606) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295474329) (lf 1144001175226966046) (lf 14295474329) (lf 14295474329)) (node (lf 100617327796375) (lf 9150341752166807830558) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 82472901722126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140411) (lf 137452510462026) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120409073901723) (lf 7379409277394614468624) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 111060741341206) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303))) (node (node (node (lf 1351813) (lf 3440973) (lf 1351813) (lf 1351813)) (node (lf 97318121808009) (lf 9150368770466037219352) (lf 97318121808009) (lf 97318121808009)) (node (lf 981897982156300426) (lf 7896107285733515526202) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712081641) (lf 134151425392676) (lf 16712081641) (lf 16712081641))) (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378131176279400482) (lf 9371702679952213475356) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448465) (lf 8560199052099731406856) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 129757942218856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836387863) (lf 1116988373153112110) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639543) (lf 7527172388865490616350) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 91268994875406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067180253) (lf 137455463252086) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345243) (lf 7896107262643771342864) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 8855392010868080934952) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 115458787917846) (lf 14832853205) (lf 14832853205)) (lf 3277083))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 9371765728147973521432) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1062970472298815690) (lf 9150666037728258162766) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 137450094542886) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 7600959364060951412764) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380739747986) (lf 84671790792716) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69826975031351) (lf 115460666966066) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056277933662230) (lf 954873077803057219) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 34638576115739) (lf 9371909846634584522782) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 7305712371992677990414) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824415) (lf 8781713156148537688168) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592731) (lf 7822122132363240767512) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515697) (lf 9298122878036193493036) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 90170288537626) (lf 6376054815) (lf 6376054815)) (lf 3162407))) (node (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 11142328850567662002190) (lf 8043708241229526974488) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929465358) (lf 78074452492296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 130853829984306) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1466515) (lf 837755297094647836) (lf 1466515) (lf 1466515)) (node (lf 34638307680295) (lf 9371909845535072895004) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 127552744914956) (lf 16443416787) (lf 16443416787)) (node (lf 136905641238745) (lf 9076743938051301589042) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738707979) (lf 1135039055815114819) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 7822230227550390878248) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 8781695092272004923406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293443)) (node (node (lf 10773132748219717271556) (lf 8855148807692109463576) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729796874311) (lf 9298086850338686091310) (lf 57729796874311) (lf 57729796874311)) (node (lf 761945) (lf 135250265948186) (lf 761945) (lf 761945)) (lf 3277107)))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 7379472332187444281368) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081278475) (lf 7896134305132256542774) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958055) (lf 115459727441956) (lf 1958055) (lf 1958055))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 7822131141761518780444) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 7453286321284087955464) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107185) (lf 115462277578826) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147990661) (lf 900814488306475052) (lf 12147990661) (lf 12147990661)) (node (lf 135802505322647) (lf 7379481342685233922078) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 9002686725987477143566) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654890217658) (lf 134154512400466) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 8043618172539944263826) (lf 7600815242275805528080) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091037) (lf 7896107275837910876200) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 130851950936086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490065))) (node (node (node (lf 40133315338245) (lf 3408207) (lf 40133315338245) (lf 40133315338245)) (node (lf 128104447385737) (lf 7600869289869380583448) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 9076743930354720194596) (lf 15638012073) (lf 15638012073))) (node (node (lf 9961593105864873598986) (lf 3195259) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 102816485367955) (lf 7895990175650529263644) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948553) (lf 9076743914961557405704) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 130857722298476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047977422454807) (lf 1144014369366499382) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639513) (lf 8043681222930297585694) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 9224119712466432475150) (lf 5973401685) (lf 5973401685)) (node (lf 1139548161054703804) (lf 8707908146763358076998) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 9298086833846011674640) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8855401018067335692328) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 135249997512726) (lf 14832804045) (lf 14832804045)) (lf 3440925))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577741) (lf 7527172385566955733016) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139655) (lf 9371909876321398472788) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792233005) (lf 115459861659686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750792) (lf 3473791) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573477) (lf 9150485866255372320796) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 6567779557548658819084) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 135251876560946) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12416393367) (lf 1080976068271767619) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 7379472340983537303592) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 8781451897892126474254) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443678910) (lf 9076870070726705397868) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771350710796430) (lf 6198817661073102192664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 14967070935) (lf 91269800181786) (lf 14967070935) (lf 14967070935)) (lf 3309863))) (node (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 9371873814539030609944) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 84671522357256) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 1654858) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161207443) (lf 756691603313459230) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 6346436652957855711262) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 137448349712396) (lf 1761367) (lf 1761367)) (node (lf 1121531562716496056) (lf 111063962566726) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10404369013426501148682) (lf 6420151563962208682000) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107771) (lf 7600878305864728363048) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 9076870019049658892302) (lf 138003542139083) (lf 138003542139083)) (lf 3391749)) (node (node (lf 94569275629700) (lf 6346436649659320827928) (lf 94569275629700) (lf 94569275629700)) (node (lf 12101532535098593321030) (lf 9298113871936450363438) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827037) (lf 115459056353306) (lf 1827037) (lf 1827037)) (lf 3424565)))) (node (node (node (node (lf 2483101701) (lf 3539273) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 6862972505321892069400) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 8855392018564662329398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365787725990) (lf 135250937036836) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 7527046286980976582788) (lf 3178869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9371657643955939688476) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 130851011411976) (lf 5436448841) (lf 5436448841)) (node (lf 1085498367919587536) (lf 134153975529546) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810733705035399300) (lf 1135001672419401772) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361651925142) (lf 7379508364282998194206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068499) (lf 84671925010446) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 135255500439656) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 7379481334988652527632) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9298059825442386935848) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 97866601611286) (lf 8389369947) (lf 8389369947)) (lf 3293463))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 7527091320773662916632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285802504204) (lf 7896161336625625464904) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1117024664621220008) (lf 97867675353126) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 96217938911371) (lf 3342715) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 7600878299267658596380) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (node (lf 138555110105300) (lf 134156391448686) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118209782161559) (lf 954865381221621818) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 7896134291938117009438) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 111060204470286) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 9076861042636729712710) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 9298122862643030704144) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 9298140890235679752232) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 8781559988681230073878) (lf 14832738461) (lf 14832738461)) (lf 3440927))) (node (node (node (lf 1812045835) (lf 3359067) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 8043681219631762702360) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 9298239994716249522262) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 8781541983078813581350) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059469) (lf 783705504496336912) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220149) (lf 7896134290838605381660) (lf 16443220149) (lf 16443220149)) (node (lf 1531274456747122770) (lf 91268860657676) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1144050661371592886) (lf 8781541989675883348018) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12416393353) (lf 1080977167783411779) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610995) (lf 7379481348182792060968) (lf 138001528610995) (lf 138001528610995)) (node (lf 9150562459341049888920) (lf 127552879132686) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3162371)) (node (node (lf 999903581552427150) (lf 6715326495137909162008) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1468220762355195970) (lf 7527172397661583638574) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967038159) (lf 1261594) (lf 14967038159) (lf 14967038159)) (lf 3391789))) (node (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731410574) (lf 8043744270026546003992) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 91268592222216) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 1949806) (lf 17114734831) (lf 17114734831))) (node (node (lf 10537345171) (lf 900806791725080606) (lf 10537345171) (lf 10537345171)) (node (lf 93694038668630720082395158) (lf 6862945487022662680606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 115458116829196) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 130855172161606) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194837147) (lf 7895891089861657165840) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 84672461881366) (lf 138003676356819) (lf 138003676356819)) (lf 3514795)) (node (node (lf 30239724216359) (lf 6862945483724127797272) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 9372026949020989390894) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 135250265948186) (lf 1810641) (lf 1810641)) (lf 3350935)))) (node (node (node (node (lf 1122437) (lf 3260747) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 7822203197156533583896) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 9372026953419035902006) (lf 113813212455051) (lf 113813212455051)) (node (lf 66527500509225) (lf 108862657576996) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 7600815248872875294748) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 8560181037701221892104) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 130855977467986) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519223940) (lf 927837185984978990) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515577) (lf 7896026205547059920926) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 8781388847497343172622) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675216444) (lf 135255903092846) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1279072875734867994) (lf 7822239221555506102288) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8523341855) (lf 9150512894450206359592) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 8781451902290172985366) (lf 6241820701) (lf 6241820701)) (lf 3424537))) (node (node (node (lf 9740205152083120300036) (lf 3293523) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1417261) (lf 8043600154838469885976) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 9298239987019668127816) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255299691) (lf 127554489745446) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837190414786698) (lf 3441021) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64325524299827) (lf 9150404801462079504412) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157846519874) (lf 6051225687487578062860) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2023543) (lf 137455329034356) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198226) (lf 1116994970222878778) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416524441) (lf 7896161313535881281566) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 130851414065166) (lf 5973286937) (lf 5973286937)) (node (lf 14093884494345342271550) (lf 9076843030437243453514) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 105014032031895) (lf 6420169582758764707864) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 7379535393577343860780) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 9076870023447705403414) (lf 6376087631) (lf 6376087631)) (lf 3195173))) (node (node (node (lf 5033385995) (lf 3375457) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 9371846792941266337816) (lf 1433647) (lf 1433647)) (node (lf 61029271330831) (lf 76974940848136) (lf 61029271330831) (lf 61029271330831)) (node (lf 138554371571884) (lf 111062620389426) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 936845489248256136) (lf 837753098071392280) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339772796967) (lf 8855392004271011168284) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 1146892) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872496543863466033208) (lf 8781560004074392862770) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738724379) (lf 1117009263874179139) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 9371729708147047514152) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 50033349713947) (lf 9076689875064563744782) (lf 50033349713947) (lf 50033349713947)) (lf 3227907)) (node (node (lf 1351717) (lf 7600770210677578252312) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 8043681231726390607918) (lf 14430052551) (lf 14430052551)) (node (lf 14966972575) (lf 127553684439066) (lf 14966972575) (lf 14966972575)) (lf 3359023))) (node (node (node (lf 112710479093899) (lf 3342697) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719401) (lf 9371909843336049639448) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 111059801817096) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 111063962566726) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295474323) (lf 963857187447791646) (lf 14295474323) (lf 14295474323)) (node (lf 135802102669491) (lf 7822176178857304195102) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 137448349712396) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445885018) (lf 115462277578826) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120407060603019) (lf 7822122127965194256400) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107373) (lf 7379535391378320605224) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 91269531746326) (lf 138003407855819) (lf 138003407855819)) (lf 3211529)) (node (node (lf 1324087980348203042) (lf 7822176175558769311768) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1044953874766045382) (lf 8043681235024925491252) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 876579) (lf 91270471270436) (lf 876579) (lf 876579)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p28464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65c0d8815d024602647f08ec702be3f447f48ff50232276c2a584a91c72101c11089ce9feb04340ad8549099217c42fa85530b122cba7f4c09903a20ebc2f885d50bbe056c511809f14cd3f460ae81cf1fd23f840ae8fd10232276c2a584a91c7208842034fd185aa3f447fa4ec782463f8416a81b102ba02647f28fef1fd2048c7f082d51fca0f047fb82211d8e04644ed8ff98a9612a42034ec7824604340ad8549099217c42fa85530b122cb45928b2b165e0e8425c861316323b1c1778f109fef08ec7fa862f13b53fd6086815b0a9213242f885f50aa616245968b2b165e12e47274fef813207441d283af0be2177c0ad8feb9496027c50b4fe586ba073c7ebc9d9115e2c925dbcaf7067e2762581c7b307761ddc400424b8496095412882e30006065c0d8802f005600b40648099002a00a40098ff3024605740cb8fe502be0db47f58fe105b207ac1e48b031c723fbc1c88bb71da23f5c1044b038e6a17bc2d581d116053fce1698117067e07c27f6c5b50e692ede0918bb71fe63fb41708ff115e93fce50488af172d3fc62ea81d09fdf0eac7f44bb7976e2dd41708fec9fcb3fac7f283bf05a6073c08b833f15ed3fae1ae8785077e3f840f58fe995f222bc4e74fe787420d727f2cfe103d627dc4578b7e9fc70b4c10e81f09fc3045c4168f849fbb2c3c45789d29faf0ec43874fa39f461e4a7eac2c907913f4e16682b285c7039c00181970246005c014801305c53f4610d83c8915f154c0ad4785874a073a17fc7851162206a171ce391c120b341588f85022e0bec4164003836200ac016801505c60bfc0018cdc8f933e8c3e44809903a20ea205c0af0eca2022001c0031fc90bfe171802d005606c420581970246005400b802900260bfa441cf5b1035213e1bd8fec85ff33b466680e7059a0ac47c2811705fe20b62a7815a8f2b1f2c3b2c89f0f0d0b8e0d882e304ca1d9227ac5c50e7d13c627a84f10bd91d96016802b08161d8673b87598c1639ea280c51b0999117e074801086970d2c7e888c90fe9102e00182f51fb90bc60328e6e85c73f9c0cb81b1005600b406580c5002e004c001800105c6166417881fb0f961f343b087650f0e1e54057812f0b7e1034416845e85e300b40d8800300021404016802b036207e417a8fe7032e031400b801305e2117c22d84571eda39b2178c02d0006102c441875905e1102e427837b05c6005c00a80c9005a00ac0d881f91fd622bc20586529edb18343088eb8915f166400b8015019200b401581f91fd60bd40cb800303f600ac06580c5002a004c3e687650f2a04bc7eb8fd300ca3a643088e7e909f0b8c2cc8015019200b401581b103f206847f487ac85e31f1c0fd42e3819200b401581b103f23f9c062800300020bc41718501815e1e1c3b087cb03f50bc617882a1032e005c0098003000207ec3e4875d0f4605bc1b68fd10ef61fd41a5863b0c86117e22f808d1fc6023a22fc0651fc20b3470642e3805a06c4001800105c60db47ea42e3805a06c47f3800300023f5400a80c9005a00ac0fc8fd10ef6231c42787f505c60bc47f682f505420014001834b115e117c22e81fb0f921f343ae876510721e5409783bb0ff61dc43d681a10bce167c28048af83f20bc417a80031fde1bfc7b688ae9fdf172439f4fd59faa05ba7e8c7f91fa13fb62d283bb03421fec45e87ac9fd70ddc12387d71fd31dc43fd8fd09fcf06c4015802d0006396c7f2c2eb1fb93f8e73a8255088238327f0c0651c1a3a4c7efc25503e5207e002800102de1e9c3b2881f08353f7609687950eca1f340fe4fdb90763f6644f88b2905b18ec31c8fd908c220b4417877b0ee2217c42c85ed09e215927ecc4f909e615942f688571192217a7e9cfd3011d3f5e2e1845709e617b44308771104a10d43294fd59eda1e8a7e9c42f0ca53f4617182f107753f3e464884e9f9b222c7e5c8c910593f2645688829f8f3e5c0fd486f90de1802280c4bd0a013f163f687711f871fec1dd41f9800607e40968fc18f9a3efe4448794901b21744064f739ee6106a3afc75f00113ef60308fbb804600427dcc0e700211da600487678ed21d9a3b6c76d0fa13ede3e883d91f6b1db44074fb3879e3e9a7d8c8b10f093ebe28e81429f0f076c7c381fe9f07076c1768f831efd3eb6406885d0f9d3eae01380109f530f3c27b8fa787b212fc7d2c8071f4722c441c481d913e20723abc75700113dfe0ed8f7e8f8b1db43e24fa1879e12f27b3c0091ece07a27c7c1db1f1d3e7e17684f71f2520fe42e883e90e721cc3004f9d8c0212f4439c8731f37222441e4f99804e07ca7cbc6010f9222c44374f9581c600427c9c3cf097e0aac7c8c83f10ba1fa27c7c26503fd3e3645887e49f17083c0fe4f8983b60bb47bac6011eea0aaa7c3c7c90eba1f941554f85804e047a152c1db05d60a927c1c1ff1f033d6c3f242a59f020a92153c2a71f031f943ae87c903f93dfe17682aa9efb21cc3004f7b915a1ef27bccf771eea18027bbc2c105513dd643987e791121f9a7b9c009103a3dc644f875e9edf034c03080be9ed73dac20d482190ba208220ccf6b08313db63ae87c903f53dae7b0881c9ed33d8c40d4f678f7a22b43ab4f6580c200427b1c8b1100d3d863b0887190e218027afc51d09993d7644f88709eb722c43e44f5983b607fa7abc1dd054d) (ReplayFast.packedGroup 6 0x166c32687dc9c3701fc0084707805200ac0178123005a273c4dd838707920a3c7ee829d13ce005c0898fd713a2278407e815d00020dac1bc89d902d227ac3d185b90eba1e4c097812d09de3f9416882cd0e621324384870713ca27b425c86690d8e38b43058e2e835306c40158029002e005406580c9005a00bc0ae800304b62a2c4dd80131c360e2c0d4900c905714b42a285510a96278c4f489e106561a942ce815e8fbb092421b87dd10d220aa70dc0c9005606c40018029002e0054065802d005e057412d8a8b13aa26ec4ed89cf0246031400983c9052a0a7414789d113ce3f741b8809f13be1f563ea8ccf035a164c2d985b70b7227844ee89eb0d4e193c12487230fb622444604ccf8356333a3eac371002a005c00085bb0ba217742eb89e513da278c1ce86691c3604b43c9875d0f4605a437e82470e7a334c3ea4e1b86421b1c66bc3bb0e7e33563fc8cd39192231a667c4a313aa17ec29685450aa2152c4f189e9023a2784195800f01d21a940af80910b2a2794665c41d0b112c9e4588792951700a400b801501960324016802b005e05740d8800304b6048c04c81cf03a20ebc2f885f30bbe2c2c54589f1013e27f2585ca19013e294257bc6c30d8e29ea545c0290c5e101a41dc36906420a8c7fb47d99452027c53746a1942a027c51c44fd9426027c5174403937e027c4e2425b824602640ad852d0be217d42a785530aaa15240e88af9165a2cac5998a8b020a2c5c352832b01f6057c2cd859d164e2cd41c783c9035a0e440458b0b06e2092e7e282c482bf1374422877110c2229c2f684fd0dbd03ee14a8b0b06e20b143f787730fb2091a001c1b102ba048c015802d0192026400b824b0de6000c18f83bf0786073c07d89cf06720ccc4ea89d71ff60d845db40fb87860efc19f8ffd06c22bda001c24b000606c4091802f005600b406480cb0132005400b80290026057c07d89cf04b6100a25ec5510ddd100e4ed8015002e00a400984bd19a21a841e083bd032e07ac4e8901108060462350c6f3032e057408b812119b203a42a58cd119ee08842b0840713ca17cc2fb858a897b005400b84bd19ae0b2c1be82d513b20d2466744bd832e005400b80290026001400081170242039c07484cf0d42333c66983490ac212f43d2c16f10761b7644f87a48d4305740f98ec70692337212dc0290056048c0af81b1005e004c00b8015018a032c016824b01f6276c12d86a1077a3824379815d059a0d8c17189d88d43065c08b800f200a023a12dc0290056057c01781970132005c12d8e0902ba0b541668fe505c70d2472d425b805600b44e780c5002e004c12d8117001e039c04682951c360f241a4837f13b1096e0f9829504a20f2207dc6f3032e048c0ad80fb0a5a17d42a785530aaa1524171811f15f22cb45958b33077a0f042cf825b047a1864350869f09ba21143b88861114e17b427e86dc8d431cc471386a11669096e59586f305b21cc459a86a11cf1092e00181b102ba048c015802d0132005400b80130496096c1df81cf2002332c4e78cd9043a3342665c3c707860cec19f833515ea3fa40f680e7199633546675001832e40041e383c306760cfc7f481ed19a13fa60f8825899ab0bbc3098cd484b7092c00181b1024600bc015802d0192032c00a80170052004c0af8fe9077a0f0412d80fb139e276c80789d1201a40461bb80e701d204044f0859f03421ebc3d887730eea211c3ed88290492404411e82db0c6a1a7c4f4853909b9404632382d919b2088480889dd086a193c67b855f13d627942d58734a023191c2548fed0d3a279c32589eaa01f3f840d8812301f6276c0cb900f0241096e0098029002e0054065802d005600bc001824b0246057c0d8825b139e276c0cb8119201f3344201c54b19b2088430a8402a0170d5c18182b484b7065c091815b0a5a153c2a98549023e2be45968b2b0b3e401c585837704b5401e0f58cd09fd306c4091900701f6273c8058fe9201b07cc668500b81f6276c7eb89d506e6335c1c689eb0b4a06843d9877711861c7c34f86a70d4627844f4854b201318d43785007832e0b8c4e781171fd3335c666c2d51999335e66b83c9043633327f0c295070a07ac12c42e3832e048c0ad8fe10a5a153c2a9854916162cb459583770b3e096e0d087ad0f5e1dc43b98861108e13c426b424b800606c40ae8123005e00ac01680c90132005400b802900260b8c1258fe904b53fee1b98ffa84b703140cb800f011e023404c815f04b603ec4e789db0782065c80281eb1fe5401625481210a961004801c607080d03ee0ad80fb01f2154c1b98b1684b7065c0ae8ec706da03ec4e789db052a40141c281eb2006040412d823d0cae18d435b5005895204842a584071fdf182471c40fb82b603e407d85530aaa2c5c5958b330656167c35281a1058a1ebc45587ee82bf057404c815f039d3fa618f83bf0786073c1ae8bb706da3ff44e78339066627547fd89d682bf05747f7815f1fd1400e0f5838505b540064e78fff8672045a7fec36d063e0cec19f833515e62bd47fdc2a307263fde7e282c28497092c7fac0171c113fce11e860904653f860ad854f0aa6047c57c8fd7870a0a541e44ec7839e3f941bf8fd684970b8c0018197005e00ac01680290026092c7f98ec69fa30b4c0f94ec7832e03140468065012e)) (q (ReplayFast.packedGroup 6 0x1fec1dd832705c2281c1a685510dfa1bdc2fd8a030b562822201c24707660eac1d283bd072205d40018123005e00ac0648099002a00a427e87d50806177c37c81d088070ebc1d583a507820e4420147d59386297c5248a3506da066c3d587ad0ef61dc43fa87fb07760c9c1708a5b069a1bcc37e86f714ae297435885ab0e611be637c80e50a96004c08c46f9805218be31786f888071a845858feb08060db40cd87ad0ee21fec1dd83270faa18d411e855105b240223eaca6b013e289a27ec247075e0eac1d281750056032404c801709fa177c09181d10f5f004c3d1c0e5022d1be625183dd080913f63508feb080613f41908ffa848f048c04c8013039e091c0b8c17102e600422dec2b30b790c4e18b86130625091e091809903ae17842ed85d50bde16ec0ba8003005600b406580150df2091c4de8a0b140628042cc8375033a27fc3d587ad0ef61dc442b88610bda13c42998567140e1bcc37e86f50d6627dc504837d0e61091e0098017002a03240158123000605d437c8099039e075c2ef8fd7048e03147eb875d0f2733341e4475d80c60232123c28f08061d741bb819b0f621dd43ed82468ebb283404f8a108df3048c04c81cf01ca1be2383c77910d51be60098175022d1abe35787308b7b080418941a98c6a101430886ee82ef28d45168393149105d60018123005e00b406480cb0132005400b8029002605dc18f83bf078e0cec19f8335039e075c2ea85db0bbe17840d48175020e16f437c839316ea2dcc1ba8b708df32e145c38375170516f65b58b6706ea2da20d4c02d0006032404c8015002e06a42dcc2710c1e09da1dacf8d0f250ba63b988a8858706742f687ad117a21820d4c1a9076a0dcc0cd87ad0f5e1dc43b987fb0fde0eec16182e909732df41ce8b54876b2a7c04f8a9883532d4c04f8b6482ef048c0ad852d0be217d42a785530aaa15240e881d701ca0e441d283ab035205dc082812f876a0edc25c8595025e2ff441d8c0489732ffc41d8c06876f2fec41d8c02876b30946138c2906eb165409741a9872206a45bf8b9516da2a741b6832704672c0c0cd41a9823e0f041c881a9156a2b3c56283271fe607ac554836b0776091c3fd88bd0fad06a61e081a903361eb43d787b10ee21dcc3ba8861108e1f6c7f981eb0466167c26b824709e22f0a119c247178106a61e083bd076e0db41bd8377184a309c6158c2d177e167c0af81eb0d3e08cc16d900b0e6105a62c985ad0b6627944f0812f8b7a12e2001c0cb019200b401581b1000606a404c812302ba0efc0e783b5139e0d044f48001002e0ce44ea833313ae0e4c0b487a30eba1e4c0978533176e26ec1e1831f06ea0bcc35289e101fe0ac41ae4393872620ea1bac0cb019200b401581b1000606a404c812302ba0efc0e783b5139e0d044f4833913aa26ec1e1831f002600041b8837506d227444f58169086a16e43d189dd035a1d7403e8793025e14cc34e89e10d4a166c0af469d81fe00421dac3c3063e057400b800106760cfc19a8343150e2bd45798b07020e2bfc352853905e60dc41b48aef02d210d43d18afb0eba166c3c9815f025d0bce16287ed0ee21fec45383bb05e61b7a0d4c3b503520f041de81b1005600a400b801501960324016802f02ba000c12d8a8b1376276c4e780130226278437c89d10e0e277434e83790faa27ac3eec5b903591a762cd8e2713ce12bc319869d0c8e1f723eac0c50e0e004c0148017002a00ac01780cb019200b40ae81b10006096c54589bb139e06a41da86f9012201940d5811313c227742cd89d1024600041b5837913b205a44f583a707461e8c4f68fdd0eba027c3c989df025e171425c89e50ba21c242c64707836200ac0148017002a032c064802d005e0574001825b1516004c4dd81a9077a0ed407e8e1a8df303f40f58e2f19a110d62db808b03590ed60148017002a032c064802d005600bc0ae81b10006096c54589db024606a44ea8e2d1fba027c4ef83c1077a26ec4e780c500260ed44e88371086a1f544f344358c6607cc11e43b583520ef40d8802b0052005c00a80cb019200b4017815d0006096c54589bb1d8e27841da81ad0b2616b42db85b913ca27744f58fc50d4e200437c871f117e23043b98775108e20a426d855f08690ed60d8802b151600a400b801501960324016802f02ba000c12d8ec713c2276c09181a91c5a3f7404f89df094626ec00081ab011627742cd8fc510020d1438389ed076a0b7409687930eba1e8c0b585c10972278c2a28ff78bae17ea25cc52f097217b426b8fe590c2211645e88448e0f0e441d6870690030e4400089d902d20e841d387a313ae27b43ae83210f260eec09788010a5e1714433c77710ce17b2716c3a31c5a27627e2c59b03520e445458029002e005406580c9005a00ac017815d0362000c12d812300020da44ec816907420e9c1d187a313ae27b47ee875d013e1e4c097852f0b8a1b1c2f6885f10c21dec3b888c7104a1cfc39d84350c7e158c40f4ec783520ef40d8802b0052005c00a80cb019200b4017815d0006096c54589bb002616cc07f81ad1c5f01f40084e2d87220ea4383c83b13ad06a60d8802b0052005c00a80cb019200b4017815d0006096c54589bb03520e1c4e78099002603f408989e11fae27441e4829d13ce1c1c71389dd1c3716dc70d81ac9c4f) (ReplayFast.packedGroup 6 0x1bf420143b787020dce1d083c8854b0e741958295053a27444f383710cd2335a0bac4a302e9091e4ea823313d2275c1c989d90656128c4f18533048e2784352815f06ea164c3c989e4848f27a44eb89e30d8a128c2d985fb0bba1b5c07f8381048e092e0be8010848f16cc0d68dcb002201f40f94233894615440cbc635080d03ee091815b115e041408380f70a5a17c42fa85f90aaa152407d809b036a065c147825b049608cc123832106563022125c3a90b79091e119824b048d096e1c0819c849720ec1db836918121a941254247980204ac613423397f204ac5fe419789fa2f6c5ee8bc917c61a94195815f06ea166c5ef8bd7083a04bc0d18448825f13242c440fb8246056c2a48555020e04144578197165a2cac12d8b1716661a940d2832b01f60dd41e48b2f072206045928369049502360b88003005e00ac01680c9002a023418f812f046627e457c8a9d067606d41238b6284670c7c19c833f145a276c15289c2825f02341e383bf02e2000c015802d0192026400a812f0466273c04d85b913e108ce18f809906760cd411983c7077e16e2161c3c3077e0d7407382b0846708cc04d81b516a6091c54c4233950e2bcc57a8af106e60e5411942a5836a091e1b9823283f3027c04e89d2825f023419f833306720f1c1df8171000600ac0628099002a005c01480130f46045c090800f01ce04bc0478cbf198a1abc10e8270825f152c2548dc7045a101a046c1710006048c017802b005a032c00a8029025e02344fc8af9153a056c0db852d0a9e2e342cf82c2811b04bc0b88003024600ac01680c90196031400a80170052004c45789cf013602744f8808d13f906761d183c8811b128c09188af137a273c0468cc701ca1e8c08c87af00d61f644fd85a3033a1ec43ba8829086e191c66882d503de066e146825c811b048c457819b011a0394114419b89460ea44fa812b140215140bac3db0801023609188af137a05d412389f706da066c3d887750fb60a9400781f901190a9609188af137a05d412389f706da128c08c801100ca07e44f78097049216bc3238446848f0df41ae82cd1b8d05d608b800f02ea07e61468246825f05c4001802f0056032404c8015002604bc2b381f913b6026c0da81b7013a286452889c30f460a941de83b107460ea43ea422980c600420fcc2290ace04bc0b8802f005600a400980e50232152c31783a3031e169c0fc84a30f2717442fd41f98026159c00a87af00c6005c668812f0026159c072811902e208a40148015005600bc3d587af00c618bc1d4825f005a0b3467881f904063362317c1230322152c31741918f261a820c7c191001e063a114c7ab0ace04bc0b8802f0056026400a80170052004c114828f040609c22ccc5cf0bf508a6072812301321e4c3508229031e062c03585d10b3108a606280e502321eb43f78cd10946152c11484068fdf0df41e44599894616623ecc5af08911ebe07280108f5b3f5c3ae47ab8ace04bc3d743f98ba2128c2d4841d0bf6121c24183f904de08ea3c9c09f013a3f7237cc3a3075205da357c1c705d60bbc660861319911a864ef809b143907e617581f9013a28e22b3c0031bad13c6342867285cb04ac51c42a5854a3f5c50742a5851e0ddc0cd87ab0f5a1dec3b888c70ff609c413b82010cc219fc51a8a5f0e7e0b941dd41c793ae026c50a412f82e2000c091802f0192032c04c8015002e00a4009815b0be217e42a785530aaa152409781c71bae039415287d900210a96072811f09fa0e8c1d4818b0dae018c03583e319a20b346788cfd19ea33cc17784ff08ae303a0e3c0290246056c2a9854f0bf217c40b88003005e00b40628099002a005c00981c701ca047c7eb875d09e20a3c27e87d903160d1400a801719a20adc00a821b059a33c41528cd889e3056c2a780e50f26047a0e3c15b0aa6153c062809909e21abc08f81c709f904be091815b0bf217c406280990ace1be41c883ad074e04bc07287d9031504be0ad85f90be2371c09786a1198d04be0ad85490aa6153c2fc85f50fde05d4663808f04aa111c20e812e8fdf331c0f5808c8df3056c2fc85f10d5e1be43ecc06b0b311be60ad80e50be206340c5870b0ea2182c3a946af82b6153c2fc85f109e2047c7eb8cc7011a1a8603285998906183424345678246056c2a9854f018a13f414783b10792375c072811f1fae0b543ae8cd089fb13f404f809d161d13f6594809b17b1071e14781c689e3003c07c8175052a091e1e48dc704a2331a0e3c3c905aa371a0bac08d03e632fa0b8c003024600ac01680cb013200540098175038e0efc0e78171048d100e39d82e199aa0eea123c12301320efc0eb85e10bb617542f785bb0786091c4de8a0b140628042cc8375033a27fc3d587ad0ef61dc442b88610bda13c42998567140e1bcc37a86af1411091e0918099077e073c0728ffe838f05d4091802b005a02640098247075e0b840e389f1013e100c4fe41c785c2048c04c8013038e100e2ef8402838f091c1d983af075605d4001802f005600a43508b0b0fb213f42f885f30bb6071c0d48af70dae37da27ec2e102460264009840382e207421a6c1a319f90b8612383b3075e0eac1d2839102ea000c017802b005a032400a840313f226f450589f713ea27c41b6809f033627f43d587ad0bbe128c3bd87710fea))) (q (q (ReplayFast.packedGroup 6 0x2744097854513c60dd40af89e50b360604123412f894605d41c781a913c5041e0fc86a109460ccc0e383410b66152c2fd81750bba278c4f686d70d8e03fc12585b306720f0c0d68dcb03e601f434e40fb878e0f0c18f833b067e0cd41a1812f036e02740b48b6316da2e541c98b7f020e2e3429c86a505e60dc407d8b4e82d30d0c19a833f06760c7c2a9810702d2128c1c7819102ea2da45d88ba5175a14e43528595080906460958b7516c22dc45bc85950a721a940af4169878e0f0c18f8b9f16ca2dbc5cc85390d4a0e4c1798b8106e203ec5a8412f86860cd419f833b078e0f0c18f8af315ea2c1c1c98107176e2bfc29c86a505e60dc457780fb8586068c7f44091811a05c4001802f005600b406580c50132005400b8029002603ec0b489cf13f2026c04e89f113fa06441c3811313fe065c2f885f50a8a2804095837513ea280c1d480fd07920a34203812f035a108c20e8090832327cc4fc84a3032227fc0cb852d0be215142a88a01140e0dd419586a51406057c2cd89fb083a0f74241419793fe128c1c7817514060dd4500419193f2152c4fc84a30b6617ec2eb8a01025627d41d4819107920a340f68dc7034633420c8c38b03da06946e341698246056c4578105020e03dc29685f10bea15542a48af916c62e345ca8b8f013a1a9419583751716057c5c8859b17121074203812e81f702340b88003005e00ac01680c90196026400a80170052004c07d816913b6026c0da81b7013a2864528828f03220e1c1e4819707620e8c1d4852d14be292451a812b14aa150c2a38a5314b61b0c1b78a5701fa101c2fc85f11b8e0b346f58df705d614446e7826f0911065e1c3828f07920ec41d183a914be292451a812b14aa175c0cb8a5b0d86044c529853906de295c1c784a5094229645278201141e07ac80381a31b8d065e51a8a490226294c0cb81a70bf612942508a59149e080450781a3200d08061b58e26832f371c16c82cd0de237ac11082eb1b9d064614786f907921be41478381040205da0b4c0130052005c00a80cb019200b4015802f02e2023407d8003024605a41c38197036a06dc101852d0be217d42a285510a96064414783c907620e8c1d486d704b60b1451e8a7f149a2bdc1b78a7701fa0a92162c3b107521b5c1c3812b0a66291c52180fd0d820a961a683f88323026c09181911442287c1ba82a51445080e04e81b7036a026410182c484b728ec0958a7084070a3c1c3812307920ec41d183a90406096c2018a6f149628e453586c3064e044c531853906de299c2d685cf0bf612a42578a6114d2166c2f6885f10c2218c3bd87710ee6231c41288a90e7e159c21b425b870e0a3c1e483b107460ea4101825b09460e3c0898533147a29ec53f8a4d14e229dc29c8af706dd14ce0958a3b06ea28fa162c09b024606442018a2102260b1450f44058bda3f9426e42c589460e3c1ba8a22832f0e1c04c82c5032e17c42fa85450a96278c4f0837513ca03f420383f9835a04bc119c0650021065e119819713bd08ce20289d7051e0e1c1e4839107620e8c4f689d90b9214cc11989e90d86044c4f0853907f20dbc4f285ad0b310dbe2ca86fd05cb17b4172873a846718d480486b30dde1a7c35889e10d7e27ac1b786f70b3a08ca299c387051e0f241d889ed080a275c4f186c704061b5c08989e106ea279407e8df7080f05fc00843f98b9212a425789dd13ce166c33385ed0e7e0b96669885e84070a3c31a820304750b160c881970be217d42a2854b13c627841ba89e5054b03f4008817f084604ba0cbc4a30806065c4f141a986ea27920cbc38f13ca0dd408989e082d3004c0148017002a032c064802d005600bc0b8808d01f6000c04c8169036a06dc04e8197035214b42a285510a96101c12d8405051e0a9451e8a7b14e20c84352839305e629341b3819c854b0a3c0958a4314760cac16286a506ea0f240af8a3f0b360fe451b425b94ca101417241a9851e048c29982a5094606a420184050b4628f41c9825b1499168e0958a43058a0f241d883a3148e28cc3608369147e0e3e2d68792858b0cac1b3838f077629143fd86a30ee21fb416242a5851e101451c85a307260a9452545a3874620ec5254533824628bc2018407946204ac51584058752101a0d4c4a303510ede3088404832f026c09181911426128c0cb852d0bea15142a8854b1442289c50f832b0d4a0dd40af8a230b36286c20e844900fe022c00881f3049305ec6e341978946026c0db81b50246065c5138403144204ac0e383b7049217ea1dbc5ad0b66288c1ba8a1e849314cc19585d10bba288c51486c106d2285c1db8295053a2834512837107761fe43fd87fd0ef61dc43b988c70fae22a439f82490acf1a14370436986560da2201c4a30bae0f6c29486050809065e251819682d3004c0148017002a032c064802d005600bc0b8808d01f6000c04c89d502d20a3c716840713ae02340b8802b0192005c2014407851e0806100827088070e4c4ec82a587020f220b4c123018a06440b48fdc84671cec38f88c7119222e20b4c9d5046627a419581690a5a17c42fa85450a9620ac4f1811d13c227ac07286a5071e06b40af8ccf0b36091e21a89dc82d3275411989e9094605d44f18247054a05a42fd42a5865616ec2e885dd13ca27b4360839d054a0edc4ec836986d2) (ReplayFast.packedGroup 6 0x7e4350480180d620023bdc53b0ef51d8e07687628ee3007c3b846a3892e1a8a0f2c1d903c90f5e1e583d683d307640f441e783b2079a0f1c1d903c5105e1e68416882b0f3420a441b879a106a3f0c8050fc1205643488348fef21a440a47b990d21ee2004c7f700111fae3fb87ea8f331fdc3cc47818fee1e023d4c85d0f511e5e42e87968f0721743c1464591221912419c891106520a6448882890a322ac42848479156211a408c8ab10211fce45587f2803722f400d4859917a2162430c88911311e9e44487a690bf22c443d477f91621dfa3ffc8ad112d1dbe45688788c8b2204322460190ea18022f6c8650bd91dae43185ec8eb721842f645c190be17b21ddc7ff0775006e3b7801a80131dac00445978eb600222b2c5c10dea165c2b244bb879e12ea25fc3cf097d223e0ee8f768553077415441fd83b607f20fdc1db03f50f661e583d8907b18fc41e477989361de2124c0210491200e0138fe2886b0e2c21a4707877617b43838802910f068c0c947f98ff20eea442c3bb100a200a43bc1bd017921ce07581bd02bd21b60ed8f8a90d7190c31d8e92907b18e475a479380ce1e4a245c3cb09ee20f2242c6011eba221a13cc48b0be6121213ac275078209e23bec05b0ef91e8631f87a090af0f2c42b47df91921f7a42dcf630f7d215e0ed80c8909707747c9483d8aba3e9a41dc45d1f511f5e31f87390fad20ae00e83dc904b3d8c3f2478990ba1e22409c4ff07b1201e36d86cc9003160421647fd87960f643fdc6cd10161fd644488a08fe3222445a47ed8022042c09e42ab83ba0aaa3dec8b1100e0f561e583d482e307a430081710f7915962b2873b10b621a446847db87963edc7ac47d9913e221a3ebc7051ec222ca3eac1dd1ee9032e1e581db019507fe0ff876780121d9c3e7424b83ba092a3e9c60100121d9c43a47d1860e050a3ddc7051fb612fa3dac0eb037a050a3d9c0e705691ebe1e583d90f5b002440388b10eb51eae43984be8f473e5c0fe47a18e7219d23cfc10302751e4e0de80c28f23206c33a878f916222123c6c8770c011e1e0ed8fc68efb06c405780091ee21e1a3bdc32d02951de6144861d0d151dde14b80dc8eeb174c3aa47738bb214823b8c15702391d8e18282b5074a04ea390c4b3053e037a38fc4a90b5217ea37ec4b101b91be614086868def1ad42d887308dc303d426646b186f61c82357c2a5117104862f083b30c0a1d5208dc121001a046a174c5ed05d206ea351c53707e11a7601381f083430ddc03981a08c6b03a427384ca858b17b41628146819303240fe462f80460f722dec3f50b731e4440288168b4703cc1144567912614e6434878e863f161c2c584210f5d042607c8109002104562d2831f022a1c8a1c7c063071d14ce0728faa833f16941bd8723033e045646188690f65040608081150021144616882b2890f11dc216448381de3d7a21bc7790f75101e16c825887f31dcc1fc4403803e00421fcc84709b10f760758228872722ac3cf438f80461eba1bac7fd077500ae01583ba86df1ddc425436b91921fc21b4c2810d150d360348010865703940464327826e056a18fc37b03410bce07484c885d30a9442f42c58f3e22ac43142c38eea1e32153c88b054b23243da4271830a0042137c7e504b722c444d424b86923dd2124c21f03e1091e3b180088443076c1534203829a038c09f42018ef21e420f6c2d91f31071e4368600836f1dd444741b59122204a0d4c0210021065e3bc87d2832301ac0084081810200420c1c28b093e1a2a0bec8bd117505e62ac84ef099905de3bc87a082eb07ac11a4171915a21b20b4c35b01e20ad20afc067032904be25f8107801220f4444876281ff06f40c640fb915a1df2065cf9703fd03263e88fb507ad0246079808d80ce004203fc5dd0bf500be2d6817f035900b61d2818303a900ae17487fc800700bc015802d0192032c04c80170052004c0018171011a024418f80fb01fe273c4fc809b036a06dc04e89f113fa128c08389ff032e14b42fa85450aa22804503812b06ea27d4501833113e61a940af859b13f61074224808b00fe07b41248010820f128c2d9854b0bf60e3c2ee85d71406282c500812b13ea0cdc1988a0713e61b041b489f7025e0f1c1e183bf04e20bec7f340ff81f6026419c8333020e05d40da81b7013a03fc0bb82c3025f05f40bc801081ff0d041998339063e048c07f819102d204bc1a08a7b066628f41e383bf04e209dc10e867f0dae29fc3618e2882d30d041998339078e0f0c1df831f145e28e45358a630a721a941c982f314960dc40b48a10832313bc095825b147228ac52185390d4a057c25185930b3614cc51b85d1083a121c224867f011601fc36b8a47002207cc360817b1b9503fe19983390246152c0c881a9080628f4518839301fe29320d4c333067228bc51c839301fe292a0c8c54b0b660d041998339025628e45158a4309460e3c2fd8a3f0bba291c360836901fe28ca0bac09906820ccc19c83c707860efc18f89d513ae27a41c98bb701fe278429c86a505e60dc44e8816984e2087412c807d002205e46e340ff81fe092c19983390585041e19980fb024607e40e386a1020e026c0958a19144204be2a28402820f03ec0fc86a10666071c1a0833907860c7c4ed89d513d20e4c5db810713c214e435282f306e2)) (q (ReplayFast.packedGroup 6 0x17c42934ffd81360e6c0dd44998932166c3b54eef879a3bba7fdc0f51ff60ad47f4c785074a075428c8fe89ff703d41d58e291fd707547f4c5d509993f9e2b08fa09fcb094c12683c88def0e2437b409581fa02527f1c06908ee10a27eecf770d3612cc0264fdb85b207c27ebc21b043a0f227e9c47d08513f262a386ea9f8f03ec01f4fc589f212ea7e1c5d109113ee60d1818a9f6f18247314ed380423b4c19d81f09da7012437e8b9e9a9335247db845b08ba3b4a7dbcedf08ae3b5a7dac3b30bc207527d3c5ab0e653e7e39986bc9a93353c6a384551a9102d614880b501b93e662e9870b0ea1194634286509f27038c7d548098aba20227c6c2d30457008411581f09f17183c71b4f77895e1a6a7bac38919a93dc6010821f1ed707bc1c281f09ed3077472d4f618bba1d4a66bc6db19ae18927afc4f711513d762bf84cc9dab116c20d4ec78b521122717c023011d38b61998e269c530eac09c85db03ad0bfe20d82ff015d389e14a837f0791386e0f684ec9b8f13e47d94a11841a07ec50887c681930f2c0644d9b8cb619741c485b50e61335e406887c99ab197c32d85ff89561a6a2fec5ff0bfa00542cb4ccf895e1a5a666c5db03a1332609983d90f32203a662c5431fed33062bf842a997f0e942ea818703a530b63218563083530ae1e68f6a8d8b3d6c7b183d70d8a07f23dec1db05d61ef2614c5470ddd309e077851f09910a16142868690ff0854312887f03f900b62ed802c984b15fc215800f0995303e2d485af0995023e04a808f052e037a1b2c68d0cb90d8e1b183bd06c92ffe00e815517fd19d63638674963f06c41778b1e981301543b44c07841607c2172c5cd073e0b92601c39f0e7927e6437885f13f12726548812513912706544812713813006079858303192ffe069804a8f630b0c3d847a383b61e8a5fec21503f503260ed84ff05ea03225fdc2eb1ead21de03388769723016c5c840ad9f6202b240ccfc910312fe67bd81e696f3017c20d4485890a1e82364cb790d912f8e7be8bdf8fce3d5a07bc0f7011d2226031888897bb008c7dc4bd98046068c072811e97af06bc12f80c2979301a406147d181da1f425e1c1db1f2e3e3a3ddc7390f751eae27d87aa978301ac2c0842a977f139c264489785de225a5dbc05300212e7e010821f009d284e0108b9e8d931ce436446539426194a5d8c2ed0fb52eb610781fa973f087c0f7487f8eda21fa20cc3cd08312e5616e82b7056129ee1058a7a937b26f41ec4b91836202ba5c6c47716d12e2640683d4970f09940fd4b8580b61da25c1c17d0eb52e06033818b010602ea5bfc0e705652df62ae84be96f31fd47be486783b621c238dc2eb0fa901de02a80768cc7198c30046f985021be44458893112a334c44288670e361cf25bac7bf1eb607f25b7c85f0c491ef63b381fc882f105c3de881a8f171e2c5b5c39302952da6032844108512d9e19b86ee877317b43b582c30726033c1dc814a870f06b41c3811c96cb0e040d64b638b4e16325b0c0e71fa52d561c5825c96a70ebc0ea4b518d0a284c3284b4f81de1322599c58301e6132a3d6c7ad07a92cbe01381ee9653030c05e8b258522038258bc6d90d992c3e41f84be9617115420b4b0789ee0f62412c8251ead2c0e0e1826d01852bee0be8fc295ef027c0674af385da07f2577c2f503f92b3e2c180f309992b1617782aa9553074c0614a99870a0a341e44a8b88d23f343444a8785da3d5a53dc2b703e129de1768a0383fa082c5014a6b8fea1f32501ca0303e1299e09d85490a4129860a6811c94bf082c16e81fc94b7039c6cd4a5781ce3b524f7c4fb13dd293e27b83d6949b07cc0f780d514950b86170873c94970ce411d4a49859e0ac2523c4cf0ab23e82521c4ad0eed28fe0128f64946f13bc1ec4a3381ea0ad2518c559099a13bc4f640978fce091a049c0970016024a517c7130e1e0eb43ba47358e2a1c341c18734863b03d41594319863a0efc18c4a2d842a07f2515c4cf1431289e07484e50995288e257854b07fd286e2b685770bf5286607484ca942f1c4c39a83bd0ea9285617a886c94273f240e34a119ef622aa507c0e90999283622b8a07901a0f62501c2b71ead27fe1ad88749013106c4048fa093fb0f041e3831693f720341eb49f98d0a188a4fbc34510e922a62af88a893e70bbc4e949f1899e3e824f7c2f5026522ae10688aa93db11541ec49e985ea3d624f2cb2702651cde3fa873693bb3da420d49d98ab212fa4ebc14d13ab007c02749d385823d5a4e8c6cd0c3e07f2448c8910e79270e1f683d68d571b6c3554881910218024decfa5097523263b488c78fd23d5a45ec0670a650d461a882b286a70d4c1ac83c891770b540f947e39eae1aac3ff87e2916b0eac0eb4077818e01da459c2b7055122c61f283d6915f0adc35d48ad842e22ae00b81e49153106c4048862914f0a041ba48a189763e447ab489f81da0c1c15a489b860e05a244cc01903c9225e437825b0d99224643388d09113068c04a488786b603c41594881907e12ea43dc06710f303ac008487580c6039444343b59eae0ed409848698862105a1eec02507b9219607682b490c7157c25f485d88ae0f6241ac687100b06dc2f647378d9e12fc39b85590e290c7e2d4831e8fdb038c3f6417183b205c23ddc3cf0f751a860ed8f9e83f3) (ReplayFast.packedGroup 6 0x3d8615b86bc83ff0bac0ff4dbb83b2083c8804d9d9b3a03d46dd467f876219fc7b0510981c63432464c2eb1191441e13280aea19f039c867409785d6025a772c0e71dc9352e0738d4a888b110c22248298c7220a2882c6410f19436e31e90daa20717ec50d84e3098944063b38b86a1ff11fc23985faa1fb161481750c9a1920aaa87dc64108b630aa87cc6411d5d43de3208600a1eb161421544858c7e1212847c7cf03f9422e845857b0ade423a879c0e71cb943c63d3816ea11710b4845842aa1df1b6c27d8896a1db0bac7c750eb8eda429a874c3491d19439e0b184be918b039c4624ee38d32333c14f829d009936766ce80ef1dc542be87380ed215d439e6cb80eb1bd5296e0748a5aa087039c72d48298d0a410a207c4f907961f4c300880d107e3dbc20784be8bdb20a42f650e581c6361a871c0e301ca35d2870cd8301de39c26e7c0e51b9d27964f282aaa1bf13e443150dd81ca375a86dc6391d2903460d880af0156098406850d988ae22a286ac0e921a9430e02f90c2a1af03a47474dbb9dc603b46dd50bf836242fa86ac0e31b751fee3fd9044a1a305148684a5b81c6296a869c5df03a528de2268a36a1a30f9402750c381d2430a867c0e91dc523160718d96912b03946ea46fd80921bf4027421982ee23120cbc219032e2252866cbfb1f02429a865cfb1015543260b787a90fd1431e36d84ff05de1ff2862c0e91ce1102e20583d4887713fc1778cc881ef003c21d80f70851430e0728ddca1830f2c22e82650ef942fe27f8132a17b1f3c7ac50bb8b0a10b285cc2eb216f083485acb7503cd42ce6f4863b1bc12c7e27f8b1ea163137c262424b8c76092a5c2c3cb17091a5e2558696a15f03c46bb50ad8c763c82850d0a11ce9429e10790a693cb27943f250ab9f8227ba854c3490f49429e17581fca14b038c6c55093901e210482e4fa589f23e9484950a381c63672850c6391ced427e0718d82a13b038c6d5484b9072212c5938161026503de006800f01b603dc84e4fa59f4a12fa84ec00d01b6128c025509b869218ec7bc48b78fd622da836c4f9079641b2083c55f00be041a84cc5ef0bee1202821c67320862eb27f6cfed0e25425e74286391d0d034e00780d29edf13e41ec40d381a63dbc05e9095875e074a849c4f907ad111622285faa123017c68b508f80ca10fc2fd846d08514236185813ea11711d421f5089885217442c550878e321c0a842c20f1a753e467c884baa107203c1eb443f887610fa840c6db112d1cc638483830e613fde3208d3e97bf10b480c8ff68f83079c5ef87c084af095c12783c88613039c18482b0a0ff0c1c8235073a0e634fa83ecd3f20f718fc6a1507981ea0ac283bc345063941d61d08360a0e7190469b50718b4e16bc215506f841e41a2836d06b1082218a835c05f001141a617a81fd14d6201a833c5750a514196077850f09c21322831c02302394186032846f087610a282fcb69205e11342ac8fb2a0bb0f644ecc44d13b210b282dc57f19824166662842c97f70b045fd5057841e0b040f350559ee61e32515c5591455414e1a48561109510fe21f85faa09f019482750519a8618ec69e504f8afe3304817843f0e6920b608b882d023d041e0838fa097c707745f144f18c7213c244bc1dd112d22061e788808d9318fc364503b8a7640ea097c1dd025d0bfe32082fea00301748004f7983b23de24fcc63913f141360ee901c9da7087c7694f5f80be3d7a08ac37b0229164614585908d130a043444f7387963dca7ffc3331ffd204e071840280ef005403b45fd80aa17f2343c3cb102508e624f8686846f08e41e38236a00f01a4803488980462222616c05f18591ac62d286b0a07b0e9c81e4139875604e2359c54d0d651d461d987509ddf0f2c777504b81ea13227ccc3a71f311b163628624a093129c06e47db88ba09943ed504781da0ac22c8c49f019a159c343458f8b2217bc2c7402d801e0534101802d0275411627f83d6a0871f643e54629853a18a433c5041804a09540f746898cd61a2281fc1f702920be41b5879aa07b1c2c2e98752a077052c26e88450f391e2e3c580ce8e4716943914805893e20140c150398c161a6a81bcf8103f91ab63ff86aca06b0194215503388fa10b2343c28b0d0d20d6145849f106940c639c86cea05f0194220842a96ff0b445bf47b18f620342816c22f03dd194e31d8652a05713dc5d84b6b96d61daa814c0330295300e2e68c02a04f13e425f45058ed6214428250258dba05aa811c5ad035940863018754827304e42ed81d28d670cf435986f0a03f0a5c070501d80b600227b9c1db001122a602f88a88007190402e845b08363dcc40d800301590bfe22d826505fd406e0d8812c8f4b40142b087a4a03310ac250842ca02f1c9438946798cf24056252869a9ee70f3422d8f7281ff003400580fe8ea317843a850038be217cc80183e29c5b0e840f98e2d03e133162508c0f099a331426550138c72071a808c01d1ec913c643887d909e13e761e78f9ca01f091444c4c5989f61eea5a8c63916a11996336866518b11eee31f87baa01b13e4175884aa0133eb41ea500788ee02f2329c7190ca5025e04b82aa816b129c05a4fdf804a3f7a802c561097d1dde024804f09621dda800c4570f5d3ffe19881f096171904585452b8516127c34445278a56)))) (q (q (q (ReplayFast.packedGroup 6 0x44123d5c1d90f5544b60ec912ca1f7076487d50f783b243da207c1d9081d40760ec901c9ecf07647b34b8583b22e128a8c1d922a1041e0ec8106a0d70764835506d83b241b2329c1d90ca5000e0ec80028fa707643e9500183b240027cec1d91f39404e0ec901289e307642784c2b83b230aa4fcc1d913f122060ec8880890b076424246c983b21b2220cc1d908312d460ec8b508faf07643eb466383b2198a2cbc1d90b2d1d5e0ec87568ebf07643af424783b2091a3c6c1d90f193df60ec8f7c838f07640e3487183b221c2300c1d90c0121be0ec886e8ed307643b4400983b200223bec1d90ef91ebe0ec87aea38b11741ec50f183b243c28e1c03912e93da61a0821d852a08ea0edc21d058e47120ecd1cd03b607646ff8f69059a470a8e6d1cd1ed20b3401380e703e2476610282b09fe7039c15a83c107461d8c469814d1fe5468607a83a52341475e2a781409c4f009c34e8e2703e547562e986e0a3a71b848d585430bae14a28e8c61d1901473e3778c290a9a132226bc84709ad1cbe3978fa709c61cca8e6c1d91c11472e3aa87750bb21b828e4c4a10bf5471e2a4854f099147160f8800d0561470e7b480e7004e465a8e0c29b01c146fe0f586bca37b150c2d885faa3770eac09f81d090b304fc0e945698eb621642b443f387a60fca8dcc3d308d146de0b981d4a36b007c8d7519d895a11220bdc17f02f600428ccc3a106354656042919c896712cc8cc508f9812423a167c2cf232945361d5914c96ab0a545aa4e2980ca204a089c2ad01ea1b848d58113031e064c0338e2889c7138c2654327866a0c9a064c21507da03221b9c33106e546ce1e7876893a3096c7ad8f6309ee0bb44e88a4ea363007c0a68776a35f045c08e85b303590c9e2a483268fc70bac3f151ad86060c1c0e951ab81ea132a8c7d071231d469617d80ed234a411a8d4c81b0f1e1e828d3c4fb22f345e409951a585fa0cee19d813aa34703c40c591a187560ad2869c0bb21a602fa8cfc4b30d3546762db81ac91a70c1c10447e18fc2234a8cdc14d0279466614f80dca32f0ac48cace2d0565464e7ab87e51ec641128c8c6bd0d6e154419e86eea0b34164215518f8a862f7a3d6c3ed0f5946362d385430b31462e25786588dd31ba42aa813f027a46261d58314a30f0d7c1d2818ca30b39dc1328e38a30709140f4476783b601543b3518184ca399a8bfc477217545f6105869ca2f7007c63350fb80ba43ea882c3cd220937060358dc0a1ef0f3487b50c183b643028a8c3cb0ed141ae1e6906aa077167c81d42ff80ba0bfa5c0c00d170143e687c8e929da70f1c76950f98c7a43e2344c4930d1143d603590f4a17701ac85d5149826245247ab514f8c1a390276dc60d1c2934f60f9914f03dd279614a838d04b90dfe1bf835c83ff1c9438641dd83ba07fa425c20f16e9059e31c8d3c82c70bac8a8412f89f20bac097884b02ce058c4f2412f85d613e40ee8247025e3b6c04b5149856e051408e50e78c0632120b0c4fb03ba439c8a487e9158a05840b39179964e20e425f416193de05848a4517780ca100a8bac15b0bea06b2464c1dd119145ce117869ca2e31c9432f4095801a003c04a4d9981ce038c6cc516f828a050253bc76d14ed0a8e27b82a2a2db0f041ae4f9185b21af2209c0e31b09104627c8f910822104c6e34f9183ba1ebc206812e9db73efc0b28132909713e442584be84df1af435b82b70db23d5c13786cc9daf039c76b4c0781ce3b6a151cf91097620e44208f5b0fd60a8c543466d8cda1b3a501c2eb14050a8e15b82a3180d3e4627b8f911efd45ae22a8dc6a2471e643b691229ac735c43208d62a2d3017c2af812ea2cf13dc3dd513da13a182c89e5165899e3d82371c6e30d6d421e31d90869ec31f9c3f882a91ec21c0a8b1ce8d0c8639fa8b0ce8d0c7e3a1a7d9c4f90aba11547d9515f89ee1154454448b88aa122a8aec7250cb1439e87387688dff1ce437f4eed8c82190c776515b8abe2de28acc5d90e99455e39290170e1e33548aac3c10ee9454e3208d8ea27f190473348b7916e1c12115c6b9045644fa04ac2551fbe110404a51519fbe41048a7c2b70416088279fc6071e7d439e27d90e6a29b0ccc18a514b87661d52873c797107e439a8a4c4fb05de0774123812f1f7e1f9c09981651589447631f911c8ecf1d9c7c751158e4a445480b514787f60f8a8a2c7250d79450e0d88265161945061768f8ea27f1534377513d81c6364a89dce470c7e390289cc63f191544de752863f1d3d44ce8998ebea26b3a6c31f8e94a267190c74b513190d63ad204bc1dd012d44be1a48eb4a12301748484dc188da11d42fd843d0ae210aa6dcc63f1b2936de6dc86430c7e36da6dccdb90c8237025bacb7503c92d9e28983e28dbf2d9c35d402b80561b7a851c0e72145439e87389eea25b016c0d8911f048d43c602d81b121e2091a6d0c0e701c63682895c0e71ccd44a607180e71b3d449e0738eeaa24b038c688512393de27a40508008a2431b64457511f9f7e04ca88ecf7d0fea40c288dc0e31a1510de39f81bb086e234a88cc0e31a0d445e37186ba912b039c44a4c07980e07f2887c60d1d3d3e5e0ee8f97221d44563869113874e1d52888c5b50895443e1758be314f607f2886c6bd0d6e442e19e8c289ec31c5c7b04b17962e1aea880c3491c31) (ReplayFast.packedGroup 6 0x9ac14d80ba869f06941a7818a96cb007c04847ff85a20acc5df84e70c6a046c83187ff0b5a2d9245bc8b71589333e2bf842496a30f342188b5092171a141f28ccf121627e204ac065004a02540084f8585b23e123aec1a30eb94a06392865aa4ff0534939527d87961f4a84ac0bd212a02fa90cc59b243113d636384f4a4f7110406e5279893a1d6a230c3d30922118293bc12702522c7293acab915ba1b1c57052738016012a90cc49708651d1e3a187470dde0f1c34d51c3873610da822c29d04692bde13f803315ed388e6398e23042a38025afd045101a49aa4dac5c30b8a2e8a1a1c55506861bba25cc4b907320e545af48598f6a486442c499f933e470c4d2499f806e00cc5294975936a26244ba899f073a049421b5271841a083c64044f5873213d2134c1f704d149be2cd85eca16b0e7c39d45238be617e4291503d841e42d236bca330dae182c81e526d801617442ea80c289e309942785209879e4822935c3cb0c013da616c81ed1fb63da435d5139a2723212165c2cb06a11ffe260818102351aae034905a85071ffc3554073850601ca919c57f0c691c263849232876f18141db5269a40a1174503526781de45da932c01d0021498e0a6813aa263190c898523f841248fc54c52618b5e17ea92fc64308ae44c24dec2b7208d209616882b08d4b13dc3fe83d9137a1a94412525d859a3f7a92dc1b124b3201c0998799114900be1c5802ea32f0b348cb4309859a0c2292bc2cd20fd0b3e07382cea3270bbc8c947fb8db613fc17787fa81bf1c8406f84ad0cb9495617a8fc0946f1e4c51b87b4a4a70bb43ed41db85f6076a3c8c6410f223b5205cc5d524a6162c2c78069017216a42144ed580ba190476a51a785de469a929c5d516a5432e02a80c72196165a928c1af09de050a243c069090d493e31f86008fbb0e040c087dca49b0c9409481469eeb0f247f28f7503e5422e032908a86e70df41b951c98ba247228a4cfbf0fce4522846c00f2119492e032905aa3b7476c25d524984d60822843c63b1efa1fc48435247899613242b5850d0bf51e9602d81b109f21e92922c5df1001490e035858120b12dbe36d8b6f10dd0b6e1988315077a0b6a156c2ad145d3f6e0138fdaa4832144466523f875e04ea91ec14d099a466c05885d5237548ee00f814d2453013c02484b107fd1aa638b86a890ff0bb443f518f88aa2e2487b47ff8ffe071a7e6c4e716650e1e1c3811896e7152408c49f58afe132a3f0c3cf00ae005412347b18dc2463c8d54653879a10c4329468987662dca0d0c5c513e901ce0d080730f610be619181f705f10b162cf82c4832f1de401b861d032d10de2e680a70cde10da134c73f0fc209a2153c689014e0e6c1534a8b89262a2a234c4930cd61a247e6846894930e5c2e581ba8acf00d4192853f029109de1de83c504ed066e0cd828d077a09da295c52b0ace48a2167c2cf14913dde1a083c89707139c179472386f61c8a319c5a517061ac2318c29d0c663dda25ec631097948e602e8c2a88ff1b9c2fd4401880211fc8014495892a0274351c5cb05d1056e1a1855502b5126624c88110d452dce2f081d281ff03fc43d4af58b5e12a42fd4a01895a407a4fac6c70e75273e4e78af5140204ac4fa4af5824a049c5b949cf9602273c0948af4a373170c8dc5229893e48a2378ce0b1d0a091467045178a2e133211dc6f1046e08ec14a81eca46f09946a1419d86fa067291ac55d08311a9e3f38f9b0fe20aa47d086a70e0547061e591e3149d32d625391c0854f0a9c0dd4c91837a04ea63acc7519220b0465a523389821af2918c20f18ed48be2ed813b0a4d46ee8dd81d4a45b15bc215522b853e183434d52298516033a089c58302d2044c44342718622147c613813f028613340858270a36b1744801407d801e002c0a6811700fa0e2c8da5227801e1322912c1bd0279488e0c6838106bd48862ea85db0dc13f067ac8fc102652f0e31f8bc2a35318fc22d91a90835466e071919a844b088c11283c8a43f319c0308c5ea43b009c716521b87860ce48d751318aba30aa435c86b226218f474d5219801e02fa90bc1fb1f5b3eb41ec521580ba0022909c06907c6463421652118cb2197c14c8f7697af27bc5eb89e8a41f0c2c15a503380d240ca80fc087203d483603381c5165108a600e8228a417190461549c993922aea87ccf5d0afe003c21650dba1b643e2904d1e31edd481e22a8c2c8a4b1844292506989fe41a2816c0212059481631c8600a407139c16886bca40313e43d751ff89f247827e9c0691fa547f627d91e0a3f7007c08c51f9836247de39c8906a3eb13fc3d75025836240943af51f38f8a1e328f8c0f1011947be7ad886e90d3016431e8868a17b1da485e51ed89f2424a0f1c20f03c547ae1e591e703f547a622d915b8c82456a8f3cf5b0b2d47965ae8ba1014e2c228f0c3cf23c1478e7b1886ea3c3476c25f50838796420a463c769118d22c627788b0a3bf005c10680898112079a20bc455082d477610681faa3b7002442051cd84160f9442b50838012420a602d1cd180a049c58c51cd82520494596487f8db621fa3fac7f51ef90f561ea8009101d423e22b83d481131da43e14081811202020ecc1d9211d30260ec8c08a36707648d947ad83b21eb2891c1d9224544760ec911ca0ab076482a510583b2)) (q (ReplayFast.packedGroup 6 0x11c8a283850e4a1adc19e83c90e1e0e941b981ff0b5247240ce857302520b5c8df904108910b5e11a89cf05ae01446028e23007227ea2b9d1450e4a1adc19e870f033a011c1c283c9074a03041b982d9046a273c16b80511a3649c46934397887210f42fd857b0e8607fa146ca8d12fa026c55540fd8e4a1adc07e86d10e1d06e6297869481fb06e407e8047052a0a3412787250d6e1b9435f86590c8e1a7c37986d10c221b5436981ff05ae1ba42b9818123920574224848d072e313461e8c5b178a14dc1724397833e2a8c5658ad715762b745718aaf15ce0c8c29b85cb072e19ac37c41b981fa011c12787250d6e1b9432c86470de61b4430886d303fe0b5c3748573030e06048e48449166e2a445a38b2d168a2cfc24685c9034314dc31940fd8e4a1adc32c84ef0dd21b4402387250d6e2ccc0ae8297052a0a3413d86e50d7e1964323869f0de607fc21b85730afa06042fd91c90e3e123436a87ef0a5e03f42f381b90b8a0e640d088cb119e05f441988c3166a2c4c59d898b013e19bc8dc45e78a5e171c095869518162dec6088bcf183a268461183d30cde026c30e8a8a81fb14bc07e85c50b8e1a546088bcf2386308a2e2c5e7151103f607e81b9073206842e2852f119623340be88510a0e230c59a83d31675230e2ce871c83732d340cf8a9681fb14bc2e383970d2a06e407e82a51087167c2e047ef8fde171c421812b072e06e43db87b90fe623440d08bab05f22fc2421cab9033e30623f7ca8f033e2d0a34ac59d0d291ba6023824f07821c9435b837f20961ba436881fe8f570f043a3475b8bea17e422447418e261c3c2e985890bea17dc2d486ef0cb21d0414c869a85af0b5c254918a8e8f0b441bf46e98b5216242f984488d2b1d6c0be871c8cf714c493c45eb8a5e49322ccc5ef0b5244522aac12b054d0bde19181f7072a0bda25ec3b11531065e19181f7032d11fe392829906a60f24389870f0e921d2c3a2857308fe17e434986ee88ff11fc34d44378e4a1c3c0ff85a90baa061c2c443798b52166216bc55107fd0abe168914483f307fc80b874b0fdd011e392865b0d6e189c8a282d1008d06264d68975133104a60fc897312da029c4b740739392270409581291375011e8b8807303fe16a402387250cb612ac2fd86b7228a0cf4377857d0c161c3c1be916c81fb2b6c5768a9515622b041cc8436808f45c403981ff0ab24514392870f06fa0d1402384b70cb612ac35b833d0c8e1a7c379852d0aaa15442a386e505ae0abc0c480fd22da17ac330868f0c1e183433d837307920e441d2814105b208d434a84bd06f11a566cb8daf1b461a846bf42d7a28a0b4416b4677879e1eaa16bc7250d6e151c2a885550a5a45c403981ff0b524514387837d008e196c255833d056e191c34f86f305ae004c011810f089219dc2c2841d024645b465f86610d1e183c33d8373079212f41c882d9046a0de61bc8bc51086137233bc6e50a8e45c42d48345079e1c9432d84ab089216148b6860f0dd2360415487e71aea091c02b8cba85af12dc32d84ab0aaa17c42d482d70b1211041c34073a2e21c9432d84ab0d6e451419e86770b5201ca33bd1710e4a196c255833d202e0df41d383c90d2a1a3c33b86d1222919de2f8874685af15f40c085fb0aaa0462039c5d30bf61b9c37280730e921a3c16b83c880e7455434d40478e4a196c35b8627008e1c4c38786d10ced011e39286b70cb6189c8b884ab228a0df416880470aaa0d0c368903903fe0f042d485fb0afa0d72023c04709de0bcc8a2837d0e4a1adc32d862722e212ac19e86470de601cc1e083a706b20e9481c867903fe1bbc2d485f10b12110481183a109de05044618da680e74514168837d0e4a1adc32d862722e20cf41e4868f13b601cc0ff49db89563e641ae48c38a5a154425e45eb8b52174466544bd897a04ac09489df13b626ec26d89ea897b27042f385c7024e28d451c84bd1489179e58d8b191642136e2e184bd892218ca039c6d10dde17c488a40478e4a196c35b9145067a0b5c461852d008e07fc80b83a707921a5436886ee808f230c2f385e50a5a45148b887250cb612ac35b833d0c8e1a7c37985a90bf6174c2ea85cf008e313459f8c4f0e3a22e43138cd30dde1afc85a4047895614b42d485fb0b9e17ac2f3869f0de614dc29d80470e3a22fc42384da808f0cf461e8bc714fa12f41db8105008e00a45728073136d230e8a282d105ae418c46142e186460b82461d14505b20b4416b91710e4a196c25586b7067a191c34f86f3234a16a42fd86e70aaa151c37282f30cee1c3c7cc858922da1104330860f0d1e19ec811904507920e441d2837911862f162cf859d15c9230e42184d886f32fac6268b3f189e2e945388bc504fe0de42e6832d05c1210e421836f19a6230c38e8b451806316a8b6d16d0d353e662d481890302161408c8023089119de392865b1f3219dc8ab51a5a28a0b5c392865b0d6e0cf40ff9017074e0f2434786d10ea9418e8b887250cb612ac35b9145067a17c483181ff0e961d1c34a83c8a0c717c48b887250cb612ac35b9145067a15f42e9870f0c4e1bbc8b69038977f388c4fdd2311929277622e863f23c60f623d9c9fb24d5194631c86508daf11544ee89ec8d6741e4370904b0dae1814359434f860e019c0de91a5069e1ecc1aa83c92492) (ReplayFast.packedGroup 6 0x169429b8804831306840c48bb916ba0a9c58441a195fe2d641538ba68313230c34a88b90a6e0a9457c8b571ffa26320bac0330e4a1adc31587250d6e00cc37386e30cb2011c8a2833d0c0616640ba8439217617ec2bd81f90f56405a0bac725228a1adc19e80330dc6182430180fd0c32011c323869f0de60464137848d02ea12f40c48b9b16022e3c5d28bb30b960a2a0c4c1890b86171c57e4189831206e45d08bb9172e2d748f283d308d106265b88aff16b22e642aa8ba682eb09bc24682190066180c08c8725228a1adc19e86e30c1203f432c80470c8e1a7c379870f0116060425c82af136a062411c81750d8e2a6c5b681a116e105d60ba8baa855f2e6c5da8b8f174a2ecc2e4828b8a6e1a52137c0330c06046410c87250cb21b8c2cc91450d6e0cf430480fd0c0e1b9c30c80470c8e1a7c37985fb0b76174c2be870f086a022c25c8189089201bc12b808706ae03041458b9b16022d6c5d78d4904de0a9a145c239022a2a9c3638a9a84732ef43638b7a843300cc30187250cb21b8c2cc91450d6e0cf402381ff202e44541d385f304ae112208cc0330e4a1964090870f03fe10dc5a78cbe81fb0ab451783a10629022e1d18a9880e701bc22440338e4a19648a28047070a1adc19e86470d3e1bcc03986ef0686442c8c885f90be214b407e84bd02320abc0458441217610d417080331fc208e433087550782101a019c43504160144019828b00720b0c16b82e90432170c248869505f226e210ccad90432312217cc5c30d2a2ba45fa859f013e0ee2174cae318ae08663bd82190d610b5e4d88adf18a2312c621849d05ad0b0e01c91d08517082c028828b093a0b0c4e38a7314e2298c16bc5c30c650b0e24e82d7150229e41618a6885af00dc8e84033886a00cc1458a5314ba295452c82d714a10b8614b80dd079201a41d980c2806710d417482e10066183c8a5408ba28a1c9435b833d008e17e42fa808b08920e9c12b42e9886a0b8401983b30d123ed418a8858806700cc4d28c37186230e45ed8b2b0b4a0ba2019c59f006626a461d8c3317c22cc4174c39b024e1252019c033132e268c4c384930736029c4d382e58b86049c174403385120cb401984fd093e1e2a170c97b159a2b1c5658ad115920b5e24f82c38b8606e211cc2e1047226345cb8b8f17262e2c2d282c284730b9416b849d0e4618cc46081b704722ebc2e18b9c85cb26444c784db13290b8654f8a9d15422a8c55285c309221a5216bcba917662e845dc859f0587170c41a428b92ee25ac4b9897109b625e208cc72500e6451435b910b06860cf4377865905161c4c20e808ba28a011c39286b7067a1d6c011808b05e604640728740851703f439286b7228a0cf403986ef0be20e9c33e875484ff2ad43638ad284df0bbc1374181830210d207ec7250e1e07fc35b9145067a01cc37785f90bea442c32c804701fa0f0412787470b0a112207ec7250e1e07fc2f885f5228a1adc19e835301fa1104094c2f30b1103f68a28047070a101a039c7250cb2451402383850d6e1b941cb80fd00e60206222840680e7451439286b7008e1964372839701fa020403940f98a5e230c45c8cd3054a0dac7e7873b01f204a409581bb0d2a141c17c845117d104a654b8b4b02522cf207ccc13158604a460f4081870a0b6407c808104b1065e1458196819b230c08a88c115ae2abc4c08a9115960b0c053827f093a0332134c385067a0f241c8869f05ae09a46268c4b182a2b74391828906460dec57d42d785ae0c8c170873b15c22fc462a8c5306f60be43f988a685c3232c466817d0fe60be455686b117dd0b5e60d8b1d179a470c6064269870a0cf41e483910d3e0b6412c806f010e09a455c8115183109a6095832313122a3c5a18b410516213a0c4c269174a2dc457f812b031109a60ba873b119623440be87b911862ecc5bd8b0923ca2e840958a4882eb2ed45de8ba317762a9c2978129892618ca039d1450e4a1adc0238385067a1964372839701fa0f243a281ff0e1e0d642e785bb0be6184c0ba84350b5247241d2819d06e60e4435f86470d3e1bcc0398129031209a439d8bb514162ef45d18bbb0a6a1712134c8cb119a05f41c988c3176628242f58b7a83132eac57f8b5923862e62094c6bf0de604a41348029007200cc1db8a01134e268c4d589a90c3a0622134c32d04d20b5c0a4879b19a61cec591903f16290b5e29a853b167d09a6196826905ae42d44668393029214d429d8c4085af0cb46228be9182614d481f4269865a09a416b80a703761edc1c987f302920be429a853b18290b5e5598bf117ee14ec24982c484d342d48e188cd0726052429a853b17d504a609489bb137e27148e189cc82530b840948a1f14ea470c4f041298b3e04a416b82690a5e29fc8e18a2085c329b45378a1d147229a41bd866904fe0b8216bc4931506470c51242698d2a0b9454241298da2278a039d1450e4a1adc0238385067a1964372839701fa0f243a281ff0e1e0d642e786110b7617cc0ce84350b5247241d283730722184c35f86470d3e1bcc0398129203e021c06e80291fc202644e782d70ae609a42f386d193d6279c4ef861d892606e2134ca7f14f228f45108a65050219ac13445e7825614bc51c8a451482171624986948ae728ec538812b13c10b5e196903b24ee2cfc0928c148253))) (q (q (ReplayFast.packedGroup 6 0x33ba17bc2f7036d0c8e01380e7232d0be610b801703cd0bde2f9840085d30f2c1ea42e180b6409216bc3051fe50b2e1e587ac858b0f3c87742c38c821b5a157c3cb13b90a9e1e59268854b0054865429f88b61e4211dc34104750a3602e91a88517190c91a428988ee484a143c5f3241905861e78160825f0f2c097427f879a45a213dc643101109c6076834e84df170c23042698c7e1bfa12cc0f32485095e0728270849f0f2c902423986aa468a10cc0e90ffd0806011875c83f303ac91241d585b248720e6c0e7059506e62d491c8836f152c57a41a18b561cc20cfc0ed241d065e2f0914a83130f2c82a4107879a041a0c1c0eb02790606823810d027505f61e791da82eb0bbc72a412b8a464632094c4ad164904863048e72823309144554085810a112a08ac105027503f62a18b7281f314dc24c40dd853e467a040c28f04e501ce1768dae808f286c26640338e4a1adc0238033053201cc313867880e7011c0199145070a1c9435b833d05320f2423f80810d1a1d240ff860b0dde442c2fa85f100e502060238033228a0e1439286b7067a0a641e4847f0c4e1a6c2fb85f30bf21bbc3a286d303fe01ce1c282d905e609645b4858880671c948a286b700661b8c30186590dce01cc0d087130e1e1dd41e08047070a0202067c5d5074a061c0ea407f8bb2444a039c0330c061c94371807300fe03360ff85d9222901fe03987250d6e451419e8047070a196401986e70dc6060c03f808b01ba182430180fd0c56181c31681750c32191c34f86f306f2173c3858181091a148429484b71666130c09180cf019a08e408c859f01f204d409084d9109a212410081b7022a26e45fa8af71501048629d853714b903e606080f8823330e46288c191366065c5f740f98d3e167c07c82890312224c1b784d90a6e2f9413789aa81f32d2461f89b917ea0e6c04e85370d45033609186470b4a1ac445c88bf11820a941b58847036e03e408a80cd09b2179429b89a917c23ff459840cd98862d0460b80cd136103e60918647026a0e941e4827b0d160dfc15080f917da0bdc60b40f989b214ec29b8a58819f048c34f80f9026a0e947f483c9013209ec0678ad915d22bac566898315be272c2e48537006e16741dc40cf8d16222c449888d19a614e40be80cf1186046411c40cf92fe267c067411995da2b041cc85c90cce1cf207cc69f018203e408c8239130a2ba41378ab082331c7446185e315be2b5455682a7151d03e645c88c1054a06dc07c811585121a2a07ccad9157a2a4c4c180cd813a2922039c7250d6e451419e8047070a196401986e70dc6060c03f808b01ba182430180fd0c32191c34f86f300e6033424685f30872110c88a870b030203e408a9275118623040db812906a609ec3458aeb157a1b1c57141158e4a196435b80330dce1b8c0c1807f228a0cf402383850116037430180cd087217cc88a80730c8e1a7c09040f98e4a196435b80330dce1b8c0c1807f228a0cf4023838501ba180c08c80c1222a182407e86070c5a05d421786470d3e045472280f90243067c0ae812881f3030407c8d5f1e5a3cec132845b155503e606080f91e8235bc22b828c81f303e46b0864108aa016420b897d15b22adc0cb8aaa822b04546818cdb1a0232e407cc26508ba2aaa066c7250d6e451419e8047070a196401986e70dc6060c03f808b01ba01cc304860301fa18ac31681750c8e1a7c37985fb0b76048409585d30af60604224806f04ae093c1c881b904d203e406641b9822a49d4461859d019a23040be827f036e1de433d898282571c9432c86b700661b9c3718183228a0cf402385fb03fe07e43a5824f08921c9432c86b700661b9c371818300fe4514023838521760b441ae41218c0604842ea81fe81bb12b414b808701ba17ec1e48449039a2f22039d1450e4a1adc19e8047011600cc37186090c0603f431586590dce060c03f862d02ea191c11c812b0bf616ec039412b8c8e1c9432c86b700661b9c371818300fe4514023862d02ea18ac19e86090c0603f404582390c0e186424685f30872445408c870b018206e462b8bf5183a2d2462e812b0d8e470a0dcc28904321a2c44987f7037209be335809f0a5634ac16c820d1a3d08e661a8c1117ce26bc0cb8c4880e700cc39286b70c56196437386e3030601fc31681750c3201cc61f89b918ae31445fa8537092200dc143809f07e616e406740738e4a451435b833d00661b8c304860301fa18ac30386590dce060c03f862d02ea18643238073043326ac4db89a113360f4c0fb866b1cad01ce144818911261fdc4458fcb092601cc0dccbef17e62f94297803707e501ce249866b013e119c2c8840900e5068638985d30e1d0626249868a8307180c2cc407f8942472403f81fe82eb1c9435b80330dce1b8c30c8659228a011c1c2833d0c8e1a7c37981750c0e180c304862b01fa16640c4870f03fe022c0c083790b9e123425685290246060c09a83a5079209ec0d081b917522ef45cb8b7b154a282429b83251742172416241b991861c8c55041a1917e23041c981b70d162e4c50289930ace2dda0c4c6190c8e1bcc09084bd0bb21dcc2fd8529166612342568123086a060e0c485e3030622340be871d1742172c58441838342172c4c7818317390686582836915e106260c48a9f1716263c5ce8b991742) (ReplayFast.packedGroup 6 0x9943428927076e259221bc3cf03663c3c09286db09350fe6092856f07f21c341e78713050a39c21fcc3cf0b6a16c41fc42858c1a0a120d9c3f1246600d2003d09501c22c941e08aa8800b06cc003812507e2183400285d90cce00d428d8ccf0afe309403f846d237a1c4a0d9c005024a0fc41e781b30cce145473841b3886e0fc40d98007024a00d4667857f08da46f4386443787e2001c1e783f9984a39c2003c00507e204941bc80350a2a199c1fc842506d21234260851d1fc63334306851b22b2191c1e6861507be0dac13a892b123a23c448d89210b9a14dc0034433836235621fcc005024a0fc41bc80350a2a10dc007851d0cce3f8c666860d0a36456423286190c8e11b41ed84230bf6164c27186eb07f214342198f1f1b56356426a8f1c8a1b3c9c7928db11aba135636d81b1120510ce21987391cf510ce1e68953129a258c4b484970ab614f421943f99bee37e46f983f91be910de333843709aa10a21bcc06b06f201ac6e0842886f310f421c837917bd1356236836888cb119409283cf09aa135e28d8e7089ab04943038f1688cb135423281250a3a181c6d4446588ca135609283cf0937181c7844465824604941f8860d0d7e456400285150cce3f8c5e08ccd0c0e3c4c78c8d5723f237c2231c363123110ce2f68432880b15b451343f98e72186436d86eb12d10fc61e68e6e850b146c03f41b38b9e175c2124139a35627d41b1865911e904961e58e6c800b1a2c00240758b2a15a201ac3cf1ce1001e9379218800b15242a185470a8a14b42f885f50c8e0f341e783cb09de3bbc778850f0a1a368c77d86b11bda0fe434685590afe135c04c8069085204e433086031de6118c2ce81b3000a252c4a389450db611ac77c882f1f961adc422888b0caa195c26a8949121e17a41424005879637b40d9842f1dde2da467983cd000e001420286db11c6257c4ac812508d6124436688311f96228c40888430f060fc401a8074880b0f2c7778b6919e637b41e68ef90d6e19543959023080a186c24d895f12b223b42328fcb10851016475895712ba066424884048b3b0f2c48188f70db6186c77c89010caa1ada231c3cb1bda368c1e78ef1000e06bc0e9860f2342392c761865905ea432209cc3cb1dfa0f3c778850d1df6143c6d185490a86151429685f109de3bdc8ac873912b625844a688e50922118c483813903a624bc8d082ef1d85118e1e683cb0b96049423190311f9622742e08fd90b3a09a226bc3cb1dde0f3c77885f10bea0fe4346857f1dfa1ac46f6850d1df6143c6d18ff11aa606c426b8ef722b247da26bc5f11dde17d41fc868d0d620f2c1e78ef10a1e3fc46f68da31aa606c42a288f70a8e240c5b4850d1df615242a186031de61b6c30d861f1df2240447786b70d761a3c259860f0caa292c939842887f30f2c3588ded079e3bc42868efb0a1e368c77785430a8e15142968647079a1a8c34a84d70c0611f47798ff11aa606c447e88f9120623dc2cd92190db60fe441344d787963bbc1e78ef10a86309477e850d1df6151429683cd1dee456439c895312c2253490c859b09ae209a34ac5f11dde1ac435183cb079e3bc42a191ab085601a434a46b187960f3c77882591ddd1a8e20e854307960f3c50c8ef08d2b0f2c6f683cf1de2143c6d1850d1df63b0c17785f91aa612240e881b111e6183c18c468da05e10b4212800b001e01ac33385430a920e1a345c3cf0a1639c233ecfe30b52121a33dc5fb14361464266424f849e11745c4411b823607ca30ecbbf1c46187410b8e508a5713ec2954679899e4522334c2b506fa0ac21b4c57506d1199e21e84390bf5196673e82e385c6375a315c2f50c5627a2319c2f515de18ae53586ce8c4f189c00c801518e5189e6688623802e318230ec20d1c4517ae10a86228bcf39e473d887f1ce517962a191d6852b0a547bb45e3804207ba2f0c0691fa640cc23e85a90f26030c0e5858a8ba703d435545c989ee21722e2c3cf079a3bfa2ddd0710a9617ea2dcc14d23f5169615b82dd20f1112625084488b33190c3c6457388da15ca2c8c2f90b13216c4e14573887210a22b3c14d211915562778f5c8a77082c26c4539879a01743b442e980ba115c1744339829a49fc027829b016208d41df8339236e045a188c5f5070d064e1888202821f0034005835b110e161408781928a6b13dc935883f2009088e11192488a5706c492a452580d603cc82d452389ee424a283c26521da13f63ca8b9089b713e409944d9a0ca48ea261c06b0b0a065225cc6430c823d3224fc24519d112762a48378893312b41bc44958bf217cc292852288ff0ce40ce4469810e290a052c4411fa5028e0318fb881430f2c0508fc1026633247df80a5048d02861e580a1101e0f6405380a3217902863b68f7301423d62233c6db0fea1b2a1a8c35105620bec1e4446188aa1a1a228c1cd07920b2417ec2fd056110de80c842b087a17ea21ac47b0bf5105e27d925a880f11e42fd440181d239821f9c01718f10f5690a910487730f0418b43b785261a621bfc2ed06fd0ece27d82ef02650e663b69104872f1f947ab437fa06e274a1bdc3cd0c7a1e320bac2eb02e90dbe00b8c7a8237047408d80e508690dae8c28d3286d315ac2fd435985820be21aac3ed042a217c362434f802e42da1a0c00f027d0c966618cdd0692)) (q (ReplayFast.packedGroup 6 0x146c5c143b7802e42e21cec5ab0b190e6e83c8e2d06390c6e83c831d07420c6c199833513a90e3628e86150406466c1d58f8d06290e0e215901922210dde2509260865b0cb4814433787da33ca197d22303290a66002878685230bac6d7427785d609ba015c2c1057a00aa137cfad03f90746503926a836f0d2468b41b3a37604f209cc3ed20122ff2092ce65225e378207cc1ff0bba445205ac4fb001e3d8c5938f5b07b211345eb4037800a1a9c7be40359c1e35e42418e0a800b0f3473783cf1ce200d40928fe3000a06cc0db4005824a1834002855b006e1bdc01a8bc101f20c7483c838320e9001601a8bc1016a03e413780b5024a0f3c3068035178200dc494800508da11d41f08923123a16843708ffb08460da447886110b7614b42a6854f0b8e1d3448d892711ba0cdc49540f984de19642314005800a09bc05a8929024a183401a826f123a04e449280f9121a193c73a4139806a09bc48e86491ce903e614c8498800b04943068035000a181c90883e2816b16740924037806a00dc0928fe3184a183413780b50852019491380051cea03e409c8fa704ee0e3448e890d0c9a249209cc26f006a0a440cd832e81f3049430680351782309401b85751fc602d42148065244e147466680f904de12cc30a827503a2247c04e88d681f309bc2ad88f0816b00d401b81251782309423683690a16412c32c8035184a00dc092860d08da0da45e08fe30a16412c13783630ab6246201bc035184a04945e0826f079646ac32c8363126e24644998fe3084a10ac81a84750cfe003c05a8b531286131c46c81390b9a0fe41ed8909126200dc07c4367a48e15d4265433d88de101a19bc6c1024e125c2824291806a0a4419b864b0c9e253a19bc03512a219344b342a986920aa2197c91d1252192449242e588e210d2148c035122e1354488426f852209bc092429187e200d41e58fe31cd909ce0778fae84df119428641cf8a96151482541b7998206d60078f5c829310a4215846f06d100d601a83f08167286c262409f81361bbc1e1833d1f3d026e35d84e30d6d0216030802308bd00d61db841d006a02cc370904b0136021421080bf095a13841b4409b879605240e7814901660edc20e803510023fec3708575209606dc07a83cf0796027c4aa88fb128a171c1cd809b0a62236c256846906d2244c8e3854d04fa23844ac8127065e140c42a888506ce0ddc8ca88e8813f052405983b7083a00d44008ffb0dc215d482581b701ea303c87c83cb013e029c25688ff11ee0da42a684df120606d448084b307c62da477e8ef91dea1cb421941b5892214c41e683cb0cd6186c137859307dd052605983b7083a00d44008ffb0dc215d482581b701ea021487c83cf0796247c49188f11236171c298849103a2027446b84ad06d2471c2a688dd124e049c197850310aa214c0bb81b502920fbc014861b0e4224920e8c3cb1aa6357430686111ab21d346ad8739125502ce042841d076e00d487c880104e602cc32c836303a1027e053809f11a907461e588f5123224d405381cf9aa6185429e40b384e6021420e83b7006a43e440080b306c6196407781231f6a073c49683ab1fd5073e1e783cb1286246449a89390cde1b1c2e184f524821422059c273076e107401a88011f6a021487c83cd079e3fc40e881cf0f0a02cc2f785f307220ef41e083ab0cb224b44a1893b123224d449c86c70aca027c4a088d924f61cca139c085083a01a405f8069010a107425680c30132021420e83b7006a43e440080b30246072c0e485370a5a0d8c1e683cf0796196448c89351272170c2818853106611ac330866f0ea6250a059c3cd07961a241b186591232250c49a8939073a19bc2e1846b102a234439f84f50d7e1b04496893f07560cdc18b4085824a10741db808509520f8a042c035076e107430685690aea16a421086150ada43e440083690a5a167404c860707c63fe42a9904b099203bc003909516d20a4491580b3010a09cc32c83630722239c49b89351272237c49e88f50b3e124c172459d8c2a183413a45698c2a15a22b6c0350b3a12a4092860d0ad914de1b485368b3b0edc20e83e3024902ce0598b528b272044418456f8e7222da2b6c61507f60da42b4c48704e9156e30a827489af135c72e44e387121cca1c2c38504b91076271841d076e0f2c1e78a0f1de1138e01a8475083a12841db8537083a00d41db84e109c514f6306836a8a6f17ec2d784c48a1b18541b544e381d2131a219c71912090ede1e781250c1a0edc73e8e710a3614748ac8e7b0866360a26bd0e91bb11356324891487f30f3c73883f9024a14746c1449b804a08ca1fcc125079e135c73d83b707f239f224cc6070d310fe601a8465024a0edc8ac83f908671454285812307c21854400849900d209d4666836b125623c439c84331be5126621684290932425413a8ccd06d6247c46b892b11e21ce404e8d5888cb183409243f9879a1714777851b1e0a14746d2820b079a0edc78384ef1dde0f3430a860d1c9a3c0c39c8632876f0fc40d9c1250366001430683f9076e145428d857f086f1cd403f8a16876f04941e783b70c223c421dbc3cf024a183478680051e1606cc35f8437076e3f8c3038f091f921a1434b8964876f0f3c6aa84370d7e0f3c092860d1e1a001478581b30c2a181c7278f091f92) (ReplayFast.packedGroup 6 0x3dcc291878485bf148c3b68aee848734cc3b9852b00a21d5c37984091cb616c466f8e730a361cfc10787c303b222648f58503201e0e5416f827d048619141dd47738ee634ca278c45d09e1125e16e84968ee714ac3ab80510b62337c739820f0ee639c40ec85a501111dce739820f1ee61d7c0ec808905ba0adc158800f0a461d62295c52b1a65155693f88128a5714ac02887571cb616c43b986031ce207d41b58e7703ba117487085550f5d1dce2da86030ee61e163028e7a8a5714ac699477d8c061d6a295c52b0eae01442d88e710afe1b8427787af08ba1dee3018e768ef30ac415b84c48eeb180c75c452b80a21d5c69986050b62180c7b987730a563ae407690c11b2514ae7b9852b0ee7203c3b4cb0708ba39da399c4ff0e651d9e17a90be8a5715947d88f73101e3ae4860845d0bde099429583d88e6f17bc754452b815e0b7427781af0286364a289c151036511d602d8736846f144c0aa81b280a339b423a8051211608dc00b8c7b0c1a07d40ae861101a60dac6998e7b1c5214ac6c1423780a239b4845860d08ea07d40ae86110c0e1d9c7f18477090e11042ac80d3046e49c473d8e771cea4284739867712162d9c6c140d388ee17c48bb83fb01a51d9e303860d0ebf39dc699873f1ce51d6e63d8e770e7634ca028ce6d08ea181c028875b090e15ec7f1867d08ee01a493885b10ebe05748d985650f9e1dfc0fd825f017e031425680070bf6144c1f183e5007e31ea311c0190c451d766408d3b0e763aa2028ce6d0c1a11d40fa815d0eb601a47f184770cfa121c2ac857b00a217ec1fd83e309de1d743afc05719bd1d762d891e08eb71d5c73686070c1a11d40fa836b1ce62eb43e785b123651d5e02b805b196d1d5600c8ce08ea718143018f3a8e97083c8d980890e8f1f3c15b81fd05ba0ac23a1c0651f751d063018e8688eb11d47384135847e1972040c01919ed014623b83f7095a0f8c8039095017e04d40e4808100a11cfe02d85c481a72ffc06945ef80b60f3a23ace6d036b11d46678cc107c206d223ad2330c1a0a140078474850b3d7414285150a16199a23ac0e920b5112e2bf908b209e40bc81a85f10e790e9e2bf83a7085a40641f0847522050e9e28590b08707406421686050c0603e41c1844b0e261c342f783a720411cf63aa83bd074e3fb21bbc0e90d5502ce1bb85290165198e33181fc850b27d47ae857f0a021454142473b802e083439bc663170d16c600c8cde886f443c7404285886e16c438982850e191cce17a85c28e63083c1f68591172a215a146c26505191cb66e486111b951c6e38d8dd30c2a37ea33fc6410cfd1cae27a80108e433e6c39b4493892607a238ec3ed231d1ba632086e88cf703bc33d471b8c1e18346e8470b80463e5237fc6410dd51bf61068af28df309943d046f789ce00ca375c4f70d211ba622a85371856203451846d3a0961b4c8d546e780b2330a372c45b09091b8e27b90008daf115c3fe46d585de0fe2369c4ef0ab20b0a368c2ef0a111b3e27b91e08d471a8c25f46cd961e49aa364ca0d24d51b1627d8b7c8d6f005c28146b185820fe22c4c58911591a8e7cd85448d33146c3f4469782f230aa34ac7af02f21a22348c68d13d9189602e85028bd713bc4e145418d1a1182140c4552261010600c861a8057083c00b83ed05f201042f586250a820a04015468f86b21f142a6468d9ec614b2345c26505310d3e16e834e8d13106c40e85528cff1154904466f80ba497a335cf9b13e23d82331c51b0f9d16662738c26800b00142cc4283800a0a0a044c0050111119e002846689e300142784657800a47ba1eac00507a9195600290808c9f001484d464d800a493a325c005210d0a9600282a48c9300145b74637800a2f0a30fc005118d0b8600282e083b300140ec461b800a3022300c00521e1077600281dc8823001420845ed800a23222f4c0050e35176600287668bab001489145cd800a447204bc005012d171e0028f968b8b00146dd45c3800a44b22e0c0052039092e002824a8b7700147b345b5800a41322d7c0052025168600287bc8b3f00144fc459d800a225a242c0050909165e00288668b270014364456d800a1f5a2b4c0050cc5159600285968ab700143ab4553800a1d7a123c005048d1536002878c8a8b00147be41c7800a071a29ec00510e114de00286008a5b0014437451b800a1da2004c00500111436002877c82e300140b84509800a1f52282c0051f11140e00287d289eb08d493182030bb60ce2271c4f713a220e45be44d5842a0eaa262c00523bd12a6002878d0f8a083400b845f09432e540f34499800a3de224bc2b72079124e15b907688e31034587446b800a0b041768be288d30bd41d54465841e0eaa231c2ed0582083c3e0445f841a0eaa1a7c2b7069d10d61f691c088671b643f1442189f20bac42b441d89f20bac45043b785820eda1edccd7149d0cce27b83ed19ae270a118c45d04ca485a08cc00523e60462024c0d90462012211ad27f13ae0a6c1998234875700143d1439b804e0e6a16dc4c909c2169c409919b029a48f42ea83db24e501e600f919b029a204c10183ab00920b6c18a80b1022e0f1c03c86fc880f17548cd43f9800a2f8a1f8c21f1426022c10443ef87fa1a4431b43db87fa17ea1cdc2cd07350f3e00291e71f1d0f3687f83e28797))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c2ac90fb1b5507860fa885909ea0cb40d783e506d6102a068c0190052016c0ae861902ee115c1fe82db1b0606c4175885b199213bc27984c91706133c2708047091a07840fe87cf101a1e2484785bd01a1078610581e10c0a3c7c791843307dd0b6e22b843b1b0505de3038e6c825b209c43382a100b615a401581f5048e159428d87e71eb61f0c096817708ae4004174869509de0f943208b8305b60cb440887d30c162fec6d7432d803e1caa16dc3d100b615947ad82470fce0bb4579873313a621b410584d91b7905de015856910ce209c096805b0aca3d6c12387e70b6a05740bb82db07ea016c2b28f5b06590fd6306805b0aca3d6c1fa82eb214e1cda1fac7731b150cb674190a71b090b6e202884d029a419433d85f30366147c745417785da4504579837b13a6083c0bb860d1e921bdc7a341779e5e1bdc799412d80b615947d882471f7e00a40ae86190e82115c80082e90d2a13bc29886410992133427082db143612341fa881702ee22140d882eb025a168419680aa910b180c6d5474182ba0ff43a0485b88b6141a3a0c05b0aca3d6c42d90ed0c0e1d0242dc05b10b6140a3f1cf2b0b8a3ca2340cf2d0fc63ca227ac405003e07d4832881310b213d433d8fb5094612bc2f98b530d0121f66c38bfb1d2d21c68a08e9890cf396c42a856902ba00ac7fd882708ae21c442c815d1ff60f4401581f51b0606c4433886f0eb121c622b815d1ff60f440fa83fd1b0606c4301886690df13fc17a8cc890cf09e413a836b1621217e27f82f524b11fce3f98ea890b7180c8a94859803e0f440fa919b1026498c26c84ef09ea0b748e6485788a23a4242ace6d005615a4306815d109a181c0fa836b1cde39cc5d687cf0f12360c73b845b1721214e24185590c1a3b54428d181175a3ba2427cf8f11063b52426c4830a3a053442485772375212628e919a908b016c72e84511d050ff6202881320ca01b433d83fd01b649fa421c4f7105e218a41ad0df0f931f2457745698ad234ca21dc1b1087520ce3058ea28ad339c401585691cde115c2af829f1f521d82418c4571b8d20be42087eb10723d6c57981e1150d206e01588148ad315a43068e6c8ce7183473f4569904e39dc14fc55f23d2099422d86411036208414f878f0ad219ca413c02b1cdd20563038e7e8ceb099422b8f631eb61e3c42e86751f1d204678990571e3920263058ede815f016c2b28fb108ba099486085c50bde1ebc0578db5100b0b7492847f38c163aaa3b1c6031d29114628d87cf0fe5012600e814d0ec6012422847ff80be140a3fec6071a691fce10787f28fef34dc28187f58c1a3fda3f9c1fd0fdf2e5404447e3841e2bca3ebc60b1e691bf676c8f3d0dfa328a3eac6410a051f4e78a8ecd214e36b23dec6031d951ee63018f1c8f6f183473b468b8c821a2a015c02b1c111eae00a80c707da08543c3cfc70ab5112e106801716e9043e032860d0c220e9c225402b821e00ac2c290bb21ea1e1c738402b8056375a3c3c0f31989146687c8ccf0a1e146433345b7a142195a087c10f071e1eda087c10f1c1110fe072819084df0fe40f083aa821f10fc3db90bb21ea16143c3810f01ca01a4201844d1cb631ec10687ab031a16dc172826f1b0613e413b426f81ca05440fc813b09de0b7413747ad85da1a923d5c1af037a360c17587a389f233223c3c43f0f6e42ec23b8e6c821f043c8f8434f910e0d3c0b4443f99be1edc85d806b087e1e8c39e8019089a0a843d58e730a361f3c165878718f51eae00c844d0f5e13dc3c245dd80d603c43d5443f8f6e1e8c21f80190bba1cf602a8d328bbb42ec226806b0b0a1ebc27c873d0bba360239ec06b0f591cd639e87348f471e8c3dc8e6d0c1a1ef23e0c0e508051ef62d88d831cee34cc66f82eb0bb11ee63d187b90f6d177607885dc8f7301ac2c290bb01ca396c2eec35b0f72177438a47b982d20d6c45a81948f6f10fc6eb47a3887e1e8c3db806b1a66337c73680550c1a204c3ad47b79a3237b466380550c1a006428d8df30f9e45043088df68f4710fc3d187ad824642bc6eb8e5b0f57043c00847a380d6375a3d0c06910251c7e1fd871e8f373b6c70547958c22385a3c8d26b107e203427b905c887f00ac704405180ca0144214842d0af610fa028c06508f60b9421f922c80570144862874300551e2e7a1860b1e890b7e077905a80a300ac032805105be1e2c09782eb09f2424c3b6878d8fd607f40f08f568ee71cfc6c7475f8eb21d7a398c0650ee50b7e028878d0056019472d84f901ce191416f8c7b0e6239ca16fc64518f6083416f87848f1b00ac032878b80463e546c1474b8c1639da295c6051cd105060d78140870711347d4424385da187a015ccdf048601a400c80570a5600ac1c18e7118f6396c82d820d0b4243821c1c057003201a428d87cf0fd239c472d87870afe416c66090e107062fec73c43bba14e438217cc6051d4500ae29580570032090c034805103ea46cc7b985650f861f3c43e85230efe1d2c1dd861d23d607f41ca8c7b1ce6396c17c82b900551d2e034801900ae46cc3e7874b0f0f39cc72d90a70ee7204c6c1474b80d2006402b8f730a46204c3028daf025e3b3a295c2430ba639c402b8019048601a40288f73077647b400c8057054214aa322c0e7080514ae73988c50e950eee034801900ae) (ReplayFast.packedGroup 6 0x5a416e8887056e40f474840ab8156098c3018d3100ba44fc28142638c0602ac096804b1bae044c1318d39025a00ac0258dd706b641cc69f8455241214b46838f63033e27b427b8d4084c702ac09687fc84c31a342e4412d8c0609843028e77025a39ea130c04b1bae05a4301860705ba3a1c0b5c6410cae3e3a055c02b0096375c05581131cbd02ae0158d370056397c055802b1d1e00ac0258dd702d20d6c301816a814313e4050416b85ba3a54062c7db09f213dc6c3819f1d3102ae0158d37005602ac3398e94815700ac0258dd70156397a057d0db0a9902ae0b482dd079e17640298ce324ca0d3c63f404b815e03a41fe80af005639bc0b5826104c6012c69c805f0abe210c05583f5018a104c85340c5a24a182c88440aba23645ac1a5404b84c6005c130805f001a115c14f82e121c20bac0d8885b214e10ec3e7880d0f121e5c84780ab20360f940628145009632b43058cae85c3115c86a885b08761e2a14fc55f053e20c4421913c84c7098402f8f731046098c1b68d6504fe10cc27b834a84c7017c28d87cf04c20b8402f8f73101e17243af426180be0eec6a582610abe083c13184f9058613cc305883507dd104e3e7883f21bd102e2af805f07eb115490543bb88ae0fd452d90cf0362083c43783bb1dca182c0738ee687eb115c2af829f10623ea4205434b9ace182c6b5416b82d635540b5802b015e0ff4737834b1aae083c6a983f505d61fd41d543f5a23202ba1a5c26306960fd430684f287eb0d2c2af86410cee18441f7c0e71aa10d2e0738d4684c3039c6a6416b84c200ac05783fd1cde0d2c0b590e110b6443c1f7416b802e017c2af829f07ea104c17581b1214e43343e787cd0f2e1ea441f87e7203605ac7d08f57057240ea209d09d0c1a104a1fac29f0abe42940d891a70a1a3aa21a5c02b015e0ff4737834b219e296c10783bb1dca183452b43bb88b6099427e8b86869700ac0578e6f053e0d2c10783bb036212341fa84370c1644aa21bc60d224d0fd676b860b180d0eee6cc860d22510d2e01580af07fa39bc14f90a303620fd427d89ef1f46218a130c02b1cde09841a5436d841e168488c434b882a34d43068d3e84c7341c0768d3084c300ac05783fd1cde14e43e7826104c60b861dd8e9c84c7017c00488230a721f3c8f48263041e429c579913c84c7017c004882323d23aa430590a502c2141a130c02b015e0ff473784f5086e02bc1fe802b1cde13d402f85390f9e1bcc2af88c523fa0b84300836d07ea2eb4436826304c20d2a1fac3fd07ea143630585078c1a3cd21fac3fd07ea3cc227ac05f0012208c8f485c508b609942868d9c891b42ac57743fd815e03a41fe441580be1f521fec0af005605dc1fe8415091a34e427a911905d6437c41c88411eb61e3227ac55f00be13d416184f9223113d630184f381ce353a246c41507fa34e402f80091046157c36784330c0618146b7443388aa456a20acd3707fb0ff422b84150866438442d843b10663a7a219c41508ae296c0d8886f05f1105622b855f053e20c47d4913c881744a43058da087fb039c76286031d2a117428390e487df3bc42af829f01c63bdc6d1860b0362469c77d4355802e083428d8747098902be0578d32865b13fc83742dba0e6140a0f0c4550c821a52068c635170614441688708815f03441b780ae826b20344e1412d8c8219d429640af81a2016c2b4802b0012203c057812d026a0b6c0f0845710ba0b2c2778b83098a0b0478a41e18aca3d6c16d820d15e6078216dc5651eb6002440782470fce0b6c22b885d0d2a13bc3208b83192e182c19682ed19350cb643689d319610b6e2b28f5b07de329c654820f15e6182c655413580b615947ad8009101e00ac09a820d0e762bcc0f0885d09de2e0c26282c10f7107860f0860b1e0904d6150805b0012208c407802b18fe115c42e869509de190431e84c9099a2e0c2708559008e10542178603196631d434981350b7504b6057805b01a215a409682db0e760cb41aa860d0aca3d6c1068af30a361f0c1fa83590a0618f43088f510dee3d3a1fac6111e950d5602d85651eb60834579873b0542146c3e183550fae0d64281863d0c161bf437b8f3686ab3cc479d90a706b236cc2cc8f38865b15947ad820d15e61cec015832d0c1a0fd47a0432d80561a043058f2a85b7016c2b28f5b05b649c4579861119110b6e02d85651eb6327c107873f15e632843058ca4825b02bc02d80d1025a181c2b28f5b041a2bcc39d8752825b016c30385651eb6180c6508605228204b2057c05b01a215a4015832d05b602bc22b8355059639ca1aac35519190b6e02d85651eb60b6c106873b03fa0b743bc87bc85b7016c63f84570c060b6a196c05b0aca3d6c00488230ad20344015817707fa102c39d84331cba083442988510c160cb2219c05b02ee1144422860d00b61d72205c0d102ee31e402d835487fb016c42b8e5e86ab1144640432d9cd22bbc6c040af80b61594057832d10ae3b7440483551dc10fd630887e287df1cec2e28ca6865b329c2288c8e85b71a543208c8483c3324c39d8f02825b329439d8f3a81a3016c2b4815d0056219c413812d01a2215422b81e105b6115c19681b105d6216c66484ef17060fbc3058f13219a3c721f7cf17219a3c8a196cda91b5e083c19684ef0462182c6d5432d899a)) (q (ReplayFast.packedGroup 6 0x358a17dc45b04ca1212156c2fb06060d441e48389055913ce02c805d196d130602e8d32892f139c5c1850b05d20b4436f447f8c7a19046b6447185de170a230c73908cd114601285a2888f190c75643d58c2a0f5221bc6431cd50f5669383d5229d1056177859d22420fe2209c5391a4d0a163068284882301543d542378be208da08dc0270235103e19f921a85af495c16b44018b6238221a8d00b06a10bde2a582f687df173c8da40d181ea03421a5c05f0dcd028e07280a285f3038c931412b898204aa174c0e710490a3e147847e8093077c024418181c60602173c6430ac615ba161c51b0c990af6177824a84ff158c344427d9b5e36ac3728db084030bbc2e6419f89de1a8a0b0c1b110dd035e0248e0c816b012470a408980923822025c0e908050126024827f00950126074804880970d2c413819f0096026402480b50112058205ac0b51b0501260248e708113017c04440b5841e067c025802b0246168485387cd0fce09f406b80b504020ba46eb42018b0618d443e41c58bd62e0a05ac0b501af09f40cf90a70f9e1e5c175903d056e212c11f820f0b42014c8668049009600ac02f80591bae035c56784ef026606bc60081a31f9a33aa06bcea119ca2f641008889034613a427580d7038a111a13ec0490056435c0cf820f0b420124861419f833e03a413e80e7033d0ae666f901118f509f60248e6084cf03ec2ad41619bae04b62c18111166502d6024802b1d1d0126413827d05720bac09684f90092083c1334049904e09f409682f90092012c86e84f900be157c05a82c30fe504b617c90dd04fa0ae4413804905d6157c0b08e73041e433485383ab0f9e190431e812c82c313ec0b0882f097d0ae682182f884fb427c17c412d907e3e842678f6d0259099e85383ef0755022610780890a360ae415e87c30f9e43dc0f28bad03fa09f417382670fbe1fe21fec05919cd0be613f82f887df09dc23887ce85f30be466f8fbd00950be64138059033e0be47b98565069644144e8876085f339b43db882700b21f520cfce5b033e0d2c13f845100be0be20cfc04b00560fbc0098019033d0fbe1a5804b0056114417482f886ab13dc366434b809239ca17ccdd7110e125c0b442e980ae0ba2024c049218a0be40bb8355104e012486e855f108639ec071860b1b0645ac73b42f98092209c0bb834b21ba180c02f90e101d20be21a5c17706aa209c024834b1bae03ac1708d828697017c2af86cf0eb20d2a1dbc6411ced0be62b28f631d3e118417c435580920d5420080e7009102d605a883921bd0d56413804906aa0edc44a84f90abe017c161860322550ede462804886ab012430390f2825f13ec43188a9107211345938f5b17ad0126024804b005604bc2c18b3316ca3f3473783ef02220d5473c83b71b050d566438c6b05820bac1aa90e6822321ec08880fe87df04bc02481131cb50dbe320869085c31044207412f85c20dbc170812f00950b86025804900560fbc63d8e711cde181c73682e1041a14dc22f8299081e203416e825f146e360a0e2c44500ce15f40e2818c87df0124025801f01190126024801718f6012c097804886ab19041fc404980920d546eb802b1cde017c0f0877a8777101433d437b80ae338a1b6c0610e1501260248e7086ab181c6eb881b0c061054743407f8e1a01fc389434fa43e0042024c04904ff012c083812fa02216c2083c0131eca189a024c0491bae209c02f855f02ee04bc7b9810704fe46cc367837b09de1fa41a584cf069e39e416089d3098a0b7463d82031b050d3e019860b1e350d2e02f8f73104610cc73b430b89ee13e46d7419f9eca33d2024c02b1bae012c0cf8e5b002e006400082e90abe01243038e6d0c060c2c27c82c321ce4044674430b98d6404465d4049802e16c40248c7a833f00ac6eb819f1cde017c3038e6d1ee6208c219906d11090ba67de8ce2833f00ac6eb8e6f05d2157c02f81771ee61b3c2a988230dba10cc3ba819f06160d140b781af24c60d5487340c589de0f9406242e98abe017c3038e5d0d9e14aa025c04b1bae039413142e18c821dea14fc7db0ef508a61148c9284c702840258dd70473005c2d8822918f503663088d40814334cc015804b1bae028406c8e6f00ba08e4739820f0b4218bc6c142398056012c6eb80d91cde017403192650ef9078e01185a2839b2f64523887481b3337c050861b0f9e015406c8e73041e17145798760825b3a240198e8481b300ac0258dd71cde186c3e780550c0e39b422b900105d213bc1f28acf1ce2480427b8d831cf60314305875a818b275c52f82028143012c6eb80a1018a005c06c806324ca31e206cc01919b9031605080170032012c6eb80c506b605a46338cb713fe028c4158262818b012c6eb888702d20b7415b80a1018a083c0fe87c71ef6078c11f888702d20cc400b85b118f6018c0e681a3040208e406c83c8818b39cc015804b1bae044c096816905ba0d6c7808e8f102a03143b142638afa22d2055c45b0ab21a22050ce5b0156098c0258dd702d20b7444382b7207a34ec0258dd7110e05a416e82b7022640f474e804b1bae05a416e8887056e40f41ad829f0142362c0cf86e31d550a7e025829f1bae05a416e8887056e40f43068e82853f375c0b482dd110e0adc81e805d079e3aa2131c0ab0056397c015804b1bae) (ReplayFast.packedGroup 6 0x11c01a8530808f0e6c0674035808e033c01a83230a55011e3068615008e033c01a80130b463fec42480f50c2249940b591ab0dc2289c27081570a2a0f7c2fd80db24e505ae6eb855902d634cc0d88e3905fe39da0abc0f502ae04341589199063905ae6be827d1a0d011e06780350026168c7fd88490c22101430a80470a1614542fd83f706360b3406780350026168c7fd884901ea18442028615008e145428585fb07ee0c6c93280db24e604340b591aa808f03d430892652096138402383f701b60c6c086927282d7181c2bb8559006a004c2d18409019e18543068ffb10921844000850b07c20f7c50d831b01b60b240269045096a10bc22290db0831033e30884970c1a07741c68615019e365c7678e4905ea35140b58eca83c73b3c6f58ecb1c920bd48a140cf892e07741c686150c1a033c68480351ab234a4320841a819f033c24b81dd071a18540f182fa805f00bc0f642fb81d2100c306840900da2b3c7e684ef0712181c1db85c883c700d424b81dd071a185418c860d0812078c83980131a0e171c69341e381d2078c131860d05f50e266be8d931b1e0e641c442fb84ea0dac6c181759bae05d40d88b0c84c733347f884cc83bb396c30a8497019e183403c81dd05f634a20eec0e90a62078c6eb81dd04c638e20eecd7903ba37fa298c4010069125e0678531092e170c72d44978c2a125a2e1c531006a170c30a85c48bd718f473a45c99ce639e432a8e7a8b8b171431e8d831c72058c73a45c59b06106c71c45c38af200d22dec3450a1116ee67d865519f1167667c8539802a3252067c611019d144671580171939033e0678d328607113424182f320062d8a067c035019e14e418185108b330d2428443038026185428e88490606080a288c6150a7200d40678e390af20f7432c8e5b0002375c73d8e7d05da14422bcc3cf18f515be1768569875629ec1fc454b98ee005466c4539819e14c430a807981de147442482031706453403c4531806a14ae7fa8c7a805f03a40178402819f033c69945118ac63dfc7c390c90fd2029c4108c2c819f033c6c1450d85da34f2283ccbd002a31b2067c0cf1cb513f6646801519e1033e06783d5006a0ad420d402f81d2139c31a82d9005e047a27acc9d002a33fa242c4e71ed111fe64d845b802a33f220dc0130b8d0f5630a8e38879f005466f40cf819e360a137c2ed04dd033e72d860d019e00d216dc6151c0908e630a8e58819f08e427e8e190026000420085a31bae06c41a48563019e207c177845b1c6108e616d82391e4d0b6e00980010c860b6c2d18dd703620d242b180cf103e0bbc22d8f1e85b7006467e823985de000425b90c51cfa08e46eb80cf83620d240674273803233f2067c563219100d613980cf1a0e0b6c01a80ef00a6004401284f285b7102406787f684e700d41cd83d5019e00d41e7860d1a6209cc20482da879f1834067847f0a0613cc0f1909084e7058c27940cf8c22106c30680cf00ba00d41ea81f50c0e1894320849704e636fc1e78eea84e7190424282731b3d121632082ed090a454a24bc0ef090615dc28e8acf036613243038027109a053c086821c890b01742d085ed041614e415b87cf1d5207c4516802119090f3e17583cf1d7109ce17a85390f9e09ca10ec1f1043a07ca20dc39b00690e268a08d8e86073ffc8c440cf8c1a033a139d1811eb1033e02e84b90a0502d60f88b5503e502ae169869c806b0f5406780491a3618341ea80cf0092389405a80ab019e044c7fd83d5009212dc1e88d79006a09cc2ac82dd109d02d61ea80cf0156044c6eb81b100ba154c3b283030c1a02d2055c61101550c0e02e845b220d077642d8e1481570f5430680cf009201740ee83031af638c4241864101550c0e0248e0700ba0bb418141dd87aa1834067804900ba077417a8303879e38520eece1d03ba38c217dc0491a35033e30880ce856b190c73e40cf819e346c0678d410c0e033c3068389056a125c18183d501ea10242a6853d09521f1440e82fb0a3a120c82585590b4e12142bc84f5083611341f181cf0bf60fdc63444f589e620ac63344859ff6118a17dc3d503ea342c6878c63041e19240f383e5056e0c6a15ac607019e183418183d505ea42141d540cf8c1a033c31286410c863d52067c3d50c0e18341c484b905f603d424282dd05ea0ac415a82b7019e15343e281e7041e362a17dce1505f63862067c483019e09ca25cc6410c863aea242c52d07563d6c1078f8f1d51118e28e848320962d8c42483ee8797190c760427d84fa09946d5438988c60f2c1c4430388120c0a1c4c3891a621834242838988c60f5425c860d0c0e0e246918d1f1a4a13f439c82ed0b2e14b42e68fd904b613bc36586d90a120fe41a482b71b8a1ae40798717099a1564134438987aa0e2423584f4871334ec875838889eb34346898d1117060bb427785cc8973118c1ea84f50c1a141c02e820f0b4210242818db708d714745c141dd84ca0772231c4631a8a183424284638c22181c30683d508c611ac1c484b91a46347c6908d2509fa0bb423044b98eda1f141ea820f03ce0b045798d7288d735ac68e8d69097211aa231c6110c1a13d423185078c4a13f632086431c65118e02e820f0d16140c3218f5508c63d4a27ac6070c1a12e431244859dda18921c4d1050a9a190c6b843038c86))) (q (q (ReplayFast.packedGroup 6 0xbbc7398e7d014239e203fcacf036a13bc03f40858c2a021406b8e451bce3b0431f822881af00bc30a8085003a0bbc0ba80d700d2089c0ee8ddf1bca11846f44227803a11dc034883d0852121c5b484390aea0da4003850b228d07760ee81e381d23eaa06bc1b71d36035c6ed4175881205d46eb4085803a06d40f18e991c8a379c320805f0a06021420d840083c706d47378dd70c82017c15840cd844e178a017c615003a00bc0f180cd036e11dc40040cd81e62b3c2c186ab019a436a0f1c01d0122004c0f1825904fa391474c82eb047109f61778e39050a0bbc00982398a5a140c1d58f5b00b249c411c8a2d19ce1144708423998be1144638402f847200bc86d86f7036d08e600e806908ee121c33e8429074e15d484a84ad06d2142c26f83e307f615440038b69013500be30a802f1cf60bbc13e82391c7a0a1674884d518fd08e602f801d01d2139c7de8f69047100be30a802f0c6a139c5c1910d0a2a0e72017c2851c8a012470b8021003a03a47de802e850b0bbc14242b185de0fe415b8e3907560124281820b1c12004c0f84285803a03a4202801f09ce3ef41c383f9068622ba13ecddf1b9a135463742398c4e140a114c2eb0b31078e5b2801c83bb0bbc36883f922020d241608ebe836f1984320913482eb057432c8e7d1cb60b9c737415782ba196473e8e6f027b158c2b6407f80fe1904737407f8b92396a00ec13d03ba01fc00e822903c6345a00ec611003a01fc0ab8d16803b01fc00e8d30813b015c281401d80fe183469f807f013a00741a4863f02ea34442828d0482eb0d240ae82b1036e34b200ec07f1a8600740ee409d80fe07d404e410f87c615d438f407f8c22078c30a807f021e07740ba82291baa0774114860d1b9a37a46f3827d1bc508a62c0848283c71854087860d06d618440ae86591cb638e40ebcf831cf505d60ab8d7480ff184473d810f0c1a055c30a836b02460c6413a836300fe19643a88ccd17aa2f2c3638bd082d70154661415784b20772087c1dd0c22007600e80e90afe3d7414283e1084901fe13a836b0d7e05d40f1401d83ba15fc087860d003a0e9c005800f1eba27d4066807f0d6a07c44f281f2819f0d24067413d87360072093c8a5100d034610a847481431ce431f8466803b00740688d1a813b1854693401d81a21e540ee825901a20f443cd83d1003a077430681d701a205ac114812700561afc0ab81f501ea099439c8d790a3a120c050813d04ea00448e38b1508460da45f483e3013a12c44ce412780561afc0ab879b0c7e049a114c0d103ba05ac0158e1883af3fec8d092450b02120c0eb412785ea07d407a82650e723e3c31587cb09de3f64370904b0ab21c141a282b3021a09d45148127162905ae06886151c01034630380d082af45648ea874c8217160403587b081b710048bb852a81a31854068860d06d639f471c8e771ce62eb431f865681b31004398852a81a3077400e80f51eba0f8466780d10509033e34c8f7e806b033c00b8228803b183400e80351a610286006800b01b1011e132863f053100d600e8e67008e00d400e8259001a002c82d8e6b002618fc2a685c11ba900d601a8e5f003b00740508d3e81b3036c82c40a1803a011c006800b01b2028412c90591b1e036e2ba800d0a3a042a06cc01d008e036406d800d0016004c0ab823304b2378a06dc01d01b6184411c40db808e007406c801307a205ac06d82590e3505ae023800d0016036400e8157a0b63aea06cc01d014300d474a401d803a346c00e804701b202840ab800d00161844166816b1a210b36006800b05da0b3431f845f04b241642ac856d0692007c63242cd801a002c82d8d1302d7147412c816b20b1055e0ab86110c2a34b20abc157001a002c30a825920b20c7468a4157801a002c82d86151a5d036600e8047001a002c0ab905b01b20bac83d845f22f503660ab801d008e036417782cd0c7e14241a4861504b23452166c00d0016416c6a14157803a028601a8d36803b011c00e80a102ae0034005905b0c22004c1e882cd1c6a18fc2a682590b6a1cb2166c00d0016416c17686371c31055e0ab86110c2a380a0abc157001a002c30a825920b20c746e14157801a002c82d82da814300d4710401d808e1844006801305fe028400e815704ca184400982cd0c7e18dc14c854d05da083c2da860704b237f2166c00d1b2a1474241825902d715d4085c10b0991055e132803502ae18fc31b829905da083c79f4157806a3c1a00ec2ff008e004c00680a102d60bac00985d903ea18440ab801305f633bc2c0801d059905ae17f80470026003405081f50c2200d40b542ff808e0bfc30a86111c8a0c6c006800b04b241642ac856d0692373218ec559069215b218dc00d0016416c308801304b20bea17fc0350c2a38f2085c10b036509f6176863681b7016c1a480da808f011c73b423380b60d2404b404781d2011a0dbc63f036e17a2023c04703ba09f41198400808f011c73e42fb9bd23b0472382ed0bdd0b367608e4719160bb410683ab0bb220f48178cee856318fc368427d8c7e2edc28140798c2201e20eec0351cdd05ae89a854d0eda38f44388e9482af0bac31b40db8d322b1206bc3490da1011e07480470afe27d47ae85010a2a01fc8de846d084a139c14240cf99ea00647104047806a185406b8e4c806b) (ReplayFast.packedGroup 6 0xc340a140bf8c2a02fa0fcc60f226d02fe73881f91cda02fc13886131cfa183c1008e771f6639ba100cda51b56122c6d741f9817e09c4033860f1cda39f46c182b303a318fc73b41b79cee0e646c140bf817e39c20d2cea50c263a7c7408ea30402362205fc615017d04a621b8e5e817f396c05f81038c1e39da07fc4b9226902fe3098067080604a42ac8103036e03fc3308067071e067c2c385f721322c0c05f8b25017a06bc0d28537107e409c1fc40bfa1320f8405f83c705360c5c104419f8ba20a1a094c06708060e3c07f81030c12067c0d781a50c4e18240cf81af036e19842968b2702520fe417082ef1e09067e033832f032a0efc1e083a104da08f2094c4db07f1040e309806701fe04a40d781a50206067a0d2c66122c236142a28e8b09f60bbc88f419f833e18fc6ca838d1d81067e216844d033e0742094c06708060e3c07f81290207156408185451f3612fc0d2819f8566067a094c06702520cbc80c826d079906966c286771d15067e27b8d92820718fc73e40ff8c26040c3308067002203fc19987b5040e1e4c93690990b0d040e0de866100ce0e3c20180ff075215642b88613020618fc41e916104de3b042fc83830509040e033840301fe15640de838f07520d3418182dd061a06941af818b0206067c0fc41a5837a019c0d285bd0315102e74d840b1d750fee8d680c087f3361c6c98d950916363a1fbc3ed0f650fbe8568eae847b08f410443e18bee426407080be87bf13e48bc43cd817632d407089fd04110ece1d4858a825301a406180bd0252109a1d4c0690be611ec594418d81de06321d3d1411f022a1a142c2850f250e76077834c8137151c04d43998c7e48221c6c5230f320eca06bc4ff01ad0e2637a866a815b015405643818c8215021b0c057001106ae0d5858a866b15841a491668667173c2c385f50a4104de1748b83026e086218ec4ff055d080627f820081ff21ec0de887301fe0e041af83a10f3d0b5e0a6851f031a466c2ba91ba85930c1c83f82591ff604ec08689f5060e41fc519866905920b5c1b041118b020444265431b88ba1eba181c1bd14ce1ed217fcf9d22ca15120dcc4ad037221da17dc4f921b1063628f84cc825704ac29485db031902b600a80c7015a1592172c06905ca10b217bc015044d0bd622e80552401092e176824a85cf117437c42db88ba2c1a166c21506650b0e02b86ce856714dc41f84f913b24822158c369051b13841b3428b8362217a142cb2510ed09be03482e50cce10a209cc45d04ca04e2113c3ed210507661f6824e8397190c645417d98be0e3c637402f87aa01240ec8f270c861024150802f0396140c02f805902fa375a0ecc3d508120a8401782ed00920ad422f8c7a8397012400080170a22326c321808482fb0e3c67e41578abe190433b41559cb600bc737415385de13ec123867902f902161378502808b0bb4042402f82a601141ea815500420cac0178e7d1a6618442ae8e7b051a1eda0aac04502a60e3c0aa80530f81055615a84010a05054e1ea86111cf602240108043220a1eda022c0451bad043e218828a810b076453d861e808b011473740799c26012475a40459cb618341db80450c0e00bc30a80211c7218442af805f0a6e15147ce8c2b083220fc3f3844d091e166c7398e771cf612fc22c8a8709de14bc3b582b707c6211c0f883e50416192426e40458c1a18543088e391c1239dc73d804902ad010e3f58a76805f39c400ec01d005e1474021904b008a11dc7f1810f05ee0f8a022c02f0a3a010c825801d0452011401780430a3a412c37080850509011601780430a3a1b8482585a7010a00740228152808700bc077851d003a01e402184771fc60f8c17b84c88087072c02181551bb5072e03c8615044d05560218e5f0c2218340218615010a055489a8f050a0a0d2474d41558086393203cc02f0c220e3403c410f805e147400e8477090e043c7f14043810a00bc28e840900861b84825815503960a161f78b62839700bc28e8043209608a400e4155839600bc28e80430dc2412c2d38dd7008b00bc28e801d10f607e40aa80450799072e01780430a3a412c3708409010a00740ae815396c6072c231404387aa07d4021822702a637ac02f80851da2158c01784090a3a183477683031855054e1ea81f50086054c113c01d005e184428e81bd00ce21ec0fc87b5066a0c541e083a90742030c05d8b8108e603820a9c04302a6007401780ef147e0f5404286110c1a12e41a58dd7044e11fc28142278a0a140c1a484f482a70f5404286110c1a089c25c86591c12141424c8f228087396c00e802f0a3a18441ea81f50086183404284b90cb2141473d4043837a019c43d81f90f6a054c0218315075202ea114c1bd00ce1fb20dac2dd0f6902160da8e6f0c2a021411c839b1cb5021600e802f0a3a18340778acf010a28fc1508229069639dc2bc87d480f300bc30a807884fb19047204239811238e2114c02f0c220e32113c46b005f184401741dd80ae0b0a017c02f1cf505d602c8cec8143016466f402f805e0e6c30380a081af0bd42e640a187aa02147398e7d1b06382410782f5075618fc3db408581120f52003c007095a4252017c6070c1a00ba03fc4471d2100be72d8d831cee00740428067005e185403f8e451d563af486685331c2d01fe042802f00fe)) (q (ReplayFast.packedGroup 6 0xacc84e42f587b20c2c870843b1e2106de6998e5b0c1e06dc17a43359e060b6c78242f584fe0d620dbc60f066a057409081b7003e012c079805322a21fa40748e77063613bc5c18f5d1cf2196444741b787a206dc66f917716d240bc07b8fc2836f06dc004880f1ce239dc17a82db0636360c73d819389de064a0dbc05b00aa39c473b8dd719be117487e882b036e39f219ac3350c1e0dea1c1c5eb1cdd0dee86d83598a060d5602e8e6e866b183c09081bb066a0d3e02d8dd6866b42842814333a27e397a0b3c1671a7d03ce0798190838b1d5c68b4121824207141c78622865f115c02e86970d910c5e2c290bb0c1e184c07c430380aa338a0b6c537101a1da40b642ff9d8218ec759416d85fe3ae2090cd3302ba07141c78c7b19be05b409041c5838a0fcc18142b185624162181c1c51baa071469881c500b631e40ae83030c1e399a181c45d05963eda0b6c3ed02d907162958d331bae0c0c63d815d062e16d44078609038a39ca18bcb850f8639e41ac81208607375c0ae8e710b6a203c309810305ff0b6c73d42e585820aa215ec63905650a1e1f682170b3d05be3d387e702dd0a060749176837701ac3e0416f9f360d242b0900502de0aaa0b6c21702d905be402816e82fb193473e417581c61d0a0b6c055018e1e1a0aec6151cd904f630980828257006465e409f93da39da04dc01919fd020e04e80e9010602bc04e40838c1e027c04e808320222d9404d83b71bae38242a68ce9003241aa04dc09d16ca40441a586e88107026c04f83b70106375c70480990ffe004c00c8017069d024602f86e88107027400e8acf16660244096854300ce14a409585db0bae02f4041828681370274074809b013a007472e860f013e102404d8129027a375c29b88211cd6481c733413d8136027c04e815d20220a0409e415d8c12026c04f8e6718f21c74731413d8122004c204812924f9026e04e80e90c1e027404d80af803a39b204dc09b0c8e027c25c8e09013214dc2a287a910421f9c3f880af1bae017c09e8ebb1d72158c61682a9069205b4382870302de114c1608ac50e460e7c35781ba827b375c25c85371042481c73e40af8972027429b8fbd0142024400991508137027c04e801d0136375c0578e8b1d1a3a1c26b813c815f027c04d8dd7097214dc4108e7d240e39da04dc09f013a0074304809b02ea3a1a04dc60900ce057404f84b91c12027429e881d1f7a100c73e809b015e05f47588ea70d1e320a0bec45510d205f438e8ce68137139c04d40af9d6e33a4757849f0ca5027e04f80af1cdd062e0de818a815f02741bb80ae83a3360c73d90c71ce502be04e80e9015d04966dc8d8e815f396c04e80af1c120af412c860f03a23b0409282c10a9a1fac1548de683a339f417287e703a21512172c2c113e60aa46ba42bd813a01a482c82698ad615d4832826e815f02740748e5b013a02bc73d41e99d82049631f8eb8815f39e430780690c1241642ac856b0aea09bc26f84c909de44342878717015e02ce0e88e7c815f14f420a8fd91b2a09a46c7409f857a183c04f80b31c12397c05787c51d260b047de8ce30032460a059c69f013a0074034860f024a15fc3558cc1085a406407780b2824b027407481251cca02743078125017e14f47ec8e6b1cd2399c38c82690ab201a482c4125813a382430780bf03d2183c05f8259024a12620f4c2c1069a004c2a687c503d2091412c8fbd1986193c677409f813e39e2059c47b016617d439a42bd81d2027204fc09f1cde48cc04e409f8c1e027a04dc4cb0992026c2d5910c8137026c26440bf907a0fba04fc0bf1cdd026e04d809e817f027425b806904b219646eb8e751cb639f473b8e7b057a15b4870855920b1027630a8e711cda02fc073809c85c3184c73d427f876e39ba04ece710c1e396c13f809d1cda39dc73784550c82184c73d8f5f21b90276736827f013a184c704800f1cf613dc170909f212607743f589f31cf10b8600790a10f210b0e3288819161509fe13f8e7085371154434428180b2337213fc0bf1cd905d67418fbd1d0a1bc45a88ce0817f02fc0ba86130c1e375c02f855f07ea3ae41db835482eb184c3078067017e0edc2018e7704fe0e3c375817484ff041c28140bf817e39ba0fcc017192502fe05f8e7083bb00cc27484eb04de15ec17240bf9cda38241a68023017d06967d48e7a817f184c304834d002601a466f8e7b1ce613dc00f8c7b042e0bdc2c483ed0a4601c43c0803e813b185404e80e7017e02743078e6101c6069205fc09d01ce382404e860f1cee396c73e863f01ca19646eb84990ac20bfc73c409d8c2a0a0405f81dd013a375c30781f91f7a3a9411e8e8119ca3a7c747801908aa09fa140c1dd1c1d02760ee80bf069a004c7de81f91bba027467242079d1615b474341dd8c2a02fc0ee8dd70c1e184c07f82071cda184c14d8e6e840f3bf47838f2122be3c9a0eec1dd0c2602fc1a6806917ba004c73e8dd70ac239ec73682c319bd077630a860f03b908067f0807c83bb02fc0ee8fbd06c6081c6eb823d0402399c72e82811cbd08f602f837a8403163c30983490ac208f414d8e871d161eec39c8c5909de30bc1008d84853739dc2458e7a847b39fc74a83351d31081e05f81dd1d1a37a4307840a83bb0d3400980230c1e39f46eb8cdf03ba39da100c7510e9e) (ReplayFast.packedGroup 6 0x7ec7c3915d0f8e0bac341876f0c4236a203ac167036a01443798e711ce639e403a82b705a6059417584f9083a3d5c11084d309a21f9410a82131ec62c9c1eb83d9026604c424885cb16d505967398027213e360c0b2820b042a41040f78c7b1fca05348d8830f03f3072409d416584420b746c1909f004e0594699834d0c1609fa0b2c1651ce631ec09c874a82cb080c27782310e9501d67388e73004e07c410581b905d613e40fe842104ee1f3c3e683e909221e5c41f87e702663f1425f82ab0b960594206807483733f7c01381f103ea427c6c181b9043a08b47ff840f067e32420dcc02703e6094c7ef8f8d029a3f9408b811d235e06fc18785b30bca13b208ac2dd068a04520b3c05102ce08f20c3cfdb05b21c9401986b909d208ac11d4167836a01440138e7303720b4c2e3856902ce360c16e820b042a41040f78c7b2362061c7f241b9804e07c41058167804e171c0b341b59cda009c0dc82d900a206d4850860b03f106d67ed820b004e14b42e3822f02cf427c3058167069a06d20dcce6d04c206e402883831cf639c473c8e73045e0bb427b87ad0fca20e47ab82ab100e12ec25f844d05760afc45188a50b2a13442df90bb101a1db46eb8a4f15e60d1c1f382110e0d098602881b9047b14b4117ce7b1ce2274473941b99cda06e430590a0837306e4305822f00c209841b6823c84c3009c0da422f845e009c0348f95047b39dc7388e75057a360a117c53d103a39dc7378cdf053639d20dcc1b91cd908b673981f79a66337c2088c7a837301440dc41c584ca363c7148c848373182c7398d331cea13c473b416783ea0a64305836a80a306e47ed82d903ee059c0dc8fdb05b207b4013860500a208b40e240518c5a1aec35c84e900a22792116c2d9004e07e67388e7b05da0a8c27b8043099e229458b416783723f6c16c816703ef1c9431686b882cf009c302860302cd06e630181b8826b009c2b440aba05a08bc71491b0811702ac01383a3026a0a3c04581ee837339b40fb81b8822b019c0b481bd022907de01386051ce239ec73b8e7905da010c35284551cde01a429141b58a7a20742e38e711cee39bc6c1836f086615a427781b51bad06e6736860503ee34ca0b3c1b9004e07dc0b3856f1a8107de73b845d03ea39c473d836b205506e684b81b8838b06e4742863d1cfd06e62b78e8a836f46c40f741b1877a0b5409a419589fe361a0c9c01900ae0622054c0a9046a0be20c5c25f146d061e0e482f8830308f41a58dda82fb13cc1818d3682db1a9c3f0416b8f9e1fa450140cf80b6033a090c121038905a6075818a828317e40dc413d803a474a09ac0ab1c4d048e0338b02805f077c017411181d60442090c05b02d503ee07185b881e33b4c00040db827a0002041c083000102b62048154815708b4055409d813a0002054c00b067102067c7888323d100f627782dd0ab603ec2a98765018e02041e9803f007a07dc0a281410151020616e8055002a156c07d80c7015a0a940fb81af22de00ea02ec3ed10fd00d62708386805b49ac27f813480033824699860f0102000401a80f10226096402e80ff01b613bc364802c81b70c1c51986e1030e1f4202ec0db1b1e036c01a8001010203c408982591b6e048c27786e10ab2361c02e83f481e30204000803501b63fec07881211bad048e34691c4824304846c78609060e41fc3e88ea9056e13bc2c882f91909048602d8d831cde048436940f181b602040008ffb01e213bc3e88d8281e3020400080db1ff6048c06d800102d203c46c74169806a4714406817c824703d44fa81211b05036e3098e7b006a000427f80db0812115c42e880b1f7e048c27f84b90d91048e00e827909fe048c04080f50226402c1318dd7239606c485f8b3d166e0b7436190791672182488540db9cde00d427f80810002036c73e831d1ced036e07a905b00a6036c0db4121860e0602078c08101ea0b2201ac0af000100b674d82af1d2900067388d330c26183c0168281000205b40ae8e6f08ae44c40908510805b183c140801302da057404082a1032609fc01a88c501e20c1c44f889b1bae004486c802d03f103c613f8daf04c2369201ac08102ba064c0b6828100320bd46eb80f102d20d6c16e803508ae20c442e87a30ab2202c0d7819500c61c8467e42f584fe0bec737428182ba05b430783550326400418d8f0282db39c4699861302da020407380da82db183c0b641cb866e33e20b6c15d0102072c059816c839717740c9834f036f0c6c73b419389ee39ea095c3cb1d3103de0e58c7e810338246998e5b02ba020407b8e6f0c1e03a413f832e824312e479086eb0cfe0dbc79381931b6103de307808101ee39bc738815d0102048413f845724121b240c98d8281ef0574040812b1ce2020413f80f702b904ae77f8335101a09fc93540f784c239ea06ccce30c8233a2040c1b70242020414084008103184c07b81b70242057404080d9025506960d28e70825739c473e8e7b0a6a06ec6eb40d9813640bc5b48559089a39c46e380d8813739d431d8e7c81030064000809b19fa020427b81bb198e0d2482990a90f4a0b740d782f9025503de30981210376183c07b41d183a239e207bc15d024206dc200806522ee0f4407b90a10a5a0d647148f6308ba0bd46f782b31aed03de8178b690af603dc24443599e1a)))) (q (q (q (ReplayFast.packedGroup 6 0xde0048003004e00dc73e80d1022a026c059860d1cda021c6c182eb09f2414c6eb806b00a1021e0718086822b000c73e80270a8a034c071881300a601ac0b78dd681a339cc001802718f6085406880b30c1a39b411683ed00d23e542108d8281a331ec10a857919be140c1d58057024e0bac871834c810f009c1a68813029a05940db806b1fc2366c259927f0c6212bc30683ff14460c4201bc0090006021c01b40c58c0602ca043ce7d01ca427c32c8dd70ac240340bb4037804e00dc1a686071a6602ac7368d8309f20bac14f4051a1261db43f58a02806f0d340938605010d00260138037059e39c472d80091cde000c01b81ed04aa21ac2a287f11cfa01442ae870307121c12004ce711cb639bc01b80d1022a15740fa8e73014200240aa8e6d09c639ec3a58fb308aa360c13d84cf0189002666f81f518f6002442089f11ed1034672d8e6f006e04542ae82d922e6337c63d80a10012034442089f1222d04560018e7c8147068c031918710e9022e01382d504a207ca01bce6f1ce2000c73e855d1cf20ad401b854500a2192c3538e7524ba396a028ce71000639f42ae82b506460d147388003004e396c32c85c71f3a068c03180a310ea360c26781c1063e161c0b480fb0bee023a021c7c90d8900de1918e5b008603940018e6f1ce200dc73c40438006009c021808b02523b0c0aa8bb700a1022e021808b1cf2000c0138e6f1ce239b466f8e7d056a15740aa832b18f619640b68dd6821f005464c408b808605f40018e6f1cda0ad40aa81b4808739e472d810f0006009c7378e711cfa0ad42ae866f1a6600dc04580430a8a171c2b486a7037204546c1408b9cde39c40018e7d0aba0ad408e815f1b0604d41a281b101161a9c350835f101604bc73d415f9f661dea09ac067037a05a40d385870b9e466c0cf40379cfa157415a8659006d04760018e7d023a0d140d8808b0d4e1a84806835f101639ec6c1812f861e28da08ec87302be360c0d782eb07bd043e66f80031cde39c473a8e7d0142043a039d1751059000e00180af023a000c03980e90afe492c7ae905b073613bc29286ab0c6a009c7398e5b1cf2375c699822d025e39ec145850d0102360a097c60b031a39dc6c182eb0fb50476001801d00e603a43558f5d09de0e6c3018605023a39b2096c0e9004e396c2b482eb05da08b46c182d71cf5047672d8e771a66494c73d407380060e6c03940ad857234ca04fc0e909ce3e12039c003003a39b400180730c0607d4305809f01d2139c5c182d90d763da43b88c28813f396c00180730c1639ec17686031ce639bc73c86db00ba31ec09a8383013e2b3c5b284ef0dae34ca04fc0030c06182c0748e731cb639ec73c805d18f63e348e786db05da39bc33084050de6009c0fa8dd70a1a09541298fe519be06b41c88749080602046c181d106321fec227845318422afc1f481991121020600e820109b101ce001801d1cda09fc001801d03ea020430b80e9004e14b47b18073159e13bc28f809e8103000c04080e9004e02b204fc09f1cbe171c6c340ad84fe18140fa8e5b1cde39dc0488e7b015a375c56784ef07b22ec4405880f06d61f9c3b6812d1406360a056c6051cf60bb402f850d03c209542bc9173056e3d5c3f287e91ec620844f6817916f10206001801d1cda436c2968f6301022b3c27783d9012339bc22a8e76810303a4039cdd71cde024473b405189fa140a003c1bb02a9000e00183231cb5000e7388051000e009c001832b01020db4030861100e610241c18e7b1b0604bc6eb408180a20a8400380ad01420204068c5791cf6159417682431eb607f415b917c81031844028400380a2001c013808101a2000c08e807384aa058c0398d3c823b10241c1811b804e034e2e38d8280070a84056860b03ea0dac63d8d331cee360c001885b05d615646eb89f71f0d034626082a1015a009c30880868103014400380d107ba18443068d331cee39ec6eb82ed0101034602882a1000e02b430884c1004e021e0228cde800f39bc02880d10c0e009c0fa800700ca422c2f8811b1fc645fc23b80d3212a021c526411b83ea18340c140079cde01440688607000e04747f184870c2211dc2ac857b0e3e0f8c24a828909de127408d84bf056e21043f58f57150e0a4208ec007037607d4306836b0c22360c175811d030e39cc6998e791cf6105c6eb411d85d6059a003c60d023a3f8c034917f090e11dc2bd8006823b184408e41b58af2140a0c1c36b1b060bac0b181678b6e3d6208ec11d024f1cf466f411d83ea0dac73d82ed1eb21f3c2bc851a81a3009c071801105e2049c737805101c6009c008834d0c1a06440688611046e047415b8d331cee0e9c73d411d829a038c013807d023a045c2d98e1a81a3038c013834d0c1a06447398c7b0af2375c69980d11ced049e3038050808b15e473d80451a65031607182d9004e29847b440758a5a3d6c29b880d0d9203148474009802a0022028ce6d036a014403a812682cb038c7c6814d02c9049e0938e7082cb009c0f98fdf022e04741298fe5235e16cc2768543037e060a093c1f5030e009c021ce7b1ce639e417684f70086049a099cfe503dd01d60b381b500a2009c0fa807503da3f6c16c87250066094c10586b909d21b6414a823b0e8a07fc38783451c5a0e9417c860b04fe07742bd836b0cce) (ReplayFast.packedGroup 6 0x13e48f6905f000638242d88162809702cc03980351cfa31ec04d82591bae00740018e09096e431400f834d1a660d3c04085b10096360c16b8e7b019e396c09586030a75012e00e8e6d048e3efc0018e090ece08cc73d8e5b0c0a012c0954081896e431400f834d1a660074736806516d2499c04f844d1b06058473d404b841e39ca01ace390c1e42840b48e39006a0274000804b0ba6036a025c1691c7200d404e80010c1e01a40259138806b38e43078e3902d20c8c63d821f1fb6182410f8021142609347ee81f1056e184c7b88615012a02cc01a81bb1f1a02ac0ac86ed01020b740b38a2f075a149c39387150ab215ec73681011cf6396c0ad8d82820305d4034826f020204242ab83e51e1a3e946d541759e3a35647868f1f1e2636ac20b8df2810306ec15b8613041212f413683af0e2a46c42ac85271cda02046ac8f1f1b5637cc58f8e5a810339ec04084ff02b619947d48e60810336ac683883b1b1100d630a85250096020401a80e9245204341799067099505b610d8fe51fae1ca466a416b81ee227c83f837d1fad05a671c81039cde190408141679ffe05961868fe482bf3f5c7f288ba829b284c126821f208218240108f8d029a3dd20adc2ef025e0e5a0a6c21f004206dc0a6830d03f105661b983f08147180c71f4043809204b2002ce71028200140ac80491cf900160ac86f30c1605040548e7b0146183473684f7000a39bc021809b02b6057c8028dd700d613dc25f8559206640bc2918163824e3dca0afc20f107220dc7ad89d11ef607f45778e5b03ce0b744de8d8282b716c45b4902f089a15640d240438a5a11944e882dd05d2396a002c20f0c860014271866f008610d43e28e5b118a02b400c811c82b304b40a041558006382c0248e8c8283183c71c40a38c1e38e43068e6d1cf2028c054c6031ce5028e0018e090c1639ec1078e71065a0b341bf83db07ca2314107860b0c1e180c306800318f6028c409814d015208d49178340827313ec2ea84690c66210437d84be826f03a41b3828d09ca17ec1b48516826b422421540f380b20914079412f89fe3d8c12d866d0d0d04b60018e08823f0ba408f82191706007c193411f96fe0b44073920309ce18d43ee811e82571fbc331411d841e1284232411b89ce0b4410c81370c8a056c35d4115802e13142d2866281db03b416382fc81ef0d5c182886481e710c416140b9810e40cc7e985e10b5202e41d940bb838602ea064ce7b1ce6360c0648c7a811b008404640cd8e3218ec35681c6817f072c63040ab87923f9406640a39cda39ec6c18e7920d239ca02bccdf00ae375a050ce990c823ae202accef00aa350a043c47d1fa640cc0a0828480ff0284737407581d6064202ec715032e063a028c00b001a416a004c06b085210e4142400380120e6c00140379c52022a001c003015e0022001ce5b006e014402e8003001201cc0749011004e171c03a8d3280bb01440018009010e0172028c00300a201cc01b8f8d0012009c2e380751a66360c07480a3080501d600180731cde01d46c14051806e02ac013800901d20d3469980270006002403f80b30c16180c07980e9069a39e473d8e731bae0bb41458d3d1b0646c40f580508157009c2e38009004e00dc074834d1b0602ac0c8812c8163007472e40a3811607d42968f6301460b7418a83ab0392082c8cd88b113ad028e10182f909de02c41eb83e50aa900d60ac80348117204c0c6851f014606148cd403581d217d401a408781160b6431a80871fbe3e9a051c18d184e147c2038b62813f418407482b0810f139c7c8405d80060024045805d06c600dc7148095004e03a41a68029010e182c04f85c702d6414417f90b30f2e1d9a04fcd8d1b2a35d41258d92810f002404a800301d2022c397802703ea09d405f85c71a0e36346ca8d911aea071438c834917a501fe31a8581010d00de01b8e5a80fb1604819405d81d216040514037806e000c03f805d00e70ad4737405d80060174059807d001211f4400865900e501fe004807d01d228fa02ec07d001200740018027073a0db443d80f722c603fc3058087025644cc02e860300fd00de01385c71b0607d4004809f000615343f5807d01d2009c1b6887b006e1964459821c80e7337c2bc8dd700e6360a04fc11b00fa000c013887b025d021e0f68635013e025c129902280fb396c00481f500fa121400e8d331ce639b463d83ed02721d2c2f3407d800600246998e7d023a0ad43028e6f1cf6021c03e8579019e375a05ac0b502290476001811d025f19642828784823b34cc00480e9004e171c2a68d830eda047473d91410ef5047600e8e6d031a0cbc2c08e6e822b139c0f68fdb0c6a2e0c04f91bf0716173c81185ad1f4e02542c640d388ae48e2068c0e90dd102d6013863502f6027a04bc02705b202d404f407d81d2009c0c8407380ae025a022c073235d00de01382d3081e07c2004c3231ce200dc7ed820b05b207b40048003004e396c02280511b060bac0fe87cd0fce0aac21f8658808b396c00180371fb6082c16c8009004e01f46c182eb03fa1f3c3e6883f0fce0aac1a2865901ca07341a6804480fb3f6c1058009004e038c1a68175008b34cc0fa8cdf024e15e4022861b0c161f3c1b581fa80a3204c035807c806f396c0048003006e0144043c09501350146013817501a5)) (q (ReplayFast.packedGroup 6 0xb2047c02710063f940674081802e14b203bc017038d01ce00b853680d306a40004065802e064a031c0f50dd1016e17783b480ab005c93e403580a21ddc08680e913e9008e28180178046183c1db80170c1e008a00bc0b300aa005c01a8023013a174c0004055864600d201ec1db0c1205b40994017802e040c71e4035804618540318023007a00d403280550c12183c7488e7f066602841f691931b0d015615b806300aa020402d8fdf03020194011803d006a18243078e7f01423a4406c819505ed0196309802280c7015401180db1cda0204309809500ae00d401e80291b06396c2bc8e7b0aca13fc1778227025e18243078f1280ab008c02a80530a66036a02dc0db0045015602a8103004501560118e5b00c600f404080350a4a42ec87e8317089a184c02a805b1b4e33dc788801523e9016e01a803d00520c2c3d780150a0e116c67d82ef0d4901560408525013a184c87e803d006a3bc46d18efb19e60054072802702a5008e71c8017802e0424096401780aa39b400b8d33004604b40248035010202cc03990331fa6156421c81371ce23e941f680a8802f005c011c03d1b05005e02d80350052026409680490102005c0328b69088240bc83080230e860e3c23c808f01d206aa00bc05b000a02640938035025a005c10685a1022a396a02dc12d009202ca02ac035025a012404080290c1a01a483e809f0c7e1cec029805b00aa01dc0d184411c5d027e09680490c1a00f4092801d226e00d400b820d00d241f475d81391ed901a6306801d010200d40148069171a184423b8077017a06bc01a812d041a012401e8125226e12340f44073806a012401e8029018a0322025c1551c7500f604f804b007a08e4039409f800638e4025c103007b012c01e860d016500f601e804b00c7183c059403d807a0194034804b1c7202cc30180350052038a01ec04b010200d4014809f007a40cc0528269017100f60318081007a03b421c80ef0aea031c1b440ef810203b421e8063013e00f4077842d08f20cf428784c70a9e06ca076c063013e00f40a4850f01de10a423c81b3007a027c0a8814881c708b4736403d9f26000471c8f931c1200d410680e30856012c03181350b5a156404f842908de005c30680291c5e04846998cdf1cda00f473840e39f26382401a804b0002020471c820d0882049c00b809f0c1a018c6998e7d19be39b46eb8e710ac200f68f0803d0cc5016e6f4805b1a85031e28780ef0a25027e059804b818e012c04f80630102182430991712502183c8ab85ff07820f1414e829311a60d72063c04b0c1e031a067c15f03dd031e02580c7096e027406780fd01c63eac025806301ee39da067c0e3019e107c02580c7096e3eac04e40c7818e03b420f82df1ce103f6040804b0a32027404f889f03b605ac83f88d303de06740058293085a068432d40bd80d202f45928bc881db020428c8e70818f012c04f8081019e14645b48429084a02740768ce50016003c034857b1fa207bc30986090cba197c105821b0c2a1ca434d83c90bf20c34290813f028a34e40298035018e099c01d40cf8096027c04080cf00a2027432e8629165d033e067809d073a0002067c1ef0c12197410d9014813f00ac71c80cf013e003c7ae84ef00ca01a4029860f01da39dc00e8d33063639b2067c09f00d2018c040804b0002033c3078e771ce203de03280ed00d2184c6998e5b1bae39ec2da880f05b60572076c3cf0069027e7c9809e819f03dc0768fe481470c040b2409f81c600ac82d8087813a38e203bc5730101018e067807700c603fc0254077820200d403180ff016601dc10b820d014501de0438d33071e03f411f8101006a005c0f287c30f06027c217807719bd027e06780b317820012043c101019e018c07f80fd047e0204043913b02520b7404f87b5025615241bc9160825700d408080fd047e22ac3df8f6302520b740c58a108253112c01a4109809201ca07fc10901fd03f607e80cf80e6018c06782a101fe045e0218e3881ff027412b808281fb018c07e8525013a012a07ec0b3010e183c01a8e390c1a020401480fd088239b40fb80a881fb183473680870c1e38e40408365006a00a4444822c819f03fc03180cf01fa02ca07fc0cf1cb6042c0024087810200d401480a5010d03f601585250bba027471b40cf81fa03fc199889b02020124067410180c6382207ec06301fa0404039410984e20002080c113000903f60948e0700923e2a075c21b165d018e013806310f1033e13e8e3c80c7018c055c0031c71018e00580ab0102033c031830d02bd018e067800b015602040758063027606fc0af4063828a033c105806300ce01ac307803501b241cc00a80c700761dfc2fe40cf80d6002c055808101d607c40f7861302ce3f943078615041248fc1d883a3075e03fc086871502862ccc0bf857d01fa1482055c0ab00163ffc07582d3029e045c0b9813a815703ac7d5409f81d6324204dc3310675020604d83830096183c850404b9c7200ae001802a806b00d40218073009600d463d8003013639f40598e091ce2183473680811bae158404f800f00a601942d891ff23c2091c3678d8309de05bc73d85671cb5027e73880811bae15843068e6d000638244098d8323da371c2268b690b62015c7b940818c1a39b4738806b003e204c0728d83069a) (ReplayFast.packedGroup 6 0x2c10580e5044a0adc000810700ba3822022c37701ba0a5c06a865d014e4672005c0070106023c000808904d6234c09a8209078e0f1430783770c120074869800b00c2022c0268107018204f484c85d109021294224865d047e011415b80c91c11022e00e81cf07fe17cc25183fa8113183c041808f01ce044c07b8fd480eb39cc2bc82ca801b07bc7b581f10146082407880b70019019603380650062000c70480751cf60bb4042812902223a4400783fc80eb01940018e0900ea0db4018407580ae0214139802280cb02240018e0900ea00c428f8dd7001e2e0c032804905420c940748cea8113184c71c40758062147c1148c2680cf182471c807500ce382463d820d0c0a026c73d40758c1238e4044803100ce382430482a100920dac03a865903ae0464045407580ce022470480311056049c0428097011200c44158127014a01d204bc0310092022c73d40899fde030c0338e09006216c4077807f0222015a033c0031fdd00c60448613003500be73b8c7b03b239d200dc0890542036c00a80e31a66022415080db002a03b40578015003639ec6c184ff200211c40a2401b81120a8405780db002a01bc0ef8d831cf613fc177813301023d8c59383d7026200c4194853f00361e740a54015829a00540338089054202bc06d80b5012e004c017801d017e360a017c02f0492284c04c838507820c4c11140bf821e11fc09780fd0a7202fa05ac6130111019e3048088802b022430980890c120a8404480af01b6360c73d84ff002a02d40904015829a00546c18089015e0a8406d8067192a03f405a8c98826704cc6c140678542036c12482b700cd02d637b80b4829b052402982a10112078c06d414980aa02ba0a2c38f1bb503c6135826d0791022671c80890056360c15081450cb203c20a2c2eb0006160470480b30c6a39e209fc02101a504b6001801d0eaa0512044ce391b06010c0968e7d01120e3c6eb412d825a16c409f4027804e034a080c4cf020100e6304821f0071051600e8e1e81f7204c273863502fe03ea0a1c181004504fe00e8e391cda04ee03f80ee827304b46ff4135a442074a092ce731cf628546c140a5802603ba04dc2ed01490036006809a80d300340344017801a005a022c00d008902b600680ac8247003409a411d801a1d0a083c00d020d046600682d6822700341564103801a0ae207cc00d020503de006866881db003424d40e7801a0d42072c00d23b1038e0068a3e81c3003420140d3801a0d32061c00d2021029e0068c0e811f00348054011801a0042004cb6900110236021923680b700345bf82e903aa027408f8fbd000100e600e84d8801f3ef4006c00d0c22003c02d80391c89003e01c805b011a410c862909f01da003c721408d80b600e40468e3e80b71854006400fa13e431427d904301c6133c092400d9cda003c006808e801f02340078c7b1ce6427c86284f9026d003e86284b7013a410c84f800f0492087c3078613056e016c0958f1f0cfe3c12047d0c51b9e427c27c800f023203dc2ac855f089a10b471e408d9fde00e607280031c12039c0248659011a410a006d043213e0bac0478f5903fa01cc105825f213e431427c904305d60034007880d0f2e0f5c7b784db02620f9422681af014e051401c80c3009e31a2047cf5b01010236078909e80b7427c00684ff2326434402d4089869203c2043c01906c1019e27f919300b60f940a28b9e80bb2fe403b40338b6a02a2017c3c7078609747e84007800e182408b4007822e03940038525217643d421c809d0c2a00bc0138803069a0d4c26185df0c1e1222003c08701b6001c0f6824d011200ca003c615010e036c309838f03ea044c08e80670492008410f860f011a1ddc15b81051a66053402e8559011e001c761408f81a63b146d281331e09019e08e808701b6200c04380db011e094c01783c901c203e409184a700cd038604380db005e0e3c070806701f1047604380db005e0222089c08701b607b40178089011d03e61c7817d071e02ee2bc8022811f184c04380db01f20e3c06788610046284c009847f021e16740f9808f0db60adc35480ba81f3021c06d838f117a05f2017c24d01d5001e73686111cda18541c78087000e03e471e854b00e600bc013832b082500be71e802f1c0103e61c78e6d0c2a021c003854b0c0e183403580f91c8614cc0548e090f8a0b0430e81e681f342ec2c280f8821f043c67d40339006023c019872505b213a430486b90e1e1d1437740bb8782197c32d811d0bfe1d24388408990060d4a033c06704da02ea043c35b16c20224089835b16c2021a08ec65f0cb612ac76340fd89fe03f200bc0170239034e00b80d2826f005c1fb4135802e0cba099c0170da904be00b8b5e8257005c1594129802e1192092c0170829048600b85ba8233005c3514115802e1ada086c01708bd042600b81188207005c2544101802e0a0a07fc01708cd03f600b865481ef005c90440f5802e4702078c0170bd103be00b818881db005c16240e9802e1262071c0171101036600b8596819f005c2a240cb802e14f2064c01702e1031e00b8702818b005c38040bd802e19c205cc0170a0902ce00b86b08153005c2a64085802e0212052c0170755028600b8298813f005c065409981e2000410f82491426183c0cd83850c260ee4104402d802e))) (q (q (ReplayFast.packedGroup 5 0xe6c00080130016019c006400b8016004e30480008017001c00e8e851d0e012c71d86f30006382c0098e8b0b5e002c7bd80b101f231f400b82dd0b9a18dc2778d35141e030c2ac812d0de2124c01640178026007471d804b0de63a2c00580b11d0e03647ec80071d0a1ce45198345005a03142ac87192356139c74440138c0a0002005c0030542007474580131c15000605780011c12000c73980071cea39dc71c8685001634cc22e86131cf600bc065824f054e008410f80690fb20f94771804f03de02f402683430d8201ec14b9049188d002e73b80e319be001c73a807310420a6c0138e6e800339cc00381df0016000406d8613002e39d473b8e7b00360a1c73e81030ba603cc7374017823e018408d400b9cee005c71c820f0016011c699400b8086350c046800b08ba20a200bc0071cea38e41078077050e3dec80781028017000c03c8007802e38e4304800b002e38e43098e7b000e39f400c8e7700b6006e73987391cf203fc36d82dd0b2641e427782b70202412a00cc141002f006c057800303ea002c704820f0252028407c807705ba31ec7bd8017003216c408182e9071e0dac7fd8e790c160be473d832d1b05006e0128e7300de002c05780030c06382407c80cb0fb2006c73b80ad05ce1e12012ce73000602bc0058603080239dc01a802500fe018c7374035815e015c02a402d803a081c74640258216002a009c0cf0fce00c400e82ed1efe02cc08684d71d1203ec63e400b815e004c72d80db001634cc00a8095024e02ec01c8030802b048c737400b8026396c01880db01c6002c00a807f0175005672d80310026036c00580e30222015c05d40138026004605581388017008400580108027396c009800700620054012865901721d62012c073101a02a43b6860304b239cc7378129175a048c16e825f146e34ca00dc0071cf9005600981df01b60054032820f06d6028200ac0671ce5004e0ef80db1c7100360018e368017008410f800c800f005404186090c260074003801b0016365c7678ec31d9200b4646400b8646002a003c00b000e00d40098051004a050a01ac083002a1824022801100a600d41bb8061003a31ec736809100e900d604180110016182400e8015006a09548208fdf01d6081406f90650776110c0498105068213bc63d8e73026e39b201ac0150022014c05d40158106002c003821f0492284c01090410022005401a806c802b002c0228083004200f4008821f2082184c00e8377001a00547618ec501123b2a01ec08f007902266cb83811d9d020e055800a808b002c0018140801738240248e390c26020c04780010c12183c04483c5008a) (ReplayFast.packedGroup 4 0x400a810b001a001c05780a90f3203e40058c7b1bae00642d8860b1c5239ec3b38d828033004c005810b003100560058015015d004e0398e5b00160034020801280330d3c0114017871e16c2009c0130062001c021800d1026014c04280170b6200dc73d40178062204c02981488027002c00681df0a56337c1c78013069e0452009c00b006631ba005c00b1a6500367048003000d002e00380031c12003c00385b1001603bc057400b801e015c00785b10016001c09d80ae801701f400040079c72183c000c0010c12045c006801305d20074003800b1c8e390c00b8e528017004c00580031c12006c00f812301a203e400c401f800e3a6c74980171d2d0076006801305d238e400e802b1cf9007673c800b002600ac00d80070006382400b80f900e60204641880d0f1e007475980d705ce36343d08d32803b0034009800b0d6613bc00f91c501a634ca00dc0071d5e3aec75b8017801a004c83c82b714660d140668a2b0c95004e000800b00ce396a006c0010016019c72d8017001a007420080070016382400d801305ba39d466f824516ea083463d809f003e034c1b5401d80de003400b800b1c12004c16e809f01f2040c1b5401b802638e400d800d1c1203e463d401b9cde002c0148e770246018c00cc0590159005e0098e38801b)) (q (ReplayFast.packedGroup 3 0x375c7f38561099e003c0048006801f00046eb81df013a38e402480cb1fb202a43f58e7d1cb60b8c15482e5018e0adc73c87170d79002e0008e70801302a40048dd7010e047466f400981521db471c800b1cda18341c781bb19be31ec08491dd1cea0dac23b86070c220024092400b9c72002c00b806b01521db43e28781071e337c0708c7b041a22ac08691dd00ba09041b88071072a0c841ba803f007604ac1c983eb028d002e00b8022800f00047388e6f000e39dc00580031bae157c02f8e0921f634cc007800d8b62008a005ce39000239c40038e6f0002027418492571cf639dc6eb81571b05001e00280018026) (q (ReplayFast.packedGroup 2 0x39c400080071c12000c71c80090c2639ec0028e77001639b404086ff1ec639bc16d813f1a65002663d800b1cda00241f680071c12000c71c80f505c1002e0038e0900060f52004ce73000e18240084007800e002403f800c801300040ef809d0012002a003c0010016077c04e8e39009239f4067838f1f36) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28464 : (runProg 6 (evenMask 217) (s28464,get4 s28464 0) p28464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s28464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z4946,Z967,Z967⟩,⟨(R Z1866 u98 98),Z5653,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7491 u34 34) u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z283,Z3806,Z283,Z283⟩,⟨(R u32 Z1210 32),Z5052,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,(R (R Z6823 u21 21) u85 85),Z2024,Z2024⟩,⟨(R Z2837 u117 117),(R (R Z7653 u21 21) u85 85),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z495 74),Z4239,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1394,Z5202,Z1394,Z1394⟩,⟨Z2210,Z7007,Z2210,Z2210⟩,⟨(R Z3127 u57 57),(R (R Z7742 u34 34) u98 98),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z654,Z4762,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5365,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R (R Z7332 u21 21) u85 85),Z2339,Z2339⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z4973,Z1019,Z1019⟩,⟨Z1906,Z5706,Z1906,Z1906⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7523 u34 34) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1254,Z5081,Z1254,Z1254⟩,⟨(R u112 Z2058 112),Z6852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R (R Z7670 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z511 74),Z4395,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1414 32),Z5256,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,Z7092,Z2236,Z2236⟩,⟨(R Z3182 u64 64),(R (R Z7765 u34 34) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4847,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1599 96),Z5395,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z7351,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3706,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1107,Z4998,Z1107,Z1107⟩,⟨Z1960,Z5817,Z1960,Z1960⟩,⟨(R u49 Z2693 49),(R (R Z7574 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z351 u67 67),Z3877,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1316,Z5136,Z1316,Z1316⟩,⟨Z2110,Z6933,Z2110,Z2110⟩,⟨Z3005,(R (R Z7687 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R Z563 u67 67),Z4547,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),Z5294,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3248,Z7813,Z3248,Z3248⟩⟩,⟨⟨Z763,Z4909,Z763,Z763⟩,⟨(R u96 Z1645 96),Z5466,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z7394,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z5021,Z1154,Z1154⟩,⟨Z1998,(R (R Z6721 u34 34) u98 98),Z1998,Z1998⟩,⟨Z2787,(R (R Z7636 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R Z405 u80 80),Z4091,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1363,Z5177,Z1363,Z1363⟩,⟨(R u74 Z2166 74),(R (R Z6973 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3077 u64 64),Z7710,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z632,Z4671,Z632,Z632⟩,⟨(R Z1516 u85 85),Z5340,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2314,Z7150,Z2314,Z2314⟩,Z3322⟩,⟨⟨Z897,Z4930,Z897,Z897⟩,⟨(R u115 Z1808 115),Z5547,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2437 112),(R (R Z7429 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3645,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R (R Z983 u67 67) u81 81),Z4950,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1871,Z5669,Z1871,Z1871⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R u32 Z1219 32),Z5061,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,(R (R Z6827 u21 21) u85 85),Z2028,Z2028⟩,⟨(R Z2865 u64 64),(R (R Z7657 u21 21) u85 85),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u74 Z499 74),Z4271,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1401,Z5206,Z1401,Z1401⟩,⟨Z2215,(R (R Z7058 u34 34) u98 98),Z2215,Z2215⟩,⟨Z3141,(R (R Z7748 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z663,Z4777,Z663,Z663⟩,⟨(R u96 Z1558 96),Z5373,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,(R (R Z7336 u21 21) u85 85),Z2343,Z2343⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1028,Z4978,Z1028,Z1028⟩,⟨(R (R Z1920 u97 97) u117 117),Z5712,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 Z2661 115),(R (R Z7529 u34 34) u98 98),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R Z321 u3 3),Z3860,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5092,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z6859,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7674 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4415,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5269,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R (R Z7097 u34 34) u98 98),Z2240,Z2240⟩,⟨Z3193,Z7770,Z3193,Z3193⟩⟩,⟨⟨(R u74 Z714 74),Z4864,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1603 96),Z5401,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R (R Z7356 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3447⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3712,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1121,Z5002,Z1121,Z1121⟩,⟨(R Z1972 u98 98),Z5833,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2748,(R (R Z7578 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨(R u74 Z1336 74),Z5150,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6944,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7691 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z590 u16 16),Z4575,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1485,Z5308,Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z7120,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3252,Z7837,Z3252,Z3252⟩⟩,⟨⟨Z767,Z4915,Z767,Z767⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5511,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u48 Z2409 48),Z7402,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,Z5032,Z1173,Z1173⟩,⟨Z2002,(R (R Z6738 u34 34) u98 98),Z2002,Z2002⟩,⟨Z2796,(R (R Z7641 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4159,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1372,Z5188,Z1372,Z1372⟩,⟨(R u74 Z2178 74),(R (R Z6978 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3094,Z7719,Z3094,Z3094⟩⟩,⟨⟨(R Z639 u9 9),Z4727,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1520 32),Z5346,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,Z7160,Z2319,Z2319⟩,Z3326⟩,⟨⟨(R Z908 u50 50),Z4934,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1826,Z5565,Z1826,Z1826⟩,⟨(R u48 Z2462 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3654,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z996,Z4958,Z996,Z996⟩,⟨Z1887,Z5685,Z1887,Z1887⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z7506 u21 21) u85 85),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨(R u96 Z1235 96),Z5067,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z6835,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2872,(R (R Z7661 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u74 Z503 74),Z4335,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1406,Z5227,Z1406,Z1406⟩,⟨Z2223,Z7066,Z2223,Z2223⟩,⟨(R Z3155 u117 117),(R (R Z7752 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z668,Z4793,Z668,Z668⟩,⟨Z1572,Z5377,Z1572,Z1572⟩,⟨Z2347,(R (R Z7340 u21 21) u85 85),Z2347,Z2347⟩,Z3399⟩⟩,⟨⟨⟨Z156,Z3683,Z156,Z156⟩,⟨Z1034,Z4985,Z1034,Z1034⟩,⟨Z1934,Z5761,Z1934,Z1934⟩,⟨Z2671,Z7562,Z2671,Z2671⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R (R Z1304 u81 81) u121 121),Z5113,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z6871,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R Z7679 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4515,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5273,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),(R (R Z7107 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3207 u128 128),Z7783,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z735,Z4885,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5405,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z7361 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3455⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3719,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1138,Z5013,Z1138,Z1138⟩,⟨Z1984,Z5848,Z1984,Z1984⟩,⟨(R Z2757 u50 50),(R (R Z7591 u34 34) u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z379 u16 16),Z3885,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u74 Z1343 74),Z5155,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2139,(R (R Z6949 u34 34) u98 98),Z2139,Z2139⟩,⟨(R u115 Z3030 115),(R (R Z7696 u34 34) u98 98),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R u74 Z595 74),Z4615,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1499,Z5319,Z1499,Z1499⟩,⟨(R u112 Z2285 112),Z7126,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3260 u128 128),Z7849,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4922,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u112 Z2429 112),Z7414,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩⟩,⟨⟨⟨Z250,Z3769,Z250,Z250⟩,⟨(R Z1195 u85 85),Z5036,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2007,(R (R Z6794 u21 21) u85 85),Z2007,Z2007⟩,⟨(R Z2808 u51 51),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u65 Z449 65),Z4199,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,Z5194,Z1377,Z1377⟩,⟨Z2193,(R (R Z6982 u34 34) u98 98),Z2193,Z2193⟩,⟨(R Z3104 u128 128),(R (R Z7734 u34 34) u98 98),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z645,Z4741,Z645,Z645⟩,⟨(R u32 Z1530 32),Z5356,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2330,Z7169,Z2330,Z2330⟩,Z3331⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4938,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1840 u34 34),Z5571,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2473 112),(R (R Z7447 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1014,Z4969,Z1014,Z1014⟩,⟨Z1896,Z5691,Z1896,Z1896⟩,⟨Z2628,(R (R Z7511 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5074,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2888 u128 128),(R (R Z7665 u21 21) u85 85),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u74 Z507 74),Z4379,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨Z2228,(R (R Z7072 u34 34) u98 98),Z2228,Z2228⟩,⟨Z3163,(R (R Z7758 u34 34) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z680,Z4819,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5390,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),Z7344,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3430⟩⟩,⟨⟨⟨Z161,Z3699,Z161,Z161⟩,⟨Z1039,Z4994,Z1039,Z1039⟩,⟨Z1953,Z5772,Z1953,Z1953⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,⟨Z1309,Z5131,Z1309,Z1309⟩,⟨Z2084,Z6899,Z2084,Z2084⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7683 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z557,Z4531,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5289,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3222,Z7791,Z3222,Z3222⟩⟩,⟨⟨(R Z747 u16 16),Z4899,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 Z1636 32),Z5413,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z7376,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1142 u85 85),Z5017,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1991,Z5859,Z1991,Z1991⟩,⟨(R (R Z2781 u114 114) u117 117),Z7628,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z391,Z4007,Z391,Z391⟩,⟨(R u74 Z1353 74),Z5168,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),(R (R Z6961 u34 34) u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,Z7702,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z606 74),Z4639,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1508,Z5333,Z1508,Z1508⟩,⟨Z2295,(R (R Z7133 u34 34) u98 98),Z2295,Z2295⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4926,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5543,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2433 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3530⟩⟩,⟨⟨⟨Z275,Z3793,Z275,Z275⟩,⟨(R Z1200 u85 85),Z5043,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,(R (R Z6818 u21 21) u85 85),Z2017,Z2017⟩,⟨(R u115 Z2819 115),(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R u74 Z488 74),Z4219,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1385,Z5198,Z1385,Z1385⟩,⟨Z2204,(R (R Z6995 u34 34) u98 98),Z2204,Z2204⟩,⟨Z3115,(R (R Z7738 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z650,Z4749,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5360,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,(R (R Z7308 u21 21) u85 85),Z2334,Z2334⟩,Z3339⟩,⟨⟨(R Z957 u3 3),Z4942,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1852,Z5588,Z1852,Z1852⟩,⟨(R u112 Z2481 112),(R (R Z7452 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u115 Z969 115),Z4947,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R Z1868 u98 98),Z5665,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7499,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,⟨(R u32 Z1215 32),Z5053,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R (R Z6824 u21 21) u85 85),Z2025,Z2025⟩,⟨Z2840,(R (R Z7654 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z496 74),Z4243,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1397,Z5203,Z1397,Z1397⟩,⟨Z2211,Z7032,Z2211,Z2211⟩,⟨(R Z3130 u57 57),(R (R Z7744 u34 34) u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z658,Z4764,Z658,Z658⟩,⟨(R u96 Z1549 96),Z5366,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),Z2340,Z2340⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3670,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1021,Z4974,Z1021,Z1021⟩,⟨Z1912,Z5707,Z1912,Z1912⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7525 u34 34) u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z315,Z3856,Z315,Z315⟩,⟨Z1255,Z5082,Z1255,Z1255⟩,⟨(R u112 Z2061 112),Z6853,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R (R Z7671 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨(R u32 Z1418 32),Z5257,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2237,Z7093,Z2237,Z2237⟩,⟨(R Z3184 u64 64),(R (R Z7766 u34 34) u98 98),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u74 Z702 74),Z4860,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1600 96),Z5396,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R Z7353 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3443⟩⟩,⟨⟨⟨Z178,Z3707,Z178,Z178⟩,⟨Z1112,Z4999,Z1112,Z1112⟩,⟨Z1966,Z5819,Z1966,Z1966⟩,⟨(R u49 Z2698 49),(R (R Z7575 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3878,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1328 u10 10),Z5137,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2122,(R (R Z6934 u21 21) u85 85),Z2122,Z2122⟩,⟨Z3006,(R (R Z7688 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R Z564 u67 67),Z4551,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1458 96),Z5296,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,Z7819,Z3249,Z3249⟩⟩,⟨⟨Z764,Z4911,Z764,Z764⟩,⟨(R u96 Z1648 96),Z5467,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7398,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,Z5029,Z1165,Z1165⟩,⟨Z1999,Z6732,Z1999,Z1999⟩,⟨Z2789,(R (R Z7637 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4111,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1368,Z5179,Z1368,Z1368⟩,⟨Z2168,(R (R Z6974 u21 21) u85 85),Z2168,Z2168⟩,⟨Z3080,Z7712,Z3080,Z3080⟩⟩,⟨⟨Z633,Z4707,Z633,Z633⟩,⟨(R Z1517 u85 85),Z5342,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2315,Z7151,Z2315,Z2315⟩,Z3323⟩,⟨⟨(R Z905 u50 50),Z4931,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5548,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2456 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4951,Z989,Z989⟩,⟨Z1873,Z5670,Z1873,Z1873⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7503 u21 21) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5063,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,(R (R Z6828 u21 21) u85 85),Z2029,Z2029⟩,⟨(R Z2866 u64 64),(R (R Z7658 u21 21) u85 85),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u74 Z500 74),Z4299,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1402,Z5212,Z1402,Z1402⟩,⟨Z2217,Z7062,Z2217,Z2217⟩,⟨Z3147,(R (R Z7749 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z665,Z4782,Z665,Z665⟩,⟨(R u96 Z1559 96),Z5374,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,(R (R Z7337 u21 21) u85 85),Z2344,Z2344⟩,Z3394⟩⟩,⟨⟨⟨Z152,Z3677,Z152,Z152⟩,⟨Z1029,Z4979,Z1029,Z1029⟩,⟨(R (R Z1922 u97 97) u117 117),Z5714,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u115 Z2662 115),(R (R Z7530 u34 34) u98 98),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R Z322 u3 3),Z3861,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5107,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),Z6861,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7676 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4419,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5270,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z7103,Z2241,Z2241⟩,⟨Z3202,Z7772,Z3202,Z3202⟩⟩,⟨⟨(R u74 Z715 74),Z4866,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1604 96),Z5402,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R (R Z7358 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3451⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3713,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1133,Z5004,Z1133,Z1133⟩,⟨(R Z1976 u98 98),Z5839,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2749,(R (R Z7588 u34 34) u98 98),Z2749,Z2749⟩⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨(R u74 Z1339 74),Z5151,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6946,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7693 u34 34) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4579,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R Z1488 u21 21),Z5309,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2279 112),Z7121,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3253,Z7838,Z3253,Z3253⟩⟩,⟨⟨Z768,Z4917,Z768,Z768⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),Z7409,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1180,Z5033,Z1180,Z1180⟩,⟨Z2003,(R (R Z6767 u21 21) u85 85),Z2003,Z2003⟩,⟨Z2797,(R (R Z7642 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z4175,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1374,Z5189,Z1374,Z1374⟩,⟨(R u74 Z2181 74),(R (R Z6979 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3099 u128 128),Z7728,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z640 u9 9),Z4733,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1521 32),Z5347,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,Z7161,Z2326,Z2326⟩,Z3327⟩,⟨⟨Z920,Z4935,Z920,Z920⟩,⟨Z1827,Z5566,Z1827,Z1827⟩,⟨(R u48 Z2465 48),(R (R Z7434 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z998,Z4966,Z998,Z998⟩,⟨Z1891,Z5686,Z1891,Z1891⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7507 u21 21) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z297,Z3831,Z297,Z297⟩,⟨(R u96 Z1236 96),Z5069,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2878,(R (R Z7662 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z504 74),Z4339,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨Z2224,Z7067,Z2224,Z2224⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7755 u34 34) u98 98),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z669,Z4795,Z669,Z669⟩,⟨(R u32 Z1573 32),Z5378,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R (R Z7341 u21 21) u85 85),Z2348,Z2348⟩,Z3424⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z1036,Z4991,Z1036,Z1036⟩,⟨(R Z1945 u34 34),Z5764,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2673,Z7563,Z2673,Z2673⟩⟩,⟨⟨Z334,Z3869,Z334,Z334⟩,⟨(R (R Z1305 u81 81) u121 121),Z5114,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z6874,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R Z7680 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4519,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5274,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3208 u128 128),Z7784,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z737,Z4887,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5406,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),Z7366,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3456⟩⟩,⟨⟨⟨Z194,Z3721,Z194,Z194⟩,⟨Z1139,Z5014,Z1139,Z1139⟩,⟨Z1988,Z5849,Z1988,Z1988⟩,⟨(R Z2759 u50 50),(R (R Z7592 u34 34) u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨(R u74 Z1347 74),Z5156,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2142,Z6952,Z2142,Z2142⟩,⟨(R u115 Z3033 115),Z7697,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z599,Z4619,Z599,Z599⟩,⟨Z1502,Z5327,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R (R Z7128 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3261 u128 128),Z7850,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4923,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1770,Z5540,Z1770,Z1770⟩,⟨(R u112 Z2430 112),Z7419,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩⟩,⟨⟨⟨Z261,Z3771,Z261,Z261⟩,⟨(R Z1196 u85 85),Z5040,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,(R (R Z6796 u34 34) u98 98),Z2010,Z2010⟩,⟨(R Z2810 u51 51),(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u65 Z450 65),Z4207,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1379,Z5195,Z1379,Z1379⟩,⟨Z2198,(R (R Z6992 u34 34) u98 98),Z2198,Z2198⟩,⟨Z3105,(R (R Z7735 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z646,Z4743,Z646,Z646⟩,⟨(R u32 Z1531 32),Z5357,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2331,Z7170,Z2331,Z2331⟩,Z3333⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4939,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1843,Z5575,Z1843,Z1843⟩,⟨(R u112 Z2474 112),(R (R Z7449 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3663,(R (R Z61 u10 10) u34 34),(R (R Z61 u10 10) u34 34)⟩,⟨Z1016,Z4970,Z1016,Z1016⟩,⟨Z1897,Z5692,Z1897,Z1897⟩,⟨Z2645,(R (R Z7512 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨Z308,Z3852,Z308,Z308⟩,⟨(R u96 Z1244 96),Z5076,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2891 u128 128),(R (R Z7666 u21 21) u85 85),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u74 Z508 74),Z4383,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1411,Z5250,Z1411,Z1411⟩,⟨Z2229,(R (R Z7083 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3168,(R (R Z7761 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4824,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u32 Z1580 32),Z5391,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z7346,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3432⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3701,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1040,Z4995,Z1040,Z1040⟩,⟨Z1954,Z5775,Z1954,Z1954⟩,⟨(R u49 Z2686 49),(R (R Z7569 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z347 u67 67),Z3874,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1311,Z5132,Z1311,Z1311⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6920 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7684 u21 21) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z559 u67 67),Z4535,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1451 96),Z5290,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3234 u64 64),Z7792,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4904,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5414,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨Z2401,Z7377,Z2401,Z2401⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3739,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1143 u85 85),Z5018,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1993,Z5862,Z1993,Z1993⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z392,Z4019,Z392,Z392⟩,⟨Z1355,Z5170,Z1355,Z1355⟩,⟨(R (R Z2161 u10 10) u34 34),Z6969,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3054,Z7703,Z3054,Z3054⟩⟩,⟨⟨(R Z616 u80 80),Z4647,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1511,Z5334,Z1511,Z1511⟩,⟨Z2311,(R (R Z7135 u34 34) u98 98),Z2311,Z2311⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4927,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1796,Z5544,Z1796,Z1796⟩,⟨(R u112 Z2434 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3531⟩⟩,⟨⟨⟨Z276,Z3794,Z276,Z276⟩,⟨Z1201,Z5044,Z1201,Z1201⟩,⟨Z2018,(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98),Z2018,Z2018⟩,⟨(R u115 Z2820 115),(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R u74 Z489 74),Z4223,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1388,Z5199,Z1388,Z1388⟩,⟨Z2205,(R (R Z6998 u34 34) u98 98),Z2205,Z2205⟩,⟨Z3119,(R (R Z7739 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨Z651,Z4758,Z651,Z651⟩,⟨(R u32 Z1535 32),Z5361,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z7318,Z2335,Z2335⟩,Z3341⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4943,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1853,Z5610,Z1853,Z1853⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7457,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u115 Z971 115),Z4948,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1869,Z5666,Z1869,Z1869⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7500,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,⟨(R u32 Z1216 32),Z5056,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,(R (R Z6825 u21 21) u85 85),Z2026,Z2026⟩,⟨Z2841,(R (R Z7655 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z497 74),Z4247,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1398,Z5204,Z1398,Z1398⟩,⟨Z2212,Z7055,Z2212,Z2212⟩,⟨(R Z3131 u57 57),(R (R Z7746 u34 34) u98 98),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z659,Z4766,Z659,Z659⟩,⟨(R u96 Z1556 96),Z5367,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R (R Z7334 u21 21) u85 85),Z2341,Z2341⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z4975,Z1023,Z1023⟩,⟨(R (R Z1918 u97 97) u117 117),Z5710,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7527 u34 34) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z316,Z3857,Z316,Z316⟩,⟨(R Z1275 u9 9),Z5086,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2064 112),Z6854,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R Z7672 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z518,Z4407,Z518,Z518⟩,⟨(R u32 Z1419 32),Z5258,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z7094,Z2238,Z2238⟩,⟨Z3189,(R (R Z7767 u34 34) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u74 Z703 74),Z4861,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1601 96),Z5397,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R Z7354 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3445⟩⟩,⟨⟨⟨Z182,Z3708,Z182,Z182⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨Z1970,Z5827,Z1970,Z1970⟩,⟨(R Z2705 u21 21),(R (R Z7576 u21 21) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨(R Z1333 u10 10),Z5138,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6935,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3009,(R (R Z7689 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z565,Z4559,Z565,Z565⟩,⟨Z1466,Z5301,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R (R Z7118 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,Z7821,Z3250,Z3250⟩⟩,⟨⟨Z765,Z4913,Z765,Z765⟩,⟨(R u96 Z1649 96),Z5488,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5030,Z1167,Z1167⟩,⟨Z2000,Z6733,Z2000,Z2000⟩,⟨Z2790,(R (R Z7638 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4119,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1370,Z5181,Z1370,Z1370⟩,⟨(R u74 Z2169 74),(R (R Z6975 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3081,Z7714,Z3081,Z3081⟩⟩,⟨⟨Z634,Z4711,Z634,Z634⟩,⟨(R Z1518 u85 85),Z5344,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2316,Z7152,Z2316,Z2316⟩,Z3324⟩,⟨⟨(R Z906 u50 50),Z4932,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z4952,Z992,Z992⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z7504 u21 21) u85 85),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨(R u96 Z1229 96),Z5065,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,(R (R Z6829 u34 34) u98 98),Z2030,Z2030⟩,⟨Z2867,(R (R Z7659 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u74 Z501 74),Z4315,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1403,Z5223,Z1403,Z1403⟩,⟨Z2218,Z7064,Z2218,Z2218⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7750 u34 34) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z666,Z4789,Z666,Z666⟩,⟨(R u96 Z1560 96),Z5375,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R (R Z7338 u21 21) u85 85),Z2345,Z2345⟩,Z3395⟩⟩,⟨⟨⟨Z153,Z3680,Z153,Z153⟩,⟨Z1030,Z4981,Z1030,Z1030⟩,⟨(R (R Z1923 u97 97) u117 117),Z5715,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u115 Z2663 115),Z7548,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R Z323 u3 3),Z3866,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1281,Z5108,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z6865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7677 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4471,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z7105,Z2242,Z2242⟩,⟨(R Z3205 u128 128),Z7774,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4876,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 Z1605 96),Z5403,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R (R Z7359 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3452⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3715,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1134,Z5006,Z1134,Z1134⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨Z2750,(R (R Z7589 u34 34) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R Z377 u16 16),Z3883,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u74 Z1341 74),Z5153,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6947 u21 21) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7694 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4587,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1489,Z5312,Z1489,Z1489⟩,⟨(R u112 Z2280 112),Z7122,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3258 u128 128),Z7839,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z770,Z4920,Z770,Z770⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5525,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2411 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3503⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3765,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1191,Z5034,Z1191,Z1191⟩,⟨Z2004,(R (R Z6769 u34 34) u98 98),Z2004,Z2004⟩,⟨Z2801,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),Z4179,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨(R Z2183 u98 98),(R (R Z6980 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3100 u128 128),Z7729,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z643 u9 9),Z4734,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1522 32),Z5353,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z7163,Z2327,Z2327⟩,Z3328⟩,⟨⟨(R Z930 u81 81),Z4936,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z5568,Z1828,Z1828⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7444 u34 34) u98 98),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z4967,Z999,Z999⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7508 u21 21) u85 85),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z298,Z3832,Z298,Z298⟩,⟨(R u96 Z1238 96),Z5071,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R (R Z6842 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2879,(R (R Z7663 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨(R u74 Z505 74),Z4355,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1408,Z5234,Z1408,Z1408⟩,⟨Z2226,Z7069,Z2226,Z2226⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7756 u34 34) u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z670,Z4797,Z670,Z670⟩,⟨(R u32 Z1577 32),Z5379,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3427⟩⟩,⟨⟨⟨Z159,Z3686,Z159,Z159⟩,⟨Z1037,Z4992,Z1037,Z1037⟩,⟨(R Z1946 u34 34),Z5766,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2674,Z7566,Z2674,Z2674⟩⟩,⟨⟨Z336,Z3870,Z336,Z336⟩,⟨(R (R Z1306 u81 81) u121 121),Z5128,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2079,Z6878,Z2079,Z2079⟩,⟨Z2991,(R (R Z7681 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z545,Z4523,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5275,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3210 u128 128),Z7785,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z741,Z4888,Z741,Z741⟩,⟨Z1624,Z5407,Z1624,Z1624⟩,⟨(R u112 Z2388 112),Z7371,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3724,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5015,Z1140,Z1140⟩,⟨Z1989,Z5852,Z1989,Z1989⟩,⟨Z2774,(R (R Z7595 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨Z382,Z3983,Z382,Z382⟩,⟨(R u74 Z1350 74),Z5165,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2157 u34 34),Z6957,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u115 Z3034 115),Z7698,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z600,Z4627,Z600,Z600⟩,⟨Z1504,Z5328,Z1504,Z1504⟩,⟨(R u112 Z2287 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3262 u128 128),Z7851,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4924,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5541,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),(R (R Z7423 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3527⟩⟩,⟨⟨⟨Z269,Z3773,Z269,Z269⟩,⟨(R Z1197 u85 85),Z5041,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2014,Z6802,Z2014,Z2014⟩,⟨(R Z2813 u51 51),(R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u65 Z452 65),Z4211,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,Z5196,Z1380,Z1380⟩,⟨Z2202,(R (R Z6993 u34 34) u98 98),Z2202,Z2202⟩,⟨Z3108,(R (R Z7736 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z647,Z4744,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5358,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,(R (R Z7295 u21 21) u85 85),Z2332,Z2332⟩,Z3335⟩,⟨⟨Z936,Z4940,Z936,Z936⟩,⟨(R Z1844 u34 34),Z5582,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2477 112),(R (R Z7450 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,Z4971,Z1017,Z1017⟩,⟨Z1899,Z5703,Z1899,Z1899⟩,⟨Z2647,Z7520,Z2647,Z2647⟩⟩,⟨⟨Z309,Z3853,Z309,Z309⟩,⟨(R u96 Z1245 96),Z5078,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2892 u128 128),(R (R Z7667 u21 21) u85 85),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u74 Z509 74),Z4387,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1412,Z5251,Z1412,Z1412⟩,⟨Z2230,Z7089,Z2230,Z2230⟩,⟨(R Z3179 u64 64),(R (R Z7763 u34 34) u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4825,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R u32 Z1581 32),Z5393,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z7347,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3433⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3703,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1041,Z4996,Z1041,Z1041⟩,⟨Z1958,Z5777,Z1958,Z1958⟩,⟨(R u49 Z2687 49),(R (R Z7570 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z348 u67 67),Z3875,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1312,Z5134,Z1312,Z1312⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6922 u34 34) u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7685 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z560 u67 67),Z4539,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1452 96),Z5291,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3235 u64 64),Z7794,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z761,Z4905,Z761,Z761⟩,⟨(R u96 Z1643 96),Z5417,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z7385,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1145 u85 85),Z5019,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1996,Z5871,Z1996,Z1996⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7634 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R Z403 u80 80),Z4067,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z6971 u21 21) u85 85),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R Z3073 u64 64),Z7706,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,Z4659,Z618,Z618⟩,⟨(R Z1513 u85 85),Z5338,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2312,(R (R Z7136 u34 34) u98 98),Z2312,Z2312⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u115 Z1797 115),Z5545,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2435 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3533⟩⟩,⟨⟨⟨Z281,Z3799,Z281,Z281⟩,⟨(R u32 Z1203 32),Z5045,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,(R (R Z6820 u21 21) u85 85),Z2019,Z2019⟩,⟨(R u115 Z2830 115),(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u74 Z491 74),Z4227,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1389,Z5200,Z1389,Z1389⟩,⟨Z2208,(R (R Z6999 u34 34) u98 98),Z2208,Z2208⟩,⟨Z3121,(R (R Z7740 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z652,Z4760,Z652,Z652⟩,⟨(R u96 Z1546 96),Z5362,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R (R Z7320 u21 21) u85 85),Z2337,Z2337⟩,Z3351⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4944,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1863,Z5611,Z1863,Z1863⟩,⟨(R u49 Z2500 49),Z7477,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u115 Z980 115),Z4949,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R Z1870 u98 98),Z5667,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7501 u21 21) u85 85),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨Z289,Z3821,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5057,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,(R (R Z6826 u21 21) u85 85),Z2027,Z2027⟩,⟨(R Z2864 u64 64),(R (R Z7656 u21 21) u85 85),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u74 Z498 74),Z4251,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1400,Z5205,Z1400,Z1400⟩,⟨Z2214,(R (R Z7056 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3135,(R (R Z7747 u34 34) u98 98),Z3135,Z3135⟩⟩,⟨⟨Z660,Z4774,Z660,Z660⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R (R Z7335 u21 21) u85 85),Z2342,Z2342⟩,Z3385⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3674,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1027,Z4976,Z1027,Z1027⟩,⟨(R Z1919 u97 97),Z5711,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 Z2659 115),(R (R Z7528 u34 34) u98 98),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z320,Z3859,Z320,Z320⟩,⟨(R (R Z1278 u9 9) u57 57),Z5087,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2065 112),Z6857,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R (R Z7673 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z519,Z4411,Z519,Z519⟩,⟨(R u32 Z1420 32),Z5268,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,(R (R Z7095 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3192,(R (R Z7768 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z704 74),Z4862,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1602 96),Z5399,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R (R Z7355 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3446⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,⟨(R Z1116 u21 21),Z5001,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1971 u98 98),Z5832,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2734,(R (R Z7577 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨Z1335,Z5149,Z1335,Z1335⟩,⟨(R Z2131 u97 97),(R (R Z6936 u34 34) u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3018,(R (R Z7690 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4563,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1478,Z5302,Z1478,Z1478⟩,⟨(R u112 Z2274 112),Z7119,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3251,Z7833,Z3251,Z3251⟩⟩,⟨⟨Z766,Z4914,Z766,Z766⟩,⟨(R u96 Z1652 96),Z5497,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R (R Z7401 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3762,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1172 u21 21),Z5031,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2001,(R (R Z6736 u21 21) u85 85),Z2001,Z2001⟩,⟨Z2795,(R (R Z7639 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4147,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1371,Z5182,Z1371,Z1371⟩,⟨(R u74 Z2172 74),(R (R Z6976 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3092,Z7716,Z3092,Z3092⟩⟩,⟨⟨Z638,Z4715,Z638,Z638⟩,⟨Z1519,Z5345,Z1519,Z1519⟩,⟨Z2318,Z7159,Z2318,Z2318⟩,Z3325⟩,⟨⟨(R Z907 u50 50),Z4933,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1824,Z5564,Z1824,Z1824⟩,⟨(R u48 Z2461 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z4956,Z993,Z993⟩,⟨Z1886,Z5681,Z1886,Z1886⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z7505 u21 21) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨(R u96 Z1232 96),Z5066,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z6831,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2870,(R (R Z7660 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨(R u74 Z502 74),Z4331,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1405,Z5225,Z1405,Z1405⟩,⟨Z2219,Z7065,Z2219,Z2219⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7751 u34 34) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z667,Z4791,Z667,Z667⟩,⟨(R u96 Z1561 96),Z5376,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,(R (R Z7339 u21 21) u85 85),Z2346,Z2346⟩,Z3397⟩⟩,⟨⟨⟨Z154,Z3682,Z154,Z154⟩,⟨Z1031,Z4983,Z1031,Z1031⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨(R u115 Z2664 115),Z7550,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R Z326 u3 3),Z3867,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1286,Z5109,Z1286,Z1286⟩,⟨(R u112 Z2073 112),Z6867,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R Z7678 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4511,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5272,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z7106,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3206 u128 128),Z7782,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z724,Z4881,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5404,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R (R Z7360 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3454⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3716,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1137,Z5012,Z1137,Z1137⟩,⟨Z1978,Z5842,Z1978,Z1978⟩,⟨Z2754,(R (R Z7590 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨(R Z378 u16 16),Z3884,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1342,Z5154,Z1342,Z1342⟩,⟨Z2136,Z6948,Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7695 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4607,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1498,Z5317,Z1498,Z1498⟩,⟨(R u112 Z2281 112),Z7124,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3259 u128 128),Z7844,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4921,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5530,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2428 112),(R (R Z7413 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩⟩,⟨⟨⟨Z247,Z3767,Z247,Z247⟩,⟨Z1192,Z5035,Z1192,Z1192⟩,⟨Z2006,(R (R Z6781 u21 21) u85 85),Z2006,Z2006⟩,⟨Z2807,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z447 65),Z4191,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5193,Z1376,Z1376⟩,⟨Z2189,(R (R Z6981 u21 21) u85 85),Z2189,Z2189⟩,⟨(R Z3103 u128 128),(R (R Z7733 u34 34) u98 98),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z644 u9 9),Z4737,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1523 32),Z5355,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,Z7168,Z2329,Z2329⟩,Z3330⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4937,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1839 u34 34),Z5570,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2472 112),(R (R Z7446 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3660,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z4968,Z1005,Z1005⟩,⟨Z1894,Z5689,Z1894,Z1894⟩,⟨(R u115 Z2626 115),(R (R Z7510 u21 21) u85 85),(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z299,Z3842,Z299,Z299⟩,⟨(R u96 Z1241 96),Z5072,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2887 u128 128),(R (R Z7664 u21 21) u85 85),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u74 Z506 74),Z4363,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1409,Z5237,Z1409,Z1409⟩,⟨Z2227,(R (R Z7070 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3158,(R (R Z7757 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z671,Z4816,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5380,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R (R Z7343 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3428⟩⟩,⟨⟨⟨Z160,Z3697,Z160,Z160⟩,⟨Z1038,Z4993,Z1038,Z1038⟩,⟨(R Z1950 u34 34),Z5768,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2680 u114 114),(R (R Z7567 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z340,Z3872,Z340,Z340⟩,⟨Z1307,Z5130,Z1307,Z1307⟩,⟨Z2083,(R (R Z6889 u21 21) u85 85),Z2083,Z2083⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7682 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z548,Z4527,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5286,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3211,Z7789,Z3211,Z3211⟩⟩,⟨⟨Z742,Z4892,Z742,Z742⟩,⟨(R u32 Z1632 32),Z5410,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),Z7373,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3733,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,Z5016,Z1141,Z1141⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨Z2780,Z7601,Z2780,Z2780⟩⟩,⟨⟨Z383,Z3995,Z383,Z383⟩,⟨(R u74 Z1352 74),Z5166,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6959 u21 21) u85 85),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z3048 u121 121),Z7701,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4635,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1505,Z5330,Z1505,Z1505⟩,⟨Z2292,(R (R Z7131 u34 34) u98 98),Z2292,Z2292⟩,Z3317⟩,⟨⟨(R Z775 u80 80),Z4925,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5542,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩⟩,⟨⟨⟨Z270,Z3774,Z270,Z270⟩,⟨(R Z1198 u85 85),Z5042,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,(R (R Z6808 u34 34) u98 98),Z2016,Z2016⟩,⟨(R u115 Z2818 115),(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R u74 Z486 74),Z4215,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1381,Z5197,Z1381,Z1381⟩,⟨Z2203,(R (R Z6994 u34 34) u98 98),Z2203,Z2203⟩,⟨Z3109,(R (R Z7737 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z648,Z4745,Z648,Z648⟩,⟨(R u32 Z1533 32),Z5359,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,(R (R Z7297 u34 34) u98 98),Z2333,Z2333⟩,Z3337⟩,⟨⟨Z941,Z4941,Z941,Z941⟩,⟨Z1851,Z5583,Z1851,Z1851⟩,⟨(R u112 Z2478 112),(R (R Z7451 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3666,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1018,Z4972,Z1018,Z1018⟩,⟨Z1901,Z5704,Z1901,Z1901⟩,⟨Z2648,(R (R Z7522 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨(R u96 Z1247 96),Z5080,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6850,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z7669 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z510 74),Z4391,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1413,Z5252,Z1413,Z1413⟩,⟨Z2231,Z7091,Z2231,Z2231⟩,⟨(R Z3181 u64 64),(R (R Z7764 u34 34) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4842,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u32 Z1582 32),Z5394,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),Z7349,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3434⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3704,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1095,Z4997,Z1095,Z1095⟩,⟨Z1959,Z5784,Z1959,Z1959⟩,⟨(R u49 Z2692 49),(R (R Z7572 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z349 u67 67),Z3876,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1314,Z5135,Z1314,Z1314⟩,⟨(R (R Z2109 u9 9) u57 57),Z6932,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2999,(R (R Z7686 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R Z562 u67 67),Z4543,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1456 96),Z5292,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u64 64),Z7806,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z762,Z4907,Z762,Z762⟩,⟨(R u96 Z1644 96),Z5454,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),Z7393,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3758,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1148,Z5020,Z1148,Z1148⟩,⟨Z1997,(R (R Z6719 u21 21) u85 85),Z1997,Z1997⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7635 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z404 u80 80),Z4079,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1362,Z5174,Z1362,Z1362⟩,⟨Z2165,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),Z2165,Z2165⟩,⟨(R Z3075 u64 64),Z7708,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z628,Z4663,Z628,Z628⟩,⟨(R Z1514 u85 85),Z5339,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2313,Z7143,Z2313,Z2313⟩,Z3321⟩,⟨⟨Z883,Z4929,Z883,Z883⟩,⟨(R u115 Z1799 115),Z5546,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2436 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3536⟩⟩,⟨⟨⟨Z282,Z3800,Z282,Z282⟩,⟨(R u32 Z1206 32),Z5046,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,(R (R Z6821 u21 21) u85 85),Z2021,Z2021⟩,⟨Z2833,(R (R Z7652 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z492 74),Z4231,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1390,Z5201,Z1390,Z1390⟩,⟨Z2209,(R (R Z7000 u34 34) u98 98),Z2209,Z2209⟩,⟨(R Z3126 u57 57),(R (R Z7741 u34 34) u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z653,Z4761,Z653,Z653⟩,⟨(R u96 Z1547 96),Z5363,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R (R Z7322 u34 34) u98 98),Z2338,Z2338⟩,Z3352⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4945,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1865 u98 98),Z5612,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2501 49),(R (R Z7489 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28464 ok28464)
