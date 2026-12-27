import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s12317 : Store4 := (node (node (node (node (node (lf 40134926082057) (lf 12819226783) (lf 88520081833996) (lf 1044928579018244138)) (node (lf 119307280490633) (lf 49483795300435) (lf 74772294172680) (lf 119307280490633)) (node (lf 1384489) (lf 1810641) (lf 78070023749646) (lf 1384489)) (node (lf 31339638464533) (lf 3482023) (lf 84667361951770) (lf 31339638464533))) (node (node (lf 112161730035853) (lf 47834058006599) (lf 82472029798422) (lf 137447141425222)) (node (lf 120409073885339) (lf 14564384981) (lf 6124994649384040972300) (lf 120409073885339)) (node (lf 3087368235) (lf 16107798700) (lf 738671707312914452) (lf 3087368235)) (node (lf 1499287) (lf 3482023) (lf 9224119724561060380708) (lf 1499287))) (node (node (lf 79724190736521) (lf 1044953874766045320) (lf 93469293445162) (lf 79724190736521)) (node (lf 87421577519247) (lf 137453853434010) (lf 76970512121868) (lf 87421577519247)) (node (lf 11611185293) (lf 16913465556) (lf 1044916484390404116) (lf 11611185293)) (node (lf 12685107355) (lf 119858042454056) (lf 1044925280483360804) (lf 12685107355))) (node (node (lf 1237015) (lf 43435743043599) (lf 639585919380340744) (lf 1237015)) (node (lf 1351717) (lf 14967070927) (lf 6124994650483552600078) (lf 1351717)) (node (lf 7583703057) (lf 139654890217690) (lf 1044917583901917206) (lf 7583703057)) (node (lf 12685107373) (lf 7600842263873569800208) (lf 1125991174495584294) (lf 12685107373)))) (node (node (node (lf 110512261243017) (lf 1564849) (lf 765700456868823054) (lf 5503500356)) (node (lf 7969822190145161576584) (lf 14564368533) (lf 74772294189064) (lf 7969822190145161576584)) (node (lf 57727112241161) (lf 1777825) (lf 78070829072398) (lf 57727112241161)) (node (lf 1548469) (lf 3522881) (lf 84667898839066) (lf 1548469))) (node (node (lf 43433863667727) (lf 1646665) (lf 88521021407258) (lf 1126027458379579474)) (node (lf 119859250954395) (lf 14564368537) (lf 6272631652368769122316) (lf 119859250954395)) (node (lf 102266259734699) (lf 16107815086) (lf 747678906701889556) (lf 102266259734699)) (node (lf 12416639145) (lf 3359103) (lf 765702102109732900) (lf 12416639145))) (node (node (lf 97316510998665) (lf 6040436811) (lf 1125993376136511530) (lf 97316510998665)) (node (lf 122608365592719) (lf 14832853205) (lf 76970780573708) (lf 122608365592719)) (node (lf 26941189349415) (lf 17114800311) (lf 9224065673668950442006) (lf 26941189349415)) (node (lf 12819325099) (lf 117661166649416) (lf 9224416962136467374116) (lf 12819325099))) (node (node (lf 47282624118807) (lf 5436465229) (lf 693629114372014088) (lf 47282624118807)) (node (lf 3490021413) (lf 17114587351) (lf 738668409180684302) (lf 3490021413)) (node (lf 16174686383) (lf 2072827) (lf 1044917583901966358) (lf 16174686383)) (node (lf 12685058205) (lf 7600842270470639566876) (lf 1044926379995054118) (lf 12685058205)))) (node (node (node (lf 109962438312073) (lf 1515697) (lf 1044923633766301710) (lf 127550328750148)) (node (lf 50029859676187) (lf 12617996333166656897046) (lf 1125974681821200392) (lf 50029859676187)) (node (lf 128104984289447) (lf 61579698176040) (lf 1125977980356083726) (lf 128104984289447)) (node (lf 1499191) (lf 3359063) (lf 1125984577425850394) (lf 1499191))) (node (node (lf 113811198828687) (lf 57730333745221) (lf 141297579606042) (lf 113811198828687)) (node (lf 86322065875085) (lf 67626072694859) (lf 9224110704167666089996) (lf 86322065875085)) (node (lf 1417261) (lf 1657395039200477232) (lf 765693305211404308) (lf 1417261)) (node (lf 12416622745) (lf 86871887822876) (lf 90164920090660) (lf 12416622745))) (node (node (lf 28589181566997) (lf 42336231399437) (lf 127552006717508) (lf 28589181566997)) (node (lf 270367) (lf 16980353237) (lf 76971317477388) (lf 270367)) (node (lf 11879702699) (lf 16644751542) (lf 6272640665065582018582) (lf 11879702699)) (node (lf 138001528610971) (lf 116561923440716) (lf 9224137740059081523238) (lf 138001528610971))) (node (node (lf 117659959279767) (lf 14027448521) (lf 738665110243147784) (lf 117659959279767)) (node (lf 1368103) (lf 17114587295) (lf 747675608167006222) (lf 1368103)) (node (lf 16174686377) (lf 17114816703) (lf 9224110711864247484442) (lf 16174686377)) (node (lf 8523341855) (lf 88519813398536) (lf 93463991844906) (lf 8523341855)))) (node (node (node (lf 112711552966797) (lf 46734412161093) (lf 725164212468531222) (lf 1126027458379579460)) (node (lf 49480036745243) (lf 5973401685) (lf 6051171644292049518604) (lf 49480036745243)) (node (lf 8560118009301034123428) (lf 136355079848104) (lf 693635711441780756) (lf 8560118009301034123428)) (node (lf 12819292311) (lf 3473761) (lf 747687702660694052) (lf 12819292311))) (node (node (lf 927837191354318991) (lf 127557846040777) (lf 765703206922960934) (lf 927837191354318991)) (node (lf 8117414157133615939732) (lf 137453853442267) (lf 9224119711366920847372) (lf 8117414157133615939732)) (node (lf 103915460059277) (lf 16175145137) (lf 81369363955732) (lf 103915460059277)) (node (lf 16711622809) (lf 102265185058846) (lf 90164920107044) (lf 16711622809))) (node (node (lf 99516339658901) (lf 120960239378572) (lf 10805198922) (lf 99516339658901)) (node (lf 1319071) (lf 16980353181) (lf 9224416948942327840780) (lf 1319071)) (node (lf 11745452175) (lf 16712016089) (lf 9224119716864478986262) (lf 11745452175)) (node (lf 138001260044443) (lf 136354072559706) (lf 1044926379994939430) (lf 138001260044443))) (node (node (lf 84122774184073) (lf 16174948553) (lf 747672310437429256) (lf 84122774184073)) (node (lf 3624255527) (lf 1827025) (lf 9224119712466432475150) (lf 3624255527)) (node (lf 1491124) (lf 1056889) (lf 747682206042079258) (lf 1491124)) (node (lf 17114325179) (lf 725157614727577612) (lf 93463991861290) (lf 17114325179))))) (node (node (node (node (lf 39584029343753) (lf 17114325151) (lf 76974471561228) (lf 1125993373518872618)) (node (lf 119309428007049) (lf 1744981) (lf 1044909887320522760) (lf 119309428007049)) (node (lf 31338833174565) (lf 1810593) (lf 78070829056014) (lf 31338833174565)) (node (lf 12416622741) (lf 3547567) (lf 84667898822682) (lf 12416622741))) (node (node (lf 918828892453732493) (lf 5235081287) (lf 1125988427595989014) (lf 1126027458379579462)) (node (lf 102265185861787) (lf 14564384969) (lf 675616914617319436) (lf 102265185861787)) (node (lf 3892674603) (lf 16913105068) (lf 738671707447132180) (lf 3892674603)) (node (lf 12282290327) (lf 3506545) (lf 765702101170208804) (lf 12282290327))) (node (node (lf 97316511015053) (lf 50033081294923) (lf 93469293461546) (lf 97316511015053)) (node (lf 122606218076311) (lf 6241820749) (lf 76971317428236) (lf 122606218076311)) (node (lf 12684992653) (lf 16913465524) (lf 9224416953340374351892) (lf 12684992653)) (node (lf 16845873339) (lf 119859250413626) (lf 1125990074983989284) (lf 16845873339))) (node (node (lf 47832447000599) (lf 14027448463) (lf 9224011622776840503304) (lf 47832447000599)) (node (lf 29140078370853) (lf 17114587355) (lf 693632413443768334) (lf 29140078370853)) (node (lf 11879702701) (lf 139654890217658) (lf 1125982378402545686) (lf 11879702701)) (node (lf 12685107357) (lf 7600977371862391160848) (lf 91264968638502) (lf 12685107357)))) (node (node (node (lf 92369178460297) (lf 1564833) (lf 88520216051726) (lf 127550328717380)) (node (lf 7969822190145161560200) (lf 120960776315028) (lf 1044909887320539144) (lf 7969822190145161560200)) (node (lf 57727112224777) (lf 1712289) (lf 1044913185855422478) (lf 57727112224777)) (node (lf 12148056213) (lf 3375433) (lf 1125984577425817626) (lf 12148056213))) (node (node (lf 42882966880271) (lf 57729259987013) (lf 84667898535962) (lf 42882966880271)) (node (lf 119859250970779) (lf 14564270233) (lf 738667309266403340) (lf 119859250970779)) (node (lf 11678351531) (lf 17047339182) (lf 747678906970325012) (lf 11678351531)) (node (lf 12416639129) (lf 3383707) (lf 8560054952304818077732) (lf 12416639129))) (node (node (lf 114908697043081) (lf 1679437) (lf 10805100612) (lf 114908697043081)) (node (lf 8191210140627843104918) (lf 14832853197) (lf 76971317444620) (lf 8191210140627843104918)) (node (lf 34637770743847) (lf 16711868599) (lf 6125057705276382412822) (lf 34637770743847)) (node (lf 12819325083) (lf 119860189937736) (lf 765703200816054310) (lf 12819325083))) (node (node (lf 100615985504407) (lf 5436465169) (lf 693629114908885000) (lf 100615985504407)) (node (lf 99517413531813) (lf 14967038111) (lf 738668409717555214) (lf 99517413531813)) (node (lf 11879686313) (lf 16980598973) (lf 738675005847797786) (lf 11879686313)) (node (lf 16980091061) (lf 7600977379558972555294) (lf 1125991174495682598) (lf 16980091061)))) (node (node (node (lf 1155085) (lf 1515681) (lf 1125988427059118094) (lf 137447141359684)) (node (lf 50031738724379) (lf 12617996333166656798742) (lf 1044909887320637448) (lf 50031738724379)) (node (lf 128104984289417) (lf 136355549880520) (lf 1044913185855520782) (lf 128104984289417)) (node (lf 12416639127) (lf 3424599) (lf 1044919782925287450) (lf 12416639127))) (node (node (lf 95668115996815) (lf 57729259970569) (lf 1125988427864424474) (lf 95668115996815)) (node (lf 103914386186381) (lf 50033349713947) (lf 747674508655378444) (lf 103914386186381)) (node (lf 24741897609229) (lf 1974505) (lf 8560054943508725055508) (lf 24741897609229)) (node (lf 16711622837) (lf 102265050841116) (lf 90165456961572) (lf 16711622837))) (node (node (lf 46181367611413) (lf 12249052440094493409292) (lf 137449758998596) (lf 46181367611413)) (node (lf 270365) (lf 14832803997) (lf 1044912086343827468) (lf 270365)) (node (lf 11879702671) (lf 17047404726) (lf 747680006079299606) (lf 11879702671)) (node (lf 12550758555) (lf 119860995244116) (lf 91264163282982) (lf 12550758555))) (node (node (lf 1253401) (lf 16174948559) (lf 738665111182671880) (lf 1253401)) (node (lf 30239724216359) (lf 106390194915959185433296928) (lf 747675608435441678) (lf 30239724216359)) (node (lf 16174686353) (lf 2089183) (lf 747682205102555162) (lf 16174686353)) (node (lf 12819325111) (lf 88519813414920) (lf 1044928579018194986) (lf 12819325111)))) (node (node (node (lf 94568470151309) (lf 5100863557) (lf 747686058896179222) (lf 5503533126)) (node (lf 49481915793435) (lf 5973401673) (lf 639588117598289932) (lf 49481915793435)) (node (lf 8560081976655523119240) (lf 16174915757) (lf 693635711978651668) (lf 8560081976655523119240)) (node (lf 1564855) (lf 3514795) (lf 747687702794911780) (lf 1564855))) (node (node (lf 113261375897743) (lf 118761216090248) (lf 91270270189606) (lf 113261375897743)) (node (lf 1302559) (lf 122060556427418) (lf 765688907164893196) (lf 1302559)) (node (lf 12684992683) (lf 1007699) (lf 1044916484390305812) (lf 12684992683)) (node (lf 1531963) (lf 109961766567966) (lf 90165456977956) (lf 1531963))) (node (node (lf 98966516727957) (lf 1695823) (lf 137449758998602) (lf 98966516727957)) (node (lf 1319069) (lf 6376054863) (lf 6124985643284297842702) (lf 1319069)) (node (lf 11745419407) (lf 16712016057) (lf 8560054944608236683286) (lf 11745419407)) (node (lf 9224227824150619963546) (lf 7526983229984559317008) (lf 1125991174495567910) (lf 9224227824150619963546))) (node (node (lf 101715094462601) (lf 5839167571) (lf 9224119709167897591816) (lf 101715094462601)) (node (lf 100617059377319) (lf 2105567) (lf 765690006676520974) (lf 100617059377319)) (node (lf 1523892) (lf 1056881) (lf 8560036932408750424090) (lf 1523892)) (node (lf 12819292335) (lf 725162012774154252) (lf 1044928579018211370) (lf 12819292335))))) (node (node (node (node (lf 39585103151113) (lf 96718788214909369626001440) (lf 88520081883148) (lf 1044928579018309674)) (node (lf 6789122479188201341064) (lf 46734814781461) (lf 1125974681821151240) (lf 6789122479188201341064)) (node (lf 22542605918217) (lf 1777873) (lf 1125977980356034574) (lf 22542605918217)) (node (lf 1515701) (lf 3490065) (lf 1125984577425801242) (lf 1515701))) (node (node (lf 25840603766799) (lf 5771952199) (lf 747686059164614682) (lf 127550328815690)) (node (lf 119857371906203) (lf 14564368585) (lf 8559964867118130970636) (lf 119857371906203)) (node (lf 3892690987) (lf 17047617742) (lf 738671708252438548) (lf 3892690987)) (node (lf 8120639513) (lf 3449251) (lf 765702101304426532) (lf 8120639513))) (node (node (lf 97316511015049) (lf 5235114059) (lf 93469293494314) (lf 97316511015049)) (node (lf 105014032031887) (lf 6241820701) (lf 1044912086343778316) (lf 105014032031887)) (node (lf 6936768500368374268044) (lf 16644735156) (lf 6125012669280108625942) (lf 6936768500368374268044)) (node (lf 138001394393259) (lf 113263120072776) (lf 1044925280483426340) (lf 138001394393259))) (node (node (lf 47281013456919) (lf 14966972559) (lf 675614715594063880) (lf 47281013456919)) (node (lf 2953117733) (lf 14967070879) (lf 738668408778031118) (lf 2953117733)) (node (lf 11879702697) (lf 138555311210682) (lf 82468338712598) (lf 11879702697)) (node (lf 16980091067) (lf 7600770212876601507868) (lf 1044926379994988582) (lf 16980091067)))) (node (node (node (lf 109961364504713) (lf 1548465) (lf 88520216100878) (lf 137447141326916)) (node (lf 1269787) (lf 1761367) (lf 74772294221832) (lf 1269787)) (node (lf 92919941079177) (lf 9445732885817342951584) (lf 78070829105166) (lf 92919941079177)) (node (lf 1482917) (lf 3539273) (lf 84667898871834) (lf 1482917))) (node (node (lf 42884040736783) (lf 40136939708425) (lf 88521021472794) (lf 42884040736783)) (node (lf 1286173) (lf 16711884953) (lf 738667309400621068) (lf 1286173)) (node (lf 12483657899) (lf 1974385) (lf 747678907507195924) (lf 12483657899)) (node (lf 16711622839) (lf 109960827043856) (lf 9224137738959569895460) (lf 16711622839))) (node (node (lf 1220629) (lf 44535388921925) (lf 10805133380) (lf 1220629)) (node (lf 8191210140627843104910) (lf 14832853149) (lf 1044912086343794700) (lf 8191210140627843104910)) (node (lf 25841409253391) (lf 17047683286) (lf 738672806824542230) (lf 25841409253391)) (node (lf 16845889723) (lf 131954818023496) (lf 765703201084489766) (lf 16845889723))) (node (node (lf 100066162573463) (lf 5436448841) (lf 9224065665972369047560) (lf 100066162573463)) (node (lf 12080971941) (lf 17114587343) (lf 9224110705267177717774) (lf 12080971941)) (node (lf 16174686381) (lf 14093889002893577273406) (lf 738675006250450970) (lf 16174686381)) (node (lf 12684992669) (lf 7600977388355065577518) (lf 93463186538538) (lf 12684992669)))) (node (node (node (lf 42333143965709) (lf 1450145) (lf 747686058761961492) (lf 127550328815684)) (node (lf 50031738740763) (lf 14564384919) (lf 1125974681821265928) (lf 50031738740763)) (node (lf 128105521160329) (lf 136355549880488) (lf 9224416950041839468558) (lf 128105521160329)) (node (lf 1515703) (lf 3375457) (lf 9224416956638909235226) (lf 1515703))) (node (node (lf 113260302041231) (lf 99135754527527676485877768) (lf 90165456699425) (lf 113260302041231)) (node (lf 121506572230797) (lf 67626072694811) (lf 747674508923813900) (lf 121506572230797)) (node (lf 97318390292621) (lf 1974449) (lf 9224137730163476873236) (lf 97318390292621)) (node (lf 12416524441) (lf 109961632350236) (lf 1044925280483311652) (lf 12416524441))) (node (node (lf 46182978224149) (lf 14027432077) (lf 10805133382) (lf 46182978224149)) (node (lf 270361) (lf 16980353229) (lf 1125976880844455948) (lf 270361)) (node (lf 105015105904783) (lf 1693423836756377656) (lf 747680006481952790) (lf 105015105904783)) (node (lf 16845856939) (lf 119861129461846) (lf 91264431718438) (lf 16845856939))) (node (node (lf 13745439023113) (lf 14027448465) (lf 747672309497905160) (lf 13745439023113)) (node (lf 3087335463) (lf 1827037) (lf 747675608972312590) (lf 3087335463)) (node (lf 12550856885) (lf 2089151) (lf 747682205236772890) (lf 12550856885)) (node (lf 12819325103) (lf 88519813447688) (lf 1125993373518823466) (lf 12819325103)))) (node (node (node (lf 112160656195725) (lf 5637734469) (lf 88520752922646) (lf 137447141359686)) (node (lf 49481915809819) (lf 5973385289) (lf 666609715362562060) (lf 49481915809819)) (node (lf 8560118005452542083208) (lf 16913400012) (lf 9224065672569438814228) (lf 8560118005452542083208)) (node (lf 12282290327) (lf 3539297) (lf 747687703063347236) (lf 12282290327))) (node (node (lf 1187857) (lf 127557309112456) (lf 91270270205990) (lf 1187857)) (node (lf 17044242358287) (lf 1126021967399051418) (lf 765688907970199564) (lf 17044242358287)) (node (lf 11611234445) (lf 16980582613) (lf 1044916484390338580) (lf 11611234445)) (node (lf 67623924883483) (lf 119857371365406) (lf 1125990074983956516) (lf 67623924883483))) (node (node (lf 116560313385109) (lf 44535523139655) (lf 137449758998610) (lf 116560313385109)) (node (lf 1319065) (lf 8523603999) (lf 666610815679496206) (lf 1319065)) (node (lf 12819226767) (lf 16711884985) (lf 9224137731262988501014) (lf 12819226767)) (node (lf 4094074925) (lf 8043555114444149587984) (lf 91264431734822) (lf 4094074925))) (node (node (lf 119307280507017) (lf 6107603027) (lf 765686708946944008) (lf 119307280507017)) (node (lf 12215189671) (lf 1826977) (lf 765690007481827342) (lf 12215189671)) (node (lf 1523894) (lf 2105599) (lf 9224119719063502241818) (lf 1523894)) (node (lf 12819292319) (lf 725164211797442572) (lf 1125993373518839850) (lf 12819292319))))) (node (node (node (node (lf 110512261177481) (lf 1564857) (lf 1125988426924900364) (lf 9224416965435002257450)) (node (lf 7969822190145161576596) (lf 48933972254741) (lf 74771757318152) (lf 7969822190145161576596)) (node (lf 57727112241189) (lf 2105561) (lf 78070292201486) (lf 57727112241189)) (node (lf 12685058197) (lf 3522841) (lf 84667361968154) (lf 12685058197))) (node (node (lf 43432789811215) (lf 5772001351) (lf 88521021358106) (lf 1126027458379579466)) (node (lf 981886983952629915) (lf 16711885013) (lf 693631313932140556) (lf 981886983952629915)) (node (lf 102816082665643) (lf 17047617710) (lf 9224110708565712601108) (lf 102816082665643)) (node (lf 12416639157) (lf 3473785) (lf 765702101572861988) (lf 12416639157))) (node (node (lf 114908697059465) (lf 6040420427) (lf 93469293559850) (lf 114908697059465)) (node (lf 122606218076303) (lf 6241755165) (lf 1125976880844406796) (lf 122606218076303)) (node (lf 1433647) (lf 16913170612) (lf 693636810953408534) (lf 1433647)) (node (lf 138001394393243) (lf 116561655005256) (lf 1125990074984054820) (lf 138001394393243))) (node (node (lf 47282624069655) (lf 122059751022734) (lf 8559964864919107715080) (lf 47282624069655)) (node (lf 3489988645) (lf 14967038159) (lf 738668408912248846) (lf 3489988645)) (node (lf 11879702673) (lf 139654822838458) (lf 1044917583901933590) (lf 11879702673)) (node (lf 12685058221) (lf 8043555121041219354652) (lf 1125991174495617062) (lf 12685058221)))) (node (node (node (lf 109962438246537) (lf 1548449) (lf 88520216166414) (lf 5503533124)) (node (lf 32437673631771) (lf 47834326425623) (lf 1044909887320571912) (lf 32437673631771)) (node (lf 128104447402149) (lf 1908841) (lf 1044913185855455246) (lf 128104447402149)) (node (lf 1482901) (lf 3457357) (lf 1044919782925221914) (lf 1482901))) (node (node (lf 113810124972175) (lf 57729259986953) (lf 84671053053978) (lf 113810124972175)) (node (lf 15944730714125) (lf 1794139) (lf 738667310205927436) (lf 15944730714125)) (node (lf 12483674283) (lf 1657395039200673872) (lf 9224119715764967358484) (lf 12483674283)) (node (lf 12416622761) (lf 119856968712216) (lf 90164651655204) (lf 12416622761))) (node (node (lf 46732801155093) (lf 51132458688581) (lf 127554154201156) (lf 46732801155093)) (node (lf 8191210140627843072142) (lf 14832804045) (lf 1125976880844423180) (lf 8191210140627843072142)) (node (lf 97318524510351) (lf 17047683254) (lf 738672807227195414) (lf 97318524510351)) (node (lf 138001528610987) (lf 139651399532616) (lf 765703201621360678) (lf 138001528610987))) (node (node (lf 117659959230615) (lf 7583965201) (lf 6272631650169745866760) (lf 117659959230615)) (node (lf 12081004709) (lf 14966972575) (lf 747675608032788494) (lf 12081004709)) (node (lf 11879653521) (lf 2089211) (lf 738675006787321882) (lf 11879653521)) (node (lf 16980091037) (lf 765700456466169864) (lf 93463454973994) (lf 16980091037)))) (node (node (node (lf 42334217805837) (lf 9445588753034933305504) (lf 1157516373631746068) (lf 137447141425220)) (node (lf 31887850700827) (lf 122060287959190) (lf 9224416946743304585224) (lf 31887850700827)) (node (lf 6789194545579406164104) (lf 131957033337000) (lf 6124994653782087483412) (lf 6789194545579406164104)) (node (lf 12819292327) (lf 3440993) (lf 6272640672762163413028) (lf 12819292327))) (node (node (lf 113261375783055) (lf 128107668906121) (lf 90168611192868) (lf 113261375783055)) (node (lf 103914386137229) (lf 67626072629275) (lf 747674509460684812) (lf 103914386137229)) (node (lf 11879686315) (lf 16175145137) (lf 81368827084820) (lf 11879686315)) (node (lf 16711622825) (lf 119857237147676) (lf 1125990074983940132) (lf 16711622825))) (node (node (lf 46182978256917) (lf 14832738445) (lf 127554154201158) (lf 46182978256917)) (node (lf 270353) (lf 14832738461) (lf 1044912086343893004) (lf 270353)) (node (lf 12819226795) (lf 2040041) (lf 747680007018823702) (lf 12819226795)) (node (lf 16845856923) (lf 131956025983066) (lf 91264968589350) (lf 16845856923))) (node (node (lf 84628054252200188107210760) (lf 14027432137) (lf 747672309900558344) (lf 84628054252200188107210760)) (node (lf 3624206375) (lf 1827033) (lf 8560036925811680657422) (lf 3624206375)) (node (lf 12483739828) (lf 1056895) (lf 747682205505208346) (lf 12483739828)) (node (lf 12819325087) (lf 1044923633363648520) (lf 93463454990378) (lf 12819325087)))) (node (node (node (lf 112161729937549) (lf 5637767237) (lf 88520752971798) (lf 127550328815686)) (node (lf 102815008792731) (lf 8120901657) (lf 666609716167868428) (lf 102815008792731)) (node (lf 1400875) (lf 16913399980) (lf 6125057704176870785044) (lf 1400875)) (node (lf 1499303) (lf 3457393) (lf 747687703600218148) (lf 1499303))) (node (node (lf 82209907429036952849072140) (lf 127557845983368) (lf 91270270304294) (lf 82209907429036952849072140)) (node (lf 52228882915343) (lf 137453719216282) (lf 9224137725765430362124) (lf 52228882915343)) (node (lf 11879686285) (lf 16711852213) (lf 1125981278890967060) (lf 11879686285)) (node (lf 12685107371) (lf 109962437656616) (lf 90165457010724) (lf 12685107371))) (node (node (lf 116560313417877) (lf 52232104534087) (lf 9224002615577585745928) (lf 116560313417877)) (node (lf 1319057) (lf 14967070935) (lf 6051207674188580175886) (lf 1319057)) (node (lf 7010555477762724118670) (lf 2056315) (lf 82468070260758) (lf 7010555477762724118670)) (node (lf 12685107381) (lf 7527055287578597376016) (lf 91264968605734) (lf 12685107381))) (node (node (lf 101715094446217) (lf 6107619411) (lf 8560054936911655288840) (lf 101715094446217)) (node (lf 12215238823) (lf 1810649) (lf 9224137726864941989902) (lf 12215238823)) (node (lf 1482805) (lf 2105593) (lf 765696604551594010) (lf 1482805)) (node (lf 17114325175) (lf 765700456734605324) (lf 93463991894058) (lf 17114325175))))))
set_option maxRecDepth 524288 in
private def p12317 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15c2334c357068903b633480ec8e2b0cec2e1425786ae0d3212ac25504ad1c2e098870a846308c4143821c8e27010400e471183f6057a387c10901e905ce0b98171001d1c3613086fe8e17092c31543a384c20e8a15fc2bf06cd1c2609980e881970bbc065466f84b619ba355c10501cd0ece07283b30d551c1e020801a8e0b05fc073400d82c20032381c1d502591c0611782228dff0acc12446fd810a002a37dc22d04451ad611586b48df308bc37746f784b619d237ac28504391bce15982808de30acc147828505011bbe1478224810f0a3c1dc4085810a021c155800e85430a8414546ed8036007c16b80b88cb7085c32d8309052d095e12b82dc8dd705b40b9801e8dab06fc0f3812c8da3036c06f801a8d9302b404d46bd834219921f3c1fb05f502860508200878707cc10b420183c602e20a1c36f06c1033e10080ce827f050c09f8216833b06740bc43bd83aa0c1a1dcc22b04490ede0ea817a876704c436841398c9204e436a86c087630acc123438583a605ea02fc05f02f205ec0ca830c8443088412441c5845a087209cc13903890bd612d814706550bc60568131004107c612581618452086a08ec13502a204aa068c0d103e100fe0b0803e82370474108811a858306ac35e42bf84060bc20dac2ab03690a7e199831484df06fc364403f84de00fc1c2829e814f0b0417a82be812706840bc409182c6057a047c09101b60edc06c80a70786023c1de409181b2029c04983b101220ee21d8c09301b60eca049c0a701b2036c049809507610f7606f80db07ba00541f340a78dc6029a374c26104910cc61998326853f058419840a7841e036406d80a70866084c10a820b053d0e5e1ab831287270d5c18a429f867610b206bc29f01ad0a461cb8393052107b616681ec8dcf07040bd406581aa0344147806481a7034c06880988dcb056409746e386d20d92364c155029e085a077c1f301de1b240764177832a06140bb46e186de0c9236fc35706850fbe221822d07dd013e10e804f01cd1b7612d80348db70d5c18c43f3833e03f2119c23304560fca36cc1af034e03f216fc2c905be0aea180c16f02ca00da17cc2ff060208e217bc27104cd069617c82f70471035e0d280d685e30bc406746d786d20d8a028c07500a11b560d682168da7094410d46d1828e04aa175c251043d033617580cc8d9f08b410d46cd84560872365c12f03c204aa09dc13b038b071409646c983521b12363c12f02561b160b581e1042d043606f80dd02191ace06c80dd0d651b0e06c80db03a6028a086c10d0015193e06d80dd0c9d1b061b7834c8d7f0104315801d03db07b405c46bd80d6021a35dc2ad0372022a32ec0b700b510c6199832887370ccc19042fb85f610c20e3c2fb038d0db617d839a85c30bec170435585f60d52186c2fb0cb90b7617d830c842f0bec10b4137826e04aa0f8c2dd03e20db235cc2b30c7d1ade020800c8d6b096c11146b3833a01b2358c10101cd1abe058805e8d5b041407b46ab820e03d2354c2af04911a9e09e82588d4b06440bf81788d47041c07b46a1827a04aa34fc25b0c651a7609881228d37062c0bd41b5801206d4045469984520c5a218c1e702c6085a216c431085a085a34bc19101ed1a5611482248d270abc31846918086006a347c0b3014502a60eb80a88d1b0abc123468b829a0482344c26104891a1e03c800a8d0b030401941d1838605ea0e3c1c703a2085a341c2ad00b91a060c7839c8cff0a1410f465f820203921bdc12301d206ec1bd465781fe051c09043a5828e0cb419443a184b60912003c00700390e760eb817a815302c4054439982fe03a21bdc17f02f50de6130822684a70b0c1294355835e195a06bc37906a900fe06b803e865f0dec197407781aa01da198c37b06610e3e1d0838e87270e941c942f387320bca1cbc39705e50e561ca82f2871306bc32f40b981b602e2067c0d9019d032e06c80ca81170374045408781ba021a066c0d90199081610282f3073a0e22315c041003d0dfe06080aa86fb074c0974307827a04b217dc2fb060e0dfc1be834d0c560d3a33ec10701c919ee08480f68cf3051c07c4677856e092233ac28f044d19ce06080708ce3030401d466f851a089a336c22b04350f8e0dd812487bf06ec09143db87be0f8c01483da8cd70adc12343a3817a00b211fc19902fa07dc036423d847a0c1411f439b84ee0b2c1864253843209b4129438587460e6c1c24669820203d2333c19f02f10e7e03c806e870f0a0c10e438187020e7a1c1c383070d19960eb817c8cc7075c051466180ea0012176c37d05da0c3232fc16b01d6045a1d4c27104750db6179836d07520e52170c0db059a0b8232ec0db03c607cc10b42e185c20c3232dc2fb05fa085a1cec38307390eae17b826687530eac1d445c78b8e0acc2e14197839a065c0be465982d6079c07581448caf079c0b58216810b0374042441784c2088a20ac415082e085a172c2e5057519560ea8653831e05ea328c24b0489193e0c5805a8c9b06340bc408981ba0222325c2610c1119261b783528c8f066c0ed464583aa04ba321c14101dd0e461d583908c830534092463f817a027231ec229044518ee09880e88c7302bc04d46378456088a31ac0af00ad18ce02080368c63092c123462f82620482316c34f032203e2315c1a1052d) (ReplayFast.packedGroup 6 0xc0e339806d052a022a17ec6710cde19ca06cc3050755010e0608043004e0364347404382a6010c019413f83be04fa168c3570cd20b441a142fb820e039a176c64b0a050b760bd817701b50b66332814107090b3e0b881a9004d0b161b78326857b07341b381ff02f90ab60f28026801b00343264279862e0c4c0b281b7004d06e60dc82ad011103fe1678277007103f607f80fd0db205f4137c1df03ea009a12ac2510cd908ee1998324842f03040364215867a0d82109c6eb0639083e18e816d0289082e39981ef85ee10c20e3c1d302f902e616c81ef0171063613882790dc10036006818c82b7003430b4141801a0f9a09fc00d078504e60068254824f003409c410d801a04fa07dc00d04dd03be00680ee81db003436340df801a1b1206dc00d05f5036600681c681a300341b6408f801a0bb201fc00d06a900e600682dc804f003410b4025834205f200ac1a100e10036006830b0606096436880fb0029005e00b809a802704c439a400d801a0094076800d81be036c01380d10026023c01c803f001a037c06c8407080a0adc31f83f90dba19da047c01301a2037c06d80390d860ff401fc13d004500e606f80db007e0ffa009c013079a009c01c810d024e0944214808f0819049e109820f042a082c0938429086610b41588246824f049c047c00d02821164047845c8283003431f873f0566116a093c4130676103a047c2b70c7d004e06880130d86111422484470562050201cc0d1004e1104361823b0802109c22982fd01be0364181844d057a0adc047815b0492091c04d825b002e00e409383dc81a3047c068426b82660dea0a0c44107fe1d0422240278376009a04cc0bd0131009e04782fd06060ae2012c0150e690036012841f004e092c06f80db083a09441fd802302820032013c025004e107a120c1330241009e01380150da20904013801506160c0c1b482590645090601380d901b60f3434680a4804f009412382af004e023c0ea8422804f009415782b7004e1062006c13d001908ce12d863c82b70094213840b0c7e1072087c1d502f903b636181d501da023a086c0df01b2056401940ed85fa0c0c15d40dd82fe024a01fc0150045009e06c80db0149009606c80dd0049005600a802701da0bf41858267002a003401f80d1879a0bf406c80db06060ae4052403f8612043418582410426037c06c80db041e0c0c10a820b06be0dbc37086b30c9e0a2c01f865b06360f141d683b507760f1c1e783c9058a09ac14c80d081db0054006810f07e500fe076803f089503b601f844f045e0fc200ac0d901ba0054012c1a100d9005600a84390262036406d802502b60f32012c0150836082c1078215042600343278415087a009406c80db0cc6109421d86f1087d005600a800d0426037c06c80db041e08541058033028e08cc04780a5079a196c07681750c9108ce17e83030576036406d83a10145009600a80df01b200940a38032804b18bc222401585fa00540988303004a048c0dd82bb01b2036c0514025826208ca00ac2fd0616099c105809101be036c2228443081200541f480df01b20ffc1ef83db04a2110200ac3e104c2036406d802507ca0fb41ff801507be0faa1f6c0df01b60fa21f0c26101be036c1f083e9803a092c34443e181be0f8406d83e907fe00541f683df86360ca21e6c2fd041e0c0c10581db057a023a1d0c2fd06060aec0eb82b8801b003410a820f028a08ee06f80db003908ce1ef808e82b70f7c051400d801a04c4125844d08aa110207dc30b06061a9a01fc23307ee08b422b400d801a092c1fa400d8262092c185830304b204f418d800d0741009e06f80d9007d003600980df01b20034013803f82b600ca013c30b061208ec17e80df01b2099c19480fb062e0fbc1dd83ad079a0f14013803e87df08cc122841104c2115a07dc0fb0436195c1f74455848e048c15781bb011d0e86181830b04b20c6c09e824b0416115404883a10651115606f80d9006a096c32843f587ea003606f80dd00190fd61fa821b045a11523a8c1f903b503f607e816501fd0f461518238858b0b1c16283d08e5318842c387290c3518863a28621056e16223a2c2b30562162a381c165001506360c687448787069c1e143e7834e1c0c1f3864485c70da4371836305c60b2415d474f832a060c0bc473b82f205ec0d4830c8347068c07e461782ae1cea15ac74f0c2e0acc15a86128c2f185c15b860e8e9f16142c182b10b0115c62e385710ade0ac42b645c78b8e0adc15a85be8e3f1c7c2f58579056e178a38fc71f056a0ac42bb471f8e3e15f23a6c19502f11d2e0d083528e93064c0d8806c8197028c0fe817c806f00cc06580368e8f0b4c05c474581de05ea027c105009e00123a1c07500a91a0e34183448e83094412341ad834e06b41a1473f856a18fa1bbc1330d1503461bb80d08e7b010400742bf857e02aa39dc151042d1ce61b483608e6f051c12d84308d830d5c360473586d20c8a399c33306251cc613d82248443087411082808d33088c34c80f48e5f021c2f2472d839a0dc41b1432d865a0c82395c35706811ca615a861c8e4f0da418e4643831a190a34cc1010d310d1e1b483468e4b051c21847238266048a390c39105251c7e15985e68767041c1d9471d86ae19a41a182d105151c6e05e80688e330cec2f347178676)) (q (ReplayFast.packedGroup 6 0xf1a0a4c5fb01fb041c1e340fb82b204aa06bc0fb059e05ea05cc2b10491001e1d5800680e304040d14007800e01c42be833b01ad01c606b8007017215cc2ba822b0dde01c42a240d7800e15e205cc00702a215ea02fc36f01ee03d40c881470c9219bc195400782aa001c1ad805f000e055438b833b0b2a041c2c5822b043a0a1416a851c80bf0554003835b02aa001c05c835700be0cec2c58549051e035c13e80ed843a08a439940d7814e0f54199873305ce0a5a02fc357012600940c481850392017c14f40b981fa029c05c82b10e8a035c11d851c81af0a1410f827f032d02e6187835704760ccc399829f07ae0f6411481b5075e035c1d38381065e093410d405f82b603b2003c0070b05013e116804e800f03f4003805f0ade164c2c4822b020e19b41258251094e0c4409e832c80bf017c1998161072d017e1258251073604f4253400782aa03f42b78007085610bc2bf85890b26041c115866d043a0944126824f0506129c05c805f0a360a1c31b80f501ce19f412f814b029207740c0820480bf063c184830500ba0d1402f819b09c606e40a983668173024c012818903b60e840fa86b50655001e0aa80fd06ae08ec399829f0452087410d82830496094439586690736129c05c8007071108ee329818f061209c436f41578e6208720aac289071e070c0e68027066a0b140b1826680e30da405181a100e2050a0a8c141068504ee09d836f066608ec198815902ae054406c827902aa0ea21a1c35706d20a241a181cd02e10eb60d08648870f08ac19fc38701450ce61b7833304760cc412d81470d31068e36d81f1073504a60988128832f090c11340138496004a0b8c0a3030a084c19f833904ce0c540868658822305fc35540fd8b02161c0b881110b1e0f2407e85468223068c2c6817106ae044419d859106d2065c1098342834705c40d185470b0e0f241d6858e8793021c2c643ad86ae0c6411483cd04390d66109817a85ab1a5c18440dd820e0372167c14f025d03ee07d81c9079105c62bb82d5001a16042b685870b1a0d6428c83ad033606842a380870dea163c1148357072e0c640b882cf0426074419d8590875b16341ac8519050a05e40be86cd0b1e0d5c1a8834f051a07e410981130d2a0c621acc18f0e9e0c24329819103361a8c2c78357079a1b7c10e81e50452009c089831885ab16042348577075a06441ac846905aa0f362c68283050a19a40c78518875b11a42c683090a320a1416ac1c50b0d096616a825886e3075414443598cf6163a09fc36906ae0e5c14486df06320ce409f81df035e0d3c1b88026836f096c0db4313851a0ee2172c1d3004908de1ac82370625031e1158416806b031c01a419f855600e20cec33b0c0503f60cf80fd033901c616f82c905ca01c21d2c4790926041c239427183ca191a047c271011d080616b820086e70cec303429d867613fa105c33b0be9042e1d6829d0416042c2ec435b8676161217bc17d03be05e20dbc70f074a06da105c105053906de084831082ab05540ad811586b6045414f415586620dcc1ba82f70416009c0db86da829f053c0aa80db04de04b2035c06b00650f260df8137826e009a0c3c02503ae0cec26c4051830e1b9a011c0e30cc1000e12580e90e8601440988219015a000c01e8022878f0f0c07343c5829a03e40c883e302f90f0e35280f687770a1417542ad83ea0ab2151c1af04dd0a5e151829682df08240b743658d3a006a014c069044e00a407c41eb82fa0d940bd81eb034e009a1dbc323004e060c0c98178876b0cec2e4416f82de00da1cac25b0dfd07de0fb803285d3175c19d85da85c70a0c051416782c6059c376428985c6028a093c2890d05047608e81268197072c065402f85de00ba152c27107a103fe15280fe80eb0d44174834e800701d4001400180020892033c33b0a090006033800101ed0d1e19d85a086830cec29342e785ce0ba4192427384e60caa075c03504ca03aa101c721072903ae131803881470ed4051834703ce0da41a081b302da03aa0a2c1f501b5028e1b48347076a079c1a081b3014603ae396802681470ed40b182c48033079c01f80eb041207e410181450032028a1dac36906820d1c1da834902ea0d8a1dac369063e0d1c0be81cd066a084a1d6c29d0906041c23a43ab8cce067c07e43a186de1d421b6c1a702ea1b540ad812e8283043c0a083b68697074c1be82dd0259084e0c28189004d033e2ab80cf06761562067c0cf06da0852067c17f031e061428b82130aae154c14285550cca05f42a281cd056618d4250810d019e091a109c553031206142aa817503361b8c01382af048e092c1288212842b0da40bc834706860a9c1a4834b05160b2410a438f830a1d321b6c557001a152c19d85590aaa063c191874f073a05ec2a281bb03aa07341598551004e091c391824b04270da410984a086cf010401b43618162006a133c369063d00be017826681930994064815d00750d7e19d85b685e705c408c429d88e216d4084859884a70b0c14e82f3071e094a1aac105020e11fa19ec4b1067612ba10ac21506990c8e0c381d0863b02c402d41ed803a07b400f40cf84961cd2018c2ef0062033a06ec0dd01cd0c5e0f481d08617063c0494309831e05e20c5c6e1065605a438840ef83161a6c0778178860b063c0bd81bb0c81) (ReplayFast.packedGroup 6 0x118a12bc60d06761822129c3b50b890906130824904fe0de2117c3570e65089e24b822d0c3102de05b80268443077c0f286de8433010437e420f8082002a101c2b30c7107fe28f82850b3107b61cb829704ad07ae153834c817702ec36e40178566005c1d8413782b604da0a5c5b90b8216fc2d8833b0b860dbc043854f02960ee20eec33b096106de11781b70445071e04981a101821d240c78302832f0cec2de418b867613b201ec33b0b59007601e801c830f1a84257416f866605bc1cd404d809a004c2e2418585960b343894181856e06f431c416f84b20c7a016c4f3005a13a20b3c2510cd505261b7818a82530af40f5410b82ca05ba06ec20d02cd034616482a0815f0594151402f84ea00ba050c2cd0141004e07080128153071c1a581fb06f902760e58212812b09542d14017802e048a040c21302f10196340820e809b004c2dd83870b6500ee0138153066a0b12009c04d0076025407e8615012a020401d806501fa135c04e802d06f6065c098849300820d84009409d80ca00ec04a80fd0c4a020426b802d06f604c4054809d00bd02a6020821903ae04a2040c26b00cb050401d809501a5013607e803b012a187a021c22f077d00ee0a0804301fa0204147804d012a00b403280070cca0644113825b01f201a40a380bb0075019614782030de61bbc11380650be6114412f825d076209ac1294081809a018404a802d0102001c1ce81d702ee05fc2fd80af099a02a402080e701d2040409883610df902be0c0839c810302042fd84cd03fe02a61e381050915020613585fa809b018404a802d0c221804138804d073a075c0bb817f0e12039c26981010082194c37e404d812a004c30040438282013406e814901fa025401680430ac212941018007073a075c0bb80af02fe119c073804102021bf439e800b048202a40d2808101a1010e04a802d01e2010c2f984c50d7a001c0ff810b00bd052e146874a808700b404a8203000e010c0c3414981fa02540a4826b0ab5052606e8095029206142f94149812a09ac1dd8533029600b404a80f100f208fc1db8211008a054c00582f30589037606e80fd0291054618081188293025401686110ad2134c1388041078e077408086870a79037607e80950c0206142b4404d8282013404a860b01ba157a026c1510292025402680fd0acd0136110826b050a013404a802d0d7a024c136817f048e1aac12582fb099a07b42454221850a00b42b286bd0126001c0bf86ab0c6a08742438221099109c604a8197091d09b615782b3000e075c1bf4221845208820a8c15104da05240cb868104d61d3c19181b9004e0254016800705660c2c25184650ace0d9c020810702ca003c1e082f9034a0aea0a4c095029109b604a80fd0a75054629b830b0ac904fe098813e812b02540a84267845a089413d81c4849b04343488026848302c4389423584a2087c13e874084431adc0398054808719941ce81a70332010a0b0c1610d6d004e14480a303760a0c0918013043d06b61098027035a05e210cc01b062e1bb201bc153006d083e191874f03720d9c0a9802684070acc1014155850a055410e420384420ec410c873083db010435f81ed003a0b4c1e941ff86f61c2c1d841dd850a087c125821d03ba18aa0b8c18f0cd1055e080815584521b6a09fc1bb02531b8c349873481cb075c05fc36f0dad00b601680070cca06441ce81a703ae0dbc0cd836306d6009c19a86790589026e1308333029a1a6204ac66503ae0e7416c817106d207fc1b14029851e00a2048c36f04e60b12029c3570c5900b6048802d00a603f419c8512805b014c048809b04c203f401680950282181204ac379051a1b02016c14d049200b404a812481370ce407e86248123026c05f80f1011a0ec437f824b04b60a241b7873503aa0734048832a817f02fc0724111826a009a05fc08d02a1026e029809b01fa02fc1e2860106f20a3414783ad0ab502fe1e2870d06ae17bc1e38101063208a40ab405380a602fc284410381fa144a069c0fd0c09014e02983bd017e023406982b309f60a240dd82470026048a069c053017e034c072c0fd0a1d034e1de808d068502fe02980bf077a0f140a440bf877a0f1405f8333020203940988266817f17b436d8229067d027607881050749026e0ea810f02f606440bf80f901d2051c094405380a61304029850100a60ddc0a085ec80ef0644087405380a6044403b84cb0e82186a03bc0d3011a01dc201849b0512028c0dd82830c7e027404d821f043a0a0405f82c7020501de3a080770a0d044608882b30a0e01dc264410384da0a6c10140778caa0ddc2fb405380a601dc08181118996186c128815482070abc142821f04961b8c39a83690386075410740778a6e0acc29c405380ee044402985070e82126a029c14d027e040c029413f8482132a088c5370e82127203bc08d022201dc1428053043a08a41e38107020604fc2854103811a18fc0dd828880ef02341b885f880a70a1410f821d050209b414d83c70206041c082823507160e341c88383052601dc16d805304921322088c08d06e214c2057c111073900b60a6802c80a702bc142805284770f142d4420584260cd413341f584960bc20eec2290262197c39e41b9833607340be4197820a0f0c3554185812606060bf870882ab0b8c10f414b86aa))) (q (q (ReplayFast.packedGroup 6 0x1d041af405b801a16ac2d28095095101160008045001a16fa022c00d005a01142d4804f827a03ea022c00d095e00b42d480a902b215bc32285b30b8e1d02004c041056e06f4004403b86ae1ccc14f8093004a068402d80af00ea07ba000c04f000200ec009837b02620f1c08081070346011201dc00d0b76003419d85bd0b7206e41c7802d046a12b402f803b0a45017e33f824b002d015e12c8460809f000402f8057009e004c034833b060a0c24288819104d61ab426a807f092101a603483050612064428686ad091a01fe1bd83c7026201c608080a280d3194c0dd872309a1013e02b800100be01a4009833b0a7e004c13584d506f619fc1e2804f0262092c288862b092101a602b805f078e041c030c0f30c49015e02f80570612064407c8147060a004c08f8069067609ac351806101e61452030c061031e1364093808e80d30c240c880f9028e063c1828069024e022c08140698612064407c81470026047c0348061831e049c329830903e60c2c03040698612064432981bb031e049c3518723011e135a028c051030601fc18e40578002017c009805701fa01a419d80f30a8501a62a0835701360ccc14f8733071e137411481b504361b4c125849f0736043411f8375019207b202bc00100be015c00980fd00d20cec33f837b078a092c098839b0a2901a602b80fd06f60f141e3813100e2144a02bc069050a19fc1bd826b078e092c098810701c6015c05680210676004c07984d880d303f4034837b078e013c0988101014603cc24940a38e7a07c4315406981fa09ac07984d680bf000402f8068811f194c0c7874f0dbe022c0a982ac80bf0034016805f0076017c08f8309001a064407c81470612194c0f9818f005a0c2c0938061067a0954129808b866610c419882d1011e0e5a030c74f01160d9c0ed80890cb9017e02f80d10145016e0d08025038e0bdc02d405f801a017c1c780bb067a03cc030833b050a1b342e44061801a10dc21a85c5019608ac11183b90cda08c4030825f04ba093c14840f386660e5c1c982290202088c39b80f48197003401680f10b8a08ac11181b704b611cc0a882188177094411a866d0da61714048c229045d00ee191874f037200ea045c0b10196082a034c00d00cf16fc0a5833b0b860dbc1c781b906ae0d3c0c8813f066e009c0e1835880bf0d0429240458c3e0cec311400180020112028c0510162032c013810d04e101161e28503001a00b4009806680131b241b240018002004c00482568087029c0c28035057100260048013023e010c02f8093034200940ef80f30362016c0224065851e19d405d806880bf004c19d838f0ac6017c0bd817d02fe06240cd86ab004e12140a9869f0ce9017e0098563071e06ec02f8065043204041e340658082004c08f818f061206440cd86a30c321b7c0f2810d0115017e00984850cea1bbc09286f904b61c94113404380260cec13584c68013017c009811f0012024c0d0802503be010c02dc04100c90026004817b02fa05fc0d386ab0ca6120435882188013010c1c7809106660e4c11b83970202044c004805b0e0a1c7202dc18f0e76016a048c0410376004c08f800d01e2048c09887070c56078c04582190402046404f81530065022e18483610c8d010e2408105001a03c41c7804306660e4c1cb811704660c02021c481001a03c430a823d0236010a02fc4c30266017c0bd817d033619f40908615028e0cc419984310692098c18a803f02dd017e0dd8722802f043439a4001802e003408f85b30b5e000404981a1004a077c02f8041011601941b78649069e0a540d9802702a60b140488337047205ca032c08b01e601ec032408b82ba07da032c1db004e054c342405f804a06ec00685b100be1af41b78007024a0bd437f405f804a024c0ef81a1023e03cc0d880458616022c35d829506a1000600685b30a9a000419d85b700ca01041c786fd0202017a000c28f001a00042384017801a16bc2d984ab0b62005c0228093034200940ef81bb02761af400382030616148209dc1bb001a12ac08f85b701e601e42908181024a04ec2b540f3847e085c0ed40378e9e00da022c00d0a9a0cec2db836f03720e3c01b867504b60cac10a80db040900de3408323004e011401b4017801a11c425585af0b6203cc2a680250376005c0e3856a81e7003414780018002064419d817d0b6e06ec02f80f3024903ae19d84ce808f00e402380ea84171d3c02880b1049900d60208265006907ae25e82510bfd06660e6819902f904b60e9812c83b3082c2f841cf833a17fa0e5c19b0317072c0be41438066030437e40d186d2050c1b782c901a207ac145414d81ee06441898648802308a4008413f8cf20c9a09dc14705f9047602685fc80a70eac2cf404d867617e2016c04d09d60134272805301460a0c1b483ab005a04ec1b7814305d60d8c24c81cf03b20b7c08e413b87560134029802d027e028c1b4836f02860abc068824902760d4a09fc04d0756014c27383090616052437b84de80a7062c026c04d0b7601341d5859b009a065c02981410b49014e2dc814d024a04fc345404d8756014c2cf804d0b3e16fc11d80a90ae21ba2029c24100a60eac2ce405384821c540a085a7029a052c1b780528277096c0a4404d8b7e013409d809b0b5109c6024836084db0cec30e42598676) (ReplayFast.packedGroup 6 0x1754049830b02fe14ac073828500aa040410e80730021007600580070012003c1d5808f002a01b400c82b3003a1ba42e9401d80320acc1d5870d0762092c00e8529050a007c010810d03320cec2f0401f83c602843a383d2803b01e411f801c80330eac00c85de803b043400f8021009202da00cc5e304c21ba438f81c3039a0914013824b0dd604341904015811e06ec06780bd002a177c2f18261012e02b4122802b0496007200ac1bb019e00540a386b90baa1774147833b0e36179c0c881cd010e020416283370bc9005600a86b90bba0a3c19d81250e36179c03b85cc802b177c1d185e2801f0024005800f041200640ba8029041e054c00a40298422082402080670216059406f830100f200cc31582ef0d6e03fc02e40198012003c10682090082002c0bc8029007e019c0858301022600641cf82a50d6d00a6108820d0412083c00c814502da04d416281da8033010438380590dd90056020806b06cd003e0078179002a06ac0d4820e802b07cc186802703c21c1a007c04103be003c13781f7004d003e0d881af041d002600583ab02fa05ec0d3800900a6003c0478041002a006401381e703d21c1a00cc3ab001e023c0be8041002a175c0bd81a700320d9c08580db0145006602083ab0bae05f432980dd00c2019c00c8032801f0eac2f185df04c205ec0bf83ab0dd203a4157871f02620914094824b0092007a004c17b02fe05f400580070756003c1598025019e00240178029011e02641d881f501d100a60d38041002a00a41b3402f87560094067800b000e003c0be81910e1a023c020806480130eac01280cf0016001c007817b02fa00b42cd828f06da165c00485a1033600dc0ff86f280530eac0a785cb00120a242f040198582083a007c00b000e05ec0be83ab0b3a00941d585dd034e0644067828f0e36023c020800f002b07ec0fe8032801f0eac2ea817f06ce036c03880e68017005400783ab0152002c2f1801903ae1c6200cc5dd0bc605f401280cf0cea096c19d81490bcd002e1d58015001e023c00585d70ba6098412482af0562176c0eb86bd057d002e1d58015001e00b400580190bbe00a419d85e103ae1aa43714029875602a42e585df04b60ca419a8029055e0ac42f081d7025100a61d585df048e092c1bd833b02621cd42f04019801e0eac00a808f048200541d5800f011e098400c8035044500661d580a9002a003c016801902fe173c073837b020204c40d14019802a0eac007808f048200641d58068803305ec0bc81f30dce065401380490126044c02886fc801f005401680a900f600040178019000202a40ec80a900020474054803100020984014800f0c6e1812007c26102f605e40f986e7032a009c02481130c7a003a014c0a902f2064400080290d460cec2ae803b0c0d00c600081ce805f000400a807b015200bc01881cf000209842fe8001009900c60008030805f02a4000801500f6006400a80a9000201ec0e78001002a01ec054802f0bf202e42fe402f801600bc1958329082e08a40b98375042500be328801501b200e400f80210096012401782e1013a02aa01cc17f002a18ec016403180f6006614e84fc802b002c05483ab008218cc019825b002a006404f87130d22092c0b5800f045200f4122821b0ba9006600a82110016010401980c50c66096c34283ab02f600640588143007e044c00f824b040a00c201ac5d70bbe08ac2f44031815200c401e80cf05d2091439785dc806300c400085f10bf219b43024031848a178a00cc211021a1a4200ac00b008200cc062801502f605dc01380b303ce1c1a00ac00b008200cc062863305de1a140e0809f004e1c4c09c80830d6e06541ae829706a1002e05483ab012a002c108817702be075c01a80430072005438980a502720c6c060803101060c941078019035205e200ac095075602a4108815f006a05dc05a8014807302541d580a90422057c01a804102ee007c00d82d7002b027c0238083041e02bc39d400b812a02a41d5800b02be009c0e080b305ba1c1a005c16502d201240b1800b001e007c1b0801b010a0aac13b82d70072030c1738014812b07ec0c5408f89e213d419d84f906de13bc047828d051e1d2c270408f811e13dc1dc84f0811f023c1ab80ec811f13d414182850cd2063c26d407b801a004c016407580ea172a036c207032601ec03780cd00d9022e19881f9022a04da03fc3ab0b2d01f600685af0026183203ac00d0b4a004c2fe40698bc6177c2eb85e9018e13d2033c20d02d61bb2030c2ff0d7e01f4125816080bf017c009826d00260cec1e3810701e6189a02fc61b07660182022c045071e013e18386a1037e056a022c00d0152001c00983c7020e03cc314861502ce135a01ec03d00020114027833300b6004c1cb8229043a0a0c142833b0cd2063c29a405b80260762027c001008a03cc2fc4045807a00040228013078e041c1b940458002034c01ec00d00ce0114006802d0002016c02f804f001a169419c800d0079017e006802d00be02a40ac8007072a10c202fc00d007a12a41b785a30e820abc39c405b808a0034016800100b6013c000804500b600342d585a500be11bc084833b0b5a05342d1405f800200342d5802d007a168c0a681010e7a083c17c818d034a067a02dc00d005a016c0548159000e191400685c703ba)) (q (ReplayFast.packedGroup 5 0x3c00b800d045a099c002802d0b7e056410d8251030d001637d822d002a099c0e2821b058609a40828225000a03dc146829905b601cc06a806303220a440378420801f003c006803d00fd003e009800f0756000c1e383ab0006041c30280110be207ac1d58003078e055c10d40118026003c00840138756016c00140118756000c1e383ab00060414004847c801f0eac0018013033a003c1d5800300260cec29a83c70756000c0098101020e0554303400f8756000c009833b0612194c0f98235097e00440ed822100520f1a001c0e10006002c19d801f001d000e2eb801701c2000c0038025002a173c13584b700360dea001c0150b9e09ac25b8021004a092c013855706f6000c0048478800708b40118002804f0e3c0e5810d0342020419a8320804b005c00a85cf04d612dc004802e803f039400382b3003e02fc1b481cd035a091c125873502da1c9a00fc18903a1005e00683ab0056005c00f80250b9609ac013401780560eac01880170bbd00c601583ab0015007e01284bb075600042594017802e0ac4159801e8057000407880250bf20cec03a4025871e013c01580250062050407540318152005401880130e520cec3a0861c806300340a08196804b186c265802b0e820054012801301521882015c609002a0cec03e4029820e181a00ec38f01ad0066236833b08d500561d580290bae005425b8141001e02a409e8018802b0034029802b0016094400e8579070a00541cc402f8d9e11e2014c141005100ae0a085df00530cec0074021896e0044296400f8bb6003c29785e1004200a425c400f8bb6003c07785a0801f003c38f802b097200a42f0402b8e82002a007c0e1002212e400786528043002c1288021043d003e0e9800e8053002423d82670bd5009e1d5859a804b00342dd40218bd60a142ed40178c62005a00fc57501ca178200bc33b0bc206e41c78016803b00740ea85eb0bae059c005401d8dca023c344800a803704c404680090bbe002c1258479045a0e6c2f4823d0e021cd412180a7079500660058579056e177c37480fb011d0056098812c8023063c357831d055205e40d5805106160222007c5d104d61682005c5e30baa002c006859c8017002c2ee8477045a1bd429581c505060c2c0c785550cd21be42f2400b8012002c2aa84b50676179c0d08025021e06ec39185cc8017177400582850a560a0c04381710bc9002e14783b9043a02442f240098c8600241c7800b032200f433c812f0d9604ac0f9811080170e3c004800b007a05f417b81790392009c02481350dda006c09580590e050026005800707560024007802d011e00540368019003a) (q (ReplayFast.packedGroup 3 0x7c1a340018002003c0a0800500220cec309800f0282002400280110676141400b82610e1a001c17286750ac50046002860f000a003c0a08013056a0042009c0a9001d0046004800505da0922003c00d000d002600e800e800b003c0028013001a00540048011029500260068141015215c400480190e8212ba00cc74103b9005600b801d002a017c00c80450029006600680190152001a00cc01502820f1c080810700321c3402f4019867614541ab829e80270504009833b09220504009833b071e08d4027845e80270e3c06b80a90282015c246849500320adc37484888023003401680fb0dca07840ac808a800b) (ReplayFast.packedGroup 0 0x20eac001800d0756000400580530756)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12317 : (runProg 5 (evenMask 217) (s12317,get4 s12317 0) p12317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h118 h119 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s12317 := ⟨⟨⟨⟨⟨Z161,(R u96 Z1606 96),(R Z6062 u98 98),(R Z7661 u101 101)⟩,⟨Z606,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6841 u98 98) u105 105),Z606⟩,⟨Z989,(R u112 Z2478 112),(R (R Z7128 u98 98) u99 99),Z989⟩,⟨Z1321,Z3335,(R (R Z7445 u98 98) u101 101),Z1321⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1770,(R Z6267 u105 105),(R (R Z7781 u99 99) u105 105)⟩,⟨Z654,(R u112 Z2269 112),Z6919,Z654⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7205 u98 98),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z3830,Z7500,(R u123 (R u89 Z1402 89) 123)⟩⟩,⟨⟨Z380,(R Z1869 u99 99),(R Z6454 u98 98),Z380⟩,⟨Z761,(R (R Z2347 u101 101) u105 105),(R (R Z6992 u98 98) u99 99),Z761⟩,⟨(R u118 Z1140 118),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7272 u105 105),(R u118 Z1140 118)⟩,⟨(R u89 Z1498 89),(R u97 Z4296 97),(R Z7540 u101 101),(R u89 Z1498 89)⟩⟩,⟨⟨Z512,Z1990,(R Z6741 u105 105),Z512⟩,⟨Z883,(R u112 Z2429 112),Z7055,Z883⟩,⟨(R u32 Z1221 32),(R (R Z3152 u117 117) u121 121),(R Z7356 u98 98),(R u32 Z1221 32)⟩,⟨(R u96 Z1547 96),Z4818,(R Z7604 u99 99),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1645 96),Z6122,(R (R (R Z7734 u98 98) u99 99) u105 105)⟩,⟨Z616,(R u122 Z2178 122),(R (R Z6849 u99 99) u105 105),Z616⟩,⟨Z999,(R u112 Z2483 112),(R (R Z7138 u99 99) u105 105),Z999⟩,⟨(R u122 (R u89 Z1340 89) 122),Z3619,(R (R Z7454 u99 99) u105 105),(R u122 (R u89 Z1340 89) 122)⟩⟩,⟨⟨Z320,Z1818,(R Z6318 u101 101),(R Z7822 u105 105)⟩,⟨(R (R Z669 u69 69) u73 73),(R u112 Z2281 112),Z6947,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7218 u99 99),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u96 Z1444 96),Z3880,(R Z7505 u105 105),(R u96 Z1444 96)⟩⟩,⟨⟨Z391,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6490,Z391⟩,⟨Z770,(R u112 Z2375 112),(R (R Z7001 u99 99) u101 101),Z770⟩,⟨Z1149,(R u123 Z3032 123),Z7306,Z1149⟩,⟨(R u89 Z1503 89),(R u97 Z4568 97),Z7556,(R u89 Z1503 89)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R u48 Z2032 48),(R Z6785 u101 101),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R u112 Z2433 112),(R Z7087 u101 101),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1236 96),(R u122 (R u118 Z3189 118) 122),(R Z7371 u101 101),(R u96 Z1236 96)⟩,⟨(R u96 Z1557 96),Z5107,(R Z7612 u105 105),(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1652 96),Z6146,(R (R Z7742 u98 98) u101 101)⟩,⟨Z622,(R Z2212 u59 59),(R Z6862 u101 101),Z622⟩,⟨Z1022,(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7151 u101 101),Z1022⟩,⟨Z1360,Z3716,(R Z7467 u101 101),Z1360⟩⟩,⟨⟨Z346,Z1832,(R Z6324 u105 105),Z346⟩,⟨Z702,Z2312,Z6958,Z702⟩,⟨Z1095,(R (R Z2864 u54 54) u55 55),(R Z7229 u99 99),Z1095⟩,⟨(R u96 Z1451 96),(R u97 Z4124 97),(R (R Z7523 u98 98) u101 101),(R u96 Z1451 96)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z1931,(R Z6547 u98 98),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2386 112),(R (R Z7009 u101 101) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z1178 119),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7320,(R u119 Z1178 119)⟩,⟨Z1508,(R u97 Z4596 97),Z7577,Z1508⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u112 Z2061 112),(R Z6796 u98 98),(R (R Z564 u67 67) u73 73)⟩,⟨Z936,(R u112 Z2437 112),(R Z7098 u99 99),Z936⟩,⟨(R u96 Z1245 96),(R u123 Z3250 123),Z7410,(R u96 Z1245 96)⟩,⟨(R u32 Z1582 32),(R Z5990 u98 98),(R (R Z7645 u98 98) u105 105),(R u32 Z1582 32)⟩⟩⟩,⟨⟨⟨Z293,Z1723,Z6234,(R Z7758 u98 98)⟩,⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R u48 Z2243 48),Z6887,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1037,(R (R Z2678 u114 114) u115 115),(R Z7194 u101 101),Z1037⟩,⟨(R u89 Z1398 89),Z3761,(R Z7491 u98 98),(R u89 Z1398 89)⟩⟩,⟨⟨(R Z350 u69 69),(R (R Z1865 u98 98) u99 99),Z6402,(R Z350 u69 69)⟩,⟨Z720,(R (R Z2342 u101 101) u105 105),Z6970,Z720⟩,⟨Z1129,(R u118 Z2879 118),(R (R Z7258 u99 99) u105 105),Z1129⟩,⟨(R u96 Z1458 96),(R u97 Z4212 97),(R (R Z7531 u99 99) u101 101),(R u96 Z1458 96)⟩⟩,⟨⟨Z497,(R (R Z1972 u98 98) u101 101),(R (R Z6602 u101 101) u105 105),Z497⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2390 112),Z7026,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u119 Z1190 119),(R u123 Z3086 123),Z7331,(R u119 Z1190 119)⟩,⟨Z1512,(R u97 Z4700 97),(R Z7591 u98 98),Z1512⟩⟩,⟨⟨Z593,(R u112 Z2073 112),(R Z6811 u105 105),Z593⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R u112 Z2474 112),Z7106,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u48 (R u32 Z3283 32) 48),(R Z7416 u105 105),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1602 96),Z6030,(R (R Z7653 u99 99) u105 105),(R u96 Z1602 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R u96 Z1608 96),(R Z6067 u99 99),(R Z7666 u101 101)⟩,⟨Z611,Z2136,(R Z6842 u98 98),Z611⟩,⟨Z991,(R u112 Z2480 112),(R (R Z7130 u98 98) u105 105),Z991⟩,⟨(R u89 Z1336 89),Z3339,(R (R Z7446 u98 98) u105 105),(R u89 Z1336 89)⟩⟩,⟨⟨(R Z299 u66 66),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6290,(R Z7786 u99 99)⟩,⟨(R (R Z665 u69 69) u73 73),(R u112 Z2273 112),(R Z6923 u99 99),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7206 u99 99),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u123 Z1406 123),Z3831,(R Z7502 u98 98),(R u123 Z1406 123)⟩⟩,⟨⟨Z382,Z1873,(R Z6458 u99 99),Z382⟩,⟨Z763,(R u48 Z2359 48),(R (R Z6994 u98 98) u105 105),Z763⟩,⟨(R u118 Z1141 118),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7282,(R u118 Z1141 118)⟩,⟨(R u89 Z1499 89),(R u97 Z4536 97),(R Z7545 u101 101),(R u89 Z1499 89)⟩⟩,⟨⟨Z522,(R u119 Z2013 119),Z6747,Z522⟩,⟨Z894,(R u112 Z2430 112),(R Z7075 u105 105),Z894⟩,⟨(R u96 Z1229 96),(R (R Z3153 u117 117) u121 121),(R Z7361 u98 98),(R u96 Z1229 96)⟩,⟨(R u96 Z1548 96),Z4868,(R (R Z7605 u101 101) u105 105),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1646 96),(R Z6130 u98 98),(R (R Z7735 u98 98) u99 99)⟩,⟨Z617,(R (R Z2184 u98 98) u105 105),(R Z6850 u99 99),Z617⟩,⟨Z1005,(R u112 Z2485 112),(R Z7139 u99 99),Z1005⟩,⟨(R u89 Z1341 89),Z3652,(R Z7460 u99 99),(R u89 Z1341 89)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z1821,(R Z6321 u105 105),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R Z670 u69 69) u73 73),(R u112 Z2286 112),(R Z6949 u98 98),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7219 u101 101),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1445 96),Z3881,Z7506,(R u96 Z1445 96)⟩⟩,⟨⟨Z392,Z1924,(R (R Z6534 u98 98) u99 99),Z392⟩,⟨Z773,(R u112 Z2376 112),(R (R Z7002 u99 99) u105 105),Z773⟩,⟨Z1159,(R u123 Z3035 123),Z7307,Z1159⟩,⟨(R u89 Z1504 89),(R u97 Z4572 97),(R Z7569 u99 99),(R u89 Z1504 89)⟩⟩,⟨⟨Z544,(R u48 Z2039 48),(R Z6786 u105 105),Z544⟩,⟨Z920,(R u112 Z2434 112),(R Z7088 u105 105),Z920⟩,⟨(R u96 Z1238 96),(R u118 Z3193 118),(R Z7401 u98 98),(R u96 Z1238 96)⟩,⟨(R u96 Z1558 96),Z5277,(R Z7617 u105 105),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨Z247,(R u96 Z1653 96),Z6166,(R (R Z7747 u98 98) u101 101)⟩,⟨Z628,(R Z2214 u59 59),(R Z6863 u105 105),Z628⟩,⟨Z1034,(R (R Z2675 u114 114) u115 115),(R Z7152 u105 105),Z1034⟩,⟨(R u89 Z1389 89),Z3719,(R Z7468 u105 105),(R u89 Z1389 89)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1834,Z6346,(R (R Z347 u67 67) u69 69)⟩,⟨Z705,Z2313,(R Z6962 u99 99),Z705⟩,⟨Z1101,(R u119 (R u118 Z2867 118) 119),Z7232,Z1101⟩,⟨(R u96 Z1452 96),(R u97 Z4148 97),(R (R Z7524 u98 98) u105 105),(R u96 Z1452 96)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R Z1950 u54 54),(R Z6566 u98 98),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2387 112),(R Z7010 u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u119 Z1184 119),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7322 u98 98),(R u119 Z1184 119)⟩,⟨(R u89 Z1509 89),(R u97 Z4656 97),(R (R Z7588 u98 98) u99 99),(R u89 Z1509 89)⟩⟩,⟨⟨Z565,(R u112 Z2064 112),(R Z6799 u105 105),Z565⟩,⟨Z941,(R u48 Z2471 48),(R Z7099 u101 101),Z941⟩,⟨(R u96 Z1247 96),(R u123 (R u119 Z3254 119) 123),(R Z7413 u98 98),(R u96 Z1247 96)⟩,⟨(R u96 Z1599 96),(R Z5994 u99 99),(R Z7646 u98 98),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6242,(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R u48 Z2247 48),(R Z6892 u99 99),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1038,(R u118 Z2776 118),(R Z7195 u105 105),Z1038⟩,⟨(R u123 (R u89 Z1399 89) 123),Z3763,(R Z7492 u99 99),(R u123 (R u89 Z1399 89) 123)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1866 u98 98) u99 99),(R Z6410 u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z724,(R (R Z2343 u101 101) u105 105),(R Z6973 u99 99),Z724⟩,⟨(R u118 Z1130 118),(R u57 (R u49 Z2910 49) 57),(R Z7259 u99 99),(R u118 Z1130 118)⟩,⟨Z1466,(R u97 Z4216 97),(R (R Z7532 u99 99) u105 105),Z1466⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z1977,(R Z6626 u101 101),(R (R Z506 u66 66) u73 73)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2406 48),Z7040,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z1193 119),(R u123 Z3087 123),Z7337,(R u119 Z1193 119)⟩,⟨Z1516,Z4775,(R Z7596 u98 98),Z1516⟩⟩,⟨⟨Z599,(R u57 Z2086 57),Z6817,Z599⟩,⟨Z967,(R u112 Z2475 112),(R Z7109 u99 99),Z967⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u48 (R u32 Z3284 32) 48),Z7417,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1603 96),Z6038,(R Z7654 u99 99),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R u32 Z1642 32),(R Z6070 u101 101),(R Z7667 u105 105)⟩,⟨Z612,Z2145,(R Z6847 u98 98),Z612⟩,⟨Z992,(R u112 Z2481 112),(R Z7136 u98 98),Z992⟩,⟨(R u122 (R u89 Z1337 89) 122),Z3397,(R Z7452 u98 98),(R u122 (R u89 Z1337 89) 122)⟩⟩,⟨⟨Z308,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6298,(R (R Z7797 u101 101) u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2279 112),Z6926,(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7208 u105 105),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u32 Z1432 32),Z3861,(R Z7503 u99 99),(R u32 Z1432 32)⟩⟩,⟨⟨Z385,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6462 u101 101),Z385⟩,⟨Z764,(R u48 Z2361 48),(R Z6995 u98 98),Z764⟩,⟨Z1142,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7294,Z1142⟩,⟨Z1501,(R u97 Z4560 97),(R Z7546 u105 105),Z1501⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R u119 Z2023 119),(R Z6770 u99 99),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R u112 Z2431 112),(R Z7085 u98 98),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1232 96),(R (R Z3156 u117 117) u121 121),(R (R Z7362 u99 99) u101 101),(R u96 Z1232 96)⟩,⟨(R u96 Z1549 96),Z5065,(R Z7606 u101 101),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1649 96),(R Z6138 u101 101),(R (R Z7740 u98 98) u99 99)⟩,⟨Z618,Z2189,(R (R Z6856 u101 101) u105 105),Z618⟩,⟨Z1018,(R u112 Z2487 112),(R (R Z7145 u101 101) u105 105),Z1018⟩,⟨(R u122 (R u89 Z1342 89) 122),Z3660,(R (R Z7461 u101 101) u105 105),(R u122 (R u89 Z1342 89) 122)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z1822,(R Z6322 u105 105),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z671,(R u112 Z2287 112),(R Z6950 u99 99),Z671⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z2840,(R Z7220 u105 105),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1446 96),(R u97 Z4012 97),Z7511,(R u96 Z1446 96)⟩⟩,⟨⟨Z459,Z1925,(R (R Z6538 u98 98) u101 101),Z459⟩,⟨Z774,(R u112 Z2378 112),(R Z7003 u99 99),Z774⟩,⟨Z1160,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7310 u98 98),Z1160⟩,⟨(R u89 Z1505 89),(R u97 Z4576 97),(R Z7570 u101 101),(R u89 Z1505 89)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u48 Z2041 48),Z6792,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2435 112),Z7094,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1242 96),(R Z3234 u59 59),(R Z7403 u101 101),(R u96 Z1242 96)⟩,⟨(R u96 Z1559 96),Z5551,(R (R Z7643 u98 98) u99 99),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨Z262,(R u96 Z1655 96),Z6182,(R (R Z7748 u98 98) u105 105)⟩,⟨Z634,(R u123 Z2225 123),(R Z6868 u105 105),Z634⟩,⟨Z1035,(R (R Z2676 u114 114) u115 115),Z7162,Z1035⟩,⟨(R u123 (R u89 Z1390 89) 123),Z3758,Z7478,(R u123 (R u89 Z1390 89) 123)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1843,(R Z6373 u105 105),(R (R Z348 u67 67) u69 69)⟩,⟨Z706,Z2314,(R Z6963 u101 101),Z706⟩,⟨Z1124,(R u119 (R u118 Z2870 118) 119),Z7237,Z1124⟩,⟨(R u96 Z1456 96),(R u97 Z4152 97),(R Z7525 u98 98),(R u96 Z1456 96)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R u118 Z1966 118),(R (R Z6570 u99 99) u101 101),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2388 112),(R Z7015 u101 101),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1188,(R (R Z3075 u58 58) u59 59),(R Z7324 u101 101),Z1188⟩,⟨(R u89 Z1510 89),(R u97 Z4676 97),(R (R Z7589 u98 98) u101 101),(R u89 Z1510 89)⟩⟩,⟨⟨Z567,(R u112 Z2065 112),(R Z6808 u98 98),Z567⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R u112 Z2472 112),(R Z7100 u105 105),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u89 Z1281 89),(R u123 (R u119 Z3255 119) 123),(R Z7414 u99 99),(R u89 Z1281 89)⟩,⟨(R u96 Z1600 96),(R Z5998 u101 101),(R Z7651 u98 98),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6254 u98 98),(R (R Z7775 u99 99) u101 101)⟩,⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R u48 Z2253 48),(R Z6908 u99 99),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1039,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7201,Z1039⟩,⟨(R u89 Z1400 89),Z3764,(R Z7493 u101 101),(R u89 Z1400 89)⟩⟩,⟨⟨Z353,(R (R Z1867 u98 98) u99 99),(R Z6414 u99 99),Z353⟩,⟨Z735,(R Z2345 u101 101),(R Z6975 u105 105),Z735⟩,⟨(R u118 Z1131 118),(R u122 Z2984 122),(R Z7266 u101 101),(R u118 Z1131 118)⟩,⟨Z1486,(R u97 Z4236 97),(R Z7538 u99 99),Z1486⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1978,(R Z6650 u105 105),(R (R Z509 u66 66) u73 73)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2411 48),(R Z7046 u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z1194 119),(R u123 Z3088 123),Z7342,(R u119 Z1194 119)⟩,⟨(R u32 Z1530 32),Z4808,(R (R Z7597 u99 99) u101 101),(R u32 Z1530 32)⟩⟩,⟨⟨Z600,(R u57 Z2089 57),(R Z6822 u105 105),Z600⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2476 112),(R Z7111 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u112 (R u96 Z3300 96) 112),Z7422,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1604 96),Z6042,(R Z7659 u99 99),(R u96 Z1604 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,(R u96 Z1644 96),Z6098,Z7677⟩,⟨Z614,Z2151,(R (R Z6848 u99 99) u101 101),Z614⟩,⟨Z993,(R u112 Z2482 112),(R (R Z7137 u99 99) u101 101),Z993⟩,⟨(R u89 Z1339 89),Z3439,(R (R Z7453 u99 99) u101 101),(R u89 Z1339 89)⟩⟩,⟨⟨Z309,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6310 u98 98),(R Z7807 u101 101)⟩,⟨(R Z667 u73 73),(R u112 Z2280 112),(R Z6939 u105 105),(R Z667 u73 73)⟩,⟨Z1070,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7214,Z1070⟩,⟨(R u96 Z1440 96),Z3862,(R Z7504 u101 101),(R u96 Z1440 96)⟩⟩,⟨⟨Z386,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6466 u105 105),Z386⟩,⟨Z765,(R u48 Z2363 48),(R Z7000 u98 98),Z765⟩,⟨Z1148,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7299 u101 101),Z1148⟩,⟨Z1502,(R u97 Z4564 97),(R Z7551 u105 105),Z1502⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R Z2025 u99 99) u101 101),Z6773,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R u112 Z2432 112),(R Z7086 u99 99),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1235 96),(R (R Z3157 u117 117) u121 121),(R Z7364 u99 99),(R u96 Z1235 96)⟩,⟨(R u96 Z1556 96),Z5097,(R Z7611 u101 101),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1650 96),(R Z6142 u105 105),(R (R (R Z7741 u98 98) u101 101) u105 105)⟩,⟨Z621,Z2204,(R Z6857 u101 101),Z621⟩,⟨Z1019,Z2628,(R Z7146 u101 101),Z1019⟩,⟨(R u122 (R u89 Z1343 89) 122),Z3675,(R Z7462 u101 101),(R u122 (R u89 Z1343 89) 122)⟩⟩,⟨⟨Z335,Z1828,(R Z6323 u105 105),Z335⟩,⟨Z676,Z2295,(R Z6952 u105 105),Z676⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z2861 u54 54) u55 55),Z7226,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1450 96),(R u97 Z4104 97),(R (R Z7522 u98 98) u99 99),(R u96 Z1450 96)⟩⟩,⟨⟨Z475,Z1929,(R Z6546 u98 98),Z475⟩,⟨Z775,(R u112 Z2385 112),(R Z7008 u99 99),Z775⟩,⟨Z1177,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7312 u101 101),Z1177⟩,⟨Z1507,(R u97 Z4588 97),(R Z7571 u105 105),Z1507⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u48 Z2050 48),Z6794,(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2436 112),(R Z7097 u98 98),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1244 96),(R u123 (R u119 Z3248 119) 123),(R Z7404 u105 105),(R u96 Z1244 96)⟩,⟨(R u96 Z1561 96),Z5982,(R (R Z7644 u98 98) u101 101),(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨Z267,(R u96 Z1658 96),Z6184,(R (R Z7753 u98 98) u105 105)⟩,⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R Z2237 u99 99) u105 105),Z6873,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1036,(R (R Z2677 u114 114) u115 115),Z7175,Z1036⟩,⟨(R u89 Z1397 89),Z3760,Z7489,(R u89 Z1397 89)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1864,(R Z6375 u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨Z714,Z2315,(R Z6964 u105 105),Z714⟩,⟨(R u118 Z1125 118),(R u119 Z2873 119),(R (R Z7257 u99 99) u101 101),(R u118 Z1125 118)⟩,⟨(R u96 Z1457 96),(R u97 Z4172 97),(R Z7530 u98 98),(R u96 Z1457 96)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R u118 Z1970 118),(R Z6578 u99 99),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2389 112),(R Z7016 u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u119 Z1189 119),(R u123 (R u122 Z3080 122) 123),(R Z7325 u105 105),(R u119 Z1189 119)⟩,⟨(R u89 Z1511 89),(R u97 Z4696 97),(R (R Z7590 u98 98) u105 105),(R u89 Z1511 89)⟩⟩,⟨⟨Z590,(R u112 Z2067 112),(R Z6810 u101 101),Z590⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R u112 Z2473 112),Z7101,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R u48 (R u32 Z3274 32) 48),(R Z7415 u101 101),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u96 Z1601 96),Z6006,(R (R Z7652 u99 99) u101 101),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6262 u101 101),(R (R Z7776 u99 99) u105 105)⟩,⟨Z647,(R u48 Z2261 48),(R Z6910 u105 105),Z647⟩,⟨Z1042,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7202,Z1042⟩,⟨(R u123 (R u89 Z1401 89) 123),Z3829,(R Z7494 u105 105),(R u123 (R u89 Z1401 89) 123)⟩⟩,⟨⟨Z377,(R (R Z1868 u98 98) u99 99),(R Z6422 u105 105),Z377⟩,⟨Z739,(R (R Z2346 u101 101) u105 105),Z6981,Z739⟩,⟨(R u118 Z1137 118),(R u122 Z2988 122),(R Z7271 u101 101),(R u118 Z1137 118)⟩,⟨(R u89 Z1497 89),(R u97 Z4276 97),(R (R Z7539 u101 101) u105 105),(R u89 Z1497 89)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1988,Z6730,(R (R Z510 u66 66) u73 73)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2428 112),Z7054,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1195,Z3105,(R (R Z7353 u98 98) u99 99),Z1195⟩,⟨(R u96 Z1546 96),Z4817,(R (R Z7598 u99 99) u105 105),(R u96 Z1546 96)⟩⟩,⟨⟨Z605,(R u57 Z2095 57),Z6823,Z605⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2477 112),Z7117,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1307,(R u112 (R u96 Z3309 96) 112),(R Z7427 u105 105),Z1307⟩,⟨(R u96 Z1605 96),Z6054,(R (R Z7660 u101 101) u105 105),(R u96 Z1605 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12317 ok12317)
