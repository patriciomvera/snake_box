import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31666 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 9003074065242245660740) (lf 90117)) (node (lf 16174686381) (lf 9150485876150976970798) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 1126029660020228204) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 1098986069003108374) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 137451705696443) (lf 9372026973210245202010) (lf 137451705696443) (lf 137451705696443)) (node (lf 122060287959238) (lf 882780299258789896) (lf 122060287959238) (lf 122060287959238)) (node (lf 68727731871803) (lf 1062977062656868378) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 107760797122582) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 882783596853805070) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 111061815083046) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 9150404802561591132190) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979623499) (lf 1318994) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638012073) (lf 9076707889463073259534) (lf 15638012073) (lf 15638012073)) (node (lf 3440943) (lf 15972810834) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 1099009158747635794) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 9371873831031705026614) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965201) (lf 639585919380340744) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 882795691481792538) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1482909) (lf 900815587817930787) (lf 1482909) (lf 1482909)) (node (lf 12685107381) (lf 1157516372826439688) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 8559928838321111941132) (lf 14564384969) (lf 14564384969)) (node (lf 68727732019261) (lf 11006263332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 6715398554930970476572) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1318938) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 778321) (lf 7231871352502177021966) (lf 778321) (lf 778321)) (node (lf 3326223) (lf 9076680881059448520742) (lf 3326223) (lf 3326223))) (node (node (lf 59926672416805) (lf 7896125284738862252062) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 17248993398) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 3355656214) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408193) (lf 909834881834975282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033385995) (lf 3539313) (lf 5033385995) (lf 5033385995)) (node (lf 93694038668630720082395158) (lf 9298140900131284402234) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1522266157846519874) (lf 90169080578056) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923154006) (lf 13288128538) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 1135039055815114787) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 17248124940) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 9395650572) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634747966) (lf 1098968476816916516) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773096719422698307588) (lf 9297996768450533867548) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 1157532867380150308) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 134149948997646) (lf 1777873) (lf 1777873)) (node (lf 3522841) (lf 15570108466) (lf 3522841) (lf 3522841))) (node (node (lf 61026184060967) (lf 8855220874082240544808) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 1157555959272161348) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484301) (lf 1044925280483049494) (lf 16980484301) (lf 16980484301)) (node (lf 3293511) (lf 130849266352178) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 9298239987019668127816) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 909834881834975258) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 32437673615371) (lf 6862891440528599253016) (lf 32437673615371) (lf 32437673615371)) (node (lf 499769) (lf 882794047180668942) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 8781695091172493295628) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 9224281854147646013476) (lf 1056889) (lf 1056889))) (node (node (lf 11678318759) (lf 6862963501421172195358) (lf 11678318759) (lf 11678318759)) (node (lf 110514274869385) (lf 1318962) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007205) (lf 8781532962685419290638) (lf 2007205) (lf 2007205)) (node (lf 3309861) (lf 13288226886) (lf 3309861) (lf 3309861))) (node (node (lf 8781505959783715618958) (lf 9371927866530652176424) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 1157562556476244038) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 15972810774) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457359) (lf 8707773037675025088580) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1161964990027087876) (lf 3473761) (lf 9224444001326417690692) (lf 1161964990027087876)) (node (lf 32439284441139) (lf 9298140893534214635566) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 1126030759531855982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1098989367538040854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82208726765350394861289480) (lf 981870486714081308) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16778772667) (lf 9372063014101892137072) (lf 16778772667) (lf 16778772667)) (node (lf 135254830145734) (lf 8560181037701221892104) (lf 135254830145734) (lf 135254830145734)) (node (lf 13946297033705294348346) (lf 1099009158747635738) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 127554154201110) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 6125057700878335901710) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 7527109338470707314718) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979607051) (lf 15570575464) (lf 58829979607051) (lf 58829979607051)) (node (lf 136904835670185) (lf 1098956382189273102) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195187) (lf 129757942218856) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058213) (lf 9372062982216054931510) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 738665108095549448) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 1062939679260966938) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295670937) (lf 981886979388497978) (lf 14295670937) (lf 14295670937)) (node (lf 12685058205) (lf 141296371646472) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 1044912086343401484) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 11006525476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 141303619682330) (lf 116561924391109) (lf 116561924391109)) (node (lf 729121) (lf 8707610878401625505806) (lf 729121) (lf 729121)) (node (lf 3457297) (lf 9076707902657212792870) (lf 3457297) (lf 3457297))) (node (node (lf 11068532865974057410572) (lf 8043708244528061857822) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388872717) (lf 111061479538738) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 129749620047894) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 1071964470836232242) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465954168998) (lf 9298276008120105762874) (lf 104465954168998) (lf 104465954168998)) (node (lf 51132995625029) (lf 8560027915313891016712) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672215) (lf 15838576666) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330428900450345598984) (lf 6862891436130552741904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325103) (lf 1044923633632083980) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 9395912716) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889967) (lf 8560172045895129923620) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11611218085) (lf 9371864809538799108124) (lf 11611218085) (lf 11611218085)) (node (lf 40136939708425) (lf 1062939682818326564) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 891790796242960398) (lf 1712289) (lf 1712289)) (node (lf 3293467) (lf 16509747250) (lf 3293467) (lf 3293467))) (node (node (lf 11142328850567662002214) (lf 9371765736944066543656) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8707854109071898132620) (lf 1157562556342026308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1107975676205760534) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 1099008059235991602) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 9371900864724097204300) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 127552476479496) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955257345633878072) (lf 1071964470836232218) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404224882845128286218) (lf 8043492068447412797464) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 96718788214909369626001440) (lf 909805195020738574) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 9529638926) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 1098968476817178660) (lf 2105593) (lf 2105593))) (node (node (lf 26940786663461) (lf 6862972508620426952734) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 13154656324) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 7453376396575170412558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 134153707094086) (lf 3227943) (lf 3227943))) (node (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465358) (lf 135250735710290) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 107756703334422) (lf 140203773255855) (lf 140203773255855)) (node (lf 3227987) (lf 9224281871739832057924) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 2483134469) (lf 3162467) (lf 9003056051943247773766) (lf 2483134469)) (node (lf 1482805) (lf 9372062977818008420398) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 1126035157578367094) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464106941382832) (lf 1071984262045827094) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 79724190736521) (lf 981871586225709086) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 141303082745889) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 1098953083654389768) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 7305658340891777351716) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431767) (lf 9297870667660967264284) (lf 52231030431767) (lf 52231030431767)) (node (lf 680003) (lf 130852689133590) (lf 680003) (lf 680003)) (node (lf 14967038159) (lf 7453223274187839537166) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 1098969576328544294) (lf 3211529) (lf 3211529))) (node (node (lf 101716168319113) (lf 8043618172535514284062) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291233317385788735498) (lf 15838748780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 8781695092272004923406) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 130857722298476) (lf 3326259) (lf 3326259)))) (node (node (node (lf 109961364504713) (lf 3309935) (lf 109961364504713) (lf 109961364504713)) (node (lf 31339772796951) (lf 9371846811632964010042) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 1044909887320145928) (lf 14027432081) (lf 14027432081)) (node (lf 16980549813) (lf 1125990074983677978) (lf 16980549813) (lf 16980549813))) (node (node (lf 47830836387863) (lf 1080976068271767587) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 1071945231127920648) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278171) (lf 6125057699778824273932) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345000124) (lf 134151425392676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 7379535384781250838556) (lf 1319057) (lf 1319057)) (node (lf 12027664488512367419458) (lf 11007172644) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827033) (lf 9529868302) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 8781695105466144456742) (lf 3277079) (lf 3277079))) (node (node (lf 130304812884109) (lf 8855401012569777553438) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 130852689133618) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314407980) (lf 137447140966422) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227973) (lf 1098987168514752562) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682399910) (lf 9371864833728054919240) (lf 135252682399910) (lf 135252682399910)) (node (lf 64327672045637) (lf 9224110701968642834440) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654621749462) (lf 16778215450) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 12416393353) (lf 8043492064049366286352) (lf 12416393353) (lf 12416393353)) (node (lf 17114325175) (lf 1157559254048997388) (lf 17114325175) (lf 17114325175)) (node (lf 137453853442267) (lf 134149814779916) (lf 137453853442267) (lf 137453853442267)) (node (lf 140204310388959) (lf 9076680879959936892964) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1368103) (lf 8855419025868775440412) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1157562554194542628) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941737) (lf 1062927584633176078) (lf 1941737) (lf 1941737)) (node (lf 3440925) (lf 13154009156) (lf 3440925) (lf 3440925))) (node (node (lf 97318524477583) (lf 7527172394363048755240) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 1157552660871446598) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 1098969576328445974) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260747) (lf 891820483862380612) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9961593105864873598986) (lf 3473789) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1531963) (lf 9372081008709192351820) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 135249057988616) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 1044943972181000218) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025421) (lf 9371864807339775852568) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 1098966829294845966) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1044913185855029262) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 9003056033251550101540) (lf 3195139) (lf 3195139))) (node (node (lf 57727649128487) (lf 8043591150937750011934) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 13288874054) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098120) (lf 8781541969884674048014) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424553) (lf 127556905664586) (lf 3424553) (lf 3424553))) (node (node (lf 7583703081) (lf 9298140892434703007788) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 1157555961688080488) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654017433774) (lf 129749620244502) (lf 139654017433774) (lf 139654017433774)) (node (lf 3391829) (lf 1098986069003223108) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13745036271621) (lf 3309923) (lf 1062977062656868434) (lf 13745036271621)) (node (lf 64325524299827) (lf 9372026952319524274228) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965261) (lf 6051171642093026263048) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 1099009158747635734) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 927836086473162787) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 725156514947497992) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 9003074032256896827400) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 8781397866791225835556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122056529404046) (lf 8855193845887406506012) (lf 122056529404046) (lf 122056529404046)) (node (lf 46734412128261) (lf 141303619682326) (lf 46734412128261) (lf 46734412128261)) (node (lf 14966972575) (lf 9002749776382260445198) (lf 14966972575) (lf 14966972575)) (node (lf 3162383) (lf 8560172046994641551398) (lf 3162383) (lf 3162383))) (node (node (lf 8560118005452542083208) (lf 9371783745845017919518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14631420107) (lf 16375513121) (lf 14631420107) (lf 14631420107)) (node (lf 1941613) (lf 9076861011850404134926) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 134156391448686) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 8043735281518988918842) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 738665108095582216) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 1098969576328445978) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047977422454807) (lf 1135023662652096547) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 1125988426656464904) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 91268860657676) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243729007) (lf 909817289648783396) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1351717) (lf 7896044218846057807900) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 90170758414372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 9530130446) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 13153894450) (lf 3408153) (lf 3408153))) (node (node (lf 1062952877965025420) (lf 9371927861033094037534) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793849541) (lf 1157533969039278148) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 882795691481792534) (lf 16175177901) (lf 16175177901)) (node (lf 3162439) (lf 1098989367538040882) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112160656195725) (lf 3473785) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639541) (lf 9150539933640156676168) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 9002758780282980319240) (lf 16443449557) (lf 16443449557)) (node (lf 139654554370230) (lf 127550328553498) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 50029859676187) (lf 8043681215233716191248) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 10805690382) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1071933684510507020) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 909817290185850916) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1324087979945549858) (lf 9372026939125384740892) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 99135754527527676485861384) (lf 1157552658723962918) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007277) (lf 7305793436785970806798) (lf 2007277) (lf 2007277)) (node (lf 3490079) (lf 134153572876356) (lf 3490079) (lf 3490079))) (node (node (lf 131403384938639) (lf 9298059825442386935848) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330891) (lf 1157555959406379078) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826438094895) (lf 13556596758) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457357) (lf 9076689904751377694788) (lf 3457357) (lf 3457357)))) (node (node (node (lf 113260302041231) (lf 3383707) (lf 113260302041231) (lf 113260302041231)) (node (lf 67624193450011) (lf 9372026969911710318676) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 1062924286098292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979499) (lf 1044946171204288538) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10478164998020239958028) (lf 6420178592157042720796) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548449) (lf 1318934) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 1107963581577740302) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 9003083054849314373668) (lf 3260675) (lf 3260675))) (node (node (lf 57727112224777) (lf 7822239229252087496734) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 13557309514) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712081641) (lf 8560199055398266290190) (lf 16712081641) (lf 16712081641)) (node (lf 3391789) (lf 135253487173706) (lf 3391789) (lf 3391789))) (node (node (lf 11879702673) (lf 9297996778346138517550) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 1157562558757945448) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 107757643005974) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359063) (lf 8781695121958818873412) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 9224434994127162933316) (lf 286725)) (node (lf 11879653521) (lf 9371846805035894243374) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491847) (lf 1157562559026380908) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279994892218925104) (lf 1107993268392067094) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 9298276025712291807322) (lf 137451705696443) (lf 137451705696443)) (node (lf 135254830153943) (lf 8781532959386884407304) (lf 135254830153943) (lf 135254830153943)) (node (lf 69827243630651) (lf 1071984262045827098) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 141300398063638) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 891790796242763790) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 11140743206) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824421) (lf 9297978755151535980574) (lf 97318121824421) (lf 97318121824421)) (node (lf 50032947060747) (lf 1056850) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803273) (lf 1044913185855520782) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 16375513170) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926082057) (lf 3309929) (lf 9003074085033454960744) (lf 40134926082057)) (node (lf 11363716799950966136882) (lf 9371900852629469298742) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 101553901283135817486237712) (lf 8559928836122088685576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1675405039931916340) (lf 909817289648668698) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1745053) (lf 1080962874132037667) (lf 1745053) (lf 1745053)) (node (lf 12685107357) (lf 88519813251080) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 738667307118805004) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 107763145932836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270367) (lf 6862972507520915324956) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 2105370) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 7453232281387094294542) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 9224254833649393369126) (lf 3375377) (lf 3375377))) (node (node (lf 59927477723173) (lf 8043699237328807100446) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 16778535034) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 107756703137814) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440961) (lf 107757643006002) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 9371927876426256826426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 13556596762) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 31337759301641) (lf 1144046255204073507) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341871) (lf 882794047046451212) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 107761535320076) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 7305793448880598712356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773132748219717271556) (lf 9371783744745506291740) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535120453701) (lf 891802896977936420) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 135249460641806) (lf 2105561) (lf 2105561)) (node (lf 3195163) (lf 15838576690) (lf 3195163) (lf 3195163))) (node (node (lf 61026184060943) (lf 9150368779262130241576) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 1107993271278157892) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 1062939679260966934) (lf 16980484269) (lf 16980484269)) (node (lf 3342663) (lf 1062977062656868402) (lf 3342663) (lf 3342663)))) (node (node (node (lf 25840603766799) (lf 3244411) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 9372026963314640552008) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 108860778528776) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 107757643005978) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50029859659787) (lf 8043483061248158040088) (lf 50029859659787) (lf 50029859659787)) (node (lf 499761) (lf 882783600947789838) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 9003056020057410568204) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 1044925280483426340) (lf 1056881) (lf 1056881))) (node (node (lf 12215189671) (lf 7895981169550786134046) (lf 12215189671) (lf 12215189671)) (node (lf 128107668906183) (lf 1056818) (lf 128107668906183) (lf 128107668906183)) (node (lf 1613989) (lf 9002893891570336563214) (lf 1613989) (lf 1613989)) (node (lf 3326245) (lf 127556637229126) (lf 3326245) (lf 3326245))) (node (node (lf 3288719405) (lf 9150666016837537234984) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330831) (lf 111061479604298) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 16375513110) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244369) (lf 8781560013969997512772) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 9224480030123436720196) (lf 872488965)) (node (lf 1378131176279400482) (lf 9150666020136072118318) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8191291231262545068174) (lf 1157562559160598638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014928) (lf 129749620506646) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82209907429036952849072140) (lf 837756396606275614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 9372081028500401651824) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1044909887320637448) (lf 1777753) (lf 1777753)) (node (lf 13946306040904549089338) (lf 91270471270436) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 52228882915343) (lf 52228882915343)) (node (lf 565315) (lf 141302814277654) (lf 565315) (lf 565315)) (node (lf 14967070927) (lf 90169483231246) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 134151559610406) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289447) (lf 7600896314765679738910) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233317385855918146) (lf 15570313320) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621220008) (lf 1107963581578231822) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227955) (lf 130857453863016) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443154597) (lf 9372080996614564446262) (lf 16443154597) (lf 16443154597)) (node (lf 14027448465) (lf 747672307484508168) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 1071946878649925658) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670941) (lf 963880277192015907) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 1157552656710696968) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 1098955282677153804) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672121417788) (lf 127554355527716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 135250735710234) (lf 1630279) (lf 1630279)) (node (lf 1056849) (lf 8781397854696597929998) (lf 1056849) (lf 1056849)) (node (lf 3490065) (lf 1062940778772971558) (lf 3490065) (lf 3490065))) (node (node (lf 97318390243469) (lf 8043735266125826129950) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625468997) (lf 127554154201138) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 130849265893398) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 1098986069003108402) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287311014) (lf 9372062984415078187066) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045651) (lf 8707601867903835865096) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672183) (lf 15972810778) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10330573028833030774806) (lf 8043483056850111528976) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325087) (lf 1157554856002420748) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 127552744914956) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889919) (lf 8707745998485074772004) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12148088997) (lf 8043708243428550230044) (lf 12148088997) (lf 12148088997)) (node (lf 57729796874311) (lf 1071946882073083940) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 909805195020877838) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326235) (lf 16778215474) (lf 3326235) (lf 3326235))) (node (node (lf 11142328842871013425166) (lf 8043618178033072422952) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854109071898083468) (lf 108862456348742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574827) (lf 1125990074983677974) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162443) (lf 1099009158747635762) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9961448981879765196810) (lf 3391869) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16711622837) (lf 9298140910026889052236) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 129751499767816) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554793) (lf 1098986069003108378) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404368998033204142090) (lf 8855193843688383250456) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564861) (lf 909805198712061966) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 78068681195534) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 1125990074984054820) (lf 2105585) (lf 2105585))) (node (node (lf 31338833174565) (lf 8043564129339985739806) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 13154394180) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 891790797048430606) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 135253218738246) (lf 3260711) (lf 3260711))) (node (node (lf 3288702993) (lf 9371765739143089799212) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 141303753916498) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654084813006) (lf 111055640870934) (lf 139654084813006) (lf 139654084813006)) (node (lf 3277139) (lf 1044942872669470788) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 4630618117) (lf 3195235) (lf 8707908148962381332554) (lf 4630618117)) (node (lf 31339638579237) (lf 9371765743541136310324) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 6124949611188743929864) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 1099005860212703254) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 97316510998665) (lf 1080950779504255006) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 141303619682337) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (node (lf 138555311210682) (lf 7453232293481722200100) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 86441664369572614550798350) (lf 9371657643955939688476) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 134148203487254) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 738668409717555214) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449))) (node (node (lf 6789194545579406164104) (lf 8855274911780210950174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 17248911468) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255299691) (lf 9003056021156922195982) (lf 8255299691) (lf 8255299691)) (node (lf 3391797) (lf 134156257230956) (lf 3391797) (lf 3391797)))) (node (node (node (lf 109962438246537) (lf 3342703) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424767508503) (lf 8043699252721969889338) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948553) (lf 1062924286098063368) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 11140382746) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 1135019264605519907) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1098966828892192776) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 90169349013516) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513899808129212) (lf 135250937036836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 7527109337371195686940) (lf 303139) (lf 303139)) (node (lf 1468216364308684866) (lf 11006910500) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827025) (lf 107761669537806) (lf 1827025) (lf 1827025)) (node (lf 3293463) (lf 9003056034351061729318) (lf 3293463) (lf 3293463))) (node (node (lf 846773498580074636) (lf 8855419026968287068190) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 134149076582450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749316948012) (lf 747687700647411734) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3260741) (lf 1044946171204288562) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 8855365006862502707272) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230546) (lf 7231871349203642138632) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139654621749430) (lf 107756703334426) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14563877001) (lf 7379454313390888255504) (lf 14563877001) (lf 14563877001)) (node (lf 12819226783) (lf 1107974028415385612) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967399051466) (lf 135249326424076) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204310388927) (lf 9224254832549881741348) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 30239724216359) (lf 9150566931048665137180) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 11141390374) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007273) (lf 1071934784022134798) (lf 2007273) (lf 2007273)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693))) (node (node (lf 131403519221927) (lf 7822320299542938452008) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104534087) (lf 1062958374515998790) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574767) (lf 409622) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293515) (lf 8707755023276515573828) (lf 3293515) (lf 3293515)))) (node (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (node (lf 33539064487963) (lf 9150666037728258162766) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641372183) (lf 137448081276936) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302006923448) (lf 1062958370958917658) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069837) (lf 9372026936926361485336) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 1107974028549603342) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1062927584632946702) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 9224416962136467374116) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 6863008537417445982238) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 13288611910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098088) (lf 9002902898769591320590) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457321) (lf 129755928952906) (lf 3457321) (lf 3457321))) (node (node (lf 7583703057) (lf 9372026947921477763116) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 1099005863232700520) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 134148203626518) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 1107993268392181828) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 22541129293829) (lf 3342691) (lf 1071984262045827154) (lf 22541129293829)) (node (lf 64324987412517) (lf 8043618185729653817398) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 6124958618387998687240) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 747687700647411738) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286297) (lf 963864884028997667) (lf 1286297) (lf 1286297)) (node (lf 4094009373) (lf 1157502079175065608) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 9003083039456151584776) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084829) (lf 9002758795676143108132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 122058542678175) (lf 6862963500321660567580) (lf 122058542678175) (lf 122058542678175)) (node (lf 11953868503918762827842) (lf 141303753916438) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587295) (lf 9224110705267177717774) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 8707745999584586399782) (lf 3211535) (lf 3211535))) (node (node (lf 8560118009301034123400) (lf 7896107270340352737310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 16375881844) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 9076897040647423164430) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 135255903092846) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258007) (lf 8043744288718243676218) (lf 65424633258007) (lf 65424633258007)) (node (lf 12470404365078758056002) (lf 9127018504) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827109511223) (lf 1107976775717404698) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033067543) (lf 1080981565829988387) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 738678858970333196) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 7453232280287582666764) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663423) (lf 90165456814116) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 29140078370853) (lf 8043618171436002656284) (lf 29140078370853) (lf 29140078370853)) (node (lf 13826064583) (lf 90168610930724) (lf 13826064583) (lf 13826064583)) (node (lf 1810641) (lf 127552879132686) (lf 1810641) (lf 1810641)) (node (lf 3424537) (lf 13288128562) (lf 3424537) (lf 3424537))) (node (node (lf 1062952877763625100) (lf 9298239963929923944478) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 107762944720964) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 891802890870751254) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 1107996566926999602) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112161729937549) (lf 3506553) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825541145) (lf 9298113886230101524552) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 9076545756577952743432) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 129749620244506) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 9371864802941729341456) (lf 32437539397643) (lf 32437539397643)) (node (lf 516153) (lf 9530515470) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 7305793435686459179020) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 8560199067492894195748) (lf 2105473) (lf 2105473))) (node (node (lf 1324087980348203042) (lf 6715371534432717832222) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912455614661) (lf 1107976778603741222) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941701) (lf 882783597793673230) (lf 1941701) (lf 1941701)) (node (lf 3178789) (lf 135253084520516) (lf 3178789) (lf 3178789))) (node (node (lf 855780697969049742) (lf 9371846801737359360040) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 1098987171535028294) (lf 52232104534031) (lf 52232104534031)) (node (lf 13503584177088541573198) (lf 671766) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3490125) (lf 9224263857341322543172) (lf 3490125) (lf 3490125)))) (node (node (node (lf 113261375783055) (lf 3408255) (lf 113261375783055) (lf 113261375783055)) (node (lf 67623924949019) (lf 9372062998708729348180) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415303) (lf 1071931485487251464) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 1098989367538040858) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12684861581) (lf 6641539521041959993372) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 2105366) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 1125977980355657742) (lf 8523604059) (lf 8523604059)) (node (lf 3293443) (lf 11140481062) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999369) (lf 7896026205547059920926) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 13557047370) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 8707773007988211138574) (lf 16175145129) (lf 16175145129)) (node (lf 3506477) (lf 137452510462026) (lf 3506477) (lf 3506477))) (node (node (lf 16174686383) (lf 9371783754641110941742) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 1099008062255956076) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 1044942872669356054) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424599) (lf 9003056050843736145988) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 9003083072441500418116) (lf 548869)) (node (lf 16174686377) (lf 9150512897748741242926) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 1099009161767583854) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 1098987168514752534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 711654507528044572) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451705696443) (lf 9372063002007264231514) (lf 137451705696443) (lf 137451705696443)) (node (lf 135254427492550) (lf 9002893888271801679880) (lf 135254427492550) (lf 135254427492550)) (node (lf 69827243499579) (lf 1099005860212703258) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 141300532297750) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 1062927584632979470) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335525) (lf 9371765731446508404766) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829040082955) (lf 2105426) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803241) (lf 1062927584633438222) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506479) (lf 16509747282) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9003083092232709718120) (lf 9740205143287027277828)) (node (lf 11363716799950966136868) (lf 9371909859828724056118) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 8707502788712033533960) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 90165456699418) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1745077) (lf 1080963973643681827) (lf 1745077) (lf 1745077)) (node (lf 16980091067) (lf 1157532865501102088) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 9395421196) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366077) (lf 108862657576996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 8043564128240474112028) (lf 270365) (lf 270365)) (node (lf 13758963909) (lf 17247387674) (lf 13758963909) (lf 13758963909)) (node (lf 761937) (lf 747675608972312590) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 9002902911963730853926) (lf 3408145) (lf 3408145))) (node (node (lf 59926403915789) (lf 8855355976573503766558) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 17249026170) (lf 59929625469003) (lf 59929625469003)) (node (lf 59930564993069) (lf 111055640674326) (lf 59930564993069) (lf 59930564993069)) (node (lf 3473729) (lf 1044942872669356082) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740152582149) (lf 3277173) (lf 24740152582149) (lf 24740152582149)) (node (lf 135802102669479) (lf 9298239979323086733370) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369477) (lf 7305649318299359805448) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684412239320891446) (lf 671770) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 48929945346057) (lf 1144050653250650147) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341855) (lf 1157532865769537548) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961290) (lf 108861046964236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186097745982) (lf 7453367401470543560740) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10773132750418740527108) (lf 8043681221830785957916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 90170758676516) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 137448483930126) (lf 1777825) (lf 1777825)) (node (lf 3244315) (lf 15972810802) (lf 3244315) (lf 3244315))) (node (node (lf 61026049777679) (lf 7379508369780556333096) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1157560357318737988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1071946878649925654) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424585) (lf 1071984262045827122) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43432789811215) (lf 3277179) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 9298276015816687157320) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 111059801817096) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950812216) (lf 1044942872669356058) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 6862900447727854010392) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 1157532865903755278) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 78067070582798) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 1062939679261343780) (lf 2105599) (lf 2105599))) (node (node (lf 12215238823) (lf 8043555122140730982430) (lf 12215238823) (lf 12215238823)) (node (lf 119310502125705) (lf 2105394) (lf 119310502125705) (lf 119310502125705)) (node (lf 1099008067021340836) (lf 9076680867865308987406) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3162407) (lf 129755660517446) (lf 3162407) (lf 3162407))) (node (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465414) (lf 1044946175029739594) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 16509747222) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162451) (lf 9002920942854914785348) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 1044943972181098566) (lf 2483101701)) (node (lf 1378133375302656034) (lf 9372026949020989390894) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 8781650092566125297806) (lf 1157560360539963508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014896) (lf 134148203888662) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 82209907429036952849072136) (lf 900806791724818462) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 88520082333708) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 1062924286098554888) (lf 5973401685) (lf 5973401685)) (node (lf 139654890217690) (lf 747687701452734500) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 52231030431771) (lf 8855148809891132719132) (lf 52231030431771) (lf 52231030431771)) (node (lf 581699) (lf 129753177489430) (lf 581699) (lf 581699)) (node (lf 17114587355) (lf 7231862345302922264590) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 135251071254566) (lf 3383707) (lf 3383707))) (node (node (lf 101716168335497) (lf 7822257243650597011486) (lf 101716168335497) (lf 101716168335497)) (node (lf 99740291179273090748661770) (lf 17248878696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 1125977980356149262) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 134155988795496) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925860) (lf 8043681238323460374586) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 9126985736) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 1098968476816801818) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 116560313417880) (lf 1080973869248479267) (lf 116560313417880) (lf 116560313417880)) (node (lf 12684992669) (lf 1062938031873163272) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 9395453964) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 129753378816036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 1157516374705487908) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 9002758783581515202574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 1098969576328806438) (lf 3522833) (lf 3522833))) (node (node (lf 103915460010125) (lf 8855392005370522796062) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 129753177489458) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 134148203429910) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 1107993268392067122) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682408119) (lf 9372080998813587701818) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327135158341) (lf 8781388844198808289288) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 16375513114) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210760) (lf 6862900443329807499280) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 1157555955514064908) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051466) (lf 129751768203276) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578824415) (lf 8781532974780047196196) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12148121765) (lf 8043735265026314502172) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 1071946879925600292) (lf 57730333745223) (lf 57730333745223)) (node (lf 876579) (lf 78070828908558) (lf 876579) (lf 876579)) (node (lf 3375389) (lf 108864805060676) (lf 3375389) (lf 3375389))) (node (node (lf 11142328850567662002190) (lf 9297996775047603634216) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1695823) (lf 141300532396102) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 11140382742) (lf 62129856929871) (lf 62129856929871)) (node (lf 3195211) (lf 1108016358136594482) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9961593097067841052682) (lf 3416479) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622825) (lf 9372026965513663807564) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 130851011411976) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 1126007667169984538) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404369013426501148682) (lf 9371765728147973521432) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 88520216166414) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 882783596853772302) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 6862999530218191224862) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 17248583748) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 8560181040999756775438) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 137452242026566) (lf 3309863) (lf 3309863))) (node (node (lf 7583703085) (lf 8043618180232095678508) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 1062977066213671016) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654084812974) (lf 5503336470) (lf 139654084812974) (lf 139654084812974)) (node (lf 3293523) (lf 1062957271447388228) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 4630814725) (lf 3228003) (lf 9003056054142271029322) (lf 4630814725)) (node (lf 64325255864371) (lf 8043618184630142189620) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 76974940848136) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 1108013059601661974) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 900814488306286627) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074925) (lf 134151224172660) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 8781695088973470040072) (lf 8120901717) (lf 8120901717)) (node (lf 139654822838458) (lf 747687703600218148) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 86441664369572614550765582) (lf 6862945485923151052828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 134151224066070) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 8560027918612425900046) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 7453367402570055188518) (lf 3326217) (lf 3326217))) (node (node (lf 8560118009301034123428) (lf 9150422816960100646942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13826097355) (lf 15973228654) (lf 13826097355) (lf 13826097355)) (node (lf 7449960523) (lf 9076842997451894620174) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 135255768875116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109962438312073) (lf 3375473) (lf 109962438312073) (lf 109962438312073)) (node (lf 34638307680279) (lf 9298077849736501100602) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027399313) (lf 1071931485487022088) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 882796790993436698) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447049751) (lf 1080977167783411747) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 1157559253780561928) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 7305649320498383061004) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872510601273245884) (lf 137449960325156) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 319523) (lf 7600896313666168111132) (lf 319523) (lf 319523)) (node (lf 1468220762355195970) (lf 17248321572) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105567) (lf 108861181181966) (lf 2105567) (lf 2105567)) (node (lf 3326231) (lf 9003083055948826001446) (lf 3326231) (lf 3326231))) (node (node (lf 1062952877965025444) (lf 9150566932148176764958) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082885) (lf 135250735710258) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845393964) (lf 11006148630) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293509) (lf 1062960569982206002) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655833) (lf 9371873840927309676616) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 747672310437429256) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136356019486902) (lf 108856349179930) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 972878685320454280) (lf 9371765723749927010320) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 1157562552583929868) (lf 17114325167) (lf 17114325167)) (node (lf 137453719216330) (lf 137448349712396) (lf 137453719216330) (lf 137453719216330)) (node (lf 9445881521099733975230) (lf 7453376408669798318116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10846928735012546469922) (lf 9298140883638609985564) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57729259970569) (lf 17248337958) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908933) (lf 1098956382189010958) (lf 1908933) (lf 1908933)) (node (lf 3490077) (lf 129755526299716) (lf 3490077) (lf 3490077))) (node (node (lf 105015105872015) (lf 8855337967672552390696) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 1157554859894734918) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 13153894422) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342667) (lf 8781541999571487998020) (lf 3342667) (lf 3342667)))) (node (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624059232283) (lf 9372026966613175435342) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907479) (lf 74772294025224) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854496202495295672) (lf 1098987168514752538) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10478164998020239958042) (lf 6198817663272125448220) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548473) (lf 1125988427059118094) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1071934784021905422) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 8781713118765142343716) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 7379517371482252951582) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 17248600134) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551554600) (lf 9224263827654508593166) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506473) (lf 130855440597066) (lf 3506473) (lf 3506473))) (node (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 1157559260223012968) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 891820483057057814) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473749) (lf 1126007667170099268) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 40133852209157) (lf 3178857) (lf 1099005860212703314) (lf 40133852209157)) (node (lf 64325255864357) (lf 9371846809433940754486) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 78074452492296) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 11006148634) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1482905) (lf 1080958476085461027) (lf 1482905) (lf 1482905)) (node (lf 8389107757) (lf 88519813021704) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 6051171644292049518604) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 9076545771971115532324) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 999903581619609742) (lf 8043555121041219354652) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 11953832472922519257092) (lf 137449758998550) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 778333) (lf 91268994875406) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 8781532975879558823974) (lf 3244303) (lf 3244303))) (node (node (lf 8560118009301034107016) (lf 8043681222930297585694) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921925) (lf 16375619700) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722712141) (lf 90162369609750) (lf 62129722712141) (lf 62129722712141)) (node (lf 3350935) (lf 137454926381166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 65425170161703) (lf 8855419042361449857082) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522263958689046594) (lf 1062924286098096136) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440148023) (lf 409626) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777044239291973655) (lf 1117010363385823267) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228309023) (lf 1157515273583230988) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 9076545758776975998988) (lf 67626072694859) (lf 67626072694859)) (node (lf 69826975227999) (lf 1044925280483164196) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 29139809902597) (lf 8855274910680699322396) (lf 29139809902597) (lf 29139809902597)) (node (lf 14362935495) (lf 141298250432548) (lf 14362935495) (lf 14362935495)) (node (lf 2105565) (lf 129751902421006) (lf 2105565) (lf 2105565)) (node (lf 3473689) (lf 13556596786) (lf 3473689) (lf 3473689))) (node (node (lf 8707709976289488437388) (lf 9372026940224896368670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1157552660737228868) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 909817289648668694) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 127550328815666) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112161730035853) (lf 3539321) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639529) (lf 8855401035659521736776) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 9224119709167897591816) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393833) (lf 134148203626522) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029725442059) (lf 9372026932528314974224) (lf 50029725442059) (lf 50029725442059)) (node (lf 516145) (lf 17248141326) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 8781532961585907662860) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 8707773020082839044132) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 6862945487022662680606) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 1125991177113255974) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941669) (lf 8560172033800502018062) (lf 1941669) (lf 1941669)) (node (lf 3195173) (lf 137452107808836) (lf 3195173) (lf 3195173))) (node (node (lf 1071961176731410598) (lf 9371864816135868874792) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 1107994370789785670) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584177088541573166) (lf 15570108438) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3359055) (lf 909834882371895364) (lf 3359055) (lf 3359055)))) (node (node (node (lf 927837191354318991) (lf 3441023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11585104751533025091610) (lf 9372026971011221946454) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 1098953083654127624) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 127550328815642) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14832345229) (lf 6715326497336932417564) (lf 14832345229) (lf 14832345229)) (node (lf 1515697) (lf 17247387670) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 9529671694) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163))) (node (node (lf 89462576903014139050622984) (lf 8043600158137004769310) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 17248632906) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016073) (lf 8781559984283183562766) (lf 16712016073) (lf 16712016073)) (node (lf 3522861) (lf 15570108498) (lf 3522861) (lf 3522861))) (node (node (lf 11879686313) (lf 7600959373956556062766) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 1157559260491448428) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991999184944) (lf 1062957271447273494) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539287) (lf 9076843027138708570180) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286731) (lf 3440993) (lf 9076870048736472842308) (lf 286731)) (node (lf 16174686353) (lf 9150539919346505515054) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 1157559260625666158) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107217) (lf 1062960569982205974) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398537) (lf 837755297094647836) (lf 44533509398537) (lf 44533509398537)) (node (lf 16778756283) (lf 9298276037806919712880) (lf 16778756283) (lf 16778756283)) (node (lf 1108007568621101254) (lf 891787498513547272) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946306041455445885018) (lf 1099008059235991578) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 17247649814) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 1098956382188814350) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 129753513033766) (lf 3482023) (lf 3482023))) (node (node (lf 92919941079177) (lf 7379535385880762466334) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081278475) (lf 15570108449) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789159081) (lf 1071934784022396942) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162419) (lf 16778215506) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152083120300036) (lf 3178861) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416622757) (lf 9372026953419035902006) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 9002650693891923230728) (lf 14027448521) (lf 14027448521)) (node (lf 16980582645) (lf 1044925280483049498) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474329) (lf 1144014369366499382) (lf 14295474329) (lf 14295474329)) (node (lf 12685058221) (lf 1157533965012746248) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 882782497342144524) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 111061680865316) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 14295834821) (lf 141303082745882) (lf 14295834821) (lf 14295834821)) (node (lf 1056857) (lf 8560036925811680657422) (lf 1056857) (lf 1056857)) (node (lf 3440913) (lf 9002920926362240368678) (lf 3440913) (lf 3440913))) (node (node (lf 11068316686594672459788) (lf 9371864810638310735902) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928820162629) (lf 108862456250418) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 127550328356886) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506497) (lf 1062957271447273522) (lf 3506497) (lf 3506497)))) (node (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322663) (lf 9372026955618059157562) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610195) (lf 738665111182671880) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684415537855774774) (lf 15570108442) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 48932092846103) (lf 5829873768000938803216) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819325111) (lf 141296640081932) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 111060070252556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711701987074490430) (lf 882795692421578788) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1157552658589745188) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 882783596854001678) (lf 2105553) (lf 2105553)) (node (lf 3277083) (lf 16375513138) (lf 3277083) (lf 3277083))) (node (node (lf 61027123585039) (lf 8855247895680004816936) (lf 61027123585039) (lf 61027123585039)) (node (lf 8117504253868195217548) (lf 1126007669787672644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399170220) (lf 1098968476816801814) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3457353) (lf 1099005860212703282) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43433863553039) (lf 3309947) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 9372062992111659581512) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 9127477256) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445145505848) (lf 1062957271447273498) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738707979) (lf 7895918115857467949080) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056825) (lf 891801246435426318) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 738668406630432782) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 1071946878650302500) (lf 2105597) (lf 2105597))) (node (node (lf 1384489) (lf 8855211861385427648542) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 13153894433) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 9224254820455253835790) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 130855172161606) (lf 3211559) (lf 3211559))) (node (node (lf 7583703087) (lf 9372026945722454507560) (lf 7583703087) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 141303082745938) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 16778215446) (lf 132507191861423) (lf 132507191861423)) (node (lf 3195219) (lf 9076707919149887209540) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 8707908146763358076998) (lf 4630585349)) (node (lf 1378133375436873762) (lf 9298276001523035996206) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8781650092566125265038) (lf 1157562559563251828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107209818288) (lf 1062977062656868374) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 82209907429036952849055752) (lf 918821190502735902) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 88520216551438) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 1071931485487513608) (lf 8120901719) (lf 8120901719)) (node (lf 139654890217658) (lf 7231871364596804927524) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 34636696838159) (lf 9150296715071022415900) (lf 34636696838159) (lf 34636696838159)) (node (lf 614467) (lf 141303082745878) (lf 614467) (lf 614467)) (node (lf 14967070879) (lf 7305649321597894688782) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 882796790993535014) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402121) (lf 7896044219945569435678) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233316286277107722) (lf 15839010924) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 8707908115977032499214) (lf 8255283307) (lf 8255283307)) (node (lf 3309875) (lf 135255500439656) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92369178460297) (lf 3285391) (lf 92369178460297) (lf 92369178460297)) (node (lf 1499191) (lf 9298059835337991585850) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 882780298318888968) (lf 16174948557) (lf 16174948557)) (node (lf 16980549845) (lf 1107975676205760538) (lf 16980549845) (lf 16980549845))) (node (node (lf 30238650343447) (lf 1117002666804314147) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 1157554855733985288) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 1062926485121351692) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 130852890460196) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319065) (lf 9371765730346996776988) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419458) (lf 11006148641) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827037) (lf 9076545759876487626766) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 8707908129171172032550) (lf 3211543) (lf 3211543))) (node (node (lf 130303739076749) (lf 8043744273325080887326) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 141303082745906) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788193594314408012) (lf 135247849275414) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195205) (lf 1126007667169984562) (lf 3195205) (lf 3195205)))) (node (node (node (lf 81000834017446539126980612) (lf 3309943) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252279746726) (lf 8855355999663247949896) (lf 135252279746726) (lf 135252279746726)) (node (lf 64327403610181) (lf 9002749773083725561864) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 16509747226) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774792) (lf 7895918111459421437968) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 1098966829160628236) (lf 12819292319) (lf 12819292319)) (node (lf 122060556427466) (lf 130851279847436) (lf 122060556427466) (lf 122060556427466)) (node (lf 140204578824383) (lf 9002893903664964468772) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 98967590600869) (lf 8043744272225569259548) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259986953) (lf 1098968479837356068) (lf 57729259986953) (lf 57729259986953)) (node (lf 194620672196642) (lf 1044913185855258638) (lf 194620672196642) (lf 194620672196642)) (node (lf 3391773) (lf 111063828348996) (lf 3391773) (lf 3391773))) (node (node (lf 91277957943850287122137102) (lf 9371783751342576058408) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139655) (lf 1044943976006484038) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856929839) (lf 882796790993436694) (lf 62129856929839) (lf 62129856929839)) (node (lf 3244363) (lf 7453376426261984362564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9961593105863934074890) (lf 3441021) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16711622809) (lf 9372062994310682837068) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 134149546344456) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360920) (lf 909835981346619418) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1062938032275816462) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 78070828679182) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 8781695104366632828964) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 7896017198347805163550) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 13288128545) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 8707754993589701623822) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 13556662346) (lf 3326247) (lf 3326247))) (node (node (lf 3288670225) (lf 9371864818334892130348) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 1157554862176436328) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957436039342) (lf 127550328553494) (lf 131957436039342) (lf 131957436039342)) (node (lf 3342675) (lf 1071964470836346948) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1122313) (lf 3260771) (lf 9003074068540780544074) (lf 1122313)) (node (lf 33538661834789) (lf 9371864822732938641460) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 639585915353808904) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 1099008059235991574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 918828887084204067) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 137449759055994) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 9003056017858387312648) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 8560036937906308562980) (lf 2072701) (lf 2072701))) (node (node (lf 104464343359630) (lf 8043537106642709839900) (lf 104464343359630) (lf 104464343359630)) (node (lf 46734143692805) (lf 134149076582422) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587343) (lf 8707601871202370748430) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 882796791933206566) (lf 3244301) (lf 3244301))) (node (node (lf 8560081976655523119240) (lf 9297996769550045495326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14631403723) (lf 17248927854) (lf 14631403723) (lf 14631403723)) (node (lf 8255266891) (lf 9003074035555431710734) (lf 8255266891) (lf 8255266891)) (node (lf 3522869) (lf 137454792163436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 30239992635415) (lf 8043708259921224646714) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 1098953083653898248) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1062940778772611098) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236410391) (lf 1135020364117164067) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341791) (lf 1107974028146950152) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 8560027917512914272268) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 882795691481907236) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 1468220762757849154) (lf 90163309215777) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1826977) (lf 111060204470286) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 9076897053841562697766) (lf 3375385) (lf 3375385))) (node (node (lf 1062946280693858444) (lf 9298140884738121613342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082829) (lf 141304022384690) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 90163309215766) (lf 16980517101) (lf 16980517101)) (node (lf 3342661) (lf 1071967769371164722) (lf 3342661) (lf 3342661)))) (node (node (node (lf 94568470151309) (lf 3449251) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825639449) (lf 8855392028460266979400) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 8781397851398063046664) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371592886) (lf 5503336474) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673631771) (lf 8043618164838932889616) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 9529729038) (lf 17114325151) (lf 17114325151)) (node (lf 137453853434058) (lf 76971317280780) (lf 137453853434058) (lf 137453853434058)) (node (lf 9445881521099197104318) (lf 8707755005684329529380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1324083581899038754) (lf 9371927859933582409756) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 99135754527527676485877768) (lf 882796797234806822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908901) (lf 1107963581577969678) (lf 1908901) (lf 1908901)) (node (lf 3359007) (lf 130855037943876) (lf 3359007) (lf 3359007))) (node (node (lf 131404458746023) (lf 9150485872852442087464) (lf 131404458746023) (lf 131404458746023)) (node (lf 43435743043599) (lf 1071965573770756166) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438324271) (lf 13288128534) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391821) (lf 9002902928456405270596) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95668115996815) (lf 3359103) (lf 95668115996815) (lf 95668115996815)) (node (lf 34638576115739) (lf 9372062995410194464846) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426780905495) (lf 1044909887320375304) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 111056177938458) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 6346391615862070296604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 141298250317846) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 1098956382188781582) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 9003074047650059616292) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128485) (lf 7527091324072197799966) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 13556596769) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361843598065704) (lf 909805195557945358) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375405) (lf 134153975529546) (lf 3375405) (lf 3375405))) (node (node (lf 11879702697) (lf 8043618181331607306286) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 1126027460996972648) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913457) (lf 909834881834975254) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539285) (lf 8707908145663846449220) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 22541666230281) (lf 3211625) (lf 1099008059235991634) (lf 22541666230281)) (node (lf 64325524299813) (lf 9371864823832450269238) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 7231763262812585050120) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768852) (lf 90163309215770) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1745049) (lf 1135001672419213347) (lf 1745049) (lf 1745049)) (node (lf 8389107741) (lf 1157515273314795528) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 78074720927756) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019293) (lf 9224119724561060380708) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 999903581619609742) (lf 9297933718055750565916) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 11953868501719538221060) (lf 90170758299674) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 778329) (lf 747675606824828942) (lf 778329) (lf 778329)) (node (lf 3293455) (lf 9002893904764476096550) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 7822338308443889827870) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 17248977012) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712109) (lf 213014) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375425) (lf 135256305746036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033287691) (lf 3506545) (lf 5033287691) (lf 5033287691)) (node (lf 65424633159703) (lf 9150566947541339553850) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157712302146) (lf 6125057697579801018376) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69826975031351) (lf 13153894426) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033116695) (lf 1135024762163740707) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 10805673996) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 9224119711366920847372) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634747998) (lf 1062939679261081636) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773132750418941878306) (lf 9150422815860589019164) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14362984647) (lf 882795697723179044) (lf 14362984647) (lf 14362984647)) (node (lf 1810593) (lf 130851414065166) (lf 1810593) (lf 1810593)) (node (lf 3490073) (lf 671794) (lf 3490073) (lf 3490073))) (node (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1157554859760517188) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 90165456699414) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260743) (lf 129749620506674) (lf 3260743) (lf 3260743)))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 9371909869724328706120) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269854716100) (lf 9127215112) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440393817) (lf 891820483057057818) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50031738724379) (lf 5829873772398985314328) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056831) (lf 882783596853862414) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 8560181039900245147660) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 9002920925262728740900) (lf 1056893) (lf 1056893))) (node (node (lf 100067236446375) (lf 8043537107742221467678) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595147973) (lf 409633) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007237) (lf 8707745986390446866446) (lf 2007237) (lf 2007237)) (node (lf 3260709) (lf 111063962566726) (lf 3260709) (lf 3260709))) (node (node (lf 1071961176731410574) (lf 9298140890235679752232) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104501263) (lf 1157560357452955718) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503521126143666798638) (lf 15838576662) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3440975) (lf 8560199085085080240196) (lf 3440975) (lf 3440975)))) (node (node (node (lf 113261375897743) (lf 3473791) (lf 113261375897743) (lf 113261375897743)) (node (lf 12752224443) (lf 9298239996915272777818) (lf 12752224443) (lf 12752224443)) (node (lf 1108007568621101254) (lf 7305793433487435923464) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002875) (lf 134148203888666) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 107756703195158) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 78068681228302) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 108862791794726) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678582280) (lf 8855256897381701435422) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829174317131) (lf 671777) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016041) (lf 9002920913168100835342) (lf 16712016041) (lf 16712016041)) (node (lf 3359023) (lf 15838576722) (lf 3359023) (lf 3359023))) (node (node (lf 11879686289) (lf 8855337970971087274030) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 1157560360003092588) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 1071964470836232214) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359067) (lf 8781713136357328388164) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p31666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c51586db03e243dc016802b11da2354093849d0842123c50f84e50b4e2abc021808f0e4a1c9c394872b0e061c1438387090fae1cec404883f07660ec4066852d0bfe0c4c1ec8a21204e289432b847517fd2abe37286eb144e1b9c51585a721d60c1417d8acb009606e44f5448f8dca1bac51386e914520dac2b589c90056235401688ed21ee07c487585470a7a123c37286eb144e10843748a29093a049c02185fd811e104e39387050e76033a088c6e70dca28ac36d8535060e0bcc274829f0a5a0ba4088811b13090dae87586e50dd6289c3738a2b0a8e14f41b585a90b4e27ac50f88a70bfa440c1e5804300a6015446a892f025207cc274829f08261c94381874f01f1229e37286e91452150c180825f21ee035606a88ec8bfb1b943748a2914461b9c51586170bfa2aac2a98ab48bfb1b943748a29144612543738a2b0c2e1b6c33488550e0a1c9c3758a2706d6169c50f85a913d643ac2a3853d03e2104c247c3250795104e021805311aa04a4877436ba1d61b943748a290dd6289c3738a2b0db62abc5f7836706d607c420988390e0a215487b848f1446185c24a8668891f1b943748a2921d62abc87b8bef06ce0dac3758a2703e2104c41c87050ee22efc5ea8341114e110c2fe848f093a23b401689c90302005419a831f220b40fc3dc50f784ba097c4e4802d11d917f68758aaf17de0d9c1b586e50dd6289c0f8841310721c1442a873b15221ba451486e714561b6c33486670c32441450980cd21ed104e87586e50dd6289c36d85470a7a14d430185fd0832104c21085c9143e288446a83cb0122103a0f8c1f103e6272401588d4a20b18dc87586e50a8614d45f7836717aa121c23b8a24a20743ac37286eb144e1b9c5158323143e169c557836b17dd43be210808ea1d71b943748a290dce28ac87785510ab243ac5fa510183e6108430150ff85321ab287ec29f09d219a435690fb90a643e6436886aa1ef02a447650f58a8e0c1c1828053013143ce22990bd10a543c63b087b590021ed2863c5ff00c2431a877c5590dca1bac51386e9145215a450e856b1392159c2cc86e714561b6c2a385430a7a0c0417d855b0aba117c1bc822d1446005c0168a130c2e125427088ed0532096454986ad10ea033c3a0c70b0e8143b630c8b9ea1d7185c30c8a2321d3029450950e7944214144c250e589d203e2871c31d0f5b153c3d690e190be204207fc53d060e0bec07f50df861e00fc1c650dd88821fae00487eb105e1be2387c85f0e1d056e11b815aa1b7161433a419383fa051c0c9491fa1b60a4c147891ea1b7246c14e8940a1b343143d14371885a0dc2861d0c301f1435e1798535023942fe29690bf08a92b1629686c310ee200a278c12d09e22b1286ac79304490dc61918370958b142c2a546138dd610cc3094ac395862b1418450d3864613cc1e350d18dd6184a867c7a105d143362fa85dea17742ec17450cb828e067208cc12b02314326385880ea18f17240ef50c58e0a2152861c52d0e9e21b440241a785d2069c860c7a10ef321b43bc50bf900a42f643687f090171c24405852c8fb720343ed50bb8f3e21de43c8876a1730e4c267472f90c21cba775ceeb097e3b8285bc86d0f252d0607687e90e8b212c3a24b3f96822cfc18450b5892a1152859c45d04592af62c4867495772af455d8308a16307f41538147036542be09780d50a860c22856c0f9044a1d44855c8570f2942a60a382a704590f162ae85630789045e0958116a14f13d435a50a596ca2d8418446cf8d9e17b25aacb5316aa0c2216ac2d50d92077a163c2c704fd035609780d4859704ac1658116a1471f3c3f450a1800203b434487491002219a84fc0710ed24276425871c800b0014199509b8d921962363c6dd0d8d426636f84e905d203e43d0909790da1d3a84ac6e30c02424e174883b107a1e92848c6df0dc616c2847c84b10c51fe643c87f88fbb21e43ee508d8fda189437e8846904f217c413508b8dde209c2d750898ece055a843c8130a9d42163b58731905e1cc2841c1c515b91f0640087c08deb1bd4004507fa09a1d123b7c0090df71bf437d47018e021dba379c6f3061a1eec19b5063862241fa3a1c10301da01c43a1871b90c21c6a0adc13520c6056a840c6eb0dca17aa83fc337088241f63dd88610fcd1f3e42587cea0f70c8483cc7ad0dde1bb63768008a0ef16342a747638e021d8a83acb9f089a2db2835c6e70dca41aa21fc311087d41ce81f87e4a077002481d8144981b04d4606507190021fb240bc8170a9d41be2a7843f102f205c836c82f0fd51d9e2a7876710c2204a835c2fb05e641a613f868ea0cf0c44220820f20cb1fb4400878e981b07140ad4bc5981a11345e250518a9e414410750638ece1bcc3c4820ea0c340c43c4505f902e153a82ec78720b7217c3ad5059a0ae41442a750578436083282ac30f0b22411a819d0330f9d414e2a7820d20a3205c3c6c82f0f19413e1c780090f9e413642586f4a097024403d5049a08a0e423e9c8010fa5411e1c790458dee1f3a821c53d0a6a133a820c7cb207f217c3d6503d85f60bcc13f503b8eb6217c3765039902640de43087ba8def1bdc81ac8150a9d40ce4258814a06321843b3502f826a2d52816c13502b540ae09b820a88770c4421d5029860a0c040ae8194a04f151c2a1833906dd) (ReplayFast.packedGroup 6 0xcbc087d0390a9d03560a686e90dca29bc3758a6d014e27742b586e714e2285c30c85610aae2fd2053c0d50dca1ba453786e714e2029c30c8617142e29a40a380ab00b9029e06a804302721ba43728a6f0dce29c405388db021e252402e84e9053e051c50b8259024a42b2087c0d5005a1b943738a710dd629b402881ec814f00b437286e714e21bac53680a7028e27bc2d4822b17f9029e37586e514da10840f9812901aa010c09c86e914de1b9c53886db142e0a6412c810f11e208943c987950e061c1439287a10ea2022c17480a721ca2522053c0610dd21b9c3728307014e435c31a89a702122ca2087c6e90dca29bc24e82590dce29c414c86eb14da10840f9812901aa010c09c86db0a6a0c1c17982250f261c0c39287390f42022c06582e900c2043c08f89a681ab00b418282fb0372035437286eb14da00b43738a7103db27bc2d4856117f9035637286e914de1bac53681ed0ad229442b589dd0f8e236c01686e714e2186430b8a1714d2051c4f780d5091d1f1e2a38307060a00ac04c41ed8aae07b21ecc24b0472014a0f6c2fb005a0c1437286eb14da1b9c5388bef0b5206e44f741af9022153a088c54f20660e32016c1af005a1b9c37585c7029a04420d7c6e70dca1ba45378a71142e156487641118dce1bac08885c6805b1bac37286e914de29b402181ed002e0f642a881af142e09642ac8bf5152615a42b58a5113ba00ac01688db11e207cc210849d0bf906be2ac81ae891f02ac4a441af8dce1bac2e381af083b0c0417d822c87b31ba43728a6f0dce29c430c8617142e29a405580a9129223c409284e9053e03e424e825f019e0dae3a7886d0e7107b637486e514de1b9c538836b0c3207b450b436b8dce1bac2e381af0dd21b945378a6d060a0c042a8819d13ba15ac2ac8bf483e31c1c41d41ed8dce1b943748a6f14e2185c0528a6882230c1417d81b281ef0c1417d81b481ab03bc0cf85a9008e017c5654073954e2a941a38aaa80ab20f43e340538dca1bac5138073143a10743748a290ad21b9c51580f713d616a436d81ed0c0620ec38388090f4a20e4382873b00aa43ac5fe86191426014c476825f024e035424c80ab0196044449740f78dca1ba451490eb0dce28ac18282fb01ee1864509814d036903de37286e91452014c476825f00aa1bac5138073143a15a424c841d21d61b9c51586db0a8e14f45fe86690b4e216450f87070f8e07c41ac80f706260f2a0f8c6e500a623b40398a1d002e008487a88d480a7035437286eb144e1ba45148073143a15a424c90eb0dce28ac36d830505f60dac0f880a9014e284c497829904b219a40298853037a1c0c09c90d483e3035437286e914521b9c0f88a2a86d7015406a86e50dd6289c3748a2921d61b9c51589eb0b522ff40f8c61906d501562a9805481ef010c37286eb144e1ba45148073143a15a424c841d0db6097c33488550e0a014c0938727125e014446a81f3011d014e02186e50dd6289c3748a2900e628742b484990dce28ac36d90fd01ee169c46a8053143d015630a80d50dca1bac51386e9145201cc50e8569093243ac3738a2b0a8e14f45f785a90b4e27ac50f81f10796010c029805511aa24bc07b825f04b223b41b5c0a9142507c622e80d58dca1bac51386e9145201cc50e85690dce28ac511861701aa15542af8bf481ab1b9c3728a2b0dd228a451186170dd6289c0398a1d0ad243ac2a3853d0602035450f83cb008607c42a98bfd0b5227ac029805511aa24bc1b5825d04b227248548a1283e314f42a390eb0dca1b9c51586eb144e01cc50e80d5143e0f2c02186e9145215a45f785a913d6014c02a88d5125e0dac12f825911da027450940d58b4e0c545df4073a1d61b943748a290dd6289c3738a2b0a8e150c0f8801701aa287c2d380731446185c5fe855f0aa60de2039c54703e2005c2a18073091e0dda039c8a7062643ac37286eb144e1b9c51580d5143e169c548841909ca07c400b86e914521b6c182830105e60d7c5f7856b1392066c0b28a2100860ecc1ec87d70e061c9440288370a5a01cc46a81f3218e022a039c6e50a8e0c1c182809700ea01cc8734a218dca035450f81f1002e151c183830501322abc46a48a783e2005c2a1854706f2123e2b386e50dd6289c3738a2b01aa287c2d386e91452123c45340d583e2005c2a385430a7a035432bc32306f2154c22f40d58dca1bac5138657139207c400b86e71456150c1808a210b5227ac87a88d5003e0352510c6e70dca28ac3748a291446185c3758a270cae27242b590eb17de154c5fe465783e2005c2a385430cae159c19283788caf195c875858117dd229e37286e914521b9c51586db07b202940518a13125e096487e465783e2005c87586e50dd228a43758a270dce28ac2a385430a7a16a445389eb21ea235419283cb06f2010c02a8567125e0dac51183d901ee123e30c90e887b31b943748a29093a027c47640f78dce1b94515829f09d21bac513842103e604a43748a290db60c1c07b436b8dce1b94515829f09d21bac513842103e604a43748a290db60c1c30b849501ef19a442988550e061c143a78727100e03dc045852d0216018486b898483e31b943748a290dd6289c2a38543060a0c041b585670ad627240f883790ac606720f8c6e50dd6289c3748a2906d615ac4e4856721d6)) (q (ReplayFast.packedGroup 6 0x117c50c8563065d029614f84e90d5243ec332402d8dca1bac1798535009a0c1c08d89bd01ae291c08386e715160a7c27486e915121b6c2a182fb050619dc0168a79014a027c50c88f30c32096424e80b10d5229f443584830e0618dc4298664805b1b9c37286eb15160a7c274812500a61ba454486db0a8e0c1c1828617092a1aa4435886f10e61c0c38287090e7220143f987550a5a11544d383a9005a0e4c53a84150822237453180990f8e00a400b89e711e6097406740ab853e13a436d853d0a6a18544fa404d8dce1b943758a8b09d202ac381804d0db61ba4544886b044616643d08a19053e1ab430a841c844702ac381874f04462e4c37286eb00a60bec182804d037a27cc0d28b34809b1bac37286e715161ba4544829f01561c0c43584e90db601342cc86ad0c2e29e43d0829c809b123c05587030fe21b9c37286eb151613a402986e91512151c29e804d07960c4c1918a790c2e42d2026c6e50dd61b9c54580ab0e0607b43a784e9024a014c18282fb134e01340dc89f2891f02ac381886b0fe21b9c37286eb15160a7c27480530dd22a2436d85470a7a298c24c848f14f2185c35685990ac60f2c0f6831508a91bbe1e4870b03d9123e09c80ab0e061e4c37386e50dd62a2c14f86e91512089414ec0a51431089630c82590449088e37286eb0dce2a2c14f820b89d207a609280f881571b9437581250dd22a2439c80ab11e6127412f80ca81571b9437580ab013a2862055c6e50dd21bac5448739015623cc37386e50dd62a2c3748a890c32084458c809f0c6902ae12c8125093a032a029c6e70dca1bac54586e91512010c50988f3024e127412f805314a2014c37386e50dd62a2c3748a890156286430c848f1631014e37386e50dd62a2c3748a890156286430c8a29137a284c479825f093a010c36d830105e602bc029824d0c6e199442987030e9e082c0f489588417049c27489a683d31b9437486eb1512284c479825f093a1b6c3738a8b0156286430c8a29137a02bc029830105e6093431b866510a61c0c435879305320bec111848f01462ca453c84e10d5219dc13d8a2681570c0417d80ab0aae154c11640ab86020bec05581e90ac608b20f4c55f0155069e41e8772815702ac0d38a230a8e150c1bc801702c607a430a820a8457049c46a420b8dca1ba43758a89142623cc24e81270db60c041798a6913dd07a637286eb0156279c51181510dd22a2450988f304be1274093830105f608b409c80cf0e7a053438389f30ee607a40be41a7942600d439640ab8dca1bac180820b215227cc17d822d027228a44de8a1311e61b9c54580a514f2138405581a71449082e0b382110dca1bac51489bd0dd22a2450988f3093a049c36d830506020bcc30a822b0abe082c0578053049a18dc4f780170aa60672105c6e50dd21bac544825f093a049c46186db01962bf457b8b030e7e0054384814310b61d6c33286ef0c6e1e1c10586e50dd21bac54485430a6a2c6c2418838834f1b9c37286eb15160a7451489bd14461ba45448a1311e6097c09380430db6057450682c103c6069a534c63704991e8e17480cd0f461cee42b873a94a3256427489a706d6032a515c7a305d128a629a830705e6046a513c283148d288e37286eb142623cc57d86eb0dca14d4183830105e6046c5114a25815e014a511c9bd015e09240294a21a1820ba250fd0d905d117f609385fc943b1cec42b872681571b9437486eb1512284c479825f093a049c02186e715162c6406586170c321ce453c8a190e0602ac3a789a712b1285e37386e50dd62a2c3748a890c2e186453c80a914311e6643c87989427010c18386e70dca1bac54586e915121b6c29e853505e6027c04e809b023629e450c863512b226f4270861705322a4c4d38b290eaa03643848a8110e627d626886770d5127be12f8665019e216c4f5c80d0e7d27765b68b75068e2e324e4c6eb0dca07642f649a7853e03e23d0c61921fd01ce3d0807317720d3c5de48a78e12049c39f80ce90ab1bac37288550ad2229a42ac6eb0dca2154531492f860a0c0486548ed8dfa200a408c52d0eaf1cec42b88068e531c1c39446fd90f21d5a07bc6fd0ab203dc37386e910212356067836b01f11bf62ac80f70dce1ba431a822b125e08442af86e5177e2f9c5d7830b11da19443298461045e082c3c786fd0fda1104256868d11aa300a478c7891093218442448118c6a08ac40881ec81ef15642af81ed11e21c2c2b080f6929309ec828492f826604dc59e48f1977e2f9c5d781370616110c37486e70dca2c9c47686510ca61184117843d0fda1bf43c7820f04e209ec3478c028df31be400448ed961e2ebc18082f3049a2ffc11d805291b71ba437286528f4301cc1aa87a0902303dc385c6eb0dce1b943858811151523562608b26914f15bc4f348558ad6276a41dc4810ca120e631e8a7c902316ac4fa470b8dd61b9438547a186922f42396c6eb0dd2162c3728a8911e6279c531856f00462aaa385c5a70b5a27ca247c6e90dce028c0508634865f0c0417d90b281ab0c848788142814f1c2c396402d860a029c372802d0dce29c43758a6d05f606f406a41ed814e07b401680f683db00b437286e714e21bac53680d593de16a45c940a7805a1b943748a6f0dce29c43758a6d014e27742b580d513de16a42ab8bee823f) (ReplayFast.packedGroup 6 0x203c2964803901214b23f1c8070a591e9e402852c8f4b200c29644238fc6108a174c7a705d11bfe3d282e880131bfc00446f18de2002221ec3110879110618884408227048c089408d825202324f8c13720ad083609b820c82b304d40ac4155826a05520abc13502ad0cde1868336822b048c08a49a78b26269a111c129044527a6371910086e312941b8419384d2064a4f3c42d21a5278637390a6939f09a485440978262025a08dc12b0235184637586108c1f1bac307460d8dd61832305c6eb0c151ad637386b48ceb1ba433a46d98dca1b62339c6e90ce519c637486708cdf1ba4337411d8256047236bc6e50dad1b5637286d48d671b9c35946b18dce1ac21bac13106e9270e1a085708ee3215c3b849c18d2e1a4a3d4c2e90a5a43243d4479f8f3e0ba2431c2e90f561ea240ac407067d1fb6048805a8c7f153c8288819102a200442587ed10c618fc22049bd8b2e163c7b949a78b1a3e5a36dc03d0db5256602083a120a9255e41a877f90f21dfa4a4c3bd0379250e81b875c925f04dc833474d826e1ba43728653045e153c40c905110021c343a649138dce1b94347413f826e086c09f47218f3a1c8238fc8010e3d23ce23b833691db197432248658f7e2136417884c8ee720bc43247578dd21d5c3b989c30ad226fa46ec6990151083e09b820e8f7721843dd8333861a0cca46ac6eb03da174c52748c3861a0c2c5dc475b828a153c870875a81ab04cc06a486b8dd21b940168a850ad6278242ac53d0a6a134a429c6eb0dce00b453f867d147920e62c6905e8e071bac3728702905b212c416482ba0621eba409c81320ed1bde37b88628e9f13043a7481b826e41423f9c58d0e551d5e37586e90ead1bee00486fb0ed91f1e09b89488f2b153c00486fb10311e4e3c987c717bd1e4e3ca87928fe329dc50285d314e51f1e5e6847116091e562368477160d1c7637586e90dce1c723c9cbeb08de2c6a39fc6e90dca00b442a873f0ada299a3b9c56b0ada28023abca0b138215bc4ff4755861a0cdc341c0090f762184378467f8cfe1a0c054474f902e11023a6c7ed08810f665d0830505e60c0417d8b5507b2429239fc6e90dca21544f4472d90c220aa395c81b0a9d18fe31f868a8e3b2a1c4f2856f14c11c36342868101511c2e37381ed146a19ec51945d993da19f44f845d58bb217540164709826a4222383c06500ce25aa382c54f20720cca381c9fd14aa174c52946ef8cba2e7a36dc10300e20024826871c8c03049412d80ce8a8300840f580470bf9131e2ca85df071a1f4c4184375886e081c04b437386e615041ba4499885a13b42a544958dc61802247c6e704d618ac3384475853e1aaa229c4a10a22109c2a544138a5a23b408a40f98252012427380f88823049414d804701f10f26004907f01d10f1e12f849d0a5a1d5c06540a98dce1b9417d82f304fe293434780a8875304a412f849d082602321b5c1b3078e171a12ec25d03010cbe1de8058860f138c115429d907e0896406872a844707cc210808a81ff13a44d386ad10e603de406875480a7014c4ab894301ca244a029c0531332036452140f586460f2a054cb23174a09ec5b24099a126180a042c02d0dd21b94525856b139d014e06f80d7137100b637586e500a600b407f8958809b0d84018402d80a61b9c37286eb15161ba45448547060e0c1418082fb05e602a404c90af11ba23cc01681ed00922a6c00f89e701ee2b4430c8a192162171c3858aca805b1b9437486eb15120c1417982fb060202a485788f304be12742a3830700a6026446e802d0dce2a2c14f84e9009a185c53c836b21a6298c01080f4809b01342a38053005a14f41e485990dca1ba43758a89060a0bcc17d8301015242bc479825f093a0c1c04c88dd01de1b9c54586db156a43f45688021003e159c0238a6313ce27cc869892f015901362a38053005a14f41e485990dca1ba43758a89060a0bcc17d8301009a02a485788f304be1274183809911ba1b9c545829f09d2049436d85430a6a1854356886b0e06201442986650c6e120c53e847108ea2b1c55480850a5902a637386e50dd62a2c14f84e90dd22a2400b832f14f20dac05488f3093a0a7207ac125044502a61b5802d0dce1b943758a8b053e13a409280530dd22a2436d85470a7a0c1417d8a170152286407a87510eaa1c14384879510e6089435681390b3206f4377436b805a1bac372853d0a6a0c1c179836a865f00b437286eb0a7a14d418382f3065e0dae08d89bd01b2133c540432f8dca1ba43758a89092a1b9c5458617005a0a7c274812500a61b6c2a3853d01ea1d443aa87050e121fcc43984550d5a0c4c1e381ed01ee0eb4568429d824a097c111c0cf06d603d2055c2fb05e60a02016c37b0dd61b940168a810dca1bac1798535060e046c4de84fd01b21b9c545829f09d2049417d80f50e9a1c343ff84c70cee1a04513402d8dce1b943758a8b053e13a4092802d044623cc50b80f516521d5438488730155088e37285350dce14f4111868f09a1088e02686e50dd60bcc29a8307023626f405780b10dd22a2424e802d095a1b9c545829f09d204944618271044629e430b80f50ea22c9438290670fe6114a111c6e50dd60bcc29a804d060e046c4de86e715161ba454486db0a8614f424e825f016229f424184d10c6e19dc05286150c32))) (q (q (ReplayFast.packedGroup 6 0x21fa20ec55b083926fe0c3816091ab1c9c39fc73b019d1bbe45382e88bab175437586e90dca282c2e88a10883b1cfc2a1854706de1aec29a841d08121bba3abcbe117920d1c5fc473f8d762e5a1b5c6eb0dce151c29e830505f60daa381c3c1072910762a8841d0a86151c2ad836f0d762e5c377c9dd0dd61b9438185d513fe1744501441d8a6a151c35d840f079a156c2a1841d06de1cfc0b3855d0ab21d5c5ba8b8d060a0c0417d82f311aa26fc56180150ddd26fe00886ef16d92356182830105f60bcc55d8b3f00261bba3abc3c121611bbe1a386e90dca0c743d7903710120cc42bb84610ca21bbc5d0473f883a1aec1e688d5137e2e342a1854706de1bac3ab873f13ba174c4ea49bf8a86151c1b78bc117b22fc41a3833313a21ee41e0903f159a004c18e48d58a86151c1b7841d0a6a1aec20783cd137e0f0446a8acd17822f645f88013068e275e18e89c5a20a0cca46ac41d079a23545c649bf8dd61b9c18282fb0b8e15744df81b291ab150c2a3836f0eae277446a8b6d16ea0f041998ac10f72004c58d441d8a6a151c35d840f0dd61b9c2a1830505f60e6c2e3855d0ab606cc1b7841d216226fe4e28161166a00cc4df49c5812205844df8a9f165a05d45a349bf937e2aac0b78aa0937f05b40bc8b588d771bac37285ec883b150c2a3836f0dd61b9c1cd85c70b321ba4372830505f60dec200855d0ab206cc85886bb012201cc20e89bf13b6275c4ec89d5138a174c30c8c068d77010c2a1854706de018435d803300e542c61828301033a024401888d38136016235dc6eb0dce27544ec88d30832139411183b10fae1c92331c059013600ba092c1f308420a7c274812510e620fc35586ad0bfe180c33186bb05d142be2f486d8a15b04a440187e30e521cec04682e5019d42a60fd860ea14f0b4c08e4b258bea2c942d94ae595c22b942a550a38cba15ca527c1bf149d42661ea838ca12706fc2ef4b0b86820cf2584cb0b16120c22844c6a920ff43e48675079845e058a83bc23f02b1419e04b805aa0bb08ec1074bbf861e2efa367c1d70d9d415e32e8576a0a31134312504d885e4342820c2010c1d40e6426876aa06708bc0ac50278d4a13743d44def9bde0d1c6f44afd88e22bf2629c46d0669300e214833a94ef0d9c53b4bff831205825fed0bb0d892fd61aa8a5497df293442b4beb895a10fa5f3c4070676184c2f74bdf88c210f25eac43d17a30d04230833c8af715ec2f74bcd87420c825dfc6f5161e1f3c4f94bbd87e62b425dcc6950d1a0a9435a4baf89b20c82155c2ab0d692cf61338670855b0ab402c4251863a43c40a0424f84a20bb41274467868a119c19a4b2980b207d4156c2ad03692c9e0ba815893e70d044f94b25904e06ba58dd03f06392c6621e87e90fca1f3c81f838d144e0c6a587d07906392c1e0b38b048b631a5c2d84b058bea15d2523c4bf148d2c0e11d8a7c95fb08fc05f4afb871a410418e4af784be1ea2568c35b06752b2e1ea8336958f00343b74abd847e40b255ac7e7155f1cbc05f4aa9a0da1102553c75905d127be4f7884e954b1d643cd4a9b8fc2200a549c35f06792a46838843d0ede0c5c19a4a8b821e0cd2544c21b0289044618783a102212a1e2568440950300540068c5294fb086c8154a798d2e16ba53bc091006529d60c3814e94e719743114a7193de153a537d07d087929b63c7902a94d3098c1264a678d9a17aa531c1d30306058252ac3a1001e0c72529c42914a527ce4f9833a94a708148684a5182f200340a04a4f845e0592526c461079a0cfa525c4bf06760cf41e68461148f0e4485188569487059c0b04a3583b20582157c2af0d6928a60df8164944f0d041e6833a944b086c8158a23a0ba051250cc167142f06fc0b04a1380220502506d08710921912502c44d08792806405888093fb08ec47649f58f061bfa4f9c3cd071927be838843c902f205c42b487990ae21b6851838e90c310f4839832090bf0e34820831a8adb15b42d94857897e1102425c3d7066d21162ff884383e2200a41ec64708821adc2568694905f12b44e0482989da13423adc1330eb5207e09290c28a83107c2a044c7861e131a052c6df01490f1e09383c681ff049407f481d8dbe43f2406c6e113dd20060929098860f125c1834601892e180223ac6df08e91e8637087a08f931ba486d47ab8dd22af218dc30b06350c8618583208cd31b8433446678dc2199a361c6dd0d851b1636e86c48d7f1b7435f46c18dba1b02044c12901110c7e185831e863b0c2c18e46658dc21992353c6df0d4d0506099814086630c341984335861a0cd20a2c1330289050e0998142811f04a4047408b8252022a301c6e30c05033e09380ce8197049c06540c9824e0322066c12701991aa636f86a88d5b1b7c35646ab8dbe1aaa1c6c30f07190e3e187838e87170c3c1c54391861e0e422ffc6e30bfd1e5e3d587968efb1eac3be479d901a1f223acc80d0eb100263ce80088f231e743c8474b8f3a1d2a39ac79d0e691c563ce87148e9320043a4473390021cca389c8010e251f8641e87e08fb320f43ec4783907a1e0a3fdc8570ff51f1642b87c48faf21b43eb47ff90f21ffa40cc82f10891d1e41787468847212c211480f909620a238bc84b0e2d2026430881e8e232184388480790be210a402c85f1039153e40c854e8a5b) (ReplayFast.packedGroup 6 0x41b4142838a85e70e44142c3cd03660cfa0f6c237205502a61a0833280e7290406b8954805b02a45be802d00e62e4c05485470a7a14d417d82f320d62c8c5d284d3050a010426181ed078a2cd4099905483db1b9c0f68a6b0cfa1c2a016c073172602a437586e70a7a14d418282fb05e60e840168b6d0ac6157c0da8b9f20d62e9434c84d3050a2c8c2618a7f0b5617622ebc4bf087d175602083908a87005418e441da18a1f8a180d05f02af1e3481540a98baa2e140ab80730dce1b942a1853d060a0bec17981b50ac615842ab814908be02a48348300815314f429a867709a202a2180c5470a86302c5e48c0f17f2175c226836f0eae2312054c5d5060a0bec0398399079a1b94373868d0a7a06d42b185430ac2117c2ab8b8502ae1bac2a38b9717262e7c83a8b8d174a175c2f686990b1e2dd41b789dd083a0c0445c80a88bab2e1418880730dd61b9c37285430a6a1c142eb85eb16ea0f345c985d508fe1e4c19b90370e3a12b43468ba50b1e421c45f889b0b5222ea38ec7050bae2dd437286eb0bd60f342ea879320c62e12382c157172d1ba682d81448d770c7c8788aaa8bab1ba437285430a6a20ea054c0a906221ba437386e514ca296c08f856b178a17544ec43018ace1bac37385470a86158c1b78a6114f61c720abcb8502ae163435d831106021aec33b85c90e090c0637286e90ca21184182830105f60bcc3a690a4805b00b42d380a89393059c85149998e3e01c23a1c03d0e85244e4c789730166239246ec67b13311c160398b93172e1c1446e802d0aa617d45c648dd974a1c1446e8b9e90ab0ef41ca47f1805e160401847bb836a015a386c6a50f51102e1eb87bb21bd047e31c811e881308ec50643d98c6e1b0a1b5c187006906ce230844082af01cc5c940ab828e06d2039c07303661b9c37287f0810b0054190407582de055a039c0730e1a0f6403a815d010a0d0419e85350dd21b942a18653090501d605581b310aa15444e68b8c80e7154404283d90a6a0c14179855d0ab601cc1b580752102077c048811b00f101d62a88085068206cc1ec85470a6a0c14180840b00ea10240ca8032881306cc2a38535081227242054085810a2842128c01504a1236e836843e918b1bac3748a5913a615ac52b45d582ba194a042c5d5207a244c2b383d9118a236c5d280850aba40a24e6c0851749231681e8913036621522eac1b30dce1b9429e85350baa133c34648c393fe0832435c701104917562ea8ba490a70c3c823408590a60212386c3d90dd61b9418282f303ba076c20385ea810b0214386886a90a71bac37486e710a61c3433d8a45149215ac4e648538dce214c461856b13be19f44e548c38dd21b9c541867d147d17565d085d51411190e09b90348bab06cc5be8597061e0f6437586e50c861ae45cb85eb079a17540ec8add007e230c09b8b64918706cc5be8597061e40d43e78391097a2e122eac3cd060a0bcc0ed902f080e153c2ea8b748c8719740d98b7d061e0f6437586e90dca0c1417988c520be153c843884d0f8220243218577045e059c46185eb079a058c0ed840706662dd2461c30505e6058c0ee436b836615741b54705953e2e5a33fc39b06390a064e885fe8367281c2a8855b13ba06cc84087048367281c17d82f320d60a040d985430a8e156c2a8836f0dce1b94461867f146219e451748c3879a281c8358a0f176e2f8419987b920b640fc461839b07820c740098ad49187282450786eb0dce171c0cf855d16a20054544470583661aec2c98b968d7741ac5d2441d8dd61b9418282f303ba076c20085ea83671574507855b140e154437586e70366171c1cd83c10d76230c59a89dd083906ce2ad8a071186154418282fb03661c0c1e68b7513ba1c1253dc18700e5190632e8640941f156c5b64a078ab62db42ae8a0907b2175c18282f303be0fec381833b067e0e541cc86bb068211841cd84ad063a1ecc836892f17091aee182830105f60bcc00a80131575175e37586e507f217aa2eac7c10665107609990e287b3282435d8b9707b21b9c37282fb083a164c5d08ba511b60b1c347441d87b2156c59f8b6d061604cc37486e50a9e41c45d08651170a118450243d98ab62db435d8b970c2a15442ad86e90dca150c29e83d9171a197422f8b85089a29ec2eb8a0687b30c2c59f813307b210740d7905f100a21345078a110cba17541fd8aa102ca058411781670c86174c8514a118aa22e32507c551171a18dc37486e50cba17545088a9f0dce1ba45078b3f002a0c2c30a83d90ab61bac37285430a7a1a341c9845f0b8e281c0cf861d0eb52cfe2ae8b34965b00f43b74a85a0e21ed4226892f14072f4418f492f889a10ea1ecc6e50dce0f643f8d0430d190f665d286bb07b22e5a266d0f90f4d0f6633b830105e6133454f8a8507b1133617982fb06020c148528b7d0cee0a0437486e70dca14f429a88db0ca213345c2822f08c212f4429892f0fe2280c504c559173d1fc62e98a088bab175437586e90dca1fc2566c65d0c852b0e09a9034941319f45044ac1846e206a555c01502812a86182830105f60bcc8418b54953f2e9435c8ba0950b09340b24a0b8b96153a501c6e90dca02a454286190c2e40ac4ffd065087d276e37d815893ab40c4819441d8aa210723e6c38d0f771eec3e64705966a04cc38249d183e2)) (q (ReplayFast.packedGroup 6 0x5840b385c900c2000c18983731142057c3d7831d02f6072c2ba8a591045072e09a841903ce17fc4ab81ca82f70e6c09b8a9f114607645ff8f4117ea3cf4200839482bf04dc79d8a9f114600940ec8bff1e820d3c0b08167000640dc3888a56804b04dc79d8b6316be2a7c0998d3113ae15842ae85570ac63d1c7a18f411e720d1c0af824718be0dcc44a82650f5e1ecc81b880910320ccc1ef83d1004a15dc2b8817b0b52187c310844f08a20a5411087970a59009609b865b0cba00947a44265912a04dc62f8003063a2fd41d685ab1e7a330445683751589009609b8d31000640dc3888333066a118432886d30da2374c08e888d00ca02c4012424791462a7c52489bf14ea089c53181d7045308a4144415f826e2a7c2ab8f411e76158c79c83470aba3d0c2b08f471146275c001854d033e05240af8cc1075a0c7444f87af0f620f34424880f0b6a16cc34c85f31e9617ac35b86c902c63d241178acc82bf2a7c0a485630aae228c4eb81371e7606b40d5826506e6229485281d702be374c12388aa914b04dc54f85571e82158c79c8347029215847a388a3114a058a455c137153e155c7a085631e720d1c2b08f471e9211dc32e88ab115e128c33748a5914604dc1228267114a3d22132ca9f035606b40a481370aae3d042b08f470ac6228c4eb8f3b149226fc0b181d7051209941228267005e0dac7a48dd3012a11dc32e836f094222f2562c1370006016c1cd83bd063a3ce2521c46f0879275e4eb81371a623cec7a283e1153e15742ab85631e863d0479c8347113e0e6c1d08f3d072a0e5c215850b081d275e09b8d311e763d141f088a3153e15344eb8c5f030e00cc1a083330f7a20b40b081bf1576177a4ebc1371e76275c5218a9f026e2662521c1bf026e34c47a283e1000e0ccc3de909d148601c255dca9f026e15742ab8f430bea3d02521c1371ba6040c71e49d7826e34c479d8f4507c2275c09b8f41069e0ccc3dc88051e8a228c45a8f4314862c12550c4290c15275e54f8bff114526661a785571e8120c64cc8830918309940b1422794ea0984382414f844e053a452c65d115d228e09b81351df5227e00189d6913b0d1c18e4899889a291244bc32d0881223e2f588218be21c660fd90d08e2b0cec19f802d8a1200b22a3c4cd0d5110ce00380030a9a2bea216c4330c210a2e0ec816484a72a7c09b839b075a33040d6805a8297151c14582f7153e04dc00181350a9a15842ae85570ac63bec5af8b631e8e3d0c7a08f3902ca058c0df8167029605240c38c5f06aa10b40ec8f450c1a17d458288a5113a228c411882104a61c4c3da882d004e0c7418f85dd082a07ac1d5844f0a060afc3d4442d826e3d0479c8c5f06aa3d0c1e682f705d6001c0018d3103be10b479e871519820e541cc839b076e12b418e80970f5e1ec402b87110e8a03bc0138e3d00ca03aa38ac003075a020c18e8715004d10b609b8d311e823ce462f83551e860f3400183d707422fd479d87af06760cfc38886130942009c2f5837900ca144c21690a7111d151e09b8a9f0ac63ce42ab8f41116a3d0c09a8efb05ee05940b181bf02ce061c0a48c5f06aa227c2a38cc11e8a0764698871914aa020479e805700b60ac41db889721a20ccc44c83f91e7522de3dc88051609227e09b8a9f026a3bec0c38c5f02ce06fc2a38f4503b234c40418718912f04dc09a8efb153e06247a0818718be059c00380030a9a1ee43de870f207e20143e780270aea2c142f98f45113e225c18e838d02ca3ce479e81d9077a34c40418cc0916b157454f48b3884a103244cc899116a16a445b4897913e22c444b85a91165227e46085ab0b4e227a460c89d0b5a230254fc133026e3a82541c6530cb229fe25186749293145c36b47158e2a1eda38cc007000601bc013870f0e310eee1dd894894f70d2418e4a6b8a2e42ba532c347063d00b6250802c94c3099c2ac867494ab153452a83a10f621f3c86f4a5b87720d741844a5980061f043898a578666009c1e6808100f51dde3bf877694a71cec3c04547826e15340b381891e8243342a38b04949b04c40978187005d292609b8b60948b0c84518d073087d28be237906294231ee481f8542941f10a42f381fb0c2128361a3857506661f044114a098866182a503c515023127fe05f83370e6a1f0a4fdc6c90ca127e62f685f114a605824efc30f209118f68189037066a18f40ac46bb802a1aea4edc135046e276a4eec26713b3154433a49d38c9a2cf2294c5230a4e14a433e82b921111eae13687aa93a31de40d4425984b2186433249cd87760e52435c1750aee21ac0ac4965a1a225862a986b4895312a433a494781a60da401841ff80ba01640ff80968a970efc1ca44998e361cbc0388a4d017d00b6016849888a700b422944f1805a13c2184c02d0a950a260168308850f0a1c175828891ef11b419848c588e222fe081823b12f522ee25683cd073122e61cd889b879a0e5241dc073136d18fe09b863e8f2703644a0475793f227ec33d89f68e9b189421f9071108d1c763c8820c8e17005418f90f102851c160c381628dd712fc09b88528dcf141c1628ac48dcb0b143624547905a208217dc2fb064114f68438809160914d64a389a301ae28ca269c8f712ca037c4b04391812200c2182c3830f290bee09987ac850b0c3c81a87cf20be) (ReplayFast.packedGroup 6 0x4ac36380d711a2106420a89b30bc626a2363c5c9026204b44658419082a25442f1894a8d3f14fc17c86770d6604ac096867912aa1a7c5c7467981ae13a44db45d9825604b409788e901ae238a20ec6e104be127420e8666891b1724098812b024204b4097899111ae290449d88ef147e1b7c274825f093a199c42c885b03e2106451e85e3146e141420a880a823f14fc17c86770d6604c4095812d0a920c0c09780530dba2a2c53d899111ae290449d88ef0a0e13a4552811f03d607cc0f781e50bb228f44e58757208243442c285870bce28fc5168a37093a008420f80652159047e096893b0a7e0be433b86b3148213a414f812b1322141c162812f11de04c446b86dd02421524181848d05d2218c441885d0d8e18dc55d8a3d21a2159c08f8a3f0b0628b420f849b0f51047e096893b0a7e0be433b86b3148213a433c812b1322141c09788ef0262235c45486dd1492048431c849d1476202c334841f082a1a64516811f146e0ce45e94abb8242218c420812f11de04c446b854505fe108420c87a90ace12743398a3e891b04ac4c88507058a04bc477813111ae1b742a282ff0242096c12a825f04ae272c50d8a3f142a2a9c51e8421157619cc13586370c9a28e43638a3b091a280255dc5670b121254516883f0936202a553c549060616148684aa58a7e0be433b86b3025604b40298a8b14f624ec520829f1322141c162813111ae1b742a483030b92183c51e85d303e610843ab812f11de04c446b812b1322048418182f103ba077c0308a91143605744e5801f04b62a7e04687290dfd2a460578255154e0452545c12b025a1a1433e883a94f704ac096867b0f271e4c4cb418983120c2252cc31b0f5e1ecc81b906d066622ec21f4a57895a0e623ddc30305f204b409887ba844f0cec19f834108c2089a52ace3f1ea210dc7ae4a478a12120250ec127024611bc05c4a058e8a03aa4ebc30d068e2a2a28ac515023509ae135862d0ce9266601e800892af0104523492f867a109c19f48db8b461892460c103016d22f621b84c1168122d61cb842507311abe357869291630d8419e48af801e29ea456c44d14e522ae18e837f066522962c681ae85f70c2c17d48a381a200ba450d035105a433244fc31120dd044e15b827d154a044a263c53f0a6e131c26746f38666236c3df46d18de61f9a306c1a51425153619b907d0875131e263854d079a2e04256906308de2be2263cb710a9a0e4c0af84c70da11536306854c91331b242f54895826204bc018454d8a9a2b62446c58d16491ec622681e7125d1b463688abe8f2f08b4056471380022262368c03915b1187e2a4853f0aaa15441e5460d826204ac03c45b5826204ac1fd80788b6704c4095812d00b20e4c03c454d807a2c82263c131025a016224fc0cb09131cec5154485853e1aa2227c443015909a66408c8b068e321a0c2c269030910de260844083770d9c19d41b7836e0bdc0dd4435806a00bc2508435061110ce1f08347066510b62ca9098883307cc210849487a3097c24e80cd143a02321bac4890a621212144c06305820452132c26303ee05740cd425384be1992123c7c1152106b618b843c823b146c08e4189894a127c19e414b8cb2194c23d8674804b06ac0d68288800f04dc54f88a3004a052c0b08163059a001c2ae85631e863ce40c4839b075a0e846608f3d072a0fe40ef81f503f2016a0c4c137153e158c79c85611e8e0094001824706820cf40c48321089a3cfa123c137153e158c79c85571e8215747a188a3004a052c0b081bf0006153418e87af0e5a062419f83cd0866433479e83f91e8906263d9906d026e2a7c2b18f390ac23d1c2308a051e7d001e09b8025048e0fec79e83cd1146052c0b081891e7228d47a281bf153e001c2ae8abb1e860e842634247826e00940c48f39153e000c19d833f068211842b08f471e7e1134113c43d03cf41cc18f41898ac62a7a0c1c0a100b9057e1fd8394829704dc0a58f45153e228c0c38c5f03123d040b380030aba158c0a48f431e720d5458288230e261ed4013831d17ea02041d68f3d158a33020a5c137153e228c0c38c5f03123d040af8025029617bc1e683f9080e22d479e8d311e86158c79c835514a9052e45181d70295057e4518025153e057c0c181890aba07563098c0321a1074619d833f09420de20afc8a3004a2a7c0b081fb02be179c19d81d10aba184a0e8c557153d057e451802502c22a7c2ab81fb141e10b419d402591462a7c012815f030e155c0e88a35048e10b430884370065074645a8137153e228c0af80251e86079c0ea81d1137d075654f88a302be061c012822703aa05820f3c137153e228c0af85571e82061c0128f3b000615340f385610ac60e6c0b08f471e7206fc0ec83471e8a0c742fa87af206e202439683350ae21774230865b0cba1adc3288f48844f2a7c451815f030e009409b90a5044e06e404888c1005d079e09b8a9f1146057c2ab8f41030e00942b181611e7207647a285f51162094c1d680911981061613081628297228c0c2815d0295057e09b8c5f03ce057c7a288a3153e15742ab856315760dcc456860d0306091e0fd816083cf04dc79d8999153d06164518a9f026e060c0c290a482bf04dc54f815f0397158c79c417b8a36046a0afc13718be3cec54f88a3004a07645ff8f41069e)))) (q (q (q (ReplayFast.packedGroup 6 0x35c32580530262234421082910a8a0bfc090848f0ce62cf433c89b70d22159c30a8c110d5221c443981f110161af420c464b8a8a0bfc32586730aa62cf206dc0b301ae04ac043812d01b60ad415982b912d625f4029815d0a061fec125c2ff05e2092a3fdc6c91745140e18182f103b9113e2a483030bca183a06dc0b301ae195c098812b11a2021c090812d05f2152429f830301b607940f9896b1366183c36085c90bce17944ce89a900a61a5420f85030d661b1433c8a0081b702cc06b8657026204ac46882910bb2021c2a2812110c628ac43a873b0d422674227897101b626d43d586150c5619e43bfc6a9136d036e05980d70256113c4b885d9026223440908657052228ac39d82e90d42267436089b301ee218c3fb88751122036c52482f90a7e1dfc35a86150c6626ac27187f8889f048405980d70cae0a44515873b0bb2113c06747f9819e03e422a8019161d1dfe059829101ae021c095812d05f20c0c33c89b708ea1aa430c85a912e202ac26946c18a920c0c2c390d08d430084067465782561b8c37089b3154e26d2227c12b0166035c17c85490a7e0c0c22786e30dbe26cc4b289b6889f02cc09580d70bb204c44688021133a005c10882910a8a048409685490a7e0ba407b80f90a6a065432b89aa832b04b4097844e816704b417c853f025e02cc4aa86b5032a18ac31480ac8a03007c0f786ee832b14fc17c812d0166255435a812b12160adc2ec85490606254c23c90d112a21a840ca828f051a09cc48e89290a02245c2b58baa8a030be418180aa832b04b409888cb084207cc24e825f0dc21854095890b0a6e048417888630f3e0ba442e877f044a19a412985690ad618dc4a289170db214040ca806300ca2494535894a832b1724095812d1216048454881cd125a06544924501825a04c4465812b121615142a485050a02042c4a5894f011a0ce4351c01706ed065617f830302ba15840ca46a1825a02cc4aa853f05f21a7634a86b28ccf2e545c485f5171d11e629f82f912c102ce095812d12160adc2ec82930166254c12f849d138211e225dc107019511e636f812d0262232c095890b010e14dc090854906060bc460084790daa014c28384bb0ace43444a881f30bea2ff225dc12b025a242c28386df0262232c09084bb12a207cc21088630f5221743518668897704ac096890b0a0e1b7c09888cb02421524181860f0b921b1443e888111064314431866903ca1a8c492880b0bce10544a544798dbe04b409888cb010e04ac09085490c6e11e42b3866710a2217443b886303d607940f9891d124a254482085e50b921b0402944798c6e021c60086df025a04c446581210a920c0c8688bf712a207cc2b585a910c6245c48e885d0cca096430a89cf125102ce14986df0d2e04ac096890b056e04c446585d9010e151417f81210a920c0c059869100a6300423c90d10ce619d45fb89510c6e18542fa81f30d8221ec44190f910c61aa412b84e1125212ce316894c88f3021c09681311196090c55c8021003e25142c48916848704c409788950b1200ba08fc037003e2ae2059c6970a6e0bc405986930da902ce095812d12161764325892d015e2be2043c537025a0bc433b811f0daa090c3258649010e11e42ec80b301ae253c49680b515f102ce095897d135e02cc57c4479825604bc29f82f90cee1acc0988121025a1524181899111ae290449d88ef1476286c36f84e9053e02d4248850104aa0af45868699162a19ac8688a3d03e610843d440878cee14dc17886d50c6e1b5c29f82f90d6604ac090812f0966130425d827505be1e4c36f808701b21234489898f09221f8c3fd8478810f1b7c0958131024204b447f88c9125624e40578255057a124423c8b0d0ffa1fe435087410f3e1e9404380cc84eb04ac096869c8487047c29f82f90cee1acc095812d048609d434ec0e501be1a0448842758cee14dc17886d50c6e1b5c098812d10b209d434e848d01b223242108415127a178c49a469d85be127412f853f05f219dc35987930dbe12ec2598131024204b42a48303083a202c2b3885b21a2199434e87a90d3e036446481f312791a7e098812b119a07cc4c942758a7e0be433b86b30f260b7c29b82f10dae172436a86370d3e09d242cc12b025a265406c893e8f2704ac09687928d3f04c4096848d01b20b0446489230842179449e448d826204ac4668421082a264c2f1898a85bf04ac096812f11c20364472427585ba0b6c16f84bb096604ac090812d0a920c0c24e841d1016159c42d883f21a2199434c85ff1326036449e42438cee14dc178811f0dae172436a86370a7e0be43598131025604842a48303025e090c868875704ea264446b8a4111de28fc51e86df053e097c24e81f3084212343a08863020a032a13ac1310256048413a82790bb2035c4da89b711a21a7c4d9475782620484096812f127625544a988cb11c6254413a82790d3f1b7c12f849d03e61084431848d90ba210433286990bfd090e33b853705e2047c36a86370dae14fc17c86b3025604b42b3848d04f609d413c869f04861b1e4a980d71369090e2ec86370262048409686e104be1274333885110b221743cc81f110c61b1c20e875701ae141428081071196252c4a7824303ca17a432789208eaf1724098812b11a210640f289b30bca25aa363c5c90262) (ReplayFast.packedGroup 6 0x16a4269812b025a23fc14f80b30086082a059c2f90606155c0de40ab825604c4466812d11fe222c52482f90a7e12144cb86b50c5218ac4c6896d04ae0a5c35087f880fb01f429f82f90d3a036c098812d00e6036446480ab127a10840f9812b00fa014c36e80b309fa0b7c04381210f261a4426e8c01181217d45fb811f10b2097c24e87a910161a9442d8668823f04c409688c904862ae4010801f1262162448a40db826204b403980d9119202ac49e842103e604ac03e80530dba02cc27e82df010e151417f812105f214fc2e486c510fe22040f884950ace1a54359879309ba202c24e88590cea185443d90f91102048409684dd0d52202c14c8497124e18b449b40ab825604b403e80530dba02cc098807301b2232427e82df010e1524181812f0c1e43442e4856708f21b143c9869110fa220444184dd180243140558859154e160c08f8914815704c409688c90242097c24e866910161a9420a8863126a07942f3892280fb02cc098812d00e6036446484fd010e151417f812b0242152418180ab127a183c868844f0bc611e4491893500fa06043c981e500c610545778af50dbe1b242a98af30ce22bc442c865f0cc21c32055c0b3025a01cc06c82df010e151417f80db0156073c42c864b125602bc58e86c90ff9073e2e48131025a0364464892300c610840f986e3110e038c27e82df1492048424e818110161e942968785107e1bf405381cf092a0a24046856b015e056400c86fa815701cc06c80b30a6e0bc405540db816601cc06c853705e2036c055c6d90c6e092c42c818100e60b7c24e825f026204b406c88c9084207cc37180b309fa048417c853f060610743d4880b0ad6216c48a86650c2a1ad43c9891f053202ac493424b8a6e0bc436c8131025a0364464842103e61b8c27e82df05fe048417c853f0606192c324892b127202bc12a8b0d09222c442fa8b090cd61ad458a90270f25036e098812d01b2232421086e309fa0b7c09085c90bd224d4032818101b621643258649125624e405784910825036e24e80da830304b417c853f09ba13644a0893702ab18bc35a40db826204b4464842103e61b8c2a281210a92202c3d2852d107e1f74053849507d602342b385690656005c1bb8930816704c4096807301b2232444380e305be021c524812b05ba0b14084810505820af402989231256113c325893d10b210841e8801f00321dbc48a876d02ba05542818b5d0d92092a039c12b025a02cc4c8849f147a01cc16282c100a6113c4fb4073825a02cc49d812b13221524181849f147a183c868847900e60a7c27485c9025e23bc06d8a3f093a097c0c0813111ae021c090854700a6141c36288811106202c431841503ca28dc2f389f68a8f1524181860f0262235c09589910242113c2f189f7146e079428284150f5112ee28386e4893f04bc05988ef01b628fc24e825f030204b449d813111ae04ac4c8812105f214fc18181f308420f1c03986b5093e043414b829b01e228544f685fd003e02ac4e5449f825e23bc09888d702562644084810505820af41e889f71436154c00b801f04ca272a086c10d084207cc3d482e901e608944f582230206032a086c1f302190f1e0f9849d04be0a7c1e3810d821a041c24f43c7853e13a421081f3093a097c3d48105078d036e0c080b3025e23bc096893b0262235c0958991010e151417f812105f214fc3fd80db04b6095412b89cb14362854553864b147a014c210850709761ad433887ab00e618dc51684e909361b9a25dc12f11de04b449d812b1322048430a862d0c5628e403984e3092e151a0c0c0b30256264409682f90a9214fc18186e30dbe28f44b2807281b702cc47087fb01b604bc477812d127604c446b812b1322021c2a282ff02420be429f830305d2433c515822513d622a487c8771145a12ec4e5801f0c0228e444886b50cea01cc2b3858309d211d40c08a3d027210842d4808f13da010c0de44bb816623843fd80db0262235c0438aa70976108451e48e18256264409682c5057a014c3258a1a8ff704b4059893b0256264417c853f052e0a7c50a87fb00e512ee09788ef025a24ec09888d7025626442a2812105d2433c4f590f9115228b43d588911472138c24b84bb0f5122a64f5849b0d41224630a862900e613a435440db8262235c0f781f313962a9c51e40b3810e04c40958121025a176405980d70522234406d851f0a4e148c24b8491093612744d589af133a26d432b864900a61dfc428886303de07cc4af86c1136521462a2812b04b6095c4af89710c5a1eaa3bfc54505fe04ac44188750d8618dc33886150c521dfa324c54505fe19243fec6730aa619c232bc12b025a0acc15c897d04bb192c02940db825602cc06b813111a20a442ec8121025a036c4af801f03de096c32b80530ffa26cc37184210a020acc4be864b136a15ac2fe825b03de007c095812d05f20c0c021804709a6033c0de873d0272069c12e450184b614023fec1310256234409085490606183c2f1844f135201f44b584150e0e0ad45478a9e8caf176412d81310256035c468829102421b7415c850081b704ac05980d7026223442ec8087024204b417c853f0cae036c16d825504be095c4be89b512e22a9c4d984210c96014c35e86370c9a26bc27f86c31102202c33c87fb8c561ad235ec12b025a)) (q (ReplayFast.packedGroup 6 0xbfc17c853f0ce6243c12f85691202047c0c0815589ba13644888155120d060606e812d026204ac46384210dc604bc46f8121024b1cfc3f1411f825a04c409588c708421b8c09788df110a29242a2812105f2152429f801700320de43b7855f0d6a244426e82930a9e1e9c2cd90f90d55036e059812d00e601f407281310256037c46380ab121a10840f986e3025e237c04382f90a7e036c35a891109ba0a4c08f80530d220ae46008c090bea2fdc092849b093a24042be890e824b04ac097812d11be151409087a50f5221dc12a825f0d8623f448786371679047e29f82f90d6a14dc17880f58d261b5a06ec12d025604bc46f8491093a2424324890e81b702cc096807300fa0394098812b01be231c055890d084207cc371812f11be021c090861501b6244426e82930d5221cc4058497092212744838909121e18b432488fb00a6095c29440db8c2a02cc096807300fa0394098812b01be231c055890d08421b8c09788df0242036c3158633121e241c12f849d09b21f8c86286690ace199a06dc12d025e18bc05640b380e604b4095812f0a6e0be429f82f109f6014c05986d70d261ad43178631015902ce096807300fa037c072812b05f214fc0598293051a244447d86310d6902ce03e807301ca037c095812d09f6014c27c89050bd223e415a85c9025e237c27b89090c92243c12f851f0262231c055890d084207cc37185450242152484a82e90ace15a44f5890106720ddc00b80ce815701cc03e80df01ca04ac09685490606183c05584fb09f2014c2f18904815701cc03e80e501be02cc055812b025a1524181860f21a211e4488829309ba1b7c09888c7025e237c043854505fe0484405852d10e61d04354861501b6240401080dd121e2a9c338803715721b2434840dd825604bc09688df04be033a06dc0b3025604b409888c7025e237c06d86c1121e23d412f801f019d02ce095812f025a237c24d849d1202036c48740ab80fa04ac03980e501be04b42a483030c1e434423c891105261b7c2e48131118e04bc46f80870242148420a841f120a240408f85e701b6014c47c890f0572079412f8bfc80fb01cc04381310256048409682f90a9214fc18182df00fa23fc46681bd0156216412f80b30a42108420a89931316183c08f85e712ca172402989690f260b0c0f2829f17f902ce03982df0156216424e825f037a04ac096807d11fe137c09888cd024202cc02984fb0a5a1d0406e86a1039e261c00f86c112b9037603982df0156216424e8121025604b403e88ff09be06f4059805309f6202c41f8873110214b412f80dd02622334445808714920be429f8993039e00643b7812501ea172434a86c50d7e1acc16c865d0d521e4a092ca0b083103d6095813100fa233403982df025a23fc0558859093a06f426f81210166014c27d89931016021c17c853f0d3a04ac09680530f261a4409285f5181102ce03982df0156216424e825f037a04ac096807d11fe037426f8131119a222c0438a490a6e048417c85490a7e0c0c1788181101614b442d88730166183c36c89930c6e073c33280190c2a1ad43c984750b361e52059c1bd00e60b7c0558859093a04ac096807d11fe137c09081810a5a1d04053880b10b6097c09888cd0a920c0c105898b01664344227856708f225a4334879303ca019c30b86a10116263407a8986816704ac03e820b131617240de807305be02ac42c849d025a23fc26f8121030214b43a087a50fba202c41f825f01ba04c4466888b149215142a489930d3e02cc2ff86a1039e261c00b801906ee0cac1f2824b8b221e52105c5c9037a01cc16f80ab10b21274095812d00fa23fc26f8121030214b43a0880b107e097c06e8131119a222c524854505fe1524181811f0bd2264c34f80b3092a17fc350856b130e25740e7801700320ddc0cd876f07f205943c7822f041e153c2c88ba8839f1d04067418180e602ac42c812b025a01f447f84df05be021c17c853f060613dc25c84b709f2263c4c5811f132606040e7824304161acc6008bf70f2616a42b584d312ba05240da420b8d92082a121c12b06720fe44c3856917c9082e2a2853708fd073e24e812b0a6e0be429f82f10db21b5c31b86930d6a1854317825321e626320c0c07d025601cc27c898b023e14dc17c853f05e202cc36b85530d6a1a4a059c56700fa04ac4c98073025a23fc26f8131119a021c2e4847908321e4c41f883701ee43e4059411f8a920c0c2f1860e815706f4095807d00e604b408f8181015613dc27d898f0c92014a0dec12b00fa0be42a4853f06061b8c36f899312ca265a0c0c12b00fa04b447f807305be151417f84970922126c4c6898f130e192402980db0d3e03d40c086730cea09ac326862912da25cc3c9829904ae0afc400418181b61a7c0958993023e04c4466830305e2159c2c4895d003e096c0478727044a1dc441f817f092a05442e485d303ba25a207ac12b0262233409688ff0a9214fc021804901ea262206dc5490606036a08fc12b026223342a483030842107c4c9898701b7160c86840ab80e604ac096807d11fe137c09888cd05be04842a4830310161e9c2968873212e42f43a080ab13264344553858312ba261c12d86a0815701cc095812d00fa23fc06e84df05be021c2a282ff05f214fc05586150d6a19d43c980b388ea) (ReplayFast.packedGroup 6 0x3dc07c402382562c8407880d705221764090812d05f214fc011851f0a46124424b849d093626bc4d58259133a1924428805310c61dfc33b8a8b0c521ac2011c12b164203c406b85d900e6166409680f304aa097c12b897d04b225c43258053021a104c33c8691151611d4439886910ee088c27f89af0c9a008c35e8418844704c40958b2101e2035c46881211016108436184190c6e008a086c2f90a7e18ac07fc6950d6103ce098812b164203c406b88d10522176403985990a8a048409685490dfe218c86782e90fb207c443a909713d622a44ce80ff0a0203cc08687a90cf2139c2718535019e26ac2dd8017064610641bc85670131043659080f101ae04ac4af899d0262234414880730b321524181851d021a17fc20c85870c22088c20986ab00fa178c2f287071351088e098812b164203c406b88d100e604b42de841109a5043628e806102562c8407880d70262234403985990a6e04b42a482f10b920f8c4d4840d081e0dec19c89af09fe014c36b86930b82268c02483b081e704840788291219e03fc43188750dfe07c4394813102562c8406b88d100e6166429b812d05e203cc045851d008e012426985350b8a16fc20984190d56047c33b807d0b921b5a07fc13102562c8407880d711a20a440398599025a106c2108535083216fc269804713a103c6039855901e103ce37f87a90e5203cc04540f1825e23bc14f8259093a1b8407f80f10262235c0958991164204841118a3d03e610840868109020a0b0415e83d113ee082c00b801f0042272c516858104c9088e0958991164201cc09685490606088c16282c100a627dc135c5e50aa21842111c12f11de0a7c12c849d0dc203fc14b80f10262235c0398599024204b42a4830305c6159c308822310c609ac43a89ed008e2b3c02f85bb082613a43564223825e23bc14f8259093a1b8414b80f10262235c0958991164201cc2cc8121025a07ac0f289ed13ee088c2df85e5082628cc02984e90d5a106c28384cc85c71b842cc881d0cd2290442e85bd10c607ac4f6429f81fe0a5c078813111ae04bc4778b2100e616642a282ff0242238423c8a950cea159c04c8a3d0f92160c4e58037003e2aca07fc29701e204c446b812f11de04ac4c88b2100e61664090812d05ce095412f82570416096450a864b00a6141c14f862b0c5a104c51c84e9092e1ab407f8873008e012440589ed0a6a10842df8a3c853f04bc477825f04b2095410580730a8a277214bc12f11de01cc2a28615052e095412f820b13ba096214bc13111ae0a5c4f681eb01e204bc4778b2102420a7c2938523093a104412c80f711c20ba214fc53f0c2a04c446b829713da04bc4778b210a8a04ac0968541145a0a7c27384e30a6a28e4191845e853f04c446b812f11de0a5c4f68541145a011c0f5861501e204ac4c88b210a8a0484208822b0ea203dc00f873b1396032c3d5810504b21b8417442978c2a03c409888d7025e23bc0958991164201cc2a282ff0446104c36f84e904d60b940f781f3139628f43e485bf04b228cc24e841b009207a440f8751020e1cec065426b8446104c274813111ae04ac4c880730b3214dc2a4826b147a16fc519841b00920a5c39487d901160ec4030806300ca0dec4fb8a370bce103214bc13111ae01cc111841304d628f42df8a3301e21d4c07c426b89d21b7c078813111ae04bc477812b13222c8403985990a8a0bfc090812d078e108412c867511c2159c4f4883f108207c41128863083a09544e5820b0f56192c51680530936141c401422381e204c446b80730b7a171451e8a330092139c111875303d1088e09888d7084207cc03985990a6e152439487d903e2088c1d885ff00c20f741bd85c9081a28da078cb2100e60b84171829b01e20a5c14f89ed142a29042de8a3d092a04c446b8421025e23bc03985990a8a023c2fe8225092e127441f8a3904b2180c2b3826a892b27b450a813111ae04bc47782ff0606005c00f8021139628b40a38581033902660f9842101311216210884313d111fe20d80490f4e1f5c1d844798ab201ca20cc12b025a254406b89b2804704ac0968b210a6e0bc436a80530a8a0bfc33985d900e604c409786050b0a160c01b844f0832007c01188d8889f04ac096891701ae257a20ec01f04b6023c078886288332ae455b86b9156109665908259147d104e590812b025a20ea15fc2b90d850a26830815884b304ac09686c684172c84095812d143625cc06c892a837b086c846843c830301cc2e0869282ab0f344ef411f83e617fa06dc1f308422112059c49d15ed02ae1e0839680e701cc59040878e5a177203ec07d0d0219f44dc407d91ba2642039c54505fe04c40958121025a0be429f812f010e01cc03e80e501be237c46380ab121a1b8c0f984210166036c2e4811f00a61a5415c86b30d8a244443d887f10ee137414990f903e21e943548495093a18542b38675121d047e06d85c9016604b4039807d01ca04c409580df118e02ac48684210dc6048417c853f01ba047c20c883f02aa202a08fc07300fa039406f80dd01b602cc09681310256231c055890d08421b8c07380870a8a0bfc09082f90a7e159c08f86370d921acc600891109ba0a4c2d487a70fc6134c87c90c50d52185433a890f0ad6096447a89cf11f5047e2b380dd025a04ac09788df0a8a))) (q (q (ReplayFast.packedGroup 6 0x20d441f8877021603740298685057d042e4f5825b019d02c6590802301ae0bfc2a284790cea159c039859901621eac0858a49026204ac090812d05be232444388ff127a24c407184fd0dc607cc21089e90936008441f82250f3a202c047835909b61364009907a82170bfc2a2802308f219d42b38b2100e61664524813102560484096812f01ce0394463888511be243448086e303e610844f4849b004220fc0f882250f3a023c1ac801300121edc078880309b62eba078c023164204ac09684fb09ee014c324890881af04ac096885901ca243a065c54505fe11e433840b18a8a0bfc09680cb016224fa065c0231642151417f812b025a039448780b188f21f22011cb2100e604c409680231276232c05881eb03e624742dc84188167040c0858811019902c6095812d0046242c09788e30262232c49d8b21016602c4030810300c60194492894b04ae035c170828d1252043412c849d019601cc0968023016602c4030812b121604c44658063124a01944a582571276035c1468929021a0964590828f123a16f420c80530446042c07882b70b321cdc39e887703e20574301856b089d035e095812d1642008c05980b100c2242c09888cb00c62494032894b04ae014c36e82230216040c49d82b7025e238c2a282ff0242045413c825901ae1e7c51588770e761b0c0668637092e19c4314894c84f3127412f87a284af0c0c17885e903bd045609680230262232c097811511c50576096830305e21b0c362863b0b9224b40ae81e0844702cc03982f90a7e088a058c0b300e60be429f80b1044719dc07c418180321e52058c12f025a008c4718131119602c408ac01f122e00844a2801700e60bfc1818581020f15740ce40f98ab21ac2058c0b301e204b4011893b0256242c15b8131119601cc2a282ff0242023411280b101f2096433880d7091e1abc4948a97051a0ba207cc12d0262008c46580f10256242c09788e305fe0bc41e880af049a24b2058c12d0262008c46580f1011a1c8c43b8225127604ac48582b7025e238c590863701f209641e880af0162041c496894f0d86193c02940f9816604b4011893b0256242c15b80730242035c07c82e9051e170c48e40f9825a008c49d8b2100e61b8c2db841881af04bc096802311c6095412b892d1252192c08640b381e204b4011893b164204ac48580e1056e04c446584130166147427284e10a6a253406b80f900a61a4408a8223011a1c8c0c0887707b1088e097812d11c604c446588891492008400c8945161e0c8c5e341818166035c09680231276104c14986df0256242c15b812f11c601cc2cc854505fe0484392822521f20ba4353825f0c2a19c412c4115825604b4011890b0262232c18182f100c2018c49281df004604b4095890b0262232c032894b00c6249459080f900a602cc06b80f1127601cc2cc85c90bce12ec140841881f304b40958b21082602cc27285350046242c09888cb0a6e0bc407c894b022a018c49285e903021b5a08ac023025a03e44a58413016613844a6812b1642139429a851d12760a4c36f80f112160adc09788e30262232c0908a91125a192c12c825f0dfe0ba43948759011a045400b8021016225144a7833906e103e60968023082602cc270894d02562c8427285350a3a24ec14986df01e2242c15b812f11c604c4465812100ca2a44496864b04b2097c37f87290fc2023404580170042010c4a289e706e20dec19583e681af104c039869b0ab22e6a059c12d004624ec20982930dbe03c4095890b056e04bc471813111962c8409080f90cfa014c06b894b00ca141454880b3125a192c12c40d78cee14dc178812b025a2c842098023127619f402986d50c6e1b5c2e480730a8a0bfc06b855913b21d5a07cc12d004624ec14986df01e204ac48582b7025e238c59080730b32151417f81210d5621a4439887510ee218c12a825f04ae24b412c89290c96014c28386c3101618dc24b84b30ce103c60968023127604ac48582b7025e238c09888cb164201cc2cc8545024214ac292841b0842105429a8419129616fc2dd8413123e035c355887510c6096c12a825f122e24b412c858514c1035e5908537025604b417886770cfa01f602985e30dad008e59080730b3204ac07885d901ae01f407c802305b609e432b8259093a088c209867908ea21bc39d80cf164203c406b812b026223442ec807d01f2008c16d80730b3209e41118679082611d443988a9133a21c40f882b512d60acc4be8017003e257c13285670b0e27a420c4223964203c42ec80d700fa03e4011865704b21274095812d0572014c15a896b056625f409888d1052201cc2cc853702421524111841908420a5c26985c513460124273829f107e08943ed880b01160ec41ed806106f626a42f4840c853f04c409588d108420c0c1788603023e15ac2e4895f03bb05740ee42978842011c0d4877b0ef2089441b808f0c06005c00f856704ca257a111c12b0262234409685bb0b7a268c02f8049157d03e6098812b164203c406b88d100e604b437186df083226dc2dd85bd1346017c0248a8c80fb04c40958b2101e2035c46880730a6e04b417881eb03ca07cc269896b083216f403e80f38bca03d203ec13102562c8407880d711a207cc20c8073025a07ac26985bf134616f433c84130522166403e847510e6) (ReplayFast.packedGroup 6 0x24ca00cc12d00462c8403380d9008a246c09888c900fa24f4210888709fa038c01b82df093a1b840398599149215140908549002e008400c8931003e1e4c2e2893309b6121440185670fb20de418983af07021e5200fc0231642019c06c812d05be04c4464801f122a005c022891b00fa24f421081f309fa00dc12f849d0dc201cc2cc82ff02420c0c26e84850a5a02c42b38863033a0a640a38926808b04b40118b2100ce036407182df011a136c26c84b1126e02cc0398b210046019c06c812d0262232403e893d084207cc44380e3006e0b7c12f849d0b32292409580af00c2040c0318065019a248c49a873d04ae1ca40f88053011e17fc2e580450f2902ce0968933110e04c44648a49004200644988b0f06462eea057c131025a232421081f307510236098812d00462c8403380d9119201f449e842103e6221c27e80e3006e0b7c12f849d0dc201cc2cc8a49024203c406d84850f4a14b440589150ace1e6405380b105d20a540468019015e248c2e78794811b02cc04640af825a008c59080d9110e04c446480e3006e0b7c12f8a4905fe0c0c00b8019033609943b7815104161e3c057820d048102c601b8b2100460b7c24e8131025a019c06c88c900fa24f421086e109fa048429680a700e61664242856704be03c448a81f302120b0415e808d1246082c00b826480fb04c409680231642019c06c88c909fa00dc16f825f093a1b8403985990a6e04ac09082f101fe01f448a80b10a5a200c40580a70e821f644398105123607ac06b89330b76032c3c9891f0cee19ec3d4805305821b5c2f28922820b03fc098812d11920b7c12f849d0b320bfc18185bd0f261e844938147019e005c010819d0b0e24c206bc131025a23242a2854903d6012c04783b3002e008418989310b0e0de2065c0ff0b3204b42df85bb123e1aac3c940b180462c8403380d9025a01f448a8131119200dc16f825f0dc201cc095841b082a107c4998935126216fc2c3891b016207ac02982c501ae032a03ec0731642008c06c80ff026204b446484fd006e0b7c12f849d0dc214dc095812105e203c420d8415126624d42dd8793020a19dc33d807c820b036409681311192048416f84fd01fe03c420d89330b761e4c2df891f003e07bc2cc80cb0d560414437873b019903fe09684dd09b61e4c2dd893281e3007c0f780dd816614b4053808c819704c409688c90b320484292841b126616fc2dd891f0f26218c43a86aa80cf00dc590802305be097c24e8073026204ac09688cd11fe137c033895d003e032c06e841b084226244c985bf09a60a6c023822a819704ac033895d0262233401b8023164201cc29b82f10196106c210848d1312264c36b85bb0d25032e16f812b0262233400f812d11fe137c12f849d0dc2166409081cf108214b427c898b0192264c2a880b0819315ac4f44067825604c44668b2100e604b42a4830300ce1a7c0f581e509a625a42df8989083609ac06e4067804604ac09688ff09be04c4466803716420b7c12f849d0dc201cc2cc812100ce014c27d80c9130e032c06b80dd0836108420a89891326262c2df85bb141e134c3c9896905361aac161907e81bb2c84011812b025a014c06b84fb11fe137c01b82df093a1b84039859902420be429f880b10e611d407f879281af0be429f86770d6229ea065c12b0262233409085670b0e032a064c021083e0492033c023025604b447f84df006e2c8416f825f093a1b8403980c90aa2019a065c4851325019e0958131119a151409085490606032c4c986110162172424685e513161e9429689690fba1d040e7806707d61a8400b832b06ee261a065c2ff02420c0c210852d039e005c08340c982562c8401182df006e01cc2cc853705e2148425c84b709f213dc4c5898f0aa202c44c980c90dae2f8c34985c1072d03260958131119a097c24e85450a921724121811f107e210445481cf0d46261a058c5490606178c308403780462c8403985990a8a0bfc098812b024204b4097803701b2137c06f88cd11ca265406484790f5619d43e489870ace02c44c9849b0dc627a441f88a91016095427d825d041503260118b21006e036409580df00e625742ac8b21004600dc06f812f025603644728131119a007c0f7899500e616642a282ff0cea02c4064808f0086012430f8988819304ac09888cd05fe151433a80b10ace04bc472801f03de096c39382250e7620fc30189930b0603744c340b18842107c4c98583130d00de0118b2100e616642a282ff026204b406b84790cea02c406582df119200dc0648421083e24f42c18930819304c409688c9122a007c0f780f1011900de098812d1192245400f825b025623fc17f85450cea159c2cc8103006e24f44f4883f13d6032201bc131025e160c01b8a9c81e304c409688c9122a007c0f7825b05fe151433a85670e4e089439d883f0c0624f42c1893101bb126c06740cb85fe151401184790cea159c0658637164201cc098812b025a04bc07288c711be03c447a825b03de007c06e890d0b06181401b89011562126c20f810b0eea05fc08688d5011904360a8812b025a0c0c1788061038a078447c410b825a04c409588c7083e04bc46f849b0a6e1524112879d011a0d5c030832b07c2103c48240dd825604bc0968b210046039446f8131118e007c039859913d2)) (q (ReplayFast.packedGroup 6 0x10ec2338c53066e136c1a1837d09f20fa45758ae915350b3e6c0826b1b3104460888d42858b02143d787b3206e41b419b88bb08750afe1cb8395095a0f342a642b5802a34bc69682b51a5215446938347063e1ecc40c8a73057b086c68f42b59a4a09ac6918111802a11b40884297979a000400780db18320f340dd410d8f821ed4086411f823e0a5c6858d390252154468e8d37056a34ec0b7801502660c2c15c859704ae3514042909b13aa1eba15cc01502660c2c06b8305113d0ad600a81330616118421e87e5207e021412b80f8856712fc44f429f88c203e214ecb0b063d0a5e08f8d0b1a720054099829704dd0a6e6bf826b1b2d0a661b3833c852f0c2c2268d7f1b2e16441d08d07052b12fc020904e852705b4612428f870610fa0f6c21b03d90a060a1861b0aed09e635b868a84eb00541a3807510560c7a137cd371a7a09ae2c883a101ad099611b810684bf096c121825d86421edc3d987631032236c0a242438b4a16840a282430c49096e00a81330616417c39580d710321d8c31285ad028909661c4871284af0e041c2810a84a700542d285a1028a4144121c8190ebd090618585910742153c3da83210636000406d832d048d0896185854f0fa61ed482f906d0716225c2a142239a960e846a8420b897a165c44f41f3802a02cc0b68c1c83e335d42c78d6e823f047c69c41ef82de0d1c3854199825e04b405641979b1a163c6c2415d8bd615e4329411f800e065c0ae86c902fe12b408f8129087e1f9481f808507360e541fc8d3482bb065c003815d023e04a4003811c832f065c09486c902fe12b468580151a62044421f84610fde426c3c8822f2056086c6a0417f815605fa0cbc129000e342c0cc8397072a12b41e6811d087e065c3f38551206e0ccc0f5c3471a7505fe0bf839683c70efc18441e189a200620eec46f0221073e13d84c11185066e016839883330e6c1e080d7032f35142c78d3c82ff0efc5dc415d9a8a34d42c783f90e0634f208fc3131a1e047c1fc8567028f1c0c2b24129889a3502090c11108de33a208fc30b1a1e345468c83f9089a0e541cc81bb073612b460c843f0e26003c3f5411d913e035c08ac4ad07360e5a088c43d0fce1f9481b903f021b0c8445c833682171fac21f401f83c6007a084c12908fd041e09b8300820b163445040ff826e102207cc31114e103d61858b0e81e7010452540f1826e437206fc13320b103762c6853c81b7164408840d9826e266206bc01505f503561ad8a5a819b04cc41c40cb82662b1a064c49b0a8102ce18580d48163049c406404583e60112057c30d11e502660cc82fd032d023e24e8252811b13a423a408b859e145203ec2d7023901ce13784a880cf128c4e94065868e18f42bb4063826a0c2c1a381590eda40c43e087b5210e017e199837f0635014e1a3854280970bbc17e8248808b1084045829d023d00de26b852f09a9008e23b8334804320b43b4401f839a1ddc0d440198a6e04ac09682f100e6166459080230032037c072802100a600dc00f851d0a4213e4482804512220a4c355887103e203d409681310256231c2e485e3023e2432022c12b025a2c84011801901ca037c0398131118e170448185c309a6017c0258abe806f0be429f867701f209d200fc12b025a2c840108053006e008c00c80df025e039446f849d0262231c37080730b3214dc09082f1008a0b6415a88f900ce007c48886ab10e6202c21080f31219007e03980370dc22c84011801901be0394095812f025a237c24e804505b20acc47e82b511f2019c032877d05ba04c4463859902420c0c178801f100607c403e8903011a134c2de890d01b60324031408d809606a203ec01f0b3204ac09685bb00fa2432033c12b025a019a03ec12d026204ac463830305e203242ff806391ea17240ee4045825604b459080370046006406f812f01ca237c24e86e100e6011403184d3051e0194033c4dd09b624442e0890280cb21d42cc812b024204b429686ab003e2442031c12d026204ac463812100c614b420d8421120616fc4864063825604b40324045806e2c84011801901be04ac097812d01ca237c12f8131118e1b84039812100c6134c022806589ba136c48885c512050116590812d0256008c00c80e5024200dc37080df0262231c09788df04be018c2698073008a170c4884063851e07ac4314045806e2c84011801901be04ac097812d01ca237c12f849d0262231c37080730b32048414986ab10c621cc0f981eb10162434269841b0b7e240a010c0371642008c00c80df025604bc09680e511be097c24e8131118e1b84039859902421a1427d82b90042244426e82930d5621cc43a880b10c6106c21081eb120624342df84d28043006415c802309f61a1401b8b2101be04ac097812d01ca237c12f8131118e1b8403985990a8a04842a4802109b6136448189070b76171448684d303e60a3c04c88630ace15a444189010d8a1b0c19185d10c720dbc4828339121100860398b210046006406f80e5003e0ae427d8685006e04ac097812d11be127437081210f4a21dc36186370c7224242a285370905007e09681310256231c20d8421120616ec486401980e6156401b8b2100460b7c12f849d0dc201cc0988121025a019c27e80d9119201f449e81f30842011448d801901ba137426d87930b8a) (ReplayFast.packedGroup 6 0x34e214dc399072a1424414425b87ee078a049c093054e06d2086c10d003d015e096813100ad0016002831e843f0a6c68c409785520a9c1d482f705520a9c04b8056821b34e4094810d1a69079e00a8356821b087c0868d0b1a7215440f3421f821a087c08682110812344c688830119cd043610884170aa202ac256810d1a1e35cc6b58d6d002a0dc421f410d882e02ac2568703079a1544685801504b604346c14417882e34646c48d7319ee290c1f387e4882f084420b8d0f1ad6094c6b744178422342c00a841685570274050841905ee0a9c150805d00ae0aac1db83bf0996025c184836d05cd10660c2822c882f097c6c281dd19e5104e69b85911a79104634c8688843f087c6874409853634f412fc01504bd0fce0a183ef92860cca12ec0b302861d8482d9071035e0e0421f425b83ba08741a38cf084a7005412d825304b90fae1cd80b285570e5c34983bf05550f9e00a821120b640fc0a28085033e0e6c0c1401f859e007a1f1c34700820c2c15e83db8f2a1f0c3db88aa87b31f0c19a43d188de0f1e1cb8395095a0f341d9c44120fa0cc21d8c58d03d50ebe6a6844d1aa90b560da90668317058c0b2818b0afe0b5432943a980ba10c402b41e3876e078a1c5c5e902ca29a40b04385831e058a0d4c1a91a210bd617582f705ea09340ce8162870708ec083437f858e09fc164816486ef075c0b282d10be10d8e364868c84df06340b1426b8a1e0462121c5eb0b6e1a3a111c58d0a9d07ee1f986070bdd048619c81210672162c21485e70c1d055e0a181570ebd04860fd858a81771adc329401f803e048469c8d411a16005418980bb0aca34c410d83770f6e06563b18791032902ee2a880bb04d6086c1b18015010a088c1218d3c8177154400a813301761f9408e8227207e0fe4137821b1aa216346a942c3858610fa1bbc015010a0c7c1cd8341067a0cec23083770fca10f21bbd05b100e050c0a2862502ce067c34b8161141e171a1b1c7b70f661e44836843f087a118419e858102c608bc53e82c39a9612fc67f4223802a021418f822306820cf419d8461079a0bec6bd89571a09066610d819481770c4c21f843d095a11841cb833d01760efc1b1845f033109be2a88015010a0c7c1cd8341072e0e5425683f907da2a143b088470286188c0b3865b02c242a42c541219a72342c69a812104de079e0f38ce884df15441374121824234d210eca31063d048600a812083cf0054099846f148608740f382c284d7352c1358d5086e31f941abd05b207e201c0a1831f0ade188a0f3c34703cd045608a843e86871b243294323897e0e3a182c7610f1e06560ca814285f7086c00a843d037a1f9482d903f028a16b4042419582ce41e4815417f873222d40ca817e8353345c17d81a8860311bc21e87e70fca40dc81f8335068e34542a88d1704820bee0018bcc85d30a641b381bb031e0fb40b081632152019c2c542e7831e00d2136c26d0ce90b9608a832085c712b4170c6c902fd007e167801e852f10ac02d423f847e348a10fcd6904d635ba0d4c3130aca0a5c68b41958a2e103a00fc01f1a3a06546858d39043e06a216ec29f0679087e69f821f002a04d4185854f01f21ed450141a98352087c15c8d36835333d409a81a9043a087e2ca8d36843b0ae407c846f1ad106a66be8d7108de0b020cacd1d1a1634e46a08135003e047469f858d002a34f42a880ab095a10fc3f387e52062416c69d8adb15ae05bc03a814302b22aac0e082bb043a087c51081a8823f13ac279839681770a64113833d125e0fdc1b18309077e0e5c27881fe803f0b3c08f8d0b032a007c05d8d34857b010400440bb8b9202ec6a18d1d1a82118400a833d06820c7c3d78809057a34dc1358d3d0aa234ea15ec16f20ad08fe1358d2881770b7415e8d41017635dc1358d850aa2360c0b7823f19dd02ee05d8ce8857b34b46918d25087a00543f2903f100e2f3469485511a4e0af445642dd9b02362c160c13305be03e211fc23f02b240e44764195803e0b0416e83f907320e540ca871485bb35cc2268d6a8583007c68582c108c234d41fc833e85830b046b58aed05b50b0616082dd1ae50b0600a8d3507f20e6419d84ad06821ec205dc015047e10f43f387e50e5e40c4424903f15fa02ec55e815911da021418f82c1093605b40b48417039a0d5c3e2878085bb0fe41cc8395095a0e6c16e843a85b70fe416cc3990e2a0e5200fcd0b023e007c167c1291a710ad61f783b70729089600a813306160e842c882250a9e1f043b78387066d09d62569062847b41c408841eba0be153c83687c102230cdc057c3cd00cb2a1c1cc40639a5a1134692401f802a0ad4057855103d6044400f8d9302de0d1c18f87af1012019200fc5511a6e16642e48d3b02de0d1c0f782750d76018c10f823d003d07ae2a88703079a07ac05e42c385be35e2088cd9b1b2a07bc10d8d56821b0d1c05ec9c5063d02be6a082b50b9204441378d8b05b23614167858f002a04343b6884f19de172411f8abd0c8a191c0ac81bf0586197c33086b702da05a40e685f10f0a1e0c1e689eb10fe02bc06784bb0f7e1cc405e42d9802a04cc185854f021a0b3e23b8cee82230444167846d05b20b6c6bd82df802a04cc185843d04ae0b763f2903f01090b6e1358d3685b311b4099830b20be153c06b906d0f82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2241cc83eb095a132c1ba8d650882078c11d87e708b2034c81b884903e619141a0865b095502261cd846f00860f341fe8a2f066e0b0c0f184b10f721ef42458455100a0fc43fb85f90696029c2ba842302ee02221f8ca2f058612dc25890be87a304342af827919da11bc2a98d5d01660f1c1a78c1e84f3043468583d1073604841db839b0ab20c340038279068e014c3d7903f206e07cc67988a519ea0d1c02987af206e07cc20d8335079a11b41f58cf887a3043468585590aa60e5c1ca80b3095a0f341e88347145e305c679820182f2080419943d1984633c41a483d0876705e422f410d830604346c4847f1a9a344c610821b0aaa21540068d83079a065e0bc834f07e50436021810d0306065c1d983f1077a34ca1f8c397072a12b41e683f1145e33dc6788c17091f086c246c179069e00341f9446786520d041e343f18aaa1232103c397072a142c268853b040d0ece6a3829319d5065e2488d0c82430c342ac855f000e04846ad8d5f1a0233b46b3846f0b1e1d3a090c30d0ab2154c00381211a26360c0cb81b18f5a014a090c30d0ab2154c00381b104f20d1c02987af0f6a40dc2a781f3024109e62a98d3a8363345c68a8ce71a3611bc0d84121824233ca059cd39072a0e5c2858095081e0f3425681830abe154c13c853909a228bc6768cf1068e0ecc230846d016633e213cc1830aa60e5c2568395079a0fc404a850b0ab2157c003809706de09e444a845389920c2204ac09511a6125a13cc30d145e33cc6728cfb04f6163c31f881b20be33e4117877304f219621f8ca2f19d50efe13d858f20a50b3e83e844083e31d840a24183830602441678397072a1fb402c81f10b66142c1f8819f013603f41848391005e251c1a081671ec23a947b483bf1e990b3e04882d5090a1fc41cc812f01a6119a0f8c091072e0e543f680590b660f341f8819f013603f427883910fe200bc4a38341094e114c0b381f11d523d441f78aaa83e30e5c25681f1091e125455582ce892b1d84838844108de378a247c3bf1e72086c09f875d0ec21d7c81b90710f1a23dc220902b08de08bc32a8e02877f113435d41f19d6207c42268ea286db1f041b841f184be36d20c1c04303060db46878d7315ce340c6a4810d1ab221542ad83bd06d200a41cb84970a160c242648d7503e2126a1b6c183000e010c247839b077a0f041df83b705aa11fc0868d0d1a8e358c6768d5f08de0ec46b0836d15ca0ff41cc84ad0a1a132c22085eb1ace1fa42f9858f0d32203c2d7436d99da034c1b682e7006a34840b3823702b241840f6448f872e0e5425683cd091e00a424a449b84f6037a014c09b013e0cbc0148328892b0e5c2568395079a123c1b4849709290da622b8368892f02542138030892b0e541cb850b095a0f34247855b0f760c24278845b01270cbc02e8093015912461498ce6891f010c23f810d091b28bc67644858726106223fc043003e356a23cc27b0b1e037a1b4c369065111d621f889f0e9a1f942d186e888cf0ffc0f1415d8d920572180c39b0601117e528844f8b3e15d2218c3490665080610087b8821712fc020810a821f043c1b844298b22255a20fc09116521fb220ec50f0a1a01fc38c85ea88370d1c4e2805280eb16347bf40218bbe008403a44198122105e153850f00f110262c68f6687d715642a983e78d92208444c43a9872e1a341cd8a7886e311bc19b4357833e020402d430186820ca216ac3bd07821592169c1d920950b3e0a383cd0aca3804055827588de09d20a3c855028d0b0e23786d114850b0622681dc857f0c341e6840106663b9c81b881285530f3405e42a78122412c03c82d302350a5e1cc8395095a0e6c522429388de21541de83cd04ea0e5a12fc46f057d09763f58a42847f11bc40b418f8bea0d1c5828a0d10460f343da818f072908f688281f284030d1c82d903f100a2aac02985ab0ae907ce237833483cf1d743b09037047906c62c789d68327418c19b84ad0f720e5c81f818f8736014a0c1c30d062235aa090c58f19f502ce33689fa812f120452385110731007e00f810d012e060a050c04119f9025e6858097059e048400a8211083202840d8805d0736021405987b70f66059c3c8906d02c608bc81582c31a9904861e080a1083206c402e40678376063c0b0816300ce048204bc3130aca025c04e836705cd025e04b841883070b3c0c14045804e01142ba4183803e043410081931a16347400a81330aa20844185818303e6079c1f383890dd9079e6bf8d771af205bc0f3870b0fca2f520c1c0150266084418581af01ae416c1cd8145033e060a10fcd83089a364a100c2cf0326342c05584ad03e70f9c16a41a983c60c241f6839483270b3c0c982110616087c0d48133002a08fc12f8d851af607cc612816d04b907ce189856505321184108821f04be35ec1608d8483530c2c6848d171a2206a409a85910f59064e16782a71a16005418985650422025c0f9839b072e0e5414b8201095a064c14983411a3a162c32d82a905ab1f9421f8d388553416c40381430c4605b46134293802a04cc185831f0e161edc3da87630a9e05142d282931a390a9e68583130aca0a6423082cf07ce1f941534297836a0a5c16a41f383e634720c9c0150422059c1f58192840f03f40ff42018402081c02d41938326080c02d42a7887a) (ReplayFast.packedGroup 6 0x30c4087c58d021d08061e6839b040209a213cc3c104f2377a1b6c58d1e890afe7e2858d1f8508061ff83410722225406981e2808b154c1db83c1000e010c20080bd0732107415f839b0a861ebc81b81f30f6641b43db876310121c4481f8399095a172400a830d035e1104236836d06e608040bc804486e70ecc100436d98660d5e2c78c7307d631c215fc55306920d1c63442018aa638541f58828821b02cc00a809b07820e6c1868089000e060c10082bf07320484256810d06ae150c3d787b5206e07cc2a78e190b1a385a1abc30d06920cb464c8c9b1552033215fc20107820e6c1e6810d821a0d24134ca1106650436003810d18d60c341298c9b0b1a421c81b8371186d094e226821b04a5043600a810d18fa31e42c680d7889a035a100c0150736100409082010692150c3d7903703e6378a100c40118de048622682968167026c1cd80890166048410041e7861a0c743d787b5206e153c0f981e68403154c10082690503003c6204269863a1ebc81b81f31b6908061a48347189104860488121082e0e62090c0bd0aa604841e683c1061a001c19987c10a9e3ab40bac58d1d5d04861e683c1061a001c1a38eed1dde03ee2c6854f06da370205ec401090a0e62059c09b07820e6c0448007030602f407d8349001e0c743d7903703e60ccc05983cd052d03ee6278c4b189a11342c680f908de30a205ec40118820d24007831d0f5e40dc0f980b3052d02a60ec857b1469026e0448395079a100400280bd0aa6157c2ac80271d8e026c6408feb1fde04847f6409b872a10042a9855f0ab20f34048805901360e440178feb1fde3fb41a081670151009e2ac855f0aa603ec00a8175004d063e0b0816504c60672013c015072a10041e68007031e0d2419987b9206e1c3c82d820102f2009a100c30d2036204c80c418f872a10041e68c8d191e09a4645858d0666063c3de816702de20b41008c5482eb0e541e680910fda01640cf809b072200bc1a0816707de050207dc5530ab20e5420083cd01f63b9c6238ee31dca0d242c685f5066628343de816702ea20b474a8201942e433207dc39508020f340488059013600bc7738ee31dca059c2fa8a0c817b0014044839508020f340c180bd18ce03ec0cb8201203a3fc48108179069e156c19988b7203d08061ca8401079a08042ad8feb091e3e8a100c201043612347be42019f823efc0908fbc832f15547a840fb872a02f46338197000e3b1c771855b069e03ea0cbc5551d8d02f61ca83cd032e3aa46338f8306920ccc3dc880520b6005405e8f7d02f20a020cbc395079a0c34003855118ce0d2419987c1032e01d42a74197872a10047c040fb857e3b92002c089072a10041e68397095a00142a9855f0ab203ec0cb8007145e08046fe830d066640dc84382fb8b1a3d5a100cc2f069e37ea0cbc5590abe154c1ca8401079a0e5c25680070122016404d8391005e0d040b3830d145e37ec6fe80dd1bfd03ee002855901120e542008553079a0e5c00380fb032e0e541e68397095a28bc6ef8395079a0e5c2568401145e0c34100834906661ee481b905b207e421c2a1858d0b4a29447084201872a0f341cb84ad080228bc1868c31068e30d408280dd037e059c0b781611855065e2568007145e370c517830d18520d2417d40fb8ab202443f68059013603ec01781fd036900160448183000904861a78179015322dc1994005872e12b41ca83cd080200140908a2f015208041ab85550ab6385c0068395079a0e5c2568a2f1be2383c10d819686af0e542008005072e12b41e68121145e02a41008e01072e12b41ca83cd001a28bc6f48dfd043615440cb8dfa840330bc2ad8c3281530e541e68397095a10040028121145e0c3400380a904020ccc81b908704f316346f04201801a0e541e68397095a28bc0038341069e08042c6889f08860ca46ea4201872e12b40038dff0aaa0ca48128fc50886086c23a40a9872a0f341cb84ad145e0c3461a858d0a9e227c3e08443185e02a41944121800e28bc090835704f2159c19987bf20da10fc10083730ab6370a1abca2f061a0bee1999037210e079e2c68dc482430d04100889f0242079c1a7827984f215542ad8eec84f33b242a88eca83cf310c2ad8c4a82430d04090858d069e079a100c443065236e20f3cecd0aaa3bba090cc43189a0ca42c68443113d00161cb84ad072a0f342008005002a28bc090821d02ef11346f14121872e12b41ca83cd080200140908a2f06920d1c619855118610486517830d000e04840bb8e190b1a153c3e08431186d05de00a821b089a11d2090c015000e04342c6811d089a37ca086cc7b1f960d2422680bc814f113417d4005800e029c51780b3087e227c3f387e50b1a40dc81f800506920d1c6258551189102ce2268dc6814f3be4626844d0692003c10e4089802e34d2013c02706ae294200bc30d000e04342a9855f0ab2005c6ad8d131b063614677834701120e6c1db812100a6106c3d7903f079a40dc45280231b0e0fac6c54089802e04342af8d5b0aa6360c1a385591b0a344c1ca80b3079a08046104017821a15642af8553061a001c68582791a8e35746af8ced08de0ec40f38d6107a20e6c0908017183e05e41a78a5103e61ee481b8805089e421a00bc2b50abe33b423785531aba34042ac8d5f15c62b7c5708615002e)) (q (ReplayFast.packedGroup 6 0x432032c03502ee054c237829300ca3b3c7d58e6b065a040c0068c85032206b605f81118e621cbc3df87e7022106461178237070a3c7a0bbc007006a0c342a9855f0ab23fdc7328fa51bf600f4081846f07623fe415a8177079a0e64447854b095a1adc28684d108821b243f3817d9ffa21240d34177866e27fc3de822f046e427478c8a2900e1054e70085551c2501967fd82d508cd01161868998806b01140328153072a0e6c1a3803502ee15846f14177889a29620a9c065068e011401a83cd06661ee43df903f20da15840a98de2829f06440a74153889a045418d4065806a155c6ee804588de054c1a381f30f7e41b40328153068e07cc3df906d008a001c23780350ac215744eb843d089a05dc7cc858d1f2505de2b084011a81054e022800708de00d42b085570aba0c340be8001001e091c427854f02ee0e641ca84ad076e110483681ad02a620e46c78419192506b62ab855d111e1adc28688290d9206b420c8c68835b36546a781a78476191a0bbc3cd02ee0b0a0bec0350aae158402280070aba07740be844d043e0e64256841903ce0d2464b417d879a0dc481b830d03ba421c0bbc44d043e408c200858d2049054e64a84191b2101160bb800f000211bc01a8139008601143908735035a0d1c0f981e70f7e12b48368399087a0f342268445043a040c4ff80b900e201b412a81e5019e17f439e8421034e28340a9817c843b158472641ad861a001c23781770002091c2a78847008a1d2c39a800f006a15842ab855d0272010c0d6825f05860e6c1e68a5907320d041a284ad043a040c05f80b901d603b406082550522033c115873909d242dc1e88c971f8e0dac11b8f32843b155c72341ad889a408c7e3858d035905de00380350ac2155c0ee844d02ee0f341f08399095a079c1a38fc7035b0ecc742417783ba113423783710eaa28bc3dc803d095a40fc7428397068e19fa022c46f0f861fbc0d682be806b00d41f78db4806b0fbc1f88015026600d41cb84ad06560114186821d007a00243f78177087d087600a8dad059e11342a8821d068e369a1f8c3ef0aa600540998035072a0f341958045061a0fc401e86f1206e0ccc1a38ddc87e3367c1f7c035072a0b161e680b384ea0e5a01ac0b30656011416280351b690b9e256889e806b11bc195804501660b54162800707820e6c021830d006a00f408182e7089a091c0ee82c3087a2964423800f079a1f9c3f4834507321cbc3a284ad017202fc07680eb04aa0a44067822b0e7213a485b83d1a0a2082411042e7820611bc003830d1d823bdc19683b1001e313c1d9843d14b21f9c1a0872f017202fc060823705ce3a6a1d9c46f065a003c01e8445062e07cc0f387bd0f7e12b484e873107320f340e4403588de0cac02280b305aa0b1400383c1073638b422681dd01f20b0c21e800f14b20f343f38341073240c470f8e29163e30e42c78e310996078c06982e7006a386c0b38373846e0562162c2c5002a001c1e0839b061a0b3c01e80090f6e05dc04242cf9b5a36a41298da0858b00541cd846f058a11342378007061a0b3c726423d847a150a18ec30d0eaa09a645d80f0821b1c6c3978268816702cc1a38553065601140868ddd002a0d1c18e846f065a391a198c0b9017e0954067432d861a0364100431d88de00541a38e59000e0c34167c03d05770024100c7c30fde0442086c55301660d1c75540b3821a02cc003855306560114100800707820e6c195804500863af475f8e1f1b6e00f4081846f03e603d43dc87bd0f7e003c81f909d0e8a1cc418d80b9017e11142248255019e1d0415d80eb01da0a4418342bb88de040c01e8b37167612b425b83990a5a0f342fc82bb00e228340a98e8c857f02bc19842bb86621ef43df909d0e6209a60388a4f017d0436059800707360cac0228201021a00040078a59088a09a40f981e70f7a1efc84e8731095a0e641e6846f0b9238740e4c10313fe01c403680b9057608c411b81e5019e294c0e442798476417405f827101ca20f471842698656011400380b3040236d2086c32b008a001c0598201076e0f041cd830d063a03d43d787b5007a40dc2a781f3066a0ccc23683cd021a163c7144201876e0f041cd830d002a150c07a87af0f6a00f481b854f03e60cd4199846d079a04342c78da8821b36bc1f58db081f708bc05f40b3800e154c1e0832b008a0c34059810d068e3bb477783e101f504362a9832b008a02cc1e083b70c16001c1cd806106260c340868001040211bc0f38247095a0e6420785310a22145c28c836f14ba266c52f8103141638aa100c007061a37141f08333206e421c2c68dc283cf11bc16781f2821b0c743d7903706660f840f38ef481670f041cd80b3068e04347e282bf07c2001c189830d0a9e1f041b88dee821b0e6c0598347002a001c1e0830d04020f34086846f06e21d5481b803d210e3a0c2c68e8084030c341cc84ad021a11bc51780f107c200f4741410d9c1e38442c6872b01b2369a059c015000e150c07a87af007a40dc0f9833307c236aa022c09b07820c3404480b3021a154c0228201073212b41348349068e10641b98c95065a110483680cd192509a61cd830d000e150c3d787b5206e153c0f9827884a3150c3d78809089e0942100c0450aa60f041cd83cd040209a41b9c30d000e0d241a38c93192a) (ReplayFast.packedGroup 6 0x5e00b80051ea1005e00b8023800a3cfa00bc023011204dc00b8151001e07220f1c401024907262ab855d000a0c347be8d3918ce0d1c09283cd08020ccc7c0903700ea421a0a8c5570aba05420c8c22f0515054609b8005061a3df47bf8d391bb60114427854f00ea163c7c08f87056a10041f38f8508ee27f2092c419073101161a387c10f6a010e19988b91139008e0448017008a003c2ab855d026e0014021837b16fe2e0c7bf8c671c8a376c0818191035a008c39a87912056230405f821502a211a423983a7075604920d6c3b7012a0e520a8c30d1efa3dfc0598f8702060d1c09b80230e6a1e4405f820f08d211dc7c2815106361ebc81f9037114a0ccc7c083cd07cd054610c8215001e11440a84191845e08dc3828f0282a31d2c39a81030002082413d88c1017e0c1c067847301d61cdc3ff84c480473df41a38f7f061a1f0c39584330666008c2c78f81079a3e141f38f86808b02242ab8005026e01147be4017802e00147c14089802e0cac044809b0736060c0028f831d52086c00a8ddb18ce22bc3db87b50f220c140f68f02829f391c2a88e488113005c0028f831d5204dc00a821b01121e3c1828f0303da376a044c0931c89014e0a7822914e9009e2c68794802f158400b80051d51005e0c88089000a3d4400385590ac200141958017004e3e04002839b00a61ebc404834708360f341cc84851efe2c140bc8c66802f00141958151002d069e3b3817c82ff19b432840bd807a1e52044c089000a158475440898ac20cac0bf808901360644003839b0ab2001405e8f51061a0d1c02987b50a9e3dfc633817904a106462a980051ef9062e0b38081006505fe2b080051d52001c2a980051efa3d440a8c015008b0d1c0228e44828f0d1c022c03d008a03d43e1839b11360cca07ec3470f861edc19988b900a502ce2c787c681470ef40514093861a2cb2032c065200215447fd40658aa615647fb403594ae227a002c035000a158c0328dd50ac6157401a815080cb00142b185610aba01942b38035056a03f40498e0119da10041cc8419111e152c2868c2f0d6e13441a783e71c0611b432088650669024e07e8035000a158c2ae80650126357c2008399083212b40594093806a00142b1800700ca0c34054854f109e11bc07e82b50ac215742c78d331eb23d74200809281fb00d400285631baa00d40028563000e157418680a90a9e3d5403280a9109e11bc15a80050ac615842ae80350b1e38fc7ae8f391eb2040c04983cd145e27fc256823b05c23d6a049c567111e0f9c35b86411eb50016195809301fa21541de8397000a142c030840f0147109c215832901460cba07ec09300ca00d46ea8035061a02a40a38559000e153c17d8f548127019401a832b0126022404d8401077a02f41cc84ad1baa02ce0f3834f18c1024e0598855079a0ef41cb84ad20c611b423083fd0526156c3dd8061056a00a4264830908ae0ca425389fb1bc900a61de8397040e1344014811f01fa024a069c36908a502ce0698065006a051c0598f38828f159c16a82c5028d02ce01a855901663d5204bd09b0686128c04b40b3800e019418680a90a9e159c01a858f1c7e11bc19685590152213c15a80350f763a8c7ae800d03160f340bf80b28317156444783eb0d6e069c7ad417f807a11bc2e483cd07fa0dc40f187bd0f7e122c84e8731039105f60b78372815f05941318160815311bc3e09071015e0dc2032c035061a0194054855d0aae158c6fd8ff71aba001c2378fa507623fe415a840107320e5444784ad083a1adc22088290fce0f9c0be40a980ca00d4195808901360ef41e0817f0c2a0b540548dd502a33d542378007061a0ec47ab40a9806a10040548399095a054423784410fde1e4479c81ed1d4505fe032832b01360ef401a8f530aa63d62054c035080202a477e415d8406063a032c03500ca155c034c5631ea501960328035031615540348dd482a31554069c0351ba901a600385550aa200d423780690322034c7d4858d1f4d034e01a85510aaa001c03480d3020600f423786150456155401a80070aa20544030832b1ffe400c1f0827502fd05462aa810f1ead034e733810f1cd101a62aa80351e7211bc2aa803502a201a408180d3046e06b2069c10308de155401a8e8f01a62c0c11d8aaf0f1101a671a80691c410546237803502a205dc08180d3047606b2069c103007a11bc0038061006a034c1cc84ad08821f9c39780bf045e05720c8c30d03d5043e18683e1021d01a623781ed046e1e2481b872f20620dc405f80692059062e0328615028e0b541e68397095a28bc6ee415d8aaa08ac0c58f2102ba3c8a0c5c5551eb6062c7ae40d3879a040c237803d0aaa185401a80d31e1e3eb408687e7086e11041718fae81a701841fe8119056a0f34081846f007a155430a803506560c340c8821f16ae3c847478a8104563c8c17084ad0726132422083c706121f9c1a080d30e3600c4040806c845709ec45e421f820600f42aa85510c2a018408687e7086e1104256821f1786402c76883750556086c4b7421f8aaa18541708a548323040c01e80f10de212b4260810d1e460b8479041778aaa38fa032c03500ca155c2b081538ac63fea032c03500ca110c0bb815308de0a4c5218ecf1ff63eac73587e7065a040c397800d017e064464241e58206))) (q (q (ReplayFast.packedGroup 6 0x3dda01cc30d0495002e005855d02e1002e710855b1c510016002800b0392028c0ba40058016072401c85631f46002c0e480050086004c66b4043800e010a0e4c00b039200e42b18f508393002c0ba81c9048d00e601c800b1d51091e0ba8013026e010e123830d0012010a123c0390016086210fc21f1dd2157480f421f8ac2156477242199d52155c7be4043868e1f0c3db80428407080c2ac85511f8d080e7e185531f9107360e685590ab63fc20e6cfed0abe407a0c5cdad0abe368a08dcdad0aa6369a03ace0d0abe37e201cc0390016376a01cc00b00723cfa022c519023500e6022813300160c340c5821b039a05440ba80111ea23c0c2ad83051efe1dbc0d28039144a1d6c69c822f00ea0a2c7c041cd808a002c0cbc1971ef9062e00580451f06157c7a840fd81fa3fc42aa901c81fb154c2af8fea81f703ec2a885531d0d03ee74285591d01013e73e85531cfd01160ba8045002a04cc005830d01f61d8402780fd0146002207dc01502661dbc051c03b1cad013e02785511f79013e72b803b002a04cc18686ed207e1bd438b8fbf075a069407a88af009e284c1a0818b18e9011607d80150016086c051804502a2072e1828f02814705d407d8015001600140e580a30aa23df20e5c01502660c343b781c980763912051c21b0f1e07b405140fb802a04cc186817501f603f4004803b0016391207dc175002a04cc005830d039240742a8901f1cfe0eb40d2803b01ea1dbc37a834106921d8438b80fb1921072600a813300160c342a98559203239f41d681a5007603d43b786f506820d243b0871701f6322a0bac00b000a33220b9c1730ac6157c6e341739b72158470041118d921a52005c1110016374a0b8c5631ccd050675f85631f4d04460a081110016072c0058ea0828305c400380110282002c71e414188de0c340a04171801605c20a0c03b057504460058dd30016001c1868171002604442ab85510aa60b047e48ec11cba0eb40d2803b047a1bd43b7834106921c5c3b080fb18f90446009814102220b047e341418026001c18685610ab205041a381f30f721f0c81f8009113a00ec1d68e5a8283004c003830d1d7a39647e181a500760eb437a876f047a1c5c3b083410692013c0a0818b18ed05c60028cc082230d1c10140fb809e062c0a040a9826e0c3412e402383e641f4521400b8046001400585570aaa02a465980131d4502a600585550aa615442ab8023026e00141868cb31d5a3ac475183ad02421134190821f0f6a342c2a7840102e9002e09b830d039205cc2ae85610ac60734009800b1eaa2d9c5b58f531eb238fc6ea8c6108de02a41d881110eda1e3c7ab80fb02e23bf207dc9bf030e07640b180fb1a6507360028ccb198607346688207868e07ae237844d14de07ca0e6c005194e32a46558347089a29641cd8397072a12b41e686f281f7040c07d41738392008c09b800506560c346598eab165e2ccc0098ea30abe156c7588ead1c3a36d40ee846f01523ad408883b10eda1e3c4278eaf03d63a2c0b8c237017e0564816902b041e040c15b817102e6073410c89f483d736d470e8eab03d608bc47680bf1d66040c3648d0b03b227e20f5cdb51c3a0a2c0b280971a16075c1ba8eb3022e22fa0eec137098209ec2c786f7082107260ee81eb0ac6081c71f81c91ba9081e0028cc283d7008c0f58e1d039236d20f5c00519650776011813703d607741a382031b6a15742b082071c2e36b4114c3ad007603d20eec2290ac2091c22681dd1bb9091e70981c91d0908a66e08e27039300ec0e4421f861a00e40f841eb804607ac1a38203068e001465185611956081e090844d0551080e0f981e70f7212b481f867f072d07ae00281eb19c611340ee8ca883e304dc83d800903df0e6c3f78beb072d01a60348eaa82a7054c77841eb8ac2154c65b402380460054008800503d6155466141eb80460054008800d000a07ac0f780a9194907be002813706560c342a781ef0ab6330a0f7cccd0b1e1634652878f19a2086c0f68b03205608bc66781ef197e025c65e41ef82c6305466a8cd3031b063484d8a7f068507ae002855f1985034e70785591c25022667084011941008e09b8005061a022401180a901a632920a2c14504a6051e6ee85511bbd008e0028761028e008c2aa855b03d6377c6528de3034a2a220f5c005039200ec6688ccb043605440514023828e0014011855103d600ec0e48dd51bbe094c6f141eb998633441298ccc8047051c00280231baa37746f1821b089a0c140f78dcc828f04dc186854f0ec200142a9855f0ab2008c6ea8ddf194a37740d2858d028e05046f08ce902ce28d40b78dcc8047072401d8cc30046332a0e4c13708de0c720c9c5591eb105162268a6481a700ec3b740a38ec20c140a28f07034a32e2044c0890ab6154471f8d9f0046391a044c0050112157c7248cad1b3e39340d280a9043607c2044ce3f1c92367c01182530053391c2a98e4c804711bc1a381931176079a00bc46f014d001600280170ac63aa4002801710aa0ef41cb850b0abe158c2aa808900c2028c011855b0f76003463380d3005105460f6906102f9008e011801710aa0ef41cb850b0abe158c2aa808901460f342ad87bb061a054406c87c306660d04194811f08ae0c220a8c0051c89026e07687490f1d022619582d50135) (ReplayFast.packedGroup 6 0x3c6c2ac8f1e81a7064c7aa40659cd61564733405580ca015400b8f510ab63dfa032c0d300aa005c0bb80e301be1f9c3f790310f2201940f68f070ab63bf2032c06502fa3c1c2ac8f0a81c705dc02a801701c605c40a8810082ef11bc0698055002e04dc002830d02ee010406f84bf20da03c4831905f002200341e683d707aa065c2ad8ccd18d6104c1698f90832f330c7ab8d3305a631820bbc055002e38fc2ad8e4882e3044c09fc55f0ab63a1a089c0171c7d040671f85550ab63a02071ce370ab638d2032c0650abe15542ad902281a7001400b80551ee6156c7a740c1846e05f4830820e8127034c7b940558126164402a830d0436041c1178137210e40dc81a87cf20be41b439587210a9e166407180c100820af4065801101be0404781813902ca319c69c8cc9083e0a2c1cd842d1f01037e23788568183015404980c101be3912080c22f007e04040df81651e0504061eb884b016a01c206fc591061a086c0838231046a04dc8439037206a203c82f906d0e561d8c39a80df08de07cc220837110960d341a784bd096a0df408081a304fa044c3cd88a7017104062b6813e8183005c0cb80930182010402a821b0b22038c00b846f097e215c4ab87e70fd21f943f783cf07a61cbc3e7905b100e1e4450e838f13e240ac1d2827304ee08bc1188101027e059c0b18efd0aaa3c12080c21b034216b40de8621088e1b843d440e3861a0992060c01702ee391a049c1e700aa086c09b8005061a05c41df8093002200347bd8cc718ca3dbc23780e31a6e024411e87c10e6607cc1b88341079a0e4403c80c1020202e211ec00500aa05447808567026e0c343c7854f047a043e2c68f7481c700147b7846f012600346328137061a015410d81e702e20efc7bd81511e022dec5bb80010ace040c0878f75047a1e243c790370e5e079483880e303e508f610d861520562c0c1178f79031b06340b140e3817e02e4521834d06960f7c11880cf08962042049c17103ce01540a8821b026e00141868f01060a3dbc3e0873320e21dbc049846f0882038c073858d01bd038e23781f306e211041a6834b069e13e407183e9017e02e43ef82310e7d079e00280db01fb15547b8408f81821fc203ec26b059601f434a4055802e015407e808f03ce087e2af8f8283cf005c7a8808f8b2204dc186846f011e417c81a90870dc61b7c836880f206e16bc220837d06e103f600280db0abe3dda06dc017000a3d3a054c78d088202fc072820e811f11bc186872b20be421c07c873520da40dc50e844103e60dc427c84d9069a0d2c85f4055802e04dc00280fd011e1644237830d20be421c2a780f920da40dc22081f306e212bc1c38493079e032c22a835900aa1fd2047c08f202a15547f2408f8aa6157c7ef405f848215742ac8dc68073024415380790a66146c4474023995e30f43f68d04802f02a400a80230aba3aa401185510ab2157411e80a9002a04dc0028039089a036c6e08347002e12fc021889f0fce1f9481b903f00bd005e0548015004615742a88005002e08f42ac8039089a036c6e08347011d036e52187e7206e036c1a381f281b715442ae8eaa80733b7c6e38ef1097e0d1c0f34023847a02a400a8017026e036c7bf844d007212fc02187e70fca40dc81f80231b86155c707834700be227a011cead0aae3e241a3802281b702a400a8017043e005c05480150482036c1a3823d03ce12fc01c42419b86158470b4039800a00e476e423d8152005400b823d048215742a88e27068e36740f58e24848338a42ab8e81068e36a40f58f7e847b08f42ae85591c5908f674385611c51051e0a3855d0ab23ac20a3cead0ac23e4a06dc0db0aae158481140db9dee154c77640a9802e04dc0548145068e051c06d814f808239120a3c0a902e905167be85511efd02a600b813701520d1c047804f1b3e377c2ae85591b6a378c0a290730085023e0028f73011e034e2ac8f768153005c002821d01a611340a780410152051a10ecf730aa23dc206dc30d00120f6a027c34708de079c027838913ad034e18680fb008212fc078846f01a615442a98e16809f0c3434181f2807300142ae85570ac2404c80b8347089a008c7034017826e013c00b8591074208742ab80390026003c11e83a11efa16441a3840b0082166442980db09860f341ea8d391992319c7c38f81054e14cc366888e847b010437542259d56154c758421d809e005c02083a10b2200e400a8ea91b6a12fc23788788393010425f886d008711342eb4039826e013c00b80410071005e0218005002e155c7b88347011f3dbc0f58dd8802f010c0028ea71ede005c6ec4043800a010c2b08f768087023c0028042811f023c0bac0051edd023e0028175011e0054753408f868e013c09b800503923a9c6ec823d03e6008c1d583a70b3a1ee43df8445100a1e342b886e1026e0c3423781f303ce1efc3e184b70e62002450e80e301ce1f8c05c905d218a023a0e4c347000a0c342a787c103e637620bac0051ee1013e027813702ea072408d8e448393087402741758aae15840028e7b1cf239dc1a3844d004636920b8c0051c85013e0278e1c82371134120404f826e001408d804f02ea390a08dce45002e367a027c04f000a05c408d846f044906c6217889882eb0c342c883a1036105c673d85531cf1028e7b880438aa6)) (q (ReplayFast.packedGroup 6 0x6fc4d68161062e059c06e41c7800a3a920dec3f905b60cfc2a485370a8a0a6c1f584828347040c01e830b03e21e5437886f50b1a06c43a28b4d02d210e413980ec824b166418980a30ace15941858015024a066c0d181bd03861634395870102fa34745a98016837b00f43b7876d0f2a05f42c68f0883470c2c0de81c30b1a068a0e1cb95002e34fa0dec015061600f408180d903e21dbc3788825060a085c0d8846102d20cf437186e1138506c601e826903c905a618586f50e8a1124222846b087200e407583ad074e207a092c30b000a05a409284090e563bfc380817c824b00141858015036234d42008399072a12b41cd8eff02de05f44ed876d206200ec3da9071210e33142a18441056a04941aa847106ad06c601e86f1206205f477f41698ace1664185800502d234d40cb8f670812068e08e815902ce05840b181bf045e041408383cd02760e541cd888c82b3110c18588a5104e201482d85f5002a03742b98143062a196c10881590b5d065e0ec840113f20ddc0bd807e82d30054185803d0ede088c0028f67061600f400a81f10892111406c87ef0ace16640028b6f16e605a41e68399072a12b41cd844101ea11ac1a88a9b07c905a601e86f102060014086816908e23daa0b5c30b017905a601e86f50e8a1bc408180050db604340df843913f203b4364827b1ed9056634b86348147028c112859906260c2c00280150316066c0d1858d019a065c0d7872b023a1cc40d888270e02111411b81590f2a041c40d813b02da05ac0b4821704ee038484880b7024e1bba0d8cf050aa63c2a0cbc197036206f42a98b9b002e35020decb89002e34ea0d8c015032e0c2c01e81f10ede0c141098217037a154c5cd8b9d173206c20dec30b007a07c45c48b8b170e06c60d883cd05b106c62248445061600f437881030db604340e181c708d610e43d483a70071068e7cc85531f15066e1fc82db072a14fc2a487bb0795065e002818b9ed2154c7b141758052390c0ba8e1c83130d041e685710bb6196c35b865082eb001c185815f02ea16342fa88a5019a40d4395880520da20b4380817d031212b4220846108e20cf419f8341079a03742b881050bb6059c32d81bf0d6e19440b08e3a83130c2c2c69035105a229441385f507320e5c1e6839b020a176c2d781bf1c661adc0b283a9045e394433e881a82eb16642b381751c9500e6185803882eb0fe416d8175067e14dc2a28637090505d61fc82db067e152459583e70535057e0028e40828319541688948823f11ec19e404f823e062201cc0f517a203c200bc15f07f60cec0cd833e800b005c01c804f0ac600146f4411b8b22062a002c039002e37b401c804f0ac2157400b8005000e37ac6f8811b1be500e60278563002e05047d18141009e157400b8fbf02ea0e842c88141009e155c2ae8017000e3ef472b83470082102c3e680f5079a0f54009800f1a9a3f0466b803918e905d60ba814188de013c2b185610aae157409c8017000a0c34003819702823e842c8905f20da215c7294197832e3f0c1038fc8832f01d41a381f30f7a1f3c0f58fb90b220e8472e813f80820c8a03acfc71f6616441d081c91cb1013e03a804f002e36da03ac075009e005c75d4075809e01d400b8ebf0ab2156c2a88ec11d6e081c75e404f832e01d4027813f002e3efc2ad8fa2827f013c0d18075002a04cc00b8e571f7e15441f18fbc80cb04fc032404f809e01d400b8f3901b7156c7a1404f81b6068c0998015009d036e0d1807508de04cc00b8203037a06c400a844d05be036a0dec5550ab63f0a0d8cfa70aa23e920d1c17500ea005c0028fb50ab2156c2a88fb91f42081c7d9407580ea005c6db8075002e3aec0028075002e3ae470f846f0b22001c1868816834316442a985551d823adc0c5c3a1039101d60cb80171e7e0684099830d00ea062a0d0c0171c79065e00b8dd283273d1c2a98f408317005c0028f3c804317d401040db88de0c343ca854f0f8241c41b883870881015672e85531cb1005e00b856301b60154754401781b6005c7a841718d921a5434682a50d6a09fc163853905da19d41a140db80aa036c0b881778ac6156c7564171802e036c0bb81138aba3d52080c1710ac6156c76e40db80aa04dc002830d01b6158c2af8555022604046de8591097e01042a7889f10a6277c838844307360f341ea8857065211b42cc8dc51b8e07746e48dcb11320f9c30486128203044c08080da8227036c2b18055026e00141868ea70b2208fc002805501b6158c2aa8ea70b2211bc2cc8137061a153c395905f01f21f0439990710f222134221837103e62b2c22083cd068212f419484411c5638c413c8e2f03620f9a06dc0171baa04dc18680db0b2208fc089417780aa005c75141719fc2157476241018ac601546ce40758b2208fa02ac01700aa01d46ea855b1bbd038e6fe85591c0101d602a8ddb01c601d410d8055026e00141868dd90b2212fc02081dd0a9e041c4ef9071045e0f5442b846108da379c6f0909b1bc9038e02a8d9e80eb015400b8137000a0c3403a80e30abe38240c58591097e01042a789df10a6227c83883cf07a60e9442b846308aa42f45898b170f4d038e00b805500ea04dc0028df71b46010425f8591061a153c4ef8853113e41c41e783d3074a215c2318455217a2c0457f87a681bf) (ReplayFast.packedGroup 6 0x29c0518e1d014e00a401283a10b2204dc1858015006a33f40e4808b034e38ca045c3a10b320c4c2b385650b220c2c0ae8e4b0bea022c81a828502ce20b41c3909302c1057620381d9146a057c0ae807a83930e842c8818b802a2efa0afc40703b228d403d802b80560cea053c025026e057c25f8958805300941d08591031600a40e4807d002a0892014c18b004a0e842c88029089a033c0008bcd10c238743da8471014d062e01283a10b2200140af81c9031507063a380ec82e306fc24c40e1807e033e58c8461067a0cfc1a083cd10bd028e25f828480fb04fc07987cb06822c6a029c1bf00a30f340384035807e2efa012c0e101461134185803500a2004c007802500a6043c09b8b7b16ee390c7ba8f01107208dc560872b01f2227c398810704e609dc072870108ca085405b902d019e0704244405398ca0274663402580a2003c009803501c2155c051844d0c2a166418580251ee201f42c78f01198e3dec11b80531ef205c40ee84ad04e210fc832820e80a711c402941dd8aae05c4364868f09de07c42678533078901f607f8e430c2a04dc2cc8f79113e077425681711ef5009603e8025038711c411d805393de23b2012ca6316f23de46328cc7030e26fc0b181d7048a0094029407d8aae3dc2028c03500fa043c01a80a3089a01f40288f75029b04dc18588a501f240fc501407d806a028c226830b00a2089c20381a31c86036469b4051800a3d7a01ac0e10aae028c2268599062600d404b814d00a2004c00781e30b1a163c7848b950386333c6368f9d046e01840d6807d1c96182c08182d907ee013c4d689790b3a093c4cf81ab04b5078e02880350146113406841bb8732096c1cb41ab88f60d9419e40d1826e0c2c0dd80d1035d0536189859901c200d404b80510026003c0a6858d199e0274636414d80a2003c01a801706261664070809701461134185810d029a31b2086c137061604320a6c187137e058c16681df03ea081a086c8a50376034607c903f08c22c2c18d4051862616640708035012e028c22680510b1a0342028c0350626166407080970146113402880d1838604ec72540978aae0fe416d81d106760bc418185b50c26076c2f74035800a00d404b80d11c82001420480e10aae028c226813706163d8c7b38eff114a17d456081dd0376227c41385af04e220bc7b640d1800a034404bc03501c2155c051844d0b320c2c002810d0026003c0a6858f198a39046318f6d056a078c03e8d350356025c364804b21a217b40f9c2cd03b507c615786b5056201720d5cf6b06ea093c462414d800a390466280050299065e081817481ff197423880fe82eb2d0421f414d8c2a04dc0ee80f9113e3db423884ad05c23daa01ac0e1000a00d40a68013001e05d404e8cc482eb0014631409d949a061c4df8163059a02740ef80530122228c012409d830e06ac0fc8a75013a00ba0a6c005006a034620480a3089a3d9c028c137061605d201ac005021a0004009800f198a03845318557014611342cc83130616001415a90d102be00d42c78b7118c63db40c386cf00a6053401280d106d600bc1b78051094a02b201ac557032e04dc01a81f3079a07c20f9c0051a6907c6002810318c626fc0df8071213a190a092c0051ec50436051844d000a0a5c200815f027634d2070c0a3024a0432053c44d014e11840704169810a0c12092c0a3026e04940b48ea68147028c2b08f770ac2155c09b8599061607c40f982031f3216343958701002e088e6a081e71e1508463b381e684070fe416d8399072a0cfc19d83030a6e151441486131132120a0f9c1f10ac2155c09b83130616074400b81f3001e3e642c6820303762c940cf8c6f040f1c1453a822f0422041a101c5610aae3e3200bc5b5002d07ce09b830b1f3216343958d4101b239320e8c3f905b6152452681d083e315840f5c0051ed106ee09b839b06320b9c1cb41a38fde1edc5ea831e82eb229444f903f05c905a62cc8313061605a40e3819b03d5023e14c81bb08c20f3421e87e70e361cbc03680b90102023a0b4c599062618542b281c703360ba4140844d03ca04ee185803d03e104962268005002a029c230847101c21ed4042831f06820cf47af410d821a387208ac47101f104362268005002a029c230847101c21ed4042831f06820cf473740e184361e3c423830503da40ac311822f0cb6195478640858f6a41c408a80848147001c0ba80a3024a3a9c2cc83130ace15941858015021a3c040b7823702fa276c3b687650ed640c4399905b100a1e348438aab041e167c07085750ae62bf405b835306aa02c2086c30b000a2dec7af810d1a6e01fc7ba858d0bea229481a8827105a022c0b3816102c606fc11785dd0166206c08386b71ef609c409d85b10d1d022e2c6830b01ba05641a082dc80ff20540ec828b080e022c03f410d802a0c2c01e810301b21dbc37887ef0f6e0c140d18217079a043423081690539068e10b801506161bc4397833f0676089c2308341088a112422080bf0a8608a425b8209074e207c1e44125800e05d4051859906260c2c09281c70336068c0f5c1e51d5e163439587011d16079e11b8c0c8347068c0f2cb31002e342a0d1c3130b32066c03081030346003c00983130b32066c2b38b311d5e32cc62081ad0c160b642fa830b079a0fdc0828119009e)))) (q (q (q (ReplayFast.packedGroup 6 0x9c413d8eb503863acc364869504861a3c28580f789de133a068c039019f000c063c55d1c39022e03a8039803e005401c808b018e010404287610f1e066471e40c7811600e400f801502660c2c00280090ede042c0d187610f1e066472a408b8006156400f80ab011600e400a8133014f0c2c053408b80720054099801f004a0c2c002810b011500e60018559003e113401c80ab8082393201cc189089a04cc0018559003e0c2c01c8e4d1a8212fc03f8f9901271654094403983121124222844d002a04cc0018559003e0c2c00486f50fde1d1401c8bb31cba12fc08180aa8073005418581330ede06242248445089a0c1410b8015061604cc37a874500121fbc0018559003e39345ce84bf0206215c01c80eb08d6024a04dc09b041d02360308eae810b00043da9071051e0c82011c00904ae1caa001c1690ac2155c042811501a2003c0098001003e0dec01280030b2e04ec7cb8e491e863e4c7c48c6b199a12fc0e18f9502d607742098271032d000e0b48085022a03440078013002a000c000801f004a033c1cd839f011a0acc6578c3d1a0a008c04881490cc502362b08e49097e040c21f81750fce1fa43f2872f0e8a1f3c40380eb0baa0a440f483cd0ea203dc19f873b215621cc23080bf066202e4063849d011a3f241108622811b09ec1048f93011a18920b4c0d1002a0094756408581a2005404241478b2a0f744ef413b8b2a3e42090c25704b1034608a80070242007c012830b01a20af425f837b0fde1f5442b8461067e0f342ea8595082620547c8412980c241c45f789de8243045400f803f004a0c2c00380090dea1fbc0d18745088a112406884bf0206215c07680eb08c211ac148833d068200a41d1839d1722207a068c0251c9102ae42b80ed01d611842358291067a0d04014809387460e7440f408f88fa100c19f40618b2a153a00fc01f004a01842ae8f7280c300942ae8f43004a023c030801301261134189855d012e155c7c481c3199a00940078b8f1f2231ac7ca81ab01a2035c4d340938272051a047c061002e15740128d3d00c2023c003855d004a06a4724408f82720216012816880c300142ae8192803f04ec03080151d4e005c0098015004a021468b8c9d0ab2007a042c00f002600540008025062601d430a844d010a38740818cb3000202ac38183c1095a0f3421f87e70fd21c6c3a2806d01d602040778058810b38a42b28c4b0206023a03ac025028d018609d806100ea3a9c09d806100ea04840d187630f22021479e821b03da050c8158167045e058c7804085804a024a03ac0171a16005c0c18559025202143c78d411a6207b403a8d1c8253005c0944183802e009469e4061827601847538121026606a47214121804a1134049406180c2001c0128169024238720b4c44d028d018609d8061052e0fe401280850266048472485590eda392c7268e3d03ce086c0b48e32821339742ac8e5a80c31134221813b004a060c0d38559035e3d1c16d8133061600f43b7876d0dea1d1484e86f102061124222844d00c200940d88b9d0212088a0d8c44d1f3106be09782f9025a0bfc3cb41a7804a04ec0c1831303363d0c099830b007a1dbc3b686f50e8a427437881030892111401281a703ce2e3c5c88f07021306c416c846b08720f3401c80eb021201b20d3c0251f21060e2268e490ab2393209dc025000a04ec0d380150026003c76a8ed7196a31142ac8182834f00147af80051e76062401280e10ab207ac0028ea5000a021410d878f02d207b477f4193804a3d9209dc13b000a0054752413b800a3d7c0038005031204ec0908e548277001409d8e408313001422681150ab23da208ac02501c300147b2408b9ce6156473a4075843605a202ac01f193d0096012819300aa164479e405580aa155c0128561032601d4003808b061606bc0d3811501c238f408d8fbb1a9606ec7db85f5114a062481a41bb800e0722070c055004a15840c981af0116069c0708f3c835f01540128561089a3d1a0d4c30b1332068a0c4c0f9105a2014230833d03120cfa0d3cfb9037639720c9c08b00aa00942cc83130326025c1b641938116005c00380550ac200941858193075e069c0d741938626166402a808b012e001c2b0802506163d1c2268e3d0242004c00781150352001c66c8bb118f6064c7e641c9853e20520ddc3a1097e04fc3e587d1207e41b418d8bd1087506a645281a781f2227c81f81a188c212b419e839706820e6c18d419383560b9c0dd40e1889a0e840704121807a0c2c4cc81ef20f50156012812100aa0e842c8830b000e387c822813e82d72054203847d054d048602a8591026600541d0830b052a009471e4095884a025202ac02500aa3a82050c58d014101560458599062601542b38565004a3cf401281bd1c7a005c698802506da047600a800702d5022e012808a81eb16340ac811c81af06ec26584c90351028641890cc80ab009405085910742035c00a805481af387c0d08ebc80ab001c18582951c3e035c02a40a1804a022c05080151d41028601280a11e79029e00481a280cf019c14c40a1804a001c1858e3d0326113409081a307f62664698408b800a3cea014c03d01e9009601283a10b2204dc05380a3014e0094014856107421644726844d019e000401f80a1044e05342038e4a805300941d08591026e) (ReplayFast.packedGroup 6 0x7e00f8a35013a08140ea4055826e0152063c72f0fce110203fc137113e01fc40d40bd91e21912055c123024e02da053c4bf0ba9028e25f87ef0faa2fbc2ea409d880e20540ec815f067612840fd8378812f11c411d81370df203c4398878d017e039482e4093847611c442b810315690216081849880bf153c838805e80ff039c3ca407d899e006202fc857097e010402f4063820603b2030c9bd1f2d016609b805880bf11840aa833e80b70bc429f82f90506078202cc1950e5500d601e8103006a1be202ac4c104f600f408181c10df1010e0a08650806b1cc405f4029800e037200fc40703b217ba00ac1350179003e13d8eb4800300140008dd7001e00046e9400f801e00046cf400f826e003c020801f0052005402180588053007c007800100b2046c6da855d1bbd007e0078041026e00040148015003e00d46f185591bbd00d62c883a100f9007e00a800100c2007a014c00f026e000402f85910742028c01a8dbe801f0164031844d00aa00a400b80010616003c00a80d919d1003e007855d00b5018e00780010ab2378a007c00f0002377a00fce0b0ab23832007c3130b32015402c800f0ac2025c00f40298fde1edc21f81a10879007e0008de10b1a378c226810d003d003e02d825300020c4c2cc819b1bc2016c0078dcd005201766ee85531bc500a62c68015062616640cd8017026e0c2c2b3801f0aca05640b3816102c606fc166810503be0f3418182d8801f005400b813700020c2c007816f01ea00a202dc0011b6901660008dda80ab00046ec4043889a029a01ac5611c19003e09b80350aa638640078cf6806b04dc708800f19e100a609b830b0b1a1cac00080d919ed007e2c6814c801f03643f94001800a00047b0801f00023aa4000855d1efe0c2c000800f00c600a42c883a1046e04d440d872b0a9e391439a87d300820e341c783cd01ca0cfc23080be80531574031800f026a0004189830b1ede025c00b8f811a7216341084013911e0f9c2898482801f0004007814f001e01640008029007a3912007c0011e06004c02c8001003e3aa42ae8f7f0b220e8410c830b000e3cfc0078d39004e3e04452888d207e067c5fa820718cd009e2ab855d14c607645f3400f8002007c754855d1efe16441d0830b006a003c63381871c8a040c04290868027016400080270026003c781801f00020c4c75485571ede332463381d10139009e0008f0300b2001c00083130616010c2ae85571ede3dfc0e880268087007c0008ea880470e6c01e8022804b289c58240218b1a008200fc01f00c5008e02d805d010203bc036837d01d5007e0218615002a04cc09c830b0046016400f802503da1e243c790310ede05f401e803b0082087400b8054804b007c02180590c2a04e4000807f007a00ec020802500a901fe021800104360054099830b012500e63b187910331008e021821b0c2a0054099813906260c2c2cc856500b2008c01c823703da28943c78787034a1dbc82d80550286005c0b3816d003e01046638a7718c900e6021802300b2086c00a80010396007c69c8f03002e01fc014808d008200e2011c0590002008c05581ed0f1240c40f38b811ede0b6c7c040ab8436005409980010616391401e80938ede072a046c591021d00e61d08038810b058c0b0822f02e1018e0008f3e80c30e842c88bbe8087007c000804300b20184031800280eb10141fa830880c701042c883a10266062a030c0590002000c2b3813900020c4c2cc856500c216347b78001037a3e02030c001023a3dbc00080171a71009e0138f8080b300140008f60808700047be85531f0500e63da87d313e6150a001c0031efd00a669c8025802e3dba011c015026616441d08034803f000472240038ab23e0a000c063089a00940148039000615442ae801f06f60c2c00380230002004c007807500861fbc838879100b20184750855d046e083c0858eae80b3001c0028e8d1d22342474b8cb1187e070c02c8e9d02d63a6203ac025019d008e0038063089a007c1858023010a04842a74023800e018c226802280c701d4012c01f004a113403180850f1e01040148039011a07b471e408d889a0054099830b00c2022c1138d1d080e3c22045c0051dfd018e012844d002a04cc011c023003d00960018559003e02ac00a8133005200e400185510ab2007c1858005004a022c7928d2d00c6089c02c84071e69022e099876f0eda3e340be8f4680c7007c01284bf002a04cc01480390006156418580051e4a018c78880591e6a205423080f080b312fc0494025802a00e40018559004a0c2c71c80fb02de276c7a3402980b21134014801f007e000c08a8029019d008e185802320f5016603a8029803e00fc1858133002a00243f78029089a10fc83d8381057100a600f803f02660c2c00a876f0eda00243f78039000615442ac8025011a12fc0d9801f007e04cc18580150df21d1c01280030ab2154401c876f0eda023425f810301d603bc002808b0dea427419e833f06820f34014806d07360e8c040805919a102367428e3902fa0422045cf25202205f47d840398006157400f80390116010470e408b8072000c00f80d1011615741858007018e010c83881c71a1601fc04640d18116113401c8003003e034408ac4bf020605d425f80070aba0dec0a38eaf1d42042e2a8855d1d56)) (q (ReplayFast.packedGroup 6 0x1d7c838878d0882083463080cb01ce38fa033c0c9047608dc11781350aa615442ab8001000a3f447f68ff11d8e3c5c7f9821b00ce058c0b28c810afe16040df800d0ca60cec0ca86b70bd20f344198fef0b1a1782064c00101923d4208ec0011ea103260b58135000204740ba8e3f0aa6154400080c908c23d5418880011eb229f43c7878d20e204ec42b8f57006a3d3a064c0c9067905d600080051e99047600080051e9a05ac09a855100023d54006811d0b2205b406c80a282db000471f411d801a154c18880011c7e3d647a7821b002e047401e8d3282bf00f40af416b826a155c09941699d9a00d47624111811e1b2404e811082bf021409b4159897e1d0a09ac0011ea504ce0008ea2805b0cec19f8399005a0e52098c21b025f05e4006814281ff0c4407f407d827201f202ac31100a904b6203833a825706dc0fe82ac81870b24061827e824f13b428590b88237142c26483ed0031043610d81a513e200445114085807a0212085c58d028217d484540918a66042a022c0910089042e1fe888e82130714674407d821201f462b410982da05bc64a40fb838a0412074c3ed15a1035e50c810481ab0c4430b81270ee61a1a013c02702b900be1dc83b507ee00bc08f801881a30c4409d40c986be0d9c63040c5867a042c19d408783ae27e4168816480e7157c2aa807280ef08ec03b402b818a110c6ef80d51e0e00047aa845b013e115c7248f4301a23e4c7bf80d71f1200047aa821b039e3e5c0158c6b001a05e40ca81570fde2f7c064402b9efe00ac21e8a4308c222c47b2402b9f123dfc7c981c31f2a1f943f788070f22188c815865b045e032432981650212144c04386cb0d92077c015848081af00047aa85571d5a035c21e87ef0f223d0c10d902b032a08bc006838518d5035e230846f15263d9206ac0d51f1200042aa8f5481ab3d0c0628f9300023d546ef815101a3158c75640c9845e08ec83c8f9504da1952062c00108ba3d52061c2eb05ee076a052c4f506c5025e17b82fd0459021e16b817a81071b242f6407f85d60bdc0ef407d9e6205e474c407984f631ca03ac103213d018684280be80b717d4043812080af325c624821b18ed01261b38032806326f403085911ef500ae0248031005601e2027c6c913f605fc313801909920d8a004c009021901260048074808f002402740398012035a01ac00905b500c60048434805b0024016402f8012035200cc30900132c8400c807d00122be40b5812d02620cbc0178133025600c40af811b079a01e2018c03116e1002600c85450a6e00c4243807d02d604b4098832f005e0024023803515f204cc5e58039174d00d657c810302d604b4098832f02660c3423b80e9023605a401a83cd046627340958131119e04bc47382f9060603240dc8962808f2be4004810302d604b4098807d065e00bc00c85450a6e00c4243813302562f74569830d01d2057c01a88cf0092020c02389a1156e258c07d8a4d02b1002657c816b025a04c403e832f005e0064018813315ce2bcc186847700120804576402f805e2c8201cc311012d00c629b85450032120c19e816b0abe158c19381ae805f00ec55f4019803200bc181854902d6156c2aa90d10abe151429b853f00b6133c44c80f107f2120200cc02f05f214fc0b5855b0abe1ad4178801906c60a0a017c0d10c6e00bc33b805a805f0c0c2a4816b0ab6155486882f90a7e157c35a854505fe19d42b1822d026204bc0188163005e08bc02b803915462ce45d58bad176205e42fa89c713ca18644f14057860615240b5855b0aaa434417c853f0abe1ad42a282ff0cea158c57c812d025e2d3c5fd8c0517e62acc2fa817911d624644f289e3018603140524039826600e45a48b1f169616340d78b4508860c4403f40398266086c5128157033e015c01c8179159206945f64039953206945564031800a05ac2aa855b0ac6157c09982ff02620c0c0978167033a01340188bd717b62d0c5d38bcf17a60d0458280391049034617882f904fe006426384ad02d615542a282ff0abe19d4124865508c204cc5b080d1170104ce0b581750266158c0b541339662004455f41158b1a048a074caf902661d1c08180e9022a040c5028134829b00440a64175826204b4197807c82e340c4090415982b22d6a053c3dd0b2a029a0b4c30d02d1047608e8a6c82d700045b4405b8a6e016a0b4c00907b1057e237847717d1056611b8bb480fb14dc17c853f05e209fc03e40fb85f20c0c1dd4007800e03ea02fc00700bd0556003820a806b001c01a40dd800e03720a7c00713310536003903a81b3001c06c4149800e06020a3c0070f29050600388a4820b001c082413b800e20e207cc00701f104de00386f0826b001c37a4133800e1be2094c0070e55049e003905e8247001c2a74121800e421a08ec0070edd002600380088237001c3aa4115895a09c400c410fa0e21f4c179410d88ae116c184410b8a22120a084c16303ee059207dc3110edd018e01e8062818f031c07d84bf09823fa207dcff509863f72063ce6d1cc612f4730407b80f638c471284bd1c4501ee77584c309823b6203bc471018e02fa022c077008a01ea07bc4a70cdd03d62018a6681e327ec84d82670aaa19d2077c4bd0b2e1a1a06ec03f028d036618782bc81a30c4407840cf807a34ea04ec0f70d1d) (ReplayFast.packedGroup 6 0x9ec117818d1ed9008e01e8103000a002c2af8f690aaa156c2b187890f1e1e2c38d872f0e921f4c84780511ed6013c4fc81bf03a601c403583cd010221542f58f5f0c2641342c8813f004604ac019404f8d6e1b247b6858f0d3213043434049800a3d9c005855f000a012410d8f688093001402483111ec10126014858d001600147208f611bae34d4081811501ba00f402c81070e3e3d7c008822f198a059402988548073001c18240298016156c070401f94122a8419d401b801615542ad8005201e005c6c7401580161554002900d002e360a005c00b0002006a005c14d000200a400a80051e26002c78e80351e2a0124747811d003e05e46e78e35020612fc03b8f2100ce018c3a2874b0f16028c4f8859101bd00a6024811d0622159c005801f02f2000400280291faa3b0c0b78df51cbe08dc0a8817d020600f47eb876d2062276c2ac8733019604840088fd300a202fc63f859119b602cc7ec84611f9e06b47ed86c90122013a014c049023a002c00080291d9a05bc00f81790622002c0008dff1cd208dc0a8817d020600f40bf876d2062276c059873301960484008900900a2320c2c88cdd200e06ac01c8fe28053007c0bc8049023a002c0008035010a01940b48fe71cc200a40b7823920ee11c4081806080cb007c0bc83110002026c0538da302a205f40bd8064814f05bc188801f02f2000425f805f0162164470180e30472032204dced11b72024c7104085806a0124000809b1cc20214138827b02223fa204dc0011baa007c0bc803f014e00d4024811d000208dc0588e210286040c2cb809b03263b4a058c237007e0c44000816f02a205f44ed876d0ed6003400887330e9241c4087878d087e1644815820f00ca0a34109810311820c1c07540a7806a012408e83110002031c0888271010a12fc6d18e21046e054440d859100c90216005800102d20304014406784e209ec0888f22809304e408e800b000205b40ba8f57022600d40b58f4e8053002c00080051bea37fc01a8df6802b00540a6401d854a0dfa00ac01502ea00a4024801d07f2007c0bc8189007e00047a88e3f020612fc03b8f5b00ce0564527809a80cf09c413d81111eb90146238823b017d01261e68029823a005400e814d003e05e40ba802d031200fc19f8461000200a43f487451c7e040c25f8077045603b47ad81931eb900a6230800110ae38fa00ec181001700047a8816d0002002c00dc1870299002e000801b00a2006c00580010225002e02485670c2a15940ba8067005a0f340058311003e05e4000858d027604140948731037e05840b289bf1baa059c1178c610206053c014801d016d019e0ba800103063d3a028cf590ac204ca024c55d0266006e0008dd5029a014400f8179001605d4188801b02ce058c117815f010a04f43c4902a80370c44028801f02f205d400d8103007a1c6c3978809010a01ac0388231082a0f3419d833f068211842ba8577017217dc2e6849d028e052400885fc803705d41888183003e05e400d803d00021e2409081370b260034008806704763d3c7ae804918c101be0d5803880cf29f406940518036007c0bc803d001605d41888001037e05840b280d302ce08bc0c18f4f029a086c53e80f9020e055c3c48c610b26173c00888091eba428c024ccc3007206ac7ad401b8272159c00f8179007a002c0ba83110b3216342fa85650c2a0334091812101ae1cc40658809002a040c00d81bf02c205940b3822f0aea15cc05f88c1092611c4058401b9012041404283cd045e0cec0b18341160d00560008dd480170534000812f1dfa05d4188801f02f200040e2800b0b1a2b0c3848129213a1f3c0b3870103ce368c01e8015014e37dc01683cd020a01bc09a808100360124617400b803e05e40e283110002002c38481290e02079c6fe85510aba04d40b78db8801705d400085951baa007c0bc81c50002019c0f381510eda0404005871f005a00f40818050825f0c440008197025e1634069412f803e05e40e280010e1204a438081e702e638040b7812e81bb12fc06e418180023d5a00fc14d000200147a6811d0302062c0008dd500ce159c00f8f57030638fa0cbc0011df906060c0811c832709c408841818326065c00080050302397a0cbc18b061e065c2c8805f0326062c0cb859103320c3c0008da3029a05c40be4199833200040cd8da28333062c0b58197832606640ce819f0ab2065c0a6800102a239aa0cfc0011ccd067600081350aa2399a0cdc067029906660c98181830205320c9c0010326044e75180010225064e0c9816c832f00046d1419383160004002816b1e99062e0ba8017031300047a74181800206040ba80171e9d060600080051e9a00040c0818780ce37520c0c0011baa04740c185670002060400f8f5683070c442ca805e803f007c77e4181862205440be805f0eda16442ca907110ae118440a817fa00a15647ff417ba06216440904179800234ca097c553026903e609780cb0ec1035e188858d028203e44028461067a0cfc1a083cd01ae2c120b5c591028505360008f3882870c4402f40c9851229f2033c16b019208dc11781350002019c1c28efc81cf06940a6406780ce032411b822f026a154c0008f59000200147a680011dfa086c000816302ce160419e846101ce050c0068c6081cf086c18880010ec2))) (q (q (ReplayFast.packedGroup 6 0xc6ed8021000e086c0058555004a3e0401a802700523dbc7c285910705004601f8021000e000c0058555002200d401380290046164402b80f30ec20d840988044804737640118f78808b30b40118c708023000c10d800700420c440128de100463e6c01f800b08f23e74008808d01d200b41fb802f008e0e5c194835d02350046001821b000e00841888025007e11e47ce8de100463e6c02c805f001a00447ba8c6d00de333a012c58d0282041c402822f02ca058c0df8167004a041201fc3110042001c10d80030016157c2aa8d9f002a008c7258e4f0b1a0164083800d045e30ec0b2826f029606fc022402b91661034194842b013e0132010c00b0ab63924005855b1bbe002c2ad8f7f0042001c10d803f009200aa021c00b01d200b41fb802f008e0e5c194835d0672046c278804300e602b2015c3110016156c0158f911a7a060c01e8f7301f200b40298c6a8093002c2ad80171f22060c7b9403f8046002c2ad8f9480471974238823b017a2c0a010c0070006002c2aa855b006a009c01480151bbe3dfc7b98d3d01263e5200ac003001615540138029007d001e003821b0006002c2af85550ab600140118f651ec20c4400a813118c600847b3840901fe041c7b5822f02ca09bc0df8a83008b1adc02d402183b2021c51a804502ce183466240158ebe416c3c6814114fa06447b34007800a375a001c0050092001c00a81511bae001c00a80490006018401a8017005a0f340a88de102120082030c061000e0054024815100060c3c2c88d9f00be376a030c007009200540a88dd8802b005404540558d32015413d90a0802b38cc6e680490006005453e878d1e06034403080351e110186024801514fa1e3c0018f0100af164402084bf021d00560248003000e086c005822f04763c0c18880150076118405a833d067e24bc458832506ba015c78085910306010425f80a301f21d2c62d8c5701da426c0314057800e01240018035002e0e5c02b84f103fe304a00ac0070092086c001800b0aaa156c18880150076018478085910306010421480a301e603e41e6879106b6316c62b83e713e2018e13d8c5c80c3002c1b088b106760f3428884291e5206ac65d8095001200641e18328807700ec07340158092000c003800b0aaa156c01a801701d200b41fb8047003e046402b801506c20ca40178f0c80af086c09880f920b600f40a08d2a802b00d462d8c57183600bc2fa810306520ce44d8400780161554782804900ba07b43c8800300ae002c2aa8007002a164403180a31ef9005607e800a800f012402e81ed0f1240c438d878d0f1e08dc001805700161554002806108c2005401e81e7020601948068311000e032c0088c8919be215404a83bd079a0da41cb806d09e2020419740658092086c0058555006a22c403e8c95001a055a00ac00b0aaa0054188813b00c600d400b8d9080c7002c2aa812480c3012402e81ed0f1e41c43c4872f046e015c05f8103002a110452b805700ba01240f687890e5e08dc05f81030f1e41c43c68003001615541888441027612b40728397021a0ef4044405d801615546ee40578016155472340498006002c2af855500923ccc74280050016157c2aa901100ae405401a8017005a40946c983cd038a00f402e807503cd015e005855f0aaa384c2c880050016157c2aa90110ac6407411b80a301e61e4406c83612056003402b40498006002c2af800500923c9471c8f2d00c23c9c2c880a301e60d8462c800d01b10186005855f00923cb41888dd11c7200147928003006a005c074802d07ee011c79a8d2d022a00f408187330196014462c8f3700a70d8401783288093000c024800b0abe39fc18880051b5a39d40be9031024216342c88e89006a39ea024c049009f087c005404982de000c005855f000a013c0be823700921db43b2876b08c211c42328733100a1e34055902b041e084c10b827700a60d0419e8f6880a715dc2ba86e10cca17ec50f404f8622000c005855f000a3814027805f1c1200d400b802d1c3233dc1e680fa809f16342c88e19006a3822001c003003501260be82370eda1dac39990710151006e005855b0abe3e4a001c00b0ab6000c783800b0ab605446ef40038006013c00585550ab63cbc707800b0ab61554002900f03da08dc3c4878f0e5e41c474080490196324c4588461017e215c081801a8093002c2aa855b00a5000e00585550ab60124001901880a7010401e801b8036404a001c0530005013e00083110092013c0e640538016156c029404f8622002c2ad804f00a70544705404f86220512024c00b0ab63caa01fc035001615542ad8e491b3e39147238e431c9e164407f4029843600d4005855b006600c40148e511c92391467e8e430d3212f401f810f0f1e211c4338a7d0c4203bc117865b017500a6014803380162ef40478009006a15542ad811107ce0dfc15082a3054a02b41b18073024e27ec19c83288053002c2aa855b010e045c01a8287006e00a46ed8d391ede3e1c08184c304f62642014c00b0ab600c410d8029006637647bd81030982015413d90a10d323dca019c21b0016028c0798791032a0d844f8800d00f100a669b8d45014609ec38e40238016157c2aa8005005201247208f611bae3d8c7b48d350622086c01e80f90072318c0088cc500462c0c4f88a7d1ed6) (ReplayFast.packedGroup 5 0x3c400c83390652049c052401b800e005401a800b0006158c00d801d004a020c0618110804b093c4bf8021846e08ec74e401d8016158c00180350036004c2aa855b010e00cc010838b0d2a007434640218016158c0018035003600cc5de80f50012004c00685550ab6049c26784ef065226944dd83610b5a008417a896703a606d200dc03700f626ca00ac0150016000c2b18ea8802b005400d801f00460004001800b0aaa01a2011c311001a002c01285f50282035c30d861d100a110c2b883010215007e001800b0abe158c758401b8006002c2b18eae802b0054001800b0ac6387200ac00b0006158c00a8041007a006a00ac0150206002c0018563003d005600580030ac6005400fc01f0037079400d401f801a000c005856302d63aa200dc0030016158c75340158016000c2b18eaf001a000c0058563002a1db40f38e950622045200ac0030016158c3998015079a0f7419f802d08c23a4c11b80be802b1c7c001800b0ac601c40e28e8a801b000c0bb800a8007003400280031e75003600680031c79003600a8003001634c400b8f3d001a317c1b0812d1e8a060c79f400d8006002c2ad8f43002a34c400b8f3d0b22003406c80a31e7d005600a80030016156c7a185911e7e028c07980d906c2003462f4015807a000c0058555002a006c7a08f3d1ba600d401681031e8a0f3479f85f501420c440df81c502823bec402801f02c227247a4401b81b6002a00ac0030016157c7a34013977a15542ad833f06760d74009401186ba047a003ca070232146419f40038016157c0038e4d000e002c2af80051ed2001c001800b0abe006c0088015002e007c01183111bc635047cc8f9f0206045439980508047001c027402182ca02bc0c782ef0499007e01683f7001603a400480170abe15542b18043005e025c0c28329045a0d8403f818e802b3e0c7bb81831f310046003800b0abe3e0c001800b0aaa009c003801b0abe0c440088591014603cc6a0814f06c200346374011800e002c2af80351eed001e0058555000a001c7b18015003e008400880070006002c2aa8035004e00a47c78b030f1e41c47b8847110ad005600f80070016155400280151ce1007e003800b0aaa391c003800b0aaa156c7c480110622001c0058555000a3d8c7c5858d003e005c02f8f70803f0014003800b0aaa3d8c00883110436000c0678039007600346658c6906c222c400f833b0a2203a41de804706510086003805c803f002c1b088b1067614440154011800e002c2aa8f7c800f002c2aa855b000e00840088ddb1c8a008c1878f6f006a005c01683f7003e3e0469c81190bea040c44940238022)) (q (ReplayFast.packedGroup 4 0xd841a0856302ba00d40018001002600c40048ea91d4e3a2c0348c41097a055406a823710d500267708e9f18a23bcc187823702e22c9a003c007002a00d4005800d0006158c75385911c3a040c0a18d12800f001c00a80350016000c2aa855b0ac6004400481d505de0bdc13f800f0026100c2f1809d0d29004600a8035001a000c005855f0aaa158c000800f00663acc75385911d623aa407f8068801f00dc03d82871322003c70e40098036001c00a803500162ef400680030abe15542b18001002217b42f78517001200740418021049e000c0058563002a2ef400483cd006a00342aa8979004a0064013833d018a25d423084a3130215a47718edb0852389a013c0030016157c2aa856306c203dc19c8099130225ec4ad856b08723b8a012c127099e13bc4bb85a71305007601b807b003a00644d582370da625f4124826704c2098c4da897112be15ac30d81528023001c00a803500160034001855f0ac6004401b807b003a08dc4be804b03e5007603d8e9b1d26342474a8e1b1d3e164402a4019849e00844be4011837e001c00a803500162ef4001855f0aaa156c2b1801301ea17a400480110032133c27780c30d1d0066127868d0d2a0a9413889e1065203dc19c8019047625ec4c28639130100660ad8e9c8023002c5de855f0022) (ReplayFast.packedGroup 2 0x1001a000c0058563000a36fc6ce8dbb000e371401a816b1b79001e000800b0ac6000c6df83111b6e157c6e380051b7636742aa8dc1001a008c0c18db31b7a005c01683cd01f6339a000c0030016158c75080050002002c2b180031d49000600f801500162ef42ad8555000e101c44786b7025a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31666 : (runProg 6 (evenMask 217) (s31666,get4 s31666 0) p31666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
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
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h67 h73 h74 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have good : Claims4 f s31666 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7760,(R u1 Z4 1)⟩,⟨(R u96 Z1242 96),Z5548,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z6686,Z2019,Z2019⟩,⟨Z2865,(R Z7359 u75 75),Z2865,Z2865⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R (R Z1514 u85 85) u89 89),Z5865,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6841 u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3115,(R Z7474 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u96 Z1654 96),(R Z6255 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R Z7072 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R (R Z7570 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1015,Z5255,Z1015,Z1015⟩,⟨Z1879,(R (R (R Z6466 u21 21) u85 85) u105 105),Z1879,Z1879⟩,⟨(R u114 Z2670 114),Z7150,(R u114 Z2670 114),(R u114 Z2670 114)⟩,⟨Z3539,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z159,Z3795,(R Z7827 u105 105),Z159⟩,⟨(R Z1328 u10 10),Z5686,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2050 48),(R Z6741 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7401 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z4381,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1546 96),Z5980,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6895,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3167,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3167,Z3167⟩⟩,⟨⟨Z777,Z5103,Z777,Z777⟩,⟨(R Z1737 u50 50),(R (R (R Z6302 u21 21) u77 77) u85 85),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2458 48),Z7097,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3390,Z7595,Z3390,Z3390⟩⟩,⟨⟨Z1108,Z5279,Z1108,Z1108⟩,⟨Z1930,(R (R Z6488 u21 21) u85 85),Z1930,Z1930⟩,⟨Z2742,(R (R (R Z7296 u75 75) u77 77) u89 89),Z2742,Z2742⟩,⟨Z3615,(R Z7689 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3832,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1381,Z5745,Z1381,Z1381⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6794 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7425 u21 21) u77 77) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4713,Z565,Z565⟩,⟨(R u32 Z1580 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2314,Z2314⟩,⟨Z3233,(R Z7519 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R Z906 u50 50),Z5146,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1818,Z6364,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3439,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1155,Z5336,Z1155,Z1155⟩,⟨Z1960,Z6556,Z1960,Z1960⟩,⟨(R u114 Z2777 114),(R Z7314 u75 75),(R u114 Z2777 114),(R u114 Z2777 114)⟩,⟨Z3649,(R (R Z7714 u89 89) u105 105),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u96 Z1440 96),Z5784,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R (R Z6819 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3056,(R Z7445 u77 77),Z3056,Z3056⟩⟩,⟨⟨Z632,Z4910,Z632,Z632⟩,⟨(R u32 Z1632 32),Z6130,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z7023,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7545,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5211,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1848,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1848,Z1848⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7133,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3495,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3495,Z3495⟩⟩,⟨⟨Z1199,Z5411,Z1199,Z1199⟩,⟨Z1996,Z6600,Z1996,Z1996⟩,⟨(R Z2813 u51 51),(R (R (R Z7339 u21 21) u75 75) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3684,Z7743,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3761,Z7765,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1255,Z5579,Z1255,Z1255⟩,⟨Z2024,Z6698,Z2024,Z2024⟩,⟨Z2876,(R Z7374 u75 75),Z2876,Z2876⟩⟩,⟨⟨Z374,Z4171,Z374,Z374⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5870,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6850,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R Z3130 u57 57),(R Z7483 u77 77),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z738,Z5067,Z738,Z738⟩,⟨(R u96 Z1658 96),(R Z6270 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z7082,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R (R Z7574 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1019,Z5259,Z1019,Z1019⟩,⟨Z1891,(R (R Z6470 u21 21) u85 85),Z1891,Z1891⟩,⟨Z2674,(R Z7155 u105 105),Z2674,Z2674⟩,⟨Z3555,(R (R Z7673 u21 21) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z185,Z3813,Z185,Z185⟩,⟨(R u74 Z1350 74),Z5706,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),(R Z6765 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R Z7406 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z501 74),Z4535,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1557 96),(R Z6004 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),(R Z6926 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R (R (R Z7505 u21 21) u85 85) u105 105),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5122,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6340 u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2467 48),Z7102,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3395,Z7610,Z3395,Z3395⟩⟩,⟨⟨(R Z1119 u21 21),Z5287,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1937,(R Z6502 u89 89),Z1937,Z1937⟩,⟨Z2749,(R (R Z7302 u75 75) u77 77),Z2749,Z2749⟩,⟨Z3619,(R Z7693 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z262,Z3852,Z262,Z262⟩,⟨(R (R Z1407 u75 75) u89 89),Z5750,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2141,Z6800,Z2141,Z2141⟩,⟨Z3031,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R Z586 u10 10),Z4757,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1600 96),Z6078,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,(R (R (R Z6975 u21 21) u85 85) u105 105),Z2329,Z2329⟩,⟨Z3248,Z7525,Z3248,Z3248⟩⟩,⟨⟨(R u114 Z922 114),Z5164,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R Z7119 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3447,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z1170 u21 21),Z5362,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1974,Z6568,Z1974,Z1974⟩,⟨Z2787,(R Z7318 u75 75),Z2787,Z2787⟩,⟨Z3658,(R Z7724 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z320,Z3873,Z320,Z320⟩,⟨(R u96 Z1450 96),Z5801,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2198,(R (R Z6823 u21 21) u85 85),Z2198,Z2198⟩,⟨Z3078,(R Z7449 u77 77),Z3078,Z3078⟩⟩,⟨⟨(R Z639 u9 9),Z4932,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1642 32),Z6137,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7549 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z990,Z5224,Z990,Z990⟩,⟨Z1859,(R (R Z6454 u21 21) u85 85),Z1859,Z1859⟩,⟨Z2645,Z7137,Z2645,Z2645⟩,⟨Z3501,(R (R Z7657 u21 21) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2001,(R Z6646 u105 105),Z2001,Z2001⟩,⟨Z2833,(R (R Z7343 u75 75) u89 89),Z2833,Z2833⟩,⟨Z3701,Z7747,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3765,Z7784,(R u1 Z41 1)⟩,⟨Z1307,Z5585,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z6710,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2891,(R Z7384 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z380,Z4235,Z380,Z380⟩,⟨(R u32 Z1522 32),Z5934,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),(R Z6866 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3155 u117 117),Z7492,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z743,Z5071,Z743,Z743⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6278 u75 75),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2432 112),Z7087,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,(R Z7585 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1029,Z5263,Z1029,Z1029⟩,⟨Z1897,(R (R Z6475 u21 21) u85 85),Z1897,Z1897⟩,⟨(R u49 Z2687 49),Z7159,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3561,(R (R Z7678 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3824,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1363,Z5716,Z1363,Z1363⟩,⟨(R u112 Z2071 112),(R Z6773 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u114 Z2990 114),(R Z7410 u77 77),(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z519,Z4605,Z519,Z519⟩,⟨(R u96 Z1561 96),Z6014,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2302,Z6946,Z2302,Z2302⟩,⟨Z3207,(R (R Z7509 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5138,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1787 u3 3),(R (R Z6354 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2473 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,Z7619,Z3427,Z3427⟩⟩,⟨⟨Z1141,Z5299,Z1141,Z1141⟩,⟨Z1948,(R Z6518 u89 89),Z1948,Z1948⟩,⟨(R Z2756 u50 50),(R (R Z7306 u75 75) u77 77),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3635,(R Z7702 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R (R Z1412 u75 75) u89 89),Z5760,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2153,Z6805,Z2153,Z2153⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7433 u21 21) u77 77) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4779,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1605 96),Z6092,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z6979 u21 21) u85 85),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3254,Z7529,Z3254,Z3254⟩⟩,⟨⟨Z936,Z5183,Z936,Z936⟩,⟨Z1830,Z6400,Z1830,Z1830⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z7123 u89 89),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3454,(R (R (R Z7645 u21 21) u85 85) u105 105),Z3454,Z3454⟩⟩,⟨⟨Z1180,Z5373,Z1180,Z1180⟩,⟨Z1984,Z6580,Z1984,Z1984⟩,⟨Z2795,(R Z7329 u75 75),Z2795,Z2795⟩,⟨Z3666,(R Z7734 u105 105),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3877,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1466,Z5816,Z1466,Z1466⟩,⟨Z2205,(R (R Z6827 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3101,(R Z7455 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z679,Z5028,Z679,Z679⟩,⟨(R u96 Z1646 96),Z6158,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R Z7062 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z7554,Z3319,Z3319⟩⟩,⟨⟨Z996,Z5242,Z996,Z996⟩,⟨Z1866,(R (R Z6458 u21 21) u85 85),Z1866,Z1866⟩,⟨(R (R Z2649 u50 50) u51 51),Z7141,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3510,(R (R Z7661 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u32 Z1219 32),Z5501,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z6660,Z2007,Z2007⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7348 u75 75) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3708,(R Z7751 u105 105),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3773,(R Z7818 u105 105),Z152⟩,⟨Z1314,Z5649,Z1314,Z1314⟩,⟨(R u48 Z2044 48),Z6734,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R Z7392 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z405,Z4337,Z405,Z405⟩,⟨(R u32 Z1532 32),Z5954,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6875,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z7497,Z3163,Z3163⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5084,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1730,(R Z6284 u75 75),Z1730,Z1730⟩,⟨(R u112 Z2436 112),Z7092,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3382,Z7591,Z3382,Z3382⟩⟩,⟨⟨Z1039,Z5267,Z1039,Z1039⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6481 u21 21) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2734,Z7165,Z2734,Z2734⟩,⟨Z3572,(R (R Z7682 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,Z5733,Z1375,Z1375⟩,⟨Z2084,(R Z6779 u77 77),Z2084,Z2084⟩,⟨Z3005,(R Z7420 u77 77),Z3005,Z3005⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4665,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z6026,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,(R (R Z6959 u21 21) u85 85),Z2310,Z2310⟩,⟨Z3222,(R Z7514 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z883,Z5142,Z883,Z883⟩,⟨Z1796,(R Z6358 u89 89),Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z1145 u85 85),Z5306,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1955,Z6536,Z1955,Z1955⟩,⟨(R u114 Z2773 114),(R Z7310 u75 75),(R u114 Z2773 114),(R u114 Z2773 114)⟩,⟨Z3642,(R Z7709 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3862,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5771,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),Z6815,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7438 u77 77) u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z622,Z4863,Z622,Z622⟩,⟨(R u32 Z1627 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R Z6988 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,(R Z7539 u105 105),Z3262,Z3262⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5189,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1844,Z6428,Z1844,Z1844⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7128,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3465,(R (R Z7649 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z1193,Z5380,Z1193,Z1193⟩,⟨Z1991,Z6588,Z1991,Z1991⟩,⟨Z2807,(R (R (R Z7335 u21 21) u75 75) u85 85),Z2807,Z2807⟩,⟨Z3675,Z7739,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3881,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1482,Z5849,Z1482,Z1482⟩,⟨Z2212,(R Z6834 u89 89),Z2212,Z2212⟩,⟨Z3107,(R Z7462 u77 77),Z3107,Z3107⟩⟩,⟨⟨(R Z697 u10 10),Z5059,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1650 96),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R Z7066 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,Z7561,Z3323,Z3323⟩⟩,⟨⟨Z1005,Z5251,Z1005,Z1005⟩,⟨Z1870,(R (R Z6462 u21 21) u85 85),Z1870,Z1870⟩,⟨(R u114 Z2665 114),Z7146,(R u114 Z2665 114),(R u114 Z2665 114)⟩,⟨Z3528,(R (R Z7665 u21 21) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R u96 Z1235 96),Z5540,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,Z6672,Z2015,Z2015⟩,⟨Z2852,(R (R Z7355 u75 75) u105 105),Z2852,Z2852⟩,⟨Z3716,Z7755,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7762,(R u1 Z6 1)⟩,⟨(R u96 Z1244 96),Z5550,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2020,Z6688,Z2020,Z2020⟩,⟨Z2866,(R Z7360 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨(R (R Z1515 u77 77) u89 89),Z5866,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6844,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3120,(R Z7475 u77 77),Z3120,Z3120⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u96 Z1655 96),(R Z6256 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R Z7073 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R (R (R Z7571 u21 21) u85 85) u105 105),Z3331,Z3331⟩⟩,⟨⟨Z1016,Z5256,Z1016,Z1016⟩,⟨Z1880,(R (R (R Z6467 u21 21) u85 85) u105 105),Z1880,Z1880⟩,⟨Z2671,(R Z7152 u105 105),Z2671,Z2671⟩,⟨Z3540,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z161,Z3799,Z7834,Z161⟩,⟨(R Z1330 u10 10),Z5692,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2053,Z6742,Z2053,Z2053⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7403 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z4453,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1548 96),(R Z5986 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),(R Z6918 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3175,(R (R Z7502 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5104,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,(R (R (R Z6304 u21 21) u77 77) u85 85),Z1749,Z1749⟩,⟨(R u48 Z2461 48),Z7099,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,Z7596,Z3392,Z3392⟩⟩,⟨⟨Z1113,Z5280,Z1113,Z1113⟩,⟨Z1931,(R (R Z6490 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2743,(R (R Z7297 u75 75) u77 77),Z2743,Z2743⟩,⟨Z3616,(R (R Z7690 u89 89) u105 105),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1383,Z5746,Z1383,Z1383⟩,⟨Z2136,Z6796,Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7426 u21 21) u77 77) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4717,Z573,Z573⟩,⟨(R u32 Z1581 32),Z6062,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R (R Z6972 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3234,Z7522,Z3234,Z3234⟩⟩,⟨⟨(R Z907 u50 50),Z5147,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1819,Z6366,Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R (R Z7116 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3443,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z1158,Z5337,Z1158,Z1158⟩,⟨Z1968,Z6562,Z1968,Z1968⟩,⟨(R u114 Z2778 114),(R Z7315 u75 75),(R u114 Z2778 114),(R u114 Z2778 114)⟩,⟨Z3651,(R Z7718 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z308,Z3869,Z308,Z308⟩,⟨(R u96 Z1444 96),Z5785,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,(R (R Z6820 u21 21) u85 85),Z2191,Z2191⟩,⟨Z3067,(R (R Z7446 u77 77) u105 105),Z3067,Z3067⟩⟩,⟨⟨Z633,Z4916,Z633,Z633⟩,⟨(R u32 Z1633 32),Z6131,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z7024,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7546 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5216,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1852,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1852,Z1852⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7134,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3496,(R (R Z7654 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1203 32),Z5412,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1997,(R Z6602 u105 105),Z1997,Z1997⟩,⟨Z2821,(R (R (R Z7340 u21 21) u75 75) u85 85),Z2821,Z2821⟩,⟨Z3691,Z7744,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,Z7768,(R u1 Z36 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5581,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2025,Z6700,Z2025,Z2025⟩,⟨Z2887,(R (R Z7378 u75 75) u105 105),Z2887,Z2887⟩⟩,⟨⟨Z377,Z4211,Z377,Z377⟩,⟨Z1519,Z5871,Z1519,Z1519⟩,⟨Z2242,(R Z6863 u105 105),Z2242,Z2242⟩,⟨(R Z3131 u57 57),(R (R Z7489 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z739,Z5068,Z739,Z739⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6272 u75 75),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2429 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R (R Z7575 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1022,Z5260,Z1022,Z1022⟩,⟨Z1892,(R (R Z6471 u21 21) u85 85),Z1892,Z1892⟩,⟨(R Z2679 u115 115),(R Z7156 u105 105),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3557,(R (R Z7674 u21 21) u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z186,Z3820,Z186,Z186⟩,⟨(R u74 Z1353 74),Z5707,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2065 112),(R Z6766 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,(R Z7407 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z504 74),Z4565,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),Z6008,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,(R Z6929 u75 75),Z2292,Z2292⟩,⟨Z3182,(R (R Z7506 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z6342 u77 77),Z1765,Z1765⟩,⟨(R u48 Z2468 48),Z7103,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3397,(R Z7613 u105 105),Z3397,Z3397⟩⟩,⟨⟨Z1133,Z5293,Z1133,Z1133⟩,⟨Z1941,(R Z6510 u89 89),Z1941,Z1941⟩,⟨Z2750,(R (R Z7303 u75 75) u77 77),Z2750,Z2750⟩,⟨Z3620,(R Z7694 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R Z1408 u89 89),Z5751,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2142,Z6801,Z2142,Z2142⟩,⟨Z3032,(R (R (R Z7430 u21 21) u77 77) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z588 u10 10),Z4763,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1601 96),Z6084,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,(R (R Z6976 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3250,Z7526,Z3250,Z3250⟩⟩,⟨⟨(R u114 Z924 114),Z5167,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1824,Z6386,Z1824,Z1824⟩,⟨(R u112 Z2487 112),(R Z7120 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3449,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3449,Z3449⟩⟩,⟨⟨(R Z1171 u21 21),Z5368,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z1976,(R Z6574 u105 105),Z1976,Z1976⟩,⟨Z2789,(R Z7319 u75 75),Z2789,Z2789⟩,⟨Z3661,(R Z7727 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3874,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1452 96),Z5809,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,(R (R Z6824 u21 21) u85 85),Z2202,Z2202⟩,⟨Z3080,(R Z7450 u77 77),Z3080,Z3080⟩⟩,⟨⟨(R Z640 u9 9),Z4948,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1643 96),Z6139,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R (R Z7057 u75 75) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7551 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z991,Z5230,Z991,Z991⟩,⟨Z1860,(R (R Z6455 u21 21) u85 85),Z1860,Z1860⟩,⟨Z2646,(R Z7138 u105 105),Z2646,Z2646⟩,⟨Z3503,(R (R Z7658 u21 21) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u32 Z1215 32),Z5453,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,(R Z6648 u105 105),Z2002,Z2002⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7345 u75 75) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3703,(R Z7748 u105 105),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3767,Z7803,(R u1 Z42 1)⟩,⟨Z1309,Z5597,Z1309,Z1309⟩,⟨(R u48 Z2038 48),Z6718,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R Z7385 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z391,Z4239,Z391,Z391⟩,⟨(R u32 Z1523 32),Z5942,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z6869,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7493,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z748,Z5072,Z748,Z748⟩,⟨Z1712,(R Z6281 u75 75),Z1712,Z1712⟩,⟨(R u112 Z2433 112),(R Z7088 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3357,Z7588,Z3357,Z3357⟩⟩,⟨⟨Z1036,Z5264,Z1036,Z1036⟩,⟨Z1899,(R (R Z6476 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u49 Z2692 49),Z7160,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3564,(R (R Z7679 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3825,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1370,Z5720,Z1370,Z1370⟩,⟨(R u112 Z2073 112),(R Z6774 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,(R (R (R Z7411 u21 21) u77 77) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z522,Z4613,Z522,Z522⟩,⟨(R u32 Z1573 32),Z6018,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R (R Z6947 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3208,(R (R Z7510 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5139,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6355 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3428,Z7620,Z3428,Z3428⟩⟩,⟨⟨(R Z1142 u85 85),Z5303,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1950,(R Z6523 u89 89),Z1950,Z1950⟩,⟨(R Z2757 u50 50),(R Z7307 u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3637,(R Z7706 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u32 Z1414 32),Z5764,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2159 u10 10),Z6808,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7434 u77 77) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z606 74),Z4789,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1606 96),Z6094,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2345 u77 77),(R (R Z6980 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3255,Z7530,Z3255,Z3255⟩⟩,⟨⟨Z941,Z5184,Z941,Z941⟩,⟨Z1832,(R (R Z6402 u21 21) u85 85),Z1832,Z1832⟩,⟨(R u114 (R u113 Z2550 113) 114),(R Z7124 u89 89),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3455,(R (R Z7646 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1181,Z5375,Z1181,Z1181⟩,⟨Z1988,Z6582,Z1988,Z1988⟩,⟨Z2796,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z2796,Z2796⟩,⟨Z3668,Z7736,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1472,Z5832,Z1472,Z1472⟩,⟨Z2207,(R (R Z6828 u21 21) u85 85),Z2207,Z2207⟩,⟨Z3103,(R Z7456 u77 77),Z3103,Z3103⟩⟩,⟨⟨Z680,Z5053,Z680,Z680⟩,⟨(R u96 Z1647 96),Z6162,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R Z7063 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,Z7556,Z3320,Z3320⟩⟩,⟨⟨Z998,Z5247,Z998,Z998⟩,⟨Z1867,(R (R Z6459 u21 21) u85 85),Z1867,Z1867⟩,⟨(R (R Z2650 u50 50) u51 51),Z7142,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3512,(R (R Z7662 u21 21) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1221 32),Z5505,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2009,Z6662,Z2009,Z2009⟩,⟨Z2840,(R (R Z7350 u75 75) u89 89),Z2840,Z2840⟩,⟨Z3710,(R Z7752 u105 105),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3774,(R Z7819 u105 105),Z153⟩,⟨Z1316,Z5658,Z1316,Z1316⟩,⟨(R u48 Z2045 48),Z6735,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R Z7398 u77 77),Z2962,Z2962⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z4345,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1533 32),Z5956,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6878,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3164,Z7498,Z3164,Z3164⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5091,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R Z1733 u50 50),(R Z6288 u75 75),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2437 112),Z7094,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3384,Z7592,Z3384,Z3384⟩⟩,⟨⟨Z1040,Z5271,Z1040,Z1040⟩,⟨Z1924,(R (R Z6482 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2736,Z7170,Z2736,Z2736⟩,⟨Z3595,(R (R Z7683 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3829,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,⟨(R Z2105 u9 9),(R (R (R Z6781 u21 21) u77 77) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3006,(R Z7421 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4677,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z6046,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,Z6963,Z2311,Z2311⟩,⟨Z3226,(R (R Z7515 u89 89) u105 105),Z3226,Z3226⟩⟩,⟨⟨Z894,Z5143,Z894,Z894⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6359 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3434,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z1146 u85 85),Z5308,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1956,(R Z6542 u105 105),Z1956,Z1956⟩,⟨Z2774,(R Z7311 u75 75),Z2774,Z2774⟩,⟨Z3644,(R Z7710 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3863,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5772,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),Z6816,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3052,(R (R Z7439 u77 77) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z626,Z4875,Z626,Z626⟩,⟨(R u32 Z1628 32),(R (R Z6123 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6992,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7540,Z3264,Z3264⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5196,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1845,Z6442,Z1845,Z1845⟩,⟨(R u114 (R u113 Z2554 113) 114),(R Z7130 u105 105),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3488,(R (R Z7650 u21 21) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R Z1195 u85 85),Z5381,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1992,Z6590,Z1992,Z1992⟩,⟨(R Z2808 u51 51),(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3677,Z7740,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3882,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1485,Z5851,Z1485,Z1485⟩,⟨Z2223,(R Z6835 u89 89),Z2223,Z2223⟩,⟨Z3108,(R Z7465 u77 77),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z714 74),Z5060,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1651 96),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),(R Z7067 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3325,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z1009,Z5252,Z1009,Z1009⟩,⟨Z1871,(R (R Z6463 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u114 Z2667 114),Z7147,(R u114 Z2667 114),(R u114 Z2667 114)⟩,⟨Z3533,(R (R Z7666 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z1236 96),Z5541,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z6678,Z2016,Z2016⟩,⟨Z2853,(R Z7356 u75 75),Z2853,Z2853⟩,⟨Z3719,Z7756,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7763,(R u1 Z7 1)⟩,⟨(R u96 Z1245 96),Z5563,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z6690,Z2021,Z2021⟩,⟨Z2867,(R Z7367 u75 75),Z2867,Z2867⟩⟩,⟨⟨Z366,Z4123,Z366,Z366⟩,⟨(R (R Z1516 u77 77) u85 85),Z5867,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6845,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3121,(R Z7476 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u96 Z1656 96),(R Z6260 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R Z7077 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R (R Z7572 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1017,Z5257,Z1017,Z1017⟩,⟨Z1881,(R (R (R Z6468 u21 21) u85 85) u105 105),Z1881,Z1881⟩,⟨Z2672,(R Z7153 u105 105),Z2672,Z2672⟩,⟨Z3542,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3800,Z7837,(R Z163 u3 3)⟩,⟨(R Z1333 u10 10),Z5697,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2058 112),Z6743,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7404 u77 77) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z4497,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1549 96),Z5992,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3176,(R (R Z7503 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5110,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u114 Z1750 114),(R (R Z6308 u77 77) u89 89),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u48 Z2462 48),(R Z7100 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,Z7602,Z3393,Z3393⟩⟩,⟨⟨Z1114,Z5281,Z1114,Z1114⟩,⟨Z1932,(R (R Z6492 u21 21) u85 85),Z1932,Z1932⟩,⟨Z2744,(R (R Z7299 u75 75) u77 77),Z2744,Z2744⟩,⟨Z3617,(R Z7691 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z259,Z3847,Z259,Z259⟩,⟨Z1395,Z5748,Z1395,Z1395⟩,⟨Z2138,Z6797,Z2138,Z2138⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z574,Z4725,Z574,Z574⟩,⟨(R u32 Z1582 32),Z6064,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2316,(R (R Z6973 u21 21) u85 85),Z2316,Z2316⟩,⟨Z3235,Z7523,Z3235,Z3235⟩⟩,⟨⟨(R Z908 u50 50),Z5152,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1820,(R Z6374 u105 105),Z1820,Z1820⟩,⟨(R u112 Z2483 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3445,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z1167,Z5342,Z1167,Z1167⟩,⟨Z1971,Z6564,Z1971,Z1971⟩,⟨Z2780,(R Z7316 u75 75),Z2780,Z2780⟩,⟨Z3654,(R Z7719 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z309,Z3870,Z309,Z309⟩,⟨(R u96 Z1445 96),Z5786,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R (R Z6821 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3075,(R Z7447 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z634,Z4926,Z634,Z634⟩,⟨(R u32 Z1636 32),Z6132,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R (R Z7053 u75 75) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7547 u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5217,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1853,Z1853⟩,⟨(R u114 Z2574 114),Z7135,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3498,(R (R Z7655 u21 21) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1209 32),Z5413,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1998,Z6606,Z1998,Z1998⟩,⟨Z2822,(R (R (R Z7341 u21 21) u75 75) u85 85),Z2822,Z2822⟩,⟨Z3697,Z7745,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7776 u105 105),(R u1 Z38 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5583,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2027,Z6704,Z2027,Z2027⟩,⟨Z2888,(R (R Z7380 u75 75) u105 105),Z2888,Z2888⟩⟩,⟨⟨Z378,Z4213,Z378,Z378⟩,⟨(R u32 Z1520 32),Z5879,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R Z6864 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7490 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z740,Z5069,Z740,Z740⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6274 u75 75),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2430 112),Z7085,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,(R (R Z7576 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z1894,(R (R Z6472 u21 21) u85 85),Z1894,Z1894⟩,⟨(R u49 Z2682 49),(R Z7157 u105 105),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,(R (R Z7675 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z187,Z3821,Z187,Z187⟩,⟨(R Z1355 u89 89),Z5712,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2067 112),(R (R (R Z6767 u21 21) u75 75) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R Z7408 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4573,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1559 96),Z6010,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2295,Z2295⟩,⟨Z3184,(R (R Z7507 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z6352,Z1770,Z1770⟩,⟨(R u48 Z2471 48),Z7104,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,(R Z7615 u105 105),Z3399,Z3399⟩⟩,⟨⟨Z1138,Z5294,Z1138,Z1138⟩,⟨Z1943,(R Z6514 u89 89),Z1943,Z1943⟩,⟨Z2754,(R (R Z7304 u75 75) u77 77),Z2754,Z2754⟩,⟨Z3632,(R Z7695 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R (R Z1409 u75 75) u89 89),Z5752,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2144,Z6802,Z2144,Z2144⟩,⟨Z3035,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z590,Z4773,Z590,Z590⟩,⟨(R u96 Z1603 96),Z6088,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2342 u105 105),(R (R Z6977 u21 21) u85 85),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3251,Z7527,Z3251,Z3251⟩⟩,⟨⟨(R u114 Z927 114),Z5173,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1826,Z6387,Z1826,Z1826⟩,⟨(R u49 Z2501 49),(R (R Z7121 u89 89) u105 105),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3451,(R (R Z7643 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R Z1172 u21 21),Z5371,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1977,(R Z6576 u105 105),Z1977,Z1977⟩,⟨Z2790,(R (R (R Z7320 u21 21) u75 75) u85 85),Z2790,Z2790⟩,⟨Z3663,(R Z7728 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3875,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1457 96),Z5813,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,(R (R Z6825 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3081,(R Z7452 u77 77),Z3081,Z3081⟩⟩,⟨⟨(R Z644 u9 9),Z5001,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),(R Z6142 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z7058 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z992,Z5236,Z992,Z992⟩,⟨Z1864,(R (R Z6456 u21 21) u85 85),Z1864,Z1864⟩,⟨Z2647,Z7139,Z2647,Z2647⟩,⟨Z3505,(R (R Z7659 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u32 Z1216 32),Z5459,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z6654,Z2004,Z2004⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7346 u75 75) u89 89) u105 105),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3704,(R Z7749 u105 105),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3769,Z7805,(R u1 Z45 1)⟩,⟨Z1311,Z5603,Z1311,Z1311⟩,⟨(R u48 Z2039 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z7386 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z392,Z4329,Z392,Z392⟩,⟨(R u32 Z1530 32),Z5943,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z6870,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7494 u105 105),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z749,Z5077,Z749,Z749⟩,⟨Z1723,(R Z6282 u75 75),Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z7089,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩,⟨⟨Z1037,Z5265,Z1037,Z1037⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6478 u21 21) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2693 49),Z7161,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3566,(R (R Z7680 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3826,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1372,Z5723,Z1372,Z1372⟩,⟨(R u112 Z2074 112),(R Z6775 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2995 u121 121),(R Z7413 u77 77),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z531,Z4633,Z531,Z531⟩,⟨(R u32 Z1574 32),Z6020,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,Z6950,Z2306,Z2306⟩,⟨Z3210,(R (R Z7511 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5140,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6356 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3430,Z7627,Z3430,Z3430⟩⟩,⟨⟨(R Z1143 u85 85),Z5304,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1951,(R Z6526 u89 89),Z1951,Z1951⟩,⟨(R Z2759 u50 50),(R (R (R Z7308 u21 21) u75 75) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3639,(R Z7707 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u32 Z1419 32),Z5767,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),(R Z6811 u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7435 u77 77) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4848,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),Z6100,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z6981 u21 21) u85 85),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3260,Z7531,Z3260,Z3260⟩⟩,⟨⟨(R Z958 u51 51),Z5185,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1834,(R (R Z6404 u21 21) u85 85),Z1834,Z1834⟩,⟨(R u114 (R u113 Z2551 113) 114),(R Z7125 u89 89),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3456,(R (R Z7647 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1191,Z5378,Z1191,Z1191⟩,⟨Z1989,Z6584,Z1989,Z1989⟩,⟨Z2797,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2797,Z2797⟩,⟨Z3670,Z7737,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z336,Z3879,Z336,Z336⟩,⟨Z1476,Z5834,Z1476,Z1476⟩,⟨Z2208,(R (R Z6832 u89 89) u105 105),Z2208,Z2208⟩,⟨Z3104,(R Z7458 u77 77),Z3104,Z3104⟩⟩,⟨⟨(R Z694 u10 10),Z5057,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1648 96),Z6166,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z7064 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3321,Z7557,Z3321,Z3321⟩⟩,⟨⟨Z999,Z5248,Z999,Z999⟩,⟨Z1868,(R (R Z6460 u21 21) u85 85),Z1868,Z1868⟩,⟨(R (R Z2651 u50 50) u51 51),Z7144,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3514,(R (R Z7663 u21 21) u85 85),Z3514,Z3514⟩⟩,⟨⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z6664,Z2010,Z2010⟩,⟨Z2841,(R Z7353 u75 75),Z2841,Z2841⟩,⟨Z3712,(R Z7753 u105 105),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3793,(R Z7820 u105 105),Z156⟩,⟨Z1322,Z5671,Z1322,Z1322⟩,⟨(R u48 Z2047 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R (R (R Z7399 u21 21) u77 77) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z4353,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1534 32),(R Z5966 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6887,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3165,Z7499,Z3165,Z3165⟩⟩,⟨⟨(R Z774 u77 77),Z5097,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1735 u50 50),(R Z6290 u75 75),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2456 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3385,Z7593,Z3385,Z3385⟩⟩,⟨⟨Z1041,Z5272,Z1041,Z1041⟩,⟨Z1925,(R (R Z6483 u21 21) u85 85),Z1925,Z1925⟩,⟨Z2737,(R (R Z7293 u75 75) u77 77),Z2737,Z2737⟩,⟨Z3613,(R (R Z7684 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3830,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1378,Z5743,Z1378,Z1378⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6788 u77 77),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3009,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z537 u3 3),Z4681,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1578 32),Z6048,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6969,Z2312,Z2312⟩,⟨Z3228,(R Z7516 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z897,Z5144,Z897,Z897⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6360 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3436,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1147,Z5309,Z1147,Z1147⟩,⟨Z1957,Z6548,Z1957,Z1957⟩,⟨Z2775,(R Z7312 u75 75),Z2775,Z2775⟩,⟨Z3645,(R (R Z7712 u89 89) u105 105),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3864,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5775,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),Z6817,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3054,(R (R Z7441 u77 77) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z627,Z4900,Z627,Z627⟩,⟨(R u32 Z1629 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6997,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7541,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z5197,Z967,Z967⟩,⟨Z1846,Z6446,Z1846,Z1846⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7131,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3489,(R (R Z7651 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R Z1196 u85 85),Z5389,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1993,Z6594,Z1993,Z1993⟩,⟨(R Z2809 u51 51),(R (R (R Z7337 u21 21) u75 75) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3680,(R Z7741 u105 105),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3883,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1490 u21 21),Z5859,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2232,(R Z6836 u89 89),Z2232,Z2232⟩,⟨Z3109,(R (R Z7468 u77 77) u105 105),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z715 74),Z5061,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1652 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3326,(R (R Z7568 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1010,Z5253,Z1010,Z1010⟩,⟨Z1873,(R (R Z6464 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u114 Z2668 114),Z7148,(R u114 Z2668 114),(R u114 Z2668 114)⟩,⟨Z3534,(R (R (R Z7667 u21 21) u85 85) u105 105),Z3534,Z3534⟩⟩,⟨⟨(R u96 Z1238 96),Z5543,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,Z6680,Z2017,Z2017⟩,⟨Z2862,(R Z7357 u75 75),Z2862,Z2862⟩,⟨Z3724,Z7757,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3760,Z7764,(R u1 Z13 1)⟩,⟨(R u96 Z1247 96),Z5569,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,Z6692,Z2022,Z2022⟩,⟨Z2869,(R Z7372 u75 75),Z2869,Z2869⟩⟩,⟨⟨Z372,Z4147,Z372,Z372⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5869,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R Z2240 u75 75),(R Z6849 u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3126 u57 57),(R Z7480 u77 77),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u96 Z1657 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),(R Z7079 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R (R Z7573 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1018,Z5258,Z1018,Z1018⟩,⟨Z1886,(R (R Z6469 u21 21) u85 85),Z1886,Z1886⟩,⟨Z2673,(R Z7154 u105 105),Z2673,Z2673⟩,⟨Z3553,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3810,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u74 Z1347 74),Z5704,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),Z6745,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u114 Z2983 114),(R Z7405 u77 77),(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨(R u74 Z498 74),Z4511,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1556 96),Z5996,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),(R Z6922 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,(R (R Z7504 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u114 Z1752 114),(R Z6332 u77 77),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u48 Z2466 48),Z7101,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3394,Z7609,Z3394,Z3394⟩⟩,⟨⟨(R Z1116 u21 21),Z5284,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1936,(R Z6498 u89 89),Z1936,Z1936⟩,⟨Z2748,(R (R Z7301 u75 75) u77 77),Z2748,Z2748⟩,⟨Z3618,(R Z7692 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z261,Z3848,Z261,Z261⟩,⟨Z1404,Z5749,Z1404,Z1404⟩,⟨Z2139,(R Z6799 u105 105),Z2139,Z2139⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7428 u21 21) u77 77) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z575,Z4751,Z575,Z575⟩,⟨(R u96 Z1599 96),(R Z6076 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,(R (R Z6974 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3236,(R Z7524 u105 105),Z3236,Z3236⟩⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨Z1821,Z6380,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z7118 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3446,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z1168,Z5348,Z1168,Z1168⟩,⟨Z1972,Z6566,Z1972,Z1972⟩,⟨(R Z2784 u117 117),(R Z7317 u75 75),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3656,(R Z7720 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z310,Z3871,Z310,Z310⟩,⟨(R u96 Z1446 96),Z5787,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2197,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2197,Z2197⟩,⟨Z3077,(R Z7448 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z638,Z4931,Z638,Z638⟩,⟨(R u32 Z1638 32),Z6134,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R Z7054 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7548 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z989,Z5218,Z989,Z989⟩,⟨Z1854,(R (R Z6453 u21 21) u85 85),Z1854,Z1854⟩,⟨Z2628,Z7136,Z2628,Z2628⟩,⟨Z3500,(R (R Z7656 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1210 32),Z5414,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1999,(R Z6636 u105 105),Z1999,Z1999⟩,⟨Z2823,(R (R (R Z7342 u21 21) u75 75) u85 85),Z2823,Z2823⟩,⟨Z3699,Z7746,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,Z7782,(R u1 Z39 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5584,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2028,Z6708,Z2028,Z2028⟩,⟨Z2890,(R Z7383 u75 75),Z2890,Z2890⟩⟩,⟨⟨Z379,Z4217,Z379,Z379⟩,⟨(R u32 Z1521 32),Z5883,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),(R Z6865 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7491,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z741,Z5070,Z741,Z741⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6276 u75 75),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2431 112),Z7086,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3351,(R Z7578 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z1025,Z5262,Z1025,Z1025⟩,⟨Z1896,(R (R Z6474 u21 21) u85 85),Z1896,Z1896⟩,⟨(R u49 Z2686 49),Z7158,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3560,(R (R Z7676 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3823,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1360,Z5715,Z1360,Z1360⟩,⟨(R u112 Z2070 112),(R Z6769 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u114 Z2989 114),(R Z7409 u77 77),(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨Z518,Z4577,Z518,Z518⟩,⟨(R u96 Z1560 96),Z6012,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,(R Z6941 u77 77),Z2300,Z2300⟩,⟨Z3189,(R (R Z7508 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5137,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1786 u51 51),(R (R Z6353 u21 21) u85 85),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2472 112),Z7105,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,Z7618,Z3424,Z3424⟩⟩,⟨⟨Z1140,Z5298,Z1140,Z1140⟩,⟨Z1945,(R Z6516 u89 89),Z1945,Z1945⟩,⟨(R Z2755 u50 50),(R (R Z7305 u75 75) u77 77),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3633,(R Z7696 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z270,Z3856,Z270,Z270⟩,⟨(R (R Z1410 u75 75) u89 89),Z5757,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2150,Z6803,Z2150,Z2150⟩,⟨Z3044,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z591 u10 10),Z4778,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),Z6090,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z6978 u21 21) u85 85),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3252,Z7528,Z3252,Z3252⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5178,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1828,Z6390,Z1828,Z1828⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7122 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3452,(R (R Z7644 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z1173,Z5372,Z1173,Z1173⟩,⟨Z1978,Z6578,Z1978,Z1978⟩,⟨Z2791,(R Z7322 u75 75),Z2791,Z2791⟩,⟨Z3665,Z7733,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3876,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1458 96),Z5815,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,(R (R Z6826 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3099,(R Z7453 u77 77),Z3099,Z3099⟩⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6150,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R (R Z7061 u75 75) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨Z993,Z5241,Z993,Z993⟩,⟨Z1865,(R (R Z6457 u21 21) u85 85),Z1865,Z1865⟩,⟨Z2648,Z7140,Z2648,Z2648⟩,⟨Z3506,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3506,Z3506⟩⟩,⟨⟨(R u32 Z1218 32),Z5480,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,Z6656,Z2006,Z2006⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7347 u75 75) u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3706,(R Z7750 u105 105),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3771,Z7809,Z141⟩,⟨Z1312,Z5624,Z1312,Z1312⟩,⟨(R u48 Z2041 48),(R Z6732 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z7389 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z404,Z4333,Z404,Z404⟩,⟨(R u32 Z1531 32),Z5951,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6871,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z7495,Z3158,Z3158⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5083,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1727,(R Z6283 u75 75),Z1727,Z1727⟩,⟨(R u112 Z2435 112),Z7090,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,(R Z7590 u105 105),Z3375,Z3375⟩⟩,⟨⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6480 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z7164,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3570,(R (R Z7681 u21 21) u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3827,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1374,Z5727,Z1374,Z1374⟩,⟨(R u112 Z2076 112),(R Z6776 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R Z7418 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4641,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z6022,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z6953,Z2308,Z2308⟩,⟨Z3211,(R Z7512 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5141,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6357 u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,Z7630,Z3432,Z3432⟩⟩,⟨⟨(R Z1144 u85 85),Z5305,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1954,(R Z6532 u89 89),Z1954,Z1954⟩,⟨(R u114 Z2771 114),(R (R Z7309 u75 75) u89 89),(R u114 Z2771 114),(R u114 Z2771 114)⟩,⟨Z3641,(R Z7708 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3861,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1425 32),Z5770,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),Z6814,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3050 u115 115),(R (R (R Z7437 u77 77) u89 89) u105 105),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z621,Z4854,Z621,Z621⟩,⟨(R u96 Z1608 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z6985 u89 89) u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3261,Z7534,Z3261,Z3261⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5186,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1843,Z6410,Z1843,Z1843⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z7126 u89 89),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3460,(R (R Z7648 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z1192,Z5379,Z1192,Z1192⟩,⟨Z1990,Z6586,Z1990,Z1990⟩,⟨Z2802,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2802,Z2802⟩,⟨Z3672,Z7738,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3880,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1478,Z5836,Z1478,Z1478⟩,⟨Z2209,(R Z6833 u89 89),Z2209,Z2209⟩,⟨Z3105,(R (R Z7461 u77 77) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z695,Z5058,Z695,Z695⟩,⟨(R u96 Z1649 96),(R Z6240 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),(R Z7065 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,Z7558,Z3322,Z3322⟩⟩,⟨⟨Z1002,Z5249,Z1002,Z1002⟩,⟨Z1869,(R (R Z6461 u21 21) u85 85),Z1869,Z1869⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7145 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3527,(R (R Z7664 u21 21) u85 85),Z3527,Z3527⟩⟩,⟨⟨(R u96 Z1232 96),Z5537,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6670,Z2014,Z2014⟩,⟨Z2847,(R Z7354 u75 75),Z2847,Z2847⟩,⟨Z3715,Z7754,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3794,(R Z7824 u105 105),Z158⟩,⟨Z1325,Z5679,Z1325,Z1325⟩,⟨(R u48 Z2048 48),Z6738,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7400 u77 77) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z4361,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1535 32),Z5976,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3166,Z7500,Z3166,Z3166⟩⟩,⟨⟨(R Z775 u75 75),Z5100,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1736 u50 50),(R Z6294 u77 77),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2457 48),(R Z7096 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3388,Z7594,Z3388,Z3388⟩⟩,⟨⟨Z1095,Z5278,Z1095,Z1095⟩,⟨Z1929,(R (R Z6484 u21 21) u85 85),Z1929,Z1929⟩,⟨Z2738,(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),Z2738,Z2738⟩,⟨Z3614,(R (R Z7685 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1380,Z5744,Z1380,Z1380⟩,⟨(R (R Z2108 u9 9) u57 57),Z6793,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3018,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4685,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z6970,Z2313,Z2313⟩,⟨Z3232,(R Z7517 u89 89),Z3232,Z3232⟩⟩,⟨⟨(R Z905 u50 50),Z5145,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6362,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3437,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3437,Z3437⟩⟩,⟨⟨Z1148,Z5330,Z1148,Z1148⟩,⟨Z1959,Z6552,Z1959,Z1959⟩,⟨Z2776,(R (R Z7313 u75 75) u105 105),Z2776,Z2776⟩,⟨Z3647,(R (R Z7713 u89 89) u105 105),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3866,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5778,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2183 u105 105),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3055,(R Z7444 u77 77),Z3055,Z3055⟩⟩,⟨⟨Z628,Z4904,Z628,Z628⟩,⟨(R u32 Z1631 32),Z6129,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z7003,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7543,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5203,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1847,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1847,Z1847⟩,⟨(R u114 (R u113 Z2556 113) 114),Z7132,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3493,(R (R Z7652 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨(R Z1198 u85 85),Z5410,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1995,Z6596,Z1995,Z1995⟩,⟨(R Z2810 u51 51),(R (R (R Z7338 u21 21) u75 75) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3683,Z7742,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3884,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5864,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R Z2236 u105 105),Z6839,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3114,(R (R Z7471 u77 77) u105 105),Z3114,Z3114⟩⟩,⟨⟨(R Z721 u77 77),Z5062,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1653 96),(R Z6253 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,(R (R Z7569 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z1014,Z5254,Z1014,Z1014⟩,⟨Z1874,(R (R (R Z6465 u21 21) u85 85) u105 105),Z1874,Z1874⟩,⟨(R u114 Z2669 114),Z7149,(R u114 Z2669 114),(R u114 Z2669 114)⟩,⟨Z3536,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3536,Z3536⟩⟩,⟨⟨(R u96 Z1241 96),Z5547,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z6684,Z2018,Z2018⟩,⟨Z2864,(R Z7358 u75 75),Z2864,Z2864⟩,⟨Z3733,Z7759,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31666 ok31666)
