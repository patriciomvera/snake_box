import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37736 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3375457) (lf 1171593) (lf 1171593)) (node (lf 1400875) (lf 9298140900131284402234) (lf 1400875) (lf 1400875)) (node (lf 2105521) (lf 134151224066152) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 9002956961756329164850) (lf 17114587351) (lf 17114587351))) (node (node (lf 1187857) (lf 9371765723749927010320) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1157515273583230988) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 909804097522712588) (lf 114912724033677) (lf 114912724033677)) (lf 17114685615)) (node (node (lf 84122774184073) (lf 7822194192156302082076) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 909809593067249686) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771155) (lf 882787997585014806) (lf 134704738771155) (lf 134704738771155)) (lf 1117028513516011702)) (node (node (lf 87421577519247) (lf 8043744273325080887326) (lf 87421577519247) (lf 87421577519247)) (node (lf 7010609527555859234970) (lf 17248370730) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626341195851) (lf 801732000385220646) (lf 67626341195851) (lf 67626341195851)) (lf 1056895))) (node (node (node (lf 10268844169) (lf 3539313) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 9371900864724097204300) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 9002677715489687502856) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 1107993268392362052) (lf 1810649) (lf 1810649))) (node (node (lf 7674566190327676371080) (lf 6862900447727854010392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3892756531) (lf 1125988426924900364) (lf 3892756531) (lf 3892756531)) (node (lf 14966972619) (lf 107761669537806) (lf 14966972619) (lf 14966972619)) (lf 16443662515)) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639449) (lf 10805788698) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 9224119719063502241818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727731871803)) (node (node (lf 1319069) (lf 9372026945722454507560) (lf 1319069) (lf 1319069)) (node (lf 12685107373) (lf 141299190431794) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 9224317884044176670758) (lf 122610245066907) (lf 122610245066907)) (lf 3457297))) (node (node (node (lf 24191134990349) (lf 3408255) (lf 24191134990349) (lf 24191134990349)) (node (lf 846773498580123812) (lf 9298276037806919712880) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 50033081294923) (lf 9127657480) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 16778215528) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 9371765728147973521432) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 141296774479886) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 7231871355800711905300) (lf 14027448465) (lf 14027448465)) (lf 139104664576213)) (node (node (lf 33537051025429) (lf 6862945487022662680606) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 11007172644) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 1125984577426096154) (lf 135804116164759) (lf 135804116164759)) (lf 9372081034555501134010)) (node (node (lf 125355869667493) (lf 9298276000423524368428) (lf 125355869667493) (lf 125355869667493)) (node (lf 8523341871) (lf 17248632906) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 135251339690026) (lf 8389369947) (lf 8389369947)) (lf 3457321))) (node (node (node (lf 43433863553039) (lf 8043483056850111528976) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904807) (lf 17248092168) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132458688581) (lf 91268860657676) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925323) (lf 9224471030620763357266) (lf 1925323) (lf 1925323))) (node (node (lf 100615985504407) (lf 7600770212876601507868) (lf 100615985504407) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 882794047583322132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055538430163) (lf 135249863294996) (lf 133055538430163) (lf 133055538430163)) (lf 9298262528114529304756)) (node (node (lf 8117288054694580748428) (lf 7600896314765679738910) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399648939) (lf 909818394999078950) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901657) (lf 11006705700) (lf 8120901657) (lf 8120901657)) (lf 1153060609204125884)) (node (node (lf 22542605918217) (lf 9371864823832450269238) (lf 22542605918217) (lf 22542605918217)) (node (lf 499769) (lf 16778535034) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 7748515314347014651954) (lf 14832738461) (lf 14832738461)) (lf 3375433)))) (node (node (node (node (lf 1368207) (lf 3490145) (lf 1368207) (lf 1368207)) (node (lf 3087368235) (lf 9298276008120105762874) (lf 3087368235) (lf 3087368235)) (node (lf 46734412161093) (lf 141304022384744) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 9224471013028577312818) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854089) (lf 7600977371862391160848) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686383) (lf 801729253753634828) (lf 16174686383) (lf 16174686383)) (node (lf 936861435992506508) (lf 81373390077966) (lf 936861435992506508) (lf 936861435992506508)) (lf 131957100495022)) (node (node (lf 101715094446217) (lf 7600842270470639566876) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418983) (lf 141297311383574) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785941) (lf 10067214358) (lf 121510330785941) (lf 121510330785941)) (lf 66528440393833)) (node (node (lf 122606218076303) (lf 9298140884738121613342) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224218816401005428890) (lf 93467146256426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 67626072694811) (lf 111061815083046) (lf 67626072694811) (lf 67626072694811)) (lf 2105599))) (node (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964941) (lf 9298276018015710412876) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098593321028) (lf 84671522357256) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1777873) (lf 13556875338) (lf 1777873) (lf 1777873))) (node (node (lf 1220629) (lf 6420223625954293252120) (lf 1220629) (lf 1220629)) (node (lf 102266796671155) (lf 1157507577135939598) (lf 102266796671155) (lf 102266796671155)) (node (lf 1712209) (lf 9530343438) (lf 1712209) (lf 1712209)) (lf 16846315731)) (node (node (lf 49481915809819) (lf 7527172387765978988572) (lf 49481915809819) (lf 49481915809819)) (node (lf 8120639513) (lf 88521021653018) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 97866870046746) (lf 1761367) (lf 1761367)) (lf 68177976049722)) (node (node (lf 29140078370853) (lf 7822230229749414133804) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058205) (lf 13154656324) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 7453286339975785627690) (lf 138003407855819) (lf 138003407855819)) (lf 3424537))) (node (node (node (lf 95118293082253) (lf 5756068777307456864272) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580074636) (lf 88520082333708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 137448081276936) (lf 120410416455883) (lf 120410416455883)) (node (lf 974887) (lf 135256305746036) (lf 974887) (lf 974887))) (node (node (lf 116560313417877) (lf 8043699234030272217112) (lf 116560313417877) (lf 116560313417877)) (node (lf 134702591025331) (lf 1157559254183215118) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948553) (lf 7231925398996240449556) (lf 16174948553) (lf 16174948553)) (lf 139104933028053)) (node (node (lf 85835946946058649289785356) (lf 8043555122140730982430) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 67624059232299) (lf 945846092506480676) (lf 67624059232299) (lf 67624059232299)) (node (lf 1108004270019068054) (lf 91270471270436) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9372076526007534436538)) (node (node (lf 3154452519) (lf 7600959373956556062766) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 1319016) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 909820590465564714) (lf 6241820701) (lf 6241820701)) (lf 3457327))) (node (node (node (lf 42884040622095) (lf 7379409277394614468624) (lf 42884040622095) (lf 42884040622095)) (node (lf 12819226795) (lf 141296371859464) (lf 12819226795) (lf 12819226795)) (node (lf 59928551710733) (lf 9002776796880513089548) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1126034055449444456) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782161559) (lf 8855148809891132719132) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 88520618999828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 81371109064724) (lf 48933972369429) (lf 48933972369429)) (lf 66528440148023)) (node (node (lf 1302559) (lf 8855274911780210950174) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 91270270517286) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384921) (lf 137449960325156) (lf 14564384921) (lf 14564384921)) (lf 14093889002893577273406)) (node (node (lf 89464347826477860678582280) (lf 9372080996614564446262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564857) (lf 141300801044554) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 9076680887656518287410) (lf 8523604059) (lf 8523604059)) (lf 3391821)))) (node (node (node (node (lf 22541666230281) (lf 3424615) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 9371864833728054919240) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111747322053) (lf 1157560360539963508) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 13154222148) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072140) (lf 9372080975723843518480) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879653521) (lf 945844441829752844) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 90169483231246) (lf 1695823) (lf 1695823)) (lf 13577380161132188794928)) (node (node (lf 7969714099905612644488) (lf 6863008536317934354460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7010591510958326464662) (lf 1125988427595989014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 945838392099880982) (lf 134704738771141) (lf 134704738771141)) (lf 136905775554777)) (node (node (lf 8191210140627843104910) (lf 7379481348182792060968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094124061) (lf 1107978977626996778) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 134151559610406) (lf 121510733439179) (lf 121510733439179)) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 9150666041026793046100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502109321) (lf 747672312182259720) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 14093713490) (lf 1712289) (lf 1712289))) (node (node (lf 46732801187861) (lf 6862963498122637312024) (lf 46732801187861) (lf 46732801187861)) (node (lf 133053390700723) (lf 765700456868823054) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965261) (lf 909805197034340366) (lf 7583965261) (lf 7583965261)) (lf 2007157)) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 1098966830100152346) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856315822162) (lf 115459056353306) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 139105067032763)) (node (node (lf 3489988645) (lf 7527109346167288709164) (lf 3489988645) (lf 3489988645)) (node (lf 16980091037) (lf 107762944933956) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 7453367404769078444074) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389))) (node (node (node (lf 94568470151309) (lf 7526956208386795044880) (lf 94568470151309) (lf 94568470151309)) (node (lf 25841409253391) (lf 1319041) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053962173398221003) (lf 666609717644263436) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584161833) (lf 111057923014730) (lf 7584161833) (lf 7584161833))) (node (node (lf 47830836387863) (lf 9372062965723380514840) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573477) (lf 725164212334313492) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033618231379) (lf 9002812830075578630164) (lf 50033618231379) (lf 50033618231379)) (lf 136905641074869)) (node (node (lf 86322065875085) (lf 6862999530218191224862) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624193450011) (lf 1157559255659610148) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 7453250307880231714852) (lf 5973401673) (lf 5973401673)) (lf 68727732019293)) (node (node (lf 100617059377319) (lf 7822257255745224917044) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 1319020) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 945849387216158762) (lf 14832853205) (lf 14832853205)) (lf 3359035))) (node (node (node (lf 13892722831) (lf 7600815242275805528080) (lf 13892722831) (lf 13892722831)) (node (lf 12819226767) (lf 1157503178955145228) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 882782499758440460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792233005)) (node (node (lf 14429905047) (lf 6641584557038233780252) (lf 14429905047) (lf 14429905047)) (node (lf 31339772796951) (lf 1125988427461771284) (lf 31339772796951) (lf 31339772796951)) (node (lf 46734814781461) (lf 90170020102166) (lf 46734814781461) (lf 46734814781461)) (lf 140204444672215)) (node (node (lf 34636696870927) (lf 7600959365160463040542) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528610995) (lf 1157560355305472038) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 7231889380094826070054) (lf 16711885001) (lf 16711885001)) (lf 17114816735)) (node (node (lf 92919941079177) (lf 9298059835337991585850) (lf 92919941079177) (lf 92919941079177)) (node (lf 1548473) (lf 1126010968322555978) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 11946229810) (lf 6376054815) (lf 6376054815)) (lf 3391829)))) (node (node (node (node (lf 21991843299337) (lf 3441009) (lf 21991843299337) (lf 21991843299337)) (node (lf 128655344107691) (lf 9298239987019668127816) (lf 128655344107691) (lf 128655344107691)) (node (lf 116561924391109) (lf 6567707497755597504520) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827033) (lf 909834883848290372) (lf 1827033) (lf 1827033))) (node (node (lf 114908697059469) (lf 7526974227183351070744) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284441139) (lf 88520082161676) (lf 32439284441139) (lf 32439284441139)) (node (lf 1504253957957607438) (lf 765690008958222350) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 140753663295664)) (node (node (lf 1269787) (lf 7600896313666168111132) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 1157518573057687578) (lf 3825655849) (lf 3825655849)) (node (lf 121510330671253) (lf 91269800181786) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410180837560)) (node (node (lf 270365) (lf 7527172394363048755240) (lf 270365) (lf 270365)) (node (lf 4094009373) (lf 17248436274) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 9224281855247157641254) (lf 121510733373595) (lf 121510733373595)) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 9372026971011221946454) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746287240) (lf 107761266884616) (lf 118760746287240) (lf 118760746287240)) (node (lf 1990891) (lf 137453047332946) (lf 1990891) (lf 1990891))) (node (node (lf 46182978256917) (lf 7600842268271616311320) (lf 46182978256917) (lf 46182978256917)) (node (lf 29140480991253) (lf 17248141326) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 82473304375316) (lf 7583965201) (lf 7583965201)) (lf 68727329169461)) (node (node (lf 119859250954395) (lf 9298140883638609985564) (lf 119859250954395) (lf 119859250954395)) (node (lf 12416524441) (lf 747687708901818404) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748119) (lf 135250265948186) (lf 119311441748119) (lf 119311441748119)) (lf 140204578660539)) (node (node (lf 125906229469349) (lf 9150539918246993887276) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 1157560357318737988) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 115460130095146) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522845))) (node (node (node (lf 918828892453732493) (lf 6862891436130552741904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318524510351) (lf 725160912994074632) (lf 97318524510351) (lf 97318524510351)) (node (lf 128657491869899) (lf 6125057699778824273932) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642281) (lf 115455969525842) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47281013456919) (lf 6641539521041959993372) (lf 47281013456919) (lf 47281013456919)) (node (lf 134702591025301) (lf 1157516373631746068) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410953392339) (lf 115458653700116) (lf 120410953392339) (lf 120410953392339)) (lf 9298276040563618513108)) (node (node (lf 121506572230797) (lf 8043600158137004769310) (lf 121506572230797) (lf 121506572230797)) (node (lf 67623924883483) (lf 11140382753) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 801730900605157412) (lf 8120901717) (lf 8120901717)) (lf 114852675792886373586534460)) (node (node (lf 100067236446375) (lf 9298113875234985246772) (lf 100067236446375) (lf 100067236446375)) (node (lf 9371806279240076607646) (lf 17248977012) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 1107978974741200938) (lf 14832804045) (lf 14832804045)) (lf 3473729))) (node (node (node (lf 11745353871) (lf 7600833256674315042832) (lf 11745353871) (lf 11745353871)) (node (lf 3288702993) (lf 1157507577001721868) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 9396125708) (lf 114912724082829) (lf 114912724082829)) (lf 17114734799)) (node (node (lf 31337759301653) (lf 9371702679952213475356) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 1157518572789252118) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 7231925400095752077334) (lf 64327135043605) (lf 64327135043605)) (lf 135805995245751)) (node (node (lf 52231030431767) (lf 9298077834343338311710) (lf 52231030431767) (lf 52231030431767)) (node (lf 102816351084699) (lf 882798996258062378) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 9224137740059081523238) (lf 1794139) (lf 1794139)) (lf 140204310257855)) (node (node (lf 828759099802173604) (lf 8043735281518988918842) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1515697) (lf 1108000967859552338) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 137450899849266) (lf 14967070927) (lf 14967070927)) (lf 3424599))))) (node (node (node (node (node (lf 1237129) (lf 3408225) (lf 1237129) (lf 1237129)) (node (lf 32438747504683) (lf 9371927876426256826426) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105505) (lf 141303619682408) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 97863783481394) (lf 14967038111) (lf 14967038111))) (node (node (lf 9346855575561) (lf 8043618164838932889616) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 747686058225090572) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 945832894541742092) (lf 121509793800333) (lf 121509793800333)) (lf 17114456239)) (node (node (lf 101715094462613) (lf 8043555121041219354652) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841239) (lf 1157536164975558678) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 111060741341206) (lf 119311307530389) (lf 119311307530389)) (lf 1144050661371592886)) (node (node (lf 105014032031895) (lf 9371909846634584522782) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029098) (lf 909820594022334506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626341195803) (lf 9076599816266155704358) (lf 67626341195803) (lf 67626341195803)) (lf 1056893))) (node (node (node (lf 11342585993) (lf 3375481) (lf 11342585993) (lf 11342585993)) (node (lf 33538124898341) (lf 9150666036628746534988) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 9076464691784659927048) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810641) (lf 1126007667170279492) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850316) (lf 7526983234382605828120) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816619602099) (lf 1157562552583929868) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893197967) (lf 111060204470286) (lf 13893197967) (lf 13893197967)) (lf 16846348531)) (node (node (lf 31887850700827) (lf 9150422815860589019164) (lf 31887850700827) (lf 31887850700827)) (node (lf 8120639541) (lf 909815645750247450) (lf 8120639541) (lf 8120639541)) (node (lf 9002984002601856041108) (lf 7231889373497756303386) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69827243499579)) (node (node (lf 1319065) (lf 9372062974519473537064) (lf 1319065) (lf 1319065)) (node (lf 12685107357) (lf 1157560356110778418) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 1125991174495862822) (lf 138003676356811) (lf 138003676356811)) (lf 3490065))) (node (node (node (lf 41783321034765) (lf 3473791) (lf 41783321034765) (lf 41783321034765)) (node (lf 792728653582860428) (lf 9372063014101892137072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5235114059) (lf 9127690248) (lf 5235114059) (lf 5235114059)) (node (lf 134155788124324) (lf 16375513196) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 98966516727957) (lf 7379535382582227583000) (lf 98966516727957) (lf 98966516727957)) (node (lf 93091568025198314593222676) (lf 88520216379406) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 91269397528596) (lf 14027432137) (lf 14027432137)) (lf 139104664576181)) (node (node (lf 51129237069845) (lf 8043537107742221467678) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064487963) (lf 11006910500) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568621101266) (lf 1098962979259252762) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9372081034555501002938)) (node (node (lf 125356406538405) (lf 9372062976718496792620) (lf 125356406538405) (lf 125356406538405)) (node (lf 8523341855) (lf 14094180434) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 137450362978346) (lf 6241869853) (lf 6241869853)) (lf 3522857))) (node (node (node (lf 43433863667727) (lf 6198817656675055681552) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 909815644542287880) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 747674511205515276) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925291) (lf 134148204101736) (lf 1925291) (lf 1925291))) (node (node (lf 118208171548823) (lf 7822131141761518780444) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 10805739540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133055538446547) (lf 137448886583316) (lf 133055538446547) (lf 133055538446547)) (lf 9298276040562678857908)) (node (node (lf 8117414157133615939732) (lf 7822257243650597011486) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399648923) (lf 945847192018108454) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 11006738468) (lf 14564384981) (lf 14564384981)) (lf 2089087)) (node (node (lf 57727112241189) (lf 9371900852629469298742) (lf 57727112241189) (lf 57727112241189)) (node (lf 499761) (lf 17249026170) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 882803390479368242) (lf 16980353181) (lf 16980353181)) (lf 3424585)))) (node (node (node (node (lf 1368215) (lf 3514795) (lf 1368215) (lf 1368215)) (node (lf 3892674603) (lf 8855355999663247949896) (lf 3892674603) (lf 3892674603)) (node (lf 5100863557) (lf 141303619682412) (lf 5100863557) (lf 5100863557)) (node (lf 778329) (lf 111063828348996) (lf 778329) (lf 778329))) (node (node (lf 44531361898505) (lf 9371864802941729341456) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686313) (lf 882794047046451212) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989769868) (lf 9076464695083194810382) (lf 990906280989769868) (lf 990906280989769868)) (lf 139654084542638)) (node (node (lf 119307280490633) (lf 6862999529118679597084) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968418967) (lf 1098966829831716886) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 134150485868566) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955258445950812216)) (node (node (lf 7010483411371519295630) (lf 9371927861033094037534) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227823600260169882) (lf 141298653528106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072629275) (lf 115459861659686) (lf 67626072629275) (lf 67626072629275)) (lf 2105597))) (node (node (node (lf 13490266249) (lf 3473785) (lf 13490266249) (lf 13490266249)) (node (lf 59926403915789) (lf 9372062994310682837068) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098593320968) (lf 9002704737087451774984) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105561) (lf 134153975529546) (lf 2105561) (lf 2105561))) (node (node (lf 29139004497941) (lf 6641584554839210524696) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089973376620331187) (lf 725164211931660302) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465229) (lf 134149948997646) (lf 5436465229) (lf 5436465229)) (lf 16846315699)) (node (node (lf 102815008792731) (lf 9371846795140289593372) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 141297579786266) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587159) (lf 107762474844186) (lf 48934106587159) (lf 48934106587159)) (lf 69277487677498)) (node (node (lf 28590255439909) (lf 9150395803058917769260) (lf 28590255439909) (lf 28590255439909)) (node (lf 16980091061) (lf 17248583748) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 801734199140040746) (lf 120410684874907) (lf 120410684874907)) (lf 3473689))) (node (node (node (lf 112710479126669) (lf 5829855753602429288464) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 88520216551438) (lf 1433647) (lf 1433647)) (node (lf 129206509478091) (lf 909801898499457032) (lf 129206509478091) (lf 129206509478091)) (node (lf 196820501069862) (lf 137455329034356) (lf 196820501069862) (lf 196820501069862))) (node (node (lf 954862087519273109) (lf 9371864807339775852568) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103915996995749) (lf 1157560353694859278) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027399313) (lf 97866467393556) (lf 14027399313) (lf 14027399313)) (lf 139104933028021)) (node (node (lf 85837127663781805736280084) (lf 7379481342685233922078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624059232283) (lf 90170758856740) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108007568621101206) (lf 747687705345048612) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2072701)) (node (node (lf 3691323431) (lf 9372026949020989390894) (lf 3691323431) (lf 3691323431)) (node (lf 17114325179) (lf 1056872) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 9002920928561263624234) (lf 8389369933) (lf 8389369933)) (lf 3506479))) (node (node (node (lf 42884040736783) (lf 7526983229984559317008) (lf 42884040736783) (lf 42884040736783)) (node (lf 11745452175) (lf 1157559253780561928) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 97865930522636) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1126035154961088616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282224791) (lf 9150296715071022415900) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424645268) (lf 141297177133076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995625029) (lf 1098959680724336660) (lf 51132995625029) (lf 51132995625029)) (lf 8523800663)) (node (node (lf 17044242358287) (lf 9150422816960100646942) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001394393243) (lf 141298385125414) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 945846088681275428) (lf 14564368585) (lf 14564368585)) (lf 14093889002893308837950)) (node (node (lf 89464347826477860678565896) (lf 7527172404258653405242) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564849) (lf 1098989370558283850) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 9224254840246463135794) (lf 6376087583) (lf 6376087583)) (lf 3490125)))) (node (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266259734699) (lf 9298113886230101524552) (lf 102266259734699) (lf 102266259734699)) (node (lf 125907840344261) (lf 76974940848136) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056857) (lf 134153572876356) (lf 1056857) (lf 1056857))) (node (node (lf 82209907429036952849072136) (lf 5829873772398985314328) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686377) (lf 1157540562351046668) (lf 16174686377) (lf 16174686377)) (node (lf 44535523139599) (lf 91268994875406) (lf 44535523139599) (lf 44535523139599)) (lf 13577380161131920359472)) (node (node (lf 7969822190145161576596) (lf 8043600157037493141532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925158) (lf 738678859909857306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 90170288537626) (lf 119311307415701) (lf 119311307415701)) (lf 136905775325369)) (node (node (lf 8191210140627843072142) (lf 7822230227550390878248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389107771) (lf 1125993376136511530) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 135251071254566) (lf 138003542139091) (lf 138003542139091)) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 9372026969911710318676) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761216090308) (lf 93467615510536) (lf 118761216090308) (lf 118761216090308)) (node (lf 9445732885817342951584) (lf 14093746258) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 28589181566997) (lf 7527046284777389129752) (lf 28589181566997) (lf 28589181566997)) (node (lf 1482805) (lf 1157522970298957838) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 78072574181390) (lf 5436448785) (lf 5436448785)) (lf 68727597867093)) (node (node (lf 102265185861787) (lf 8043744272225569259548) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416622761) (lf 1157559254988521498) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 10335617050) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204578857179)) (node (node (lf 3490021413) (lf 8043618180232095678508) (lf 3490021413) (lf 3490021413)) (node (lf 4228341815) (lf 141300398391364) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 882798992432857130) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773))) (node (node (node (lf 112160656195725) (lf 7600743184681767469072) (lf 112160656195725) (lf 112160656195725)) (node (lf 34637770743823) (lf 17247830049) (lf 34637770743823) (lf 34637770743823)) (node (lf 119860593524939) (lf 9076464693983683182604) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121032777) (lf 1098989367538286666) (lf 8121032777) (lf 8121032777))) (node (node (lf 47832447000599) (lf 6198817663272125448220) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 1157509776561881108) (lf 134702322573461) (lf 134702322573461)) (node (lf 5772050515) (lf 107762072190996) (lf 5772050515) (lf 5772050515)) (lf 139104664461525)) (node (node (lf 103914386186389) (lf 7896017198347805163550) (lf 103914386186389) (lf 103914386186389)) (node (lf 32439015923739) (lf 1125990077601628196) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 765702103586127908) (lf 8120901719) (lf 8120901719)) (lf 68727732019261)) (node (node (lf 11745435815) (lf 8043618184630142189620) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 2105452) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 945849387484594218) (lf 14832853197) (lf 14832853197)) (lf 3375425))) (node (node (node (lf 96217938927759) (lf 6420241635954756255760) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 725160913262510092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 111060070252556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68177238007884)) (node (node (lf 963870386419859607) (lf 6862945485923151052828) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 34638307680295) (lf 1157509776696098838) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 91269531746326) (lf 64327135158293) (lf 64327135158293)) (lf 140204444672183)) (node (node (lf 52228882915343) (lf 8043681222930297585694) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911211163) (lf 1125991177113255974) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 93469628776486) (lf 14564270233) (lf 14564270233)) (lf 17114816703)) (node (node (lf 97318121808009) (lf 8043699252721969889338) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548465) (lf 141301337882706) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 11946262578) (lf 6375989279) (lf 6375989279)) (lf 3424597)))) (node (node (node (node (lf 39584029343753) (lf 3457393) (lf 39584029343753) (lf 39584029343753)) (node (lf 128655344124075) (lf 9372026963314640552008) (lf 128655344124075) (lf 128655344124075)) (node (lf 125358017413317) (lf 81372987424776) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827025) (lf 945863680867319876) (lf 1827025) (lf 1827025))) (node (node (lf 97316510998665) (lf 8043483061248158040088) (lf 97316510998665) (lf 97316510998665)) (node (lf 31889461510195) (lf 141296640294924) (lf 31889461510195) (lf 31889461510195)) (node (lf 14027448523) (lf 7231925395697705566222) (lf 14027448523) (lf 14027448523)) (lf 16577896691)) (node (node (lf 32437673631771) (lf 7822257242551085383708) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655833) (lf 801729254693158938) (lf 3825655833) (lf 3825655833)) (node (lf 134704470204565) (lf 7453232287984164061210) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 270361) (lf 7600959370658021179432) (lf 270361) (lf 270361)) (node (lf 8389107757) (lf 909824992068845618) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139035) (lf 945847188192903206) (lf 138003542139035) (lf 138003542139035)) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059277) (lf 9372081014206750490710) (lf 103915460059277) (lf 103915460059277)) (node (lf 118761216090248) (lf 9076680864566774104072) (lf 118761216090248) (lf 118761216090248)) (node (lf 16242262244) (lf 884840) (lf 16242262244) (lf 16242262244))) (node (node (lf 99516339658901) (lf 6715425574329711493144) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412517) (lf 909815644944941070) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 675621314945531924) (lf 14027448525) (lf 14027448525)) (lf 68177774944340)) (node (node (lf 119859250970779) (lf 9371927859933582409756) (lf 119859250970779) (lf 119859250970779)) (node (lf 16711622825) (lf 765702107411333156) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 137449289236506) (lf 135804250415255) (lf 135804250415255)) (lf 138005018534075)) (node (node (lf 125906229502117) (lf 9298113870836938735660) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 1126007669787672644) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 11409358890) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007))) (node (node (node (lf 1171471) (lf 7379400270195359711248) (lf 1171471) (lf 1171471)) (node (lf 11879702699) (lf 1157506477221642248) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 90169349013516) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1098993765584797778) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47282624069655) (lf 6715326497336932417564) (lf 47282624069655) (lf 47282624069655)) (node (lf 103915996881045) (lf 765700457271476244) (lf 103915996881045) (lf 103915996881045)) (node (lf 133605361361107) (lf 9932963860) (lf 133605361361107) (lf 133605361361107)) (lf 9298276040563618513076)) (node (node (lf 103914386137229) (lf 9371765731446508404766) (lf 103914386137229) (lf 103914386137229)) (node (lf 94902964506261946789871642) (lf 11141390374) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385241) (lf 107763145932836) (lf 5973385241) (lf 5973385241)) (lf 1153060609606975708)) (node (node (lf 1384489) (lf 9372026952319524274228) (lf 1384489) (lf 1384489)) (node (lf 516153) (lf 16510099574) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 1125993373519118378) (lf 16980353237) (lf 16980353237)) (lf 3506497))) (node (node (node (lf 13892837519) (lf 8043555114444149587984) (lf 13892837519) (lf 13892837519)) (node (lf 7583703085) (lf 725164211797442572) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 134149814779916) (lf 121509793849541) (lf 121509793849541)) (lf 17114734767)) (node (node (lf 84628054252200188107210772) (lf 6862963500321660567580) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 801729254424723478) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 97866601611286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310192311)) (node (node (lf 86441664234464075638292494) (lf 9371864810638310735902) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 138001260109995) (lf 11408850977) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278171) (lf 7231925408891845099558) (lf 51133398278171) (lf 51133398278171)) (lf 17114587327)) (node (node (lf 828755251310133384) (lf 8043744288718243676218) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1515681) (lf 1126015366369067090) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 909824988243640370) (lf 17114587355) (lf 17114587355)) (lf 3539287))))) (node (node (node (node (node (lf 1368201) (lf 3440993) (lf 1368201) (lf 1368201)) (node (lf 31888924573739) (lf 9150666026733141884986) (lf 31888924573739) (lf 31888924573739)) (node (lf 9445588753034933305504) (lf 141303753916520) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 1098976173398753330) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854093) (lf 7527172381168909221904) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702697) (lf 1157516373094875148) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989769924) (lf 76973062553612) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654084772046)) (node (node (lf 119307280507029) (lf 6862972507520915324956) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322675) (lf 141297311350806) (lf 135802505322675) (lf 135802505322675)) (node (lf 121510330785989) (lf 115458787917846) (lf 121510330785989) (lf 121510330785989)) (lf 1144050111280234678)) (node (node (lf 122606218076311) (lf 8855419026968287068190) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150620029082) (lf 945849391041364010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 107763280150566) (lf 67626072694859) (lf 67626072694859)) (lf 1056889))) (node (node (node (lf 13490069641) (lf 3408249) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 9298239989218691383372) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 82472499068936) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105565) (lf 115462277578826) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252850312) (lf 7600770210677578252312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133603213615283) (lf 725160913396727822) (lf 133603213615283) (lf 133603213615283)) (node (lf 14966972559) (lf 115458251046926) (lf 14966972559) (lf 14966972559)) (lf 16577880275)) (node (node (lf 49480036745243) (lf 9297996768450533867548) (lf 49480036745243) (lf 49480036745243)) (node (lf 3825541145) (lf 1157536165243994138) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 93468823470106) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69277555056730)) (node (node (lf 1319057) (lf 9372080988917983051816) (lf 1319057) (lf 1319057)) (node (lf 16980091067) (lf 1125997774183022642) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 7231925411090868355114) (lf 122610245001371) (lf 122610245001371)) (lf 3522833))) (node (node (node (lf 41784394776589) (lf 3506559) (lf 41784394776589) (lf 41784394776589)) (node (lf 846773498580123788) (lf 9372081028500401651824) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6040420427) (lf 134149546344456) (lf 6040420427) (lf 6040420427)) (node (lf 974953) (lf 16509747308) (lf 974953) (lf 974953))) (node (node (lf 116558702772373) (lf 8043618169236979400728) (lf 116558702772373) (lf 116558702772373)) (node (lf 101716973740197) (lf 141296774512654) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948557) (lf 93468420816916) (lf 16174948557) (lf 16174948557)) (lf 134706483601589)) (node (node (lf 33537051025421) (lf 6862963501421172195358) (lf 33537051025421) (lf 33537051025421)) (node (lf 67624059232307) (lf 17248321572) (lf 67624059232307) (lf 67624059232307)) (node (lf 999917878962176150) (lf 6272640672762163413028) (lf 999917878962176150) (lf 999917878962176150)) (lf 9372081034554964132026)) (node (node (lf 125356406571173) (lf 9372080991117006307372) (lf 125356406571173) (lf 125356406571173)) (node (lf 12819325111) (lf 17248698450) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 7748542331546732412970) (lf 6241820749) (lf 6241820749)) (lf 3391789))) (node (node (node (lf 25290780835855) (lf 6346391609265000529936) (lf 25290780835855) (lf 25290780835855)) (node (lf 11745452199) (lf 88519813693448) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 93467883945996) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 135247849947240) (lf 16846250187) (lf 16846250187))) (node (node (lf 12282175639) (lf 7895918118056491204636) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424759956) (lf 909815645347594260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 909808495569223700) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 8117414157133615939724) (lf 7896044219945569435678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001394393267) (lf 91270270484518) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 134151425392676) (lf 14564384969) (lf 14564384969)) (lf 14093889002893577470014)) (node (node (lf 57727112241161) (lf 9372026953419035902006) (lf 57727112241161) (lf 57727112241161)) (node (lf 96718788214909369626001440) (lf 945866983227408458) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 882803390747803698) (lf 6376087639) (lf 6376087639)) (lf 3457353)))) (node (node (node (node (lf 91269532598408) (lf 3539297) (lf 91269532598408) (lf 91269532598408)) (node (lf 3892690987) (lf 9150503904843137646664) (lf 3892690987) (lf 3892690987)) (node (lf 5637734469) (lf 141303753916524) (lf 5637734469) (lf 5637734469)) (node (lf 778321) (lf 115461874925636) (lf 778321) (lf 778321))) (node (node (lf 44531361882121) (lf 9372026932528314974224) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686289) (lf 10805673996) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 82472901722126) (lf 990904631520952460) (lf 990904631520952460)) (lf 139653681889454)) (node (node (lf 119309428007061) (lf 8043591149838238384156) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322663) (lf 1157559254720086038) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 135249997512726) (lf 117112149942421) (lf 117112149942421)) (lf 113643749955258445145505848)) (node (node (lf 8191075032088930599054) (lf 9150666011339979096094) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094124085) (lf 93469293772842) (lf 4094124085) (lf 4094124085)) (node (lf 104575551798932480008470554) (lf 11140923430) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105593))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 9372081008709192351820) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485861384) (lf 90169080578056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 135253487173706) (lf 1777825) (lf 1777825))) (node (node (lf 46731190542357) (lf 7600815246673852039192) (lf 46731190542357) (lf 46731190542357)) (node (lf 133053122248883) (lf 738678859104550926) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436465225) (lf 135249460641806) (lf 5436465225) (lf 5436465225)) (lf 16309182643)) (node (node (lf 120407194837147) (lf 8043699236229295472668) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639145) (lf 88521021685786) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 9224254827052323602458) (lf 52232641470487) (lf 52232641470487)) (lf 140204713140467)) (node (node (lf 28590255439909) (lf 9297969755648862617644) (lf 28590255439909) (lf 28590255439909)) (node (lf 12684992669) (lf 909834887673495620) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 801734199408476202) (lf 138003407855771) (lf 138003407855771)) (lf 3490073))) (node (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349391) (lf 88520619204628) (lf 26941189349391) (lf 26941189349391)) (node (lf 129207314784459) (lf 78074720927756) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121098345) (lf 137455463252086) (lf 8121098345) (lf 8121098345))) (node (node (lf 1237015) (lf 9150666008041444212760) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1125988427059118094) (lf 103915996995733) (lf 103915996995733)) (node (lf 16174948497) (lf 7748434233061047418900) (lf 16174948497) (lf 16174948497)) (lf 136905641205973)) (node (node (lf 85837127663781805736280076) (lf 8043564129339985739806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638576115739) (lf 141298250874916) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108007568553951382) (lf 7231889378995314442276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727732084845)) (node (node (lf 3691372583) (lf 7896026217641687826484) (lf 3691372583) (lf 3691372583)) (node (lf 12819292335) (lf 2105448) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9076707904856236048426) (lf 6241755165) (lf 6241755165)) (lf 3391797))) (node (node (node (lf 10671497359) (lf 8043492064049366286352) (lf 10671497359) (lf 10671497359)) (node (lf 12819226791) (lf 1157560353292206088) (lf 12819226791) (lf 12819226791)) (node (lf 51132458639373) (lf 9002812825677532119052) (lf 51132458639373) (lf 51132458639373)) (lf 68727060930605)) (node (node (lf 14429708439) (lf 9297870667660967264284) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 88520619032596) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 84672461881366) (lf 51132995624981) (lf 51132995624981)) (lf 7986667575)) (node (node (lf 34636696870935) (lf 9297996769550045495326) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911276715) (lf 1098969579348983846) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 90167202086948) (lf 16711885013) (lf 16711885013)) (lf 17114816759)) (node (node (lf 97318121824421) (lf 8043681238323460374586) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564833) (lf 1157559258209747018) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 111062620389426) (lf 6376054863) (lf 6376054863)) (lf 3359055)))) (node (node (node (node (lf 40134926016521) (lf 3506535) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 9371909869724328706120) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 125908377215173) (lf 9076428662987640897544) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 135253084520516) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849055752) (lf 6346382606463792283672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686353) (lf 88520082128908) (lf 16174686353) (lf 16174686353)) (node (lf 52232104534031) (lf 7453232281387094294542) (lf 52232104534031) (lf 52232104534031)) (lf 111225898279994892218925104)) (node (node (lf 7969822190145161576584) (lf 9371765730346996776988) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651925142) (lf 747686059164614682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 6272640667264605274138) (lf 134704738771093) (lf 134704738771093)) (lf 9445854497302812229816)) (node (node (lf 1318945) (lf 9371765736944066543656) (lf 1318945) (lf 1318945)) (node (lf 4094074909) (lf 1157562554597195818) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 137450094542886) (lf 121510733439131) (lf 121510733439131)) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318390292621) (lf 9372062998708729348180) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211803272) (lf 97865662087176) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925349) (lf 134154512400466) (lf 1925349) (lf 1925349))) (node (node (lf 46181367611413) (lf 7379481339386699038744) (lf 46181367611413) (lf 46181367611413)) (node (lf 31339638579237) (lf 882794047180668942) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 1098956382189453326) (lf 7583965257) (lf 7583965257)) (lf 68727597867061)) (node (node (lf 119857371906203) (lf 8855419025868775440412) (lf 119857371906203) (lf 119857371906203)) (node (lf 12416622745) (lf 1125988427864424474) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822102) (lf 10335649818) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 140204578857147)) (node (node (lf 99517413531813) (lf 7527172396562072010796) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 1098986072023400516) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 9224254835848416624682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440925))) (node (node (node (lf 112161729937549) (lf 5829873768000938803216) (lf 112161729937549) (lf 112161729937549)) (node (lf 11142112670088899641358) (lf 725156514947497992) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128656686547147) (lf 82472767504396) (lf 128656686547147) (lf 128656686547147)) (node (lf 8121032745) (lf 1126010965705162826) (lf 8121032745) (lf 8121032745))) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 738678859507204116) (lf 101716973625493) (lf 101716973625493)) (node (lf 6040485971) (lf 882786897804951572) (lf 6040485971) (lf 6040485971)) (lf 139104664461493)) (node (node (lf 121506572230805) (lf 8043591150937750011934) (lf 121506572230805) (lf 121506572230805)) (node (lf 67623924949035) (lf 765703206922960934) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 7231925407792333471780) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658288700)) (node (node (lf 12282306727) (lf 7527172400960118521908) (lf 12282306727) (lf 12282306727)) (node (lf 17114325167) (lf 16375881844) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 9002956957358282653738) (lf 16980353243) (lf 16980353243)) (lf 3408193))) (node (node (node (lf 113810124972175) (lf 6862963493724590800912) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 1157506477490077708) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 115458116829196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 61579966644268)) (node (node (lf 1253401) (lf 8043537106642709839900) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 1157515274254319638) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 747680008763654166) (lf 48933972254741) (lf 48933972254741)) (lf 136905775308983)) (node (node (lf 52231030431771) (lf 7600977379558972555294) (lf 52231030431771) (lf 52231030431771)) (node (lf 138001528610987) (lf 801734202965245994) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 7748398214159633039398) (lf 16711884953) (lf 16711884953)) (lf 17114783967)) (node (node (lf 101716168319113) (lf 9371864826031473524794) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548449) (lf 1098993768604794962) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 134152364916786) (lf 8523603999) (lf 8523603999)) (lf 3539285)))) (node (node (node (node (lf 39585103085577) (lf 3482023) (lf 39585103085577) (lf 39585103085577)) (node (lf 1417261) (lf 9372062992111659581512) (lf 1417261) (lf 1417261)) (node (lf 125358554284229) (lf 7453151213295266594824) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105567) (lf 107759388131396) (lf 2105567) (lf 2105567))) (node (node (lf 114908697043081) (lf 6420178589958019465240) (lf 114908697043081) (lf 114908697043081)) (node (lf 3624304691) (lf 1098966829160628236) (lf 3624304691) (lf 3624304691)) (node (lf 114912858300559) (lf 97866064740366) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147)) (node (node (lf 50029859676187) (lf 7896044218846057807900) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639543) (lf 1157522971104264218) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 7748380193164053757978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827377979483)) (node (node (lf 270353) (lf 9371846801737359360040) (lf 270353) (lf 270353)) (node (lf 8389107741) (lf 945853789087875122) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 945847188461338662) (lf 122610245066955) (lf 122610245066955)) (lf 3408145))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 9150666044325327929434) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211803272) (lf 111059801817096) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16443547845) (lf 16375513192) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525703317) (lf 7896017195049270280216) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987412501) (lf 1157536164438687758) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 84672327663636) (lf 14027448521) (lf 14027448521)) (lf 65978550091828)) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 801730904430362660) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 945840591123136538) (lf 135804653068499) (lf 135804653068499)) (lf 138004481663163)) (node (node (lf 98967590600869) (lf 9150666019036560490540) (lf 98967590600869) (lf 98967590600869)) (node (lf 8523341879) (lf 13556596769) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 11409391658) (lf 6241869909) (lf 6241869909)) (lf 3408159))) (node (node (node (lf 25840603766799) (lf 7600761199080276983824) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702695) (lf 765700456466169864) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 6567788564747913576460) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 1108000964973756498) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47282624118807) (lf 6862900449926877265948) (lf 47282624118807) (lf 47282624118807)) (node (lf 134702859460773) (lf 1157518572655034388) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130461395) (lf 9932996628) (lf 119861130461395) (lf 119861130461395)) (lf 9298276040563618382004)) (node (node (lf 121506572181645) (lf 7379535385880762466334) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550665770) (lf 11141128230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901705) (lf 111061680865316) (lf 8120901705) (lf 8120901705)) (lf 1153060609606975676)) (node (node (lf 26940786663461) (lf 8043618185729653817398) (lf 26940786663461) (lf 26940786663461)) (node (lf 516145) (lf 17248993398) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 9224471008630530801706) (lf 14832803997) (lf 14832803997)) (lf 3522881))) (node (node (node (lf 13892968591) (lf 7379481334988652527632) (lf 13892968591) (lf 13892968591)) (node (lf 3288670225) (lf 1157509776025010188) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 135249326424076) (lf 112713566560397) (lf 112713566560397)) (lf 16174932143)) (node (node (lf 84628054252200188107210760) (lf 7379472334386467536924) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135802102669491) (lf 882794047717539862) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 107762206408726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144050661371822294)) (node (node (lf 86441664369572614550798358) (lf 8043708244528061857822) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001260109979) (lf 11409825834) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626206978075) (lf 97867675353126) (lf 67626206978075) (lf 67626206978075)) (lf 9445881521099733975230)) (node (node (lf 828759099802173576) (lf 8855419042361449857082) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 2105529) (lf 10805411944) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 9002920932959310135346) (lf 14967070879) (lf 14967070879)) (lf 3359067))))) (node (node (node (node (node (lf 1237135) (lf 3473761) (lf 1237135) (lf 1237135)) (node (lf 31888924573739) (lf 9372026955618059157562) (lf 31888924573739) (lf 31888924573739)) (node (lf 1613893) (lf 137449758998632) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1107983372787712050) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361898509) (lf 7600959357463881646096) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702673) (lf 765700456734605324) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 1125976880844701708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654084772014)) (node (node (lf 101715094462601) (lf 7527055294175667142684) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 88520753250326) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206611) (lf 10067181590) (lf 134705007206611) (lf 134705007206611)) (lf 2039929)) (node (node (lf 105014032031887) (lf 9150566932148176764958) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 93469293740074) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 882796793678037030) (lf 50033349713947) (lf 50033349713947)) (lf 1056881))) (node (node (node (lf 11342651529) (lf 3424633) (lf 11342651529) (lf 11342651529)) (node (lf 59926403964965) (lf 9372026965513663807564) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7231817306008113594376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 13556842570) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252833928) (lf 8043492068447412797464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213631667) (lf 1157506477624295438) (lf 133603213631667) (lf 133603213631667)) (node (lf 999913480378728590) (lf 9530310670) (lf 999913480378728590) (lf 999913480378728590)) (lf 16577880243)) (node (node (lf 49481915793435) (lf 9371783744745506291740) (lf 49481915793435) (lf 49481915793435)) (node (lf 8120639529) (lf 945844442769276954) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834291348) (lf 7231925402294775332890) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69277555056698)) (node (node (lf 1351717) (lf 7527055302971760164908) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 1157562555134066738) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 97867943788586) (lf 138003676356763) (lf 138003676356763)) (lf 3408153))) (node (node (node (lf 41784394874893) (lf 3539327) (lf 41784394874893) (lf 41784394874893)) (node (lf 846771849111306380) (lf 9372081032898448162936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6040436811) (lf 135249057988616) (lf 6040436811) (lf 6040436811)) (node (lf 860199) (lf 16778215532) (lf 860199) (lf 860199))) (node (node (lf 116560313385109) (lf 9371846792941266337816) (lf 116560313385109) (lf 116560313385109)) (node (lf 101716973740181) (lf 1098966829294845966) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432081) (lf 765693307493105684) (lf 14027432081) (lf 14027432081)) (lf 139104933028069)) (node (node (lf 51129237069837) (lf 7527046288075924013086) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064422427) (lf 909817295487451172) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061571222) (lf 7231871364596804927524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298289549712696230074)) (node (node (lf 1368103) (lf 8043618181331607306286) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 852001) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 909820590197129258) (lf 8389369941) (lf 8389369941)) (lf 3506477))) (node (node (node (lf 42882966880271) (lf 6862900443329807499280) (lf 42882966880271) (lf 42882966880271)) (node (lf 105015105904783) (lf 141296371826696) (lf 105015105904783) (lf 105015105904783)) (node (lf 59929625469003) (lf 765688909446594572) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 1108019656671527016) (lf 16846250155) (lf 16846250155))) (node (node (lf 14429659287) (lf 8043492070646436053020) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 945844442366623764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 945837292588253204) (lf 48933972369477) (lf 48933972369477)) (lf 8121147479)) (node (node (lf 8117414157133615890572) (lf 8043618172535514284062) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 141298385092646) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 135250937036836) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634616894)) (node (node (lf 57727112224777) (lf 9372062982216054931510) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564861) (lf 111061479817290) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 9002893911361545863218) (lf 6376087631) (lf 6376087631)) (lf 3539273)))) (node (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 9298077857433082495048) (lf 102816082665643) (lf 102816082665643)) (node (lf 5637767237) (lf 137449758998636) (lf 5637767237) (lf 5637767237)) (node (lf 761945) (lf 13154189380) (lf 761945) (lf 761945))) (node (node (lf 44533509398537) (lf 9372062961325334003728) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686381) (lf 909815644810723340) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989720716) (lf 84671925010446) (lf 990906280989720716) (lf 990906280989720716)) (lf 1974385)) (node (node (lf 6789122479188201341064) (lf 9297969746852769595420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135801968320663) (lf 1157560354231730198) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 137449020801046) (lf 134704470319253) (lf 134704470319253)) (lf 113643749955257345633878072)) (node (node (lf 8191210140627843104918) (lf 9372026940224896368670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094124077) (lf 1098971778372239402) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 11140956198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105585))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (node (lf 90671650296583557193433100) (lf 9372026966613175435342) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455598217) (lf 91268592222216) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 137452510462026) (lf 2105553) (lf 2105553))) (node (node (lf 46732801155093) (lf 9371702677753190219800) (lf 46732801155093) (lf 46732801155093)) (node (lf 133053390684339) (lf 747686058359308302) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465169) (lf 137448483930126) (lf 5436465169) (lf 5436465169)) (lf 9224480056519836713138)) (node (node (lf 120409073885339) (lf 9371864809538799108124) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 141297579819034) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 111061009776666) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140459)) (node (node (lf 2953117733) (lf 9371765739143089799212) (lf 2953117733) (lf 2953117733)) (node (lf 16980091053) (lf 141300398358596) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 107763548586026) (lf 138003407790235) (lf 138003407790235)) (lf 3522841))) (node (node (node (lf 112711552966797) (lf 6420151563962208682000) (lf 112711552966797) (lf 112711552966797)) (node (lf 34637770743847) (lf 93469293944874) (lf 34637770743847) (lf 34637770743847)) (node (lf 129207314800843) (lf 81373255860236) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161865) (lf 945866979402203210) (lf 7584161865) (lf 7584161865))) (node (node (lf 30238650343447) (lf 9372026936926361485336) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 1157562552718147598) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 801722104512135188) (lf 1728595) (lf 1728595)) (lf 136905641205941)) (node (node (lf 85837127663781805736230924) (lf 6715425577628246376478) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67624193450035) (lf 90170758889508) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401685) (lf 93469494558756) (lf 5973401685) (lf 5973401685)) (lf 68727732084797)) (node (node (lf 29689901285415) (lf 9371765743541136310324) (lf 29689901285415) (lf 29689901285415)) (node (lf 12819292319) (lf 884769) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9224281857446180896810) (lf 8389369885) (lf 8389369885)) (lf 3424565))) (node (node (node (lf 11745239183) (lf 6420223621556246741008) (lf 11745239183) (lf 11745239183)) (node (lf 11745419407) (lf 725157614727577612) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 107761535320076) (lf 59928551661581) (lf 59928551661581)) (lf 62129722466349)) (node (node (lf 118209782210711) (lf 9371657643955939688476) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796967) (lf 1098966829697499156) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 7231862349700968775702) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672243)) (node (node (lf 52228882915351) (lf 9371783745845017919518) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911276699) (lf 1157559255793827878) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 6567806593440074252326) (lf 14564368537) (lf 14564368537)) (lf 140204578889919)) (node (node (lf 101716168335525) (lf 8855337977568157040698) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105535) (lf 1157560357721391178) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 115460666966066) (lf 8523604055) (lf 8523604055)) (lf 3457359)))) (node (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654538801323) (lf 9150666034429723279432) (lf 128654538801323) (lf 128654538801323)) (node (lf 125908377247941) (lf 78074452492296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 137452107808836) (lf 1827037) (lf 1827037))) (node (node (lf 97316511015053) (lf 6862891440528599253016) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 141296640262156) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623630) (lf 93468018163726) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 16174948529)) (node (node (lf 7969822190145161560200) (lf 7379535384781250838556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653869361651826838) (lf 765700457674129434) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 6567788572444494970906) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315055288)) (node (node (lf 270367) (lf 8043618178033072422952) (lf 270367) (lf 270367)) (node (lf 8389107765) (lf 11946696754) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 7748542329347709157414) (lf 138003542139083) (lf 138003542139083)) (lf 3514795))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 9150666042126304673878) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699776136) (lf 9002812823478508863496) (lf 114362699776136) (lf 114362699776136)) (node (lf 1990885) (lf 135254024044626) (lf 1990885) (lf 1990885))) (node (node (lf 46182978224149) (lf 7527055291976643887128) (lf 46182978224149) (lf 46182978224149)) (node (lf 33538661834789) (lf 10805690382) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 1107963581578412046) (lf 5436416017) (lf 5436416017)) (lf 66528305913909)) (node (node (lf 981886983952629915) (lf 9150566931048665137180) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 1157562553523453978) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 134150754304026) (lf 135804250415315) (lf 135804250415315)) (lf 140204578791611)) (node (node (lf 125905692598437) (lf 9371864818334892130348) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 1157559257807093828) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 111062083518506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077))) (node (node (node (lf 112161730035853) (lf 6420169578360718196752) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318524510375) (lf 1157502079175065608) (lf 97318524510375) (lf 97318524510375)) (node (lf 128657491853515) (lf 84671790792716) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642313) (lf 9224480033421971603530) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29688827412503) (lf 6420178592157042720796) (lf 29688827412503) (lf 29688827412503)) (node (lf 134702591025317) (lf 747686058761961492) (lf 134702591025317) (lf 134702591025317)) (node (lf 6040502355) (lf 111060607123476) (lf 6040502355) (lf 6040502355)) (lf 139104664330421)) (node (node (lf 103914386186381) (lf 6863008537417445982238) (lf 103914386186381) (lf 103914386186381)) (node (lf 67623924949019) (lf 1157518573862993958) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 97867541135396) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672121417788)) (node (node (lf 12282355879) (lf 9371864822732938641460) (lf 12282355879) (lf 12282355879)) (node (lf 17114325151) (lf 16375619700) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1098971775352242218) (lf 14832853149) (lf 14832853149)) (lf 3440961))) (node (node (node (lf 113811198713999) (lf 7379472327789397770256) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288703017) (lf 725162012774154252) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 9396092940) (lf 114912724082885) (lf 114912724082885)) (lf 68177036410924)) (node (node (lf 13745439023113) (lf 9297915703657241051164) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633258007) (lf 765700457405693974) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 93468555034646) (lf 51132995510293) (lf 51132995510293)) (lf 140204310421719)) (node (node (lf 34636696838159) (lf 8043699237328807100446) (lf 34636696838159) (lf 34636696838159)) (node (lf 138001528610971) (lf 1157522972178006058) (lf 138001528610971) (lf 138001528610971)) (node (lf 9150562459341049888920) (lf 765703203366191142) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 17114783935)) (node (node (lf 6789194545579406164104) (lf 8043708259921224646714) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2105533) (lf 1157559258746617938) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 135251876560946) (lf 14967070935) (lf 14967070935)) (lf 3359063)))) (node (node (node (node (lf 39585103151113) (lf 3506545) (lf 39585103151113) (lf 39585103151113)) (node (lf 26941055131685) (lf 9372081006510169096264) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554316997) (lf 666607518621007880) (lf 125358554316997) (lf 125358554316997)) (node (lf 1826977) (lf 1098986069003403332) (lf 1826977) (lf 1826977))) (node (node (lf 114910844559501) (lf 6641539518842936737816) (lf 114910844559501) (lf 114910844559501)) (node (lf 3892740147) (lf 1157559254048997388) (lf 3892740147) (lf 3892740147)) (node (lf 14027448463) (lf 801718805977251854) (lf 14027448463) (lf 14027448463)) (lf 16443662547)) (node (node (lf 50031738724379) (lf 8043618171436002656284) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639465) (lf 882794047985975322) (lf 3825639465) (lf 3825639465)) (node (lf 8117540287063797563540) (lf 747682207518474266) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69827377979451)) (node (node (lf 1319071) (lf 9371864816135868874792) (lf 1319071) (lf 1319071)) (node (lf 12685107381) (lf 141299190399026) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 9076743931454231822374) (lf 138003676356819) (lf 138003676356819)) (lf 3440913))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 9372026973210245202010) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 115457848393736) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 16509747304) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136316053) (lf 9297969744653746339864) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 945844441963970574) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948559) (lf 90169885884436) (lf 16174948559) (lf 16174948559)) (lf 68177573347380)) (node (node (lf 15944730714125) (lf 9372026939125384740892) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150418326558640242840) (lf 11006148641) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631447) (lf 1098962979259219994) (lf 122609976631447) (lf 122609976631447)) (lf 9372081034555501134042)) (node (node (lf 1026919682631073957) (lf 9372026947921477763116) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228243487) (lf 13557309514) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 134151828045866) (lf 6241869901) (lf 6241869901)) (lf 3424553))) (node (node (node (lf 43432789811215) (lf 7822122127965194256400) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702671) (lf 10805641224) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162635) (lf 7231871351402665394188) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056427) (lf 1126015363751673938) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 7526983236581629083676) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 801729254290505748) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055269994707) (lf 134150351650836) (lf 133055269994707) (lf 133055269994707)) (lf 9150688575524852891828)) (node (node (lf 121508719730829) (lf 7527109338470707314718) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550600218) (lf 17248337958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 115459727441956) (lf 5973286937) (lf 5973286937)) (lf 1153060609606779068)) (node (node (lf 31338833174565) (lf 9371846809433940754486) (lf 31338833174565) (lf 31338833174565)) (node (lf 1056831) (lf 16778215457) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 107764085456946) (lf 16980353229) (lf 16980353229)) (lf 3547567))) (node (node (node (lf 927837191354318991) (lf 7527055287578597376016) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7583703081) (lf 738678858970333196) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 137448349712396) (lf 121509793849485) (lf 121509793849485)) (lf 17114685647)) (node (node (lf 84628054252200188107194376) (lf 7527046286976412385308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135802102669479) (lf 10805755926) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 882787997316579350) (lf 119311307530437) (lf 119311307530437)) (lf 1144050661371822262)) (node (node (lf 86441664369572614550765582) (lf 8043735266125826129950) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001260044443) (lf 11409563690) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909905995) (lf 801732000116785190) (lf 52232909905995) (lf 52232909905995)) (lf 2105473)) (node (node (lf 828759099802157192) (lf 9150566947541339553850) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1450145) (lf 17247862888) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 945853785262669874) (lf 14967038159) (lf 14967038159)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p37736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a44ef86570aba1dfc19480ab0e1e273c41581b50f2a26543e0827f002e07aa4f1c7890f1e27943c689e714d2277c32b878b13d2278c3598f491f07107431e8c029e931e244f186250c5e1e243c589e90f1e279453489df1766278424780370f1a279c32b840107fa2ffc33689af009a013c44089151e920c9c1948323132a23044e781b5004e07fa5d9c66b08122eca7bfc63d083d29a6534800f1efb18bc315843a9ef718bc2018401014a3dde03780710d15256e3c5878913d20e742e7878f13ca12e4140819d0f1a279c3bf840312b53d263c5878913d20e742e7878f13ca12e4140819d0f1a279c3bf84030d6615644adc70f104a209c3c887930f661e7c402814d0122185408c817300b63d1c4ad4a698f121e344f3878f13ca1e2c4f4862f0c5610041fe8f490cb226547bb8a69087a07fc336866b0c8226bc4f081b50822273c37186b514d53dde3c4878f13ca1e344f38f490cb200ac4ca4179819a1e2c3c489e90efe187420183ef0b9e0e7430a814d07ca05e408c818f12b53d263c4878d13ce1e3c4f2878b13d218bc315862508060ff45ff866d0cd626bc4f08f491efe3dec2478037009a013c4408915033a0a042e7839d1eea1e743c887b3029a053c0548f770ac223047be8f818006044a7a4c7890f1e27943c589e90cda26bc3c689e70c560ff4193832906463e044ca88c1139e3d240058ec29eff299c3c4878d13ce278c2ac878b13d21acc3bf870f10561e543e088270f261e7c3c789e517fe19ac4f0866d135e18bc312840107ee3dfc7ba848f0492104c0d38c0303d61b8c0da89949eeb00dc0268881033a3dd27c0c3270652265401988c09eff09fc1408995006222027bec62f0c5610d27bdc7890f1e27943c589e908223de64f0866b17fd3dde08c87890f1a279c3c789e50f1627a43bf862f0c56189420183f70152149c0b186b1122a1c3c7b8813f104e19b43358793135e27843cf848f009a22041408f75897202527b9c3970eb13dc61ce85cf0e1e1d647b7c8251edb20d44194f6b8c5e100c200804d014d3da627d8f11104906ae0d58b4c9ecf1a7c31d4f65905220da3d7c7990f5d3d8e31c86350f1a1e2c16f86da9ec3001c7614f5f8d5a0ac27aec62b08060ff47adc1130006045a7acc3f707de2f141c24f578d560df41584f558c6e0ac25b7cb510f1e1e2420083fd03f22dbc0f189a09cef18fc3508e769ea70df40994f51858206ca7a7c58509a93d3633186849e971e3c3c486350d093d2614581b503ed1fae76d814e83f707f40fd828b0fd53c7e30e87891e3d3d1e1f7861d03213d1635382b09e8704ec0b14f418c2a1dac41e88009e6706842eb8f329e7f1f341614f3d850a07440fe4f3b8a36031a4e4c9c90b653ce632081c29e6f1aac156489d80c2017c44e4f3585060912799c5f90c653cc62b5852098a3191c6284f25897a17e445c8f250c6611242b5841e9e071e3c7814f2f8c3a187c2024f2d8d460c5234cc78f0d3122e62e885d3083d2296452805d11713cae12881ce9e531f541f24f27847e0712792c4bd094d3c8e22484a69393137426f86a90b6d25c63238c70929725c4030805f129525c64b8805d13913c8634d86fe9e3f129c33086869e3b0c4418b8f1b8d4e0aba78cc35505413c5e3cc880c9e2b1e4c4134edb8c2a1ecc41a880282933b6c0a44f138342178402781649e2320d43f848098f2e202430a4f0f897a10ea786c619094d3c2e1458f09836a07fa3f5c63f03891f1e2e58671046211d43e3880b0fd520f641f883c9e0f20d43e64f0586ae3692781c4c90d313c0628d82e29dff0dd410d4efd86e20c0477dc6ab05613be632081c495032a0453f84049def0e841574ef583463b0c31584049de7053c16187b51de320a43e74eef8d4618ea776cedd01913bae34e8ebe9dd306d4773c3a705c53b961f38ee387d60902770c6410909043e0d1810e8317067c0c54edf89863b76208843c9db71edc1f287970fb52b6632f826d0ee61a3256bcad715b2101276cc5df0ec13b5e3b9868696af2d545ab84049dab092c0ec4ed3865e030a768c3c507013b3e16a81ef03853b2e0618ecb01913b3619c8ecb8ade3b0a764c2cf01852b7656d8add08093b1e355863a9d8b068c2b981149d87068c08a4ec1833e0f240c54ebf8cce18ea756c6a31d593af6334863a9d770e747504eb98cc618ea75bc66908b13ad63558eaa9d6720fc3e84eb18cc21162757c66306f6086a756c6411d57197c31d4ea98f1e131414786989d4f1db43824ea58eda197c3424ea388b611123b5c7810ed53a863c185cf07ca053c3ea8e9f906a1eca74ec7870d260f9440d881d0fb13a6e28684e09d331a942714e97906a205a74ac23900a13a4e31f863a9d231a9c31d4e8f8d4e0ab23fbc83f0fed3a2e16f81c4978b071c3c7878b0f1210041f7865f178a1aac3a0837b0d0a1a1c03e82729d0309441064bc58cbe071c3c6878b0f123a2c351873f1d021bf42bc852909ae2f12745c6491d153a360b581289d17191c6024e898d5218ea743c47d083d3a1609f81269d0714a437e4e818f1a1e241fe83ef0dfa1bfc2a083109cff04fc05c4b0f85ea2c3a73ec2bb053d39ee28680c89cf31e343c5850f0db139de3c6878b05a21b6a73ac463088939ce11584691ce304fc0234e6f8f1e1e2413286869cdb12d413f865b0d25) (ReplayFast.packedGroup 6 0xc9c01b878b145a1dfc317840312b604640a8892f00a60e740a489b7000a205a4dbcb9f07fa0fbc5b381e105e6299c0bc899580060c424adc78d0f1228ac3c78a271116267c32c8b9f165624545b38bc51eb230241ab89f4922b1e343c48a2b0f1e289c445899f0cb22cac30e840307de002c00488c1960a063c560816b12f512d63c6878914561e3c513888b133e19645cf8031169a0ff41fb8aeb05c212d2445c03108020ff434ac1ff000a07e225ac2b913ad08c63c4878d14561e2c516878f144e26dc3368bff0cae196450889af133d00c63c4878d14561e2c516878f144e08c44cf865900623d6c4db40318f1a1e24515878f144e08c44cf8659006208e434a8e77096a2e7c5c5878907ee0fbc604838306aa27d225ac78d0f1228ac3c78a270462267c32c8695096a23040dd8eaa8d2b12d40dd82b30f1a1e24515878f144e08c44cf86590f1628b434a86b317fe1d34604865f0c761aac35186a9173e30144ad8bf291031e243c786868d2b1e343c48a2b0f1e289c1188880896b1e343c48a2b0f1e289c118899f0cb21e2c51689d703861ad431f8c02846300c401b81a70f121e34515878b145a1e3c513877f135e28442ae84b50cae08c44db81b5036e275c20d86b5072e0c8c38788250f221f3416180a9180609ee3c6878b0c56189436d86dd0d3e147a118c27b0cda0e6c11886951d2e1f123f2c1991de500c60d3878d0f1228ac3c58a2d0f1e289c312840308020ff41fb89150cae1964508899f0062222c3f2819d132a09140da89d7072e277c0b3892f139e0c8c00780331196158405580ff05863c1c3d349df8f1a1e2451583230f1628b41cb878f144e19644cf8657142202a416187cd0f221e9c4ef800f0066232c2b080fe93bf10041fe89cf83fa270e3318e6e935f18bc315802b087526563f287890f1a28ac3c78a27122a195c5088659133e00c4445878b145a189420183f7136e19b454d8c0b007218fc4978e8b02cd1f963c4878d14561e3c51389150cae284432c899f0062222c3c58a2d0c4a100c1fb86b50d66275c51081b5136e1f9449780c102cd00c63178403080200c405349158f1a1e24515878b145a1e3c5138bff0cda26dc48a863f0376300c35a89d6922b0fdc20087890f1e289c3c58a2d17fe19b44db8245122a300c3a68c090cce3afc3518c050c9239bc5b3495b853a1ba4269491587ee10043c4878f144e1e2c5168bff0cda26dc12286630c761e243c5878d0c56189420183fd07ee23044eb86dd122a146c0b38aeb0386106c49780ab119600cc08b491589ca103c5d748c18d3e2fcc3c482df15d61b147bf8a2109e22eba440c99f0cb2300a415c78d0f1228ac3c58a2d07fa0fdc35886b50d66275c51082eb0152030405f892f119606642e7839d029e158419480ff10371ecc41a87a690331e5440d4817801202923f3c5611ee11f9609e821d0cda00e402c8a9a8fc71e3c3c6878b0f12291c52189c30cd6013451546e3905620743f246dd8dc618dc36e442d8d4e1bfa0d5c00908020ff400081fc82f31e3c3c6878b0f121dfc315862513d227944f38a6913be12d42ae865713c606ac4ad88c103360ca43f389af04f619b434a88190f261ea43f1817901fe2654216417982f200dc3c4895b118229a44ef862f080610040078013014e22020bcc7890f1e279453489df096a1e344f386570f1627a43f389af0cda1dfc13d869510361e5440387d910321e4c3d488170f221f143d981ab18161ad44e7839b12b62304194819b13c615741fe83f70462069c17580a9018203ec0bc89148fcf1e243c789e50f1a279c53489df0cae1e2c4f487e71ef1265620380a90a4d1f9e3c4878d13ce256c4608329033629a44ef855d0f1e279425a8f3f0fce00dc027804d122a22041408f750f3a1e7c3d087910f261e543d987a90fb2201c0bc80fc8fcf3cfc3c4878d13ce1e2c4f489e10d6a273c4ad88c106521e3c4f28a6913be195c2ae84b50c5e189420083f7091e092420381a7036a10b44ca87e704fe07ac3e1c7990f8527863c4878d13ce256c460832903561e3c4f28a6913be195c2ae84b50f1627a43bf862f0c4a302c387866b105627843ca87e51e7e10b47a48407091d3cfe3c4895b118229a44ef800f00263dac440495b93c61e243c789e50f1a279c53489df0cae15743c589e90efe10041fb8f851f123d7405480bf017a273c48a839706461c3c4ad882504921e440d38f3e9f13278c3c4878d13ce1e2c4f486b5139e3e1e05f8f5c9f0b1e243c789e50f1a279c53489df0cae1e2c4f489af1eb719b45ff4f49806e1e243c789e50f1a279c53489df0cae157425a877f06521c3c413879312b6066c3cf891500922204140809492b700dc3c4878f13ca1e344f38a6913be195c2ae878b13d21dfc7b8895b0cd6220402689e083571ac43c4878f13ca1e344f38a6913be195c2ae878b13d218bc3128bff0cda19ac4d789e11e92123c01b804d009e220448a895b064e0c8c4ca89cf036a06aa7a4c7890f1e27943c589e90f1a279c53489df0cae2ffc33589e10cda26bc35889e30aba18ac20183fd0a363d2401b804d009e220448a895b06523d6a7a4c7890f1e27943c689e714d2277c32b8aeb0f1627a45ff866d135e18ac312840308020ff41fb824902ce24547a48f5b9eb623027a4c1a70f121e3c4f2878d13ce)) (q (ReplayFast.packedGroup 6 0x65c18e83bb0aa617c4374888d0b9e0e7475d87eb011e29b24f2c78b0f121e3c522878d14861acc35a8a33017e276a05ec78b0f121e3c522878d14863d7405e80bb14661acc4f249e388020ff41fb83ef13c63bd24f2c7890f1a1e3c52180e501ce05e43818a390dd230424f1c0370f1e1e243c58a450f1a290c315840307fa044c054802700522674010800113421b144c7888d064e294c5828ac104fa05dc0b58ebb1656054449f49e18b6a1c6c3aa49df9db605324ebc62f0c4a1ecc4e28037091d273e194870b01fe20b43d6c80b0f5909be3c7878904de1a1a4e2c39d029d12c63c78789096212ac51749b78d6a3dca463c43b0839223e4478baa8d8b1e3c3c488c70cae1b12463c78f0f12231c50d49a588020ff478449a38f7620024cfc62f0806100403880a28f431ea441488048f2b1e543d0499d8c56187420183fd07de037c76189838002064a4bdc6a509c11eee41f87ba92b701f4343492f8052037c76149159eca1fca47cc70f0c8a1c2a468c0ff1036053a447ca61084e2f3240bc78f0f161e2440b888f148923063c6878b0d420b4c36d48af8b0a135a448c0a711191b1632e89a0896b18fc0e141fb83f602ec3d284b50d8a00c420083fd112222bc16f81fe91231e9425a81fb0176230436280310f1e1e343c5862f0c561874201840107fa0fbc36e850f115e07fc0fe81d303aa3d8c31f800b001218ec78f81790a8a064c34d8455112230345dc846317dd22be317862b087a1e2446588af0cd623e45ff88c78cb2267205dc78d0f1602f405d86dc918318bc315843d0f1e1e343c488cf11a223e446348918f1e1e2446089831472033c44848c18f1e1e343c486e901a6290c448c66b16111b163c587890f1a291c3c78a450c5e18ac21a88f9143d12d6018878d0f1218ac30e83fd07de001400186c50c6e24bc18881790dfe12d4460854b112112d625a878f0f1a1e2448a866b148524be3c6878b0f1218ac30e83fd07de0b4c15686dd062e143c495c5450df9245600180050f1e1e343c4862b0c3a0ff41f78311096a05e437f866b1182152c48a46c5800600140fd80310f1e1e343c4862b0c3a0ff41f786c50d361a7c3508543062e12d40bc88c1112219ac52189158dd228e2448c78d0f161e2452386e914751b163c6878b0db6030436c41fb8f1e1e343c5878903f6291452386c5134a19645e6488f8cde2712362c6c51116001420083fd03f1222e16f863f018620ae01381c28d8b07ec20083fd0d8a0b7c31f8ecb03861f9e00581fc8d8b00c43f380530d891f9e3c4878f1ef51b163c587890f1e2914317840308020fdc05382491122271401e866f153507ee3d286b100621e3c3c687890c5e18ac201840107fa0fdc1f781fb018a03243f182df05a61b1477a81f7000e039c0728435014a05e43f38a43143a2ecc51a46c5806210041fb802100a612d4124881683f71e94018878d0f1218ac30e840107fa0fdc1f7850f0d8a030c3f181fb0006009c010854500a620ac31b863f0492205c37e84b5062e0ab240bc78f0f12205a415c78f0f1a1e2c3c4840107ee1b6c0e186a1105507ee3f1862f080610041fe83f707de3bd400380e701ca02940bc862b0c5e10d4358878d0f120ff40fd87e7143a268c447801514c11f9e315862f086a1e3c3c4831d0fce298447c89a1002a22323f3c78f0f121dfc50d899d1256285433586590aa63dc23f1c40107fa0fdc1f7800500163bd2362c50f0f4a1ac4018878d0f1218ac30e840107fa0fbc16f82d3017e1b143f1888b0016151437e831502f207fc315862f086a1e243bf88cb0cd622bc18e88f9133a24ac3f388c691f3195c5e648af8f1a18ac31784350f12287446889a3002e2982445c62f0c5610f41fe840103ee1e343c488cb0cd622bc50e88d11346196c44548af87fa10040fb88cb0f121dfc457899d1256231c19387e78cb21f9a457c3fd080207dc3c4877f0aba195c5a68b6714ce078447c88af06523dc2465c78f0f1a1e2452188cf1342286c32e888b802e299a3f1c7a508020ff4002888b03f2001400183fd07de0c440bc862b0c3a15140008403032600c43178401006a028c02b821d0fc612d2460cba3161e2dc23f1c78f0f1219ac3f18a39131e268450d80d50cba2c12445c62f0c5610ca415c4b50492205e3358671137d1e9628d8f7e8f330ff41fb8f0105c112d65d083fd07de00140018b6b06222c2417a81788463000405141498f321e92018c1490f1a1e24515878f144e222c4cf865915d600c45a68f5d119612d4582823101ee000453344b58006002c53381e116cd08c63c4878b145a0fdc2008031046209040a484b50f1a28ac3c78a271116267c32c881716560de44fa83931eba232c2b0829715d60c9c1008249006e1dfc30e840307de2c140c980f712f620ac1db870f06b63acc411481780621e343c48a2b0f1e289c445899f0cb22d3430e840307de205a0a4c0310f1a1e24515878f144e222c4cf8659169a187420183ef0292205e08c891516ce07845338003000223020a4c817006208c43c483f708020924054878d14561e3c513888b133e1964529827f064e00dc120878b145a1dfc30e840307de2cac0a88379125e014c4fa8133073a05241d9806d02f203ac0c94817806208c43c483f708020924054878d14561e3c513888b133e19645298b4d04fe) (q (ReplayFast.packedGroup 6 0x2a5c575870d027e05ea043c7890f1a1e3c52180e71472154c40187bd0f1629142e7819900561dfc04483db063a05e47ae80e10202263c2f8861502fe022c0438a56811320943c4878f0f1a290c0738a390aa61dfc7ae89e50e161ba40728178810b1f543de87a70f161e243c78a45073a0664015878d14861dfc317840308020c8c3ce88cf0f52182c2a9855d1472286c3eb80e301d2263c0bc83bb07ca05fc02d80a3111a021404447d788020ff41fb83ef00523bd2042c78f0f1218ac1fe83dd04fa02144d0817f0066263c0718ec281131e243c7878d14861ea42ae8a1b0aa628e430587a70f3a233c19187d50f7a1e2c522839d033200ac3bf8a7901c603a44c7817907760f940bf827d011226840198a568f531e243c7878d14861e9c3ce88cf0f5202a47ae402f805a00bc362417b90061ef43c587890f1e29142e7819900561e34521877f0c5e100c20086e902f203844c785f10c2a05ec02d8087014622323d4c7890f1a1e3c52183230f16291435a877f104a1c3c3d3879d119e1ea47ae47c194721ba40bc47a98f521e2c3c4878f148a1e3452186b5056600ac31786250f822c3436e81fb0fa3146c24747c18f121e343c78a43056604f4015862f080610041fe8101014e223401d80310f821f9c36247c18c5e18ac77647a98f121e343c78a4306461e2c52286b5073a173c015840107fa29d453c87e50202069c52b81ff03ce26823cec3230332158405580fa885b1e343c4830908591b6640e87c08c23066c46843e38f1a1e24790439b8f1a1e2c285869f0db10d6e41487a883571f5c1f241778f1e1e2420083ef00b6094413989ca80571e243c789e3119e00ac7bb87890f1a1e3c52183290ac21dfc317861d080610041fe83ef014a000c00280250046064c362898f160a2b045b38471019e05dc0b586e502f22cac386831110461e6c3e881ab04e62e2c12889ca83570a5c3c587890f1e29141008379140e0e4c1ad402b8f1e1e240d5800508020fbc000888d001e0f8c0158a1b096e0ff40fc839b04e6172a1cdc1a70f121e3c4f188cf033600dc3c58a45040208e44df839b04f208bc04a87c5106a1e722e5c78f0f1218bc78f868a83570f8c3c7862f08020ff40d581fd03a63c7c1f187890f1e1a2c3c7878908020fbc0e98f4d04e50f8e4f183e308833df446543e38f121e3c44689a104fa278c467801107c61e3452183290ac2066c01b878b148a1dfc317862b0c4a187420183fd07ee0fbc0008003000a00d40c9898f088202543cf87930f52209c07e847101a2033c3728a3902f21c2c2a283110d661ad42198a3313b6104426c82a31e86014a220c7890f1e18bc315861d096612bc0188a2f094e11f421943e38f121e343c78a4313c6233c1948561006e1e2c52283f7015211041f1839d073624fc4df81511e260124018888d096627d2220c0a90f121e343c78a4313c6233c1948561006e1e2c52284410c22173c2e5893f0062013c02589bf111a09e44fac9e70026004450d89af935e26824f3c19b01fe02544ebc7a910521e7a220c9e308821fae0008009096117ce51980c113b512c6317862b08020ff40fe843b119511c63c787890c5618741fe83ef0a960c5c51c80d302f1110623880a90f121e343c78a4313c6233c2b0819b006e1dfc317862b0c4a187420183ef0326263c2f989d713ce034451c84a70a8a152c51786a513d227d426c850d147e1214018844109622fa455e87eb102e017c49f8049111927d64f1878b0f121e3c522878d148628cc06286b302a22ccc0b58ac893d318bc31281fb1cf218f424249e781521e243c6878f1486278c46783290ac2066c01b878b148a1dfc312861d160603ec4fa87a70d621e443d98833138a1d5449f871b02a216dc579858b147d275e3c4878f0c3a11c41f784030326263c054878d1486278c46783290ac2066c3c58a450efe284423e89e71472034455480fb0f4e1ea43c8879313ae1f5c49f8151009e012c57989bf111a05c413c83e493cf1e243c7861d01521e3452189e3119e0ca42b0877f0c5615142a584cf0dca279c358850f0e163da451949e78c3a18ac3c4878f13c6233c1f784030326263c2a586e50a8a1a94054878d14860ca42b0819b006e1e2c522877f0c5e27d4067817913ce13847588f1f03ae003400780ff139e1e9c35a89e894231e243c7861d07de100c0c9898f13c6233c0fd89f501a228e44f3866108ad27d605487890f1a1e3c52189e3119e0ca42b0819b006e1e2c5228b0d01f61acc35a87a7146627a64ed879101821ecc4e2893e93cf1e243c7861d07de100c0c9898f0f1629143c68a430c56151426c85ab14661acc5998ac902d62c322f9c7890f1e18741f784030326263c3c58a450f1a290c317862b0bd617cc2f88a3f145e28e42a284a709b216ac2248a3303f61acc5998173159111c605487890f1a1e3c52189e3119e0ca42b0819b006e1e2c522877f0c5e18ac30e8403019a000c00380fb0f4e1ea43c887930f661fa440289c5127e05447a3898f13ce18542f585f3147e28bc2538449087e00c42388407086a223c50d49e78f121e3c317840108060294446862b0c3a12bc25b84b3145e286c01884a708fa10d24f1c0370f161e243c78a450f1a290c3bf862f080610044f18f5d133a000c07280e7000e02f4054898f02f21c0c51c80a5127e) (ReplayFast.packedGroup 6 0x123c1c2863d1181021e01780cd0f161e243c78a45073a173c0cc802b0c5e18ac312840307fa021c04488cf022602a44f2814b16661edc0fd87971072022c2474089810e1e243c783ef0c3a00bc0668403031e263c3c58a450f1a290c315862501a2033c51c8179011203a451984d90b6a151c33286f90e8103a61948561073a173c0cc878d0f161dfc1fe83ef09ca1acc0568b3302962b4c36e82d30f6603a418a4089805e1e243c783ef0c3a0334201818f131e03443c68a430ac2021c2bc878b148a0e742e78199011207dc51986b3015a052c3da879309ae1fcc27d40878f121e3c1f7861d005e0334201818f131e046c5038089010d07de3c4878f07de187401780cd0806063c4c7878b148a1e34521877f0c5618942b0832901a2033c51c817909b2151c2da86e50df21c6c31d81f70d621ad428e89db0c820a8c3cc41f7873a173c3aa8f6f0e1503a63c886e5104a1c2a044c3f707de19a43328386810f1e243c783ef0c3a00bc0668403031e263c0b5802b08020ff41fb8089010e00c422a899f111a00ec538800100123bd452b81f701d2233a043c43f0f1e1e242248087145d0226017816b019a04f4015862b07fa0224538813f154e0a6c76189e511162b2214dc78f0f1200bc015816b14e204fc553811b027a233c06180cf05660b3c14d8ab28113033420083fd07ee0fbc00080091dea12c2043c7890f1e0fbc30e802f019a100c0c7898f0236281c0b7816b08020ff41fb808710621e6c3f680890002002477a81f7088102263c4878f005618bc2018401014622342578496810f1e243c783ef0c3a00bc0668403031e263c015878b148a1e34521862f0c4a10041fb80870492123c4df808b0112276c35a8b5104562a7a044c3fd07ee0224175408b873a173c3bf86250c3a1ac431e839b13c1022606687890f1e18ac1fe83f705c60a8c0bc80cf119e3b0c05f89e500521f8c5b78f82810f00bc3c587890f1e29141ce85cf0f1a290c3bf83fd07ee26dc3ac89db0d620b8c17582a313ca05e406788ce805f022c01787910f6600ac3c787890c5e1894247808914f2000c04280871466104450d40898aa61e243c7802b07ee10040448249137e18bc20180390456223423a8af48aa71e243c7802b07ee10040448249137e18bc2018b09153600e444684758006029a045c08900561e3c3c4840107ee00c412489bf102e00fc54d40898116022401787910fe21e2c3c4878f148a173c015878d148618bc315862508060ff423a848f080e104451986b30ab213f405480ad1f02233a23ac089011600c4015831d000629e218ec78f0f1200ec012888c845f190420f408b805e1e44419878b0f121e3c522839d0b9e00ac3c68a430efe18bc3128a1b011628cc35987590462123c0188409102e2edc36e81b5045d08c6320841c82ef122c40b803081171e243c7808b015208bc0bb89db01563d74467422f81121e3c3c4878d14861b140018b0482ef02240d3802f0f221f143c4878f036a07c44df80010f161e243c78a45073a00ac31784030802028c446803904f22a141178a71040205da045c089034e00bc3c887cd0f661e2c3c4878f148a0e742e7819900561e34521862f080610044e280e313b6022c0bdc2311119022e3c78789010200e404589be81c71ad419182c2811706d47c38034811300bc3c887b30f161e243c78a450b9e0664015878d148618bc2018401014e22340428a3301161ac435a89db01c6271401c89bf036a05ec50d88cb017e02220bdc02b0f121e3c31784010806029c446878b148a173c0cc802f0f221ecc04586b10f1a290c35a89db01c6271401d8031010a28cc3158edc81c71e3c3c48085146618bc20084030056029c44687e90f661e2c52285cf0c5618941fe80a901c6045c29388cf080e1044018803b096605ec23a408b8f1e1e240178791010a28cc3178401080600ac053888d10661ecc3c58a45073a173c3bf862b07fa1d543ac808b0152045c46780ab13b6038c21e8411006200ec0bdc81714ae06d4074c0111341038e3c4878f08060ff431580a9022e233c05589db0c5e100401580a7111a286c4658087036a00e44df408b8e361e243c7862f0802100c01580a7111a1e2c522839d0b9e0664312861d138a052c01d81190062123c2088a1b0112146c28685b517ee162451f40898f121e3c3178401080600ac053888d0c560ff408b8a5b0026233a042c7890f1e18bc20084030056029c44687f10f661e2c52285cf03321e3452186250d66156404289c509fa00ec203848f006102163c787890c56100c1fe80a9015a0212043c7890f1e18bc20084030056029c446878b148a0e742e781990c560ff40a78a570152004c042c117119d00be3c587890f1e29141ce819900561e34521862f0c56100c20087a7010a276c01788cf0ac20ca407e80fb001e02b40538a33111a004400989a11436021c0d381b5137e00e421e8279080e104401884b30f8d021e20083fd03fd00be3c4878f010a276c412878d148618ac201840107fa0fdc1f7808702263bd44f280bf161a28cc16f8559005e0c9c01389a0805f100c1fe862b022627940158a7908020fbc1fb8ef50f121e343c78a430efe1c3c017888d007209244df4087904a00ac3c4878d0f1e290c3bf862f080610040738a390aa6021c44680a7005e040401689a1064e)))) (q (q (ReplayFast.packedGroup 6 0x1724308429b903e07ee40587a281230a0425c809083ef16ac22b417b843a015a0bcc51b083905de31f8e8a81d318f41cd40e3907202f640587b681771a6c31d408d8c7a18ea042c0851276249c09088ee810b02144b7811d1405022e31f8248811310442474087810e02241ab835916ed02265ca8353174d021e58c8b3706aa2c72042c11f0236262a018c359041500be3c787890d0900ae3c4878d0f1e290c1fb802b0c4a100c017893f02ce02a404280870176233c0cd8031001e1dfc2b089cf0dca18ac30e83fd07de001400183170a961f02043c08517b100c6042802b0062021c54f4031806200ac3c4878f005e24fc1fb86250806059c3c5878d0c5e02243e886dc81131e3c3c483f700561894201802f127e059c06080310c5e18ac247863d118d021e3c4878f0c5e1004201802b014e22340428a6b01062b243f587890f1e00bc49f862b07fa02f47614031806202161fb802b0c4a100c3c4878f005e24fc0b3878b148a1e3452186b30d6a17ca018c62500560fdc20187890f1e00bc49f816703f62f62017c02b0f161e243c78a450f1a290c317840308020ff41fb83ef005e033404380a71dea22344678085006200ec52b80f7002229d44d081fb153e1ad44ed89a5102e2a6a042c62f00560214312848a810f0214015862f0c4a02340cc878b0f121e3c52285cf073a003c0438a330112022c0a6802b0c5e100c200803b02f5022e042802b0c5e1894045808d891600c2045c78b0f121e3c52285cf073a003c0438a330112022c467878d14861584194808d015218ac31280e90d6202ac4ed83fd07ee0bac29386410056116c20d80e3063a2a6a071c7890f1e1e2c52285cf073a003c0438a330112022c467878d14861584194808d015218ac31286b10a4e0ff405589db07ee0bac320845b083614841728085005610043a6881701c60c741228aa30cce0de42d6874481d31ecc3c888250f121e3c00780871466022c467878d14861584194877f11f1038e592846914f902360cc80e881170224042802f019a1e2c3c4878f148a0e742e7819900561e34521877f0c5e18ac312840308020ff41fb811313ca02fc05489db02961ed43db87930f2e1f3c41c80e30eb2069c12481768113021401780cd00561e3c3c4862f0c56189430e840307fa0fbc08c818f131e046c08e8a07147e16dc2d9873d0e7607dc467811313ca27a42868a9f176e2fb424384650061021e042802f019a1e2c3c4878f148a0e742e7878d14861dfc31586250c3a100c1fe83ef0d6615640438119031e263c08e8a3f0b6e16cc38d84cf0eaa20dc3c987f309f602a40568088810f1e243c6878f148615643c58a450d66021401780cd073a173c0cc802b0efe18bc315862508060ff40bc88cf022602a40a587b50f6e1e4c3cb87f3107213f43ac8407090e00c40fd846f153d021601780cd0f161e243c78a45073a173c3c68a430c56100c1fe808702320214007808b146605e4467808d022505e62ac8199065202b4074c0ff1036052a046c7890f1a1e3c521808b146615643c58a450d6602140438119073a173c0cc813d0efe02a40a580c50f66009c014879113421b1441283270e1d022e04280870f1e1e240458a3f0b5600bc015862f0c561894046851f0a3a123c0fd408d819a1e3c3c4862b0c3a100c1fe83ef0002064c2a2898f14720344467811313ca146c5ec4085805e02343c78789010e04640428a3301d21e3c3c4840107de0fdc1fe802f019a3bd4467862f080600ac053888d002226ba042c7890f1a1e3c521840107de0fdc1fe802f019a3bd446783290ac218bc201802b014e22343c58a45073a173c0cc862b0d6602b4042814b0f221ed43d3879301fe1fcc00984fd1436101c21e40e98f121e3c3178401080600ac053888d0c56295c01d8edf006102363c4878f08020fbc1fb83fd019a3bd4467862f080600ac053888d1436004c530408b805e03343c4878f0c3a100c1f7808b0bce17ac51780e9131d022e2bc8087027a04e42bc8087023200bc066878f0f1218ac20183fd011a0a6c22081130116233c05589db05460a940bc80d314721e343c4862b0c3a1bfc2a544418af2021c09e8135023210fc017878b0f121e3c522839d0b9e0664054814b0f621e6c3fe858d099e110431c861d019a0fbc20181930f1e1e343c4862b133a002446785450dfa11c2220c61d005e03341f78403010e04f409a819300f6116214dc087005e033409e861d08060fdc1f783831d6e04d4074c07b0325022e01780cd00561e3c3c4862b08060ff40898a750116233a046c579010e046421f802f019a1e2c3c4878f148a0e742e781990c56187420183fd07de1c6c1be86650b1e1cfc3fe86a30d521e6c18a85470f6205e451c814b01a602a4044c113119d021e21f802f019a00ac3c7878b0f12187420183fd07de063c4c78087147e04742f58a7d0112233c0678179011602ac4ed808d166e19943a2873f05463cb2046c78b0f121e3c52283f707de1c6c3908a0705460e12045c7890f1a1e3c52183290ac21e2c522839d0b9e0664015877f0c5e100c200814b0f661e443d3880301fe1854007808d112102263c4878f07de187401780cd0806063c4c785eb023a1e2c522839d0b9e0664015862f0c5618941fe83f7022602a44f2814b16661ec40fd879b0ffa163c38d8721140e) (ReplayFast.packedGroup 6 0x1c7438f871b08421e3c3c6845b0ce2194c51e8a05137a106c312861d0b6210041fb83ef146218ec1088383048239dc5864a318f1e1e3426d869f146210245db4b058c9e1e3c3c6878b1609277e0cc8399007e277a586cbed08c62eda582c65314812c0e0da824095eb0b040d84a1783ae1bfa32ac6250c3a13642d846518f1e1e3432a8651142d2bce3228bdc8f371e3c3c4840107de09cc251868488072f343cc83f707de19143238bdd16be2f8c201879b085a0e023c9c6a90f252bae0ed81ae95a73db43e94acb86fe086a560c4490b612af61bc821a84f70ff41fb82e104f505860b081650752031a559c5d10b6d2aa63558a96954f0eb41224aa38d5216b42704a9f843a082a54dc52f09a52846231840f088a13945084a97859e0aba549c5ad13952a460528054950b12fc34c4a75874e0a0c2024a718e921d042ea8a1494db2a4c548840494d7197c1368ed694d31a7436b874694cf13bc35f42938c82290c149841b14c3131434c4a5b88d2118c62f49278d560b2c4934a578202031a529c16901b9229621388a4948f0ccc0fe4a4585a20ab2521c6411e060a4c14781c085af0b5c25a4a3f827a011a51dc4e5147315e426a4a35898e1be2510c52f144128ce27c8a1c945f08a40224a2b88b6107a513c0091a91288617b893a943f19146b04a1d88c6103a50dc7490e7e0e943b04a1587561d824edc3310e29167e35484e109be10642cf89da942315e42704a0785ee0a82501c6451c6127d62bc84e113d3139420749e58a1213824f1c63d0a16107a4f0c41d13b715942a549cf8a16137a4e5c6a909c5271604b8050904f05444028135018a03241b58377033e209a4e1c37d100926fe18a81d8936f197c04647b38f661ed24d7ccd3068220124d2c0051871268e09a81a102b218ca4d0c4f309a5267e0058cfc933b0bdc414474589ca13523a1c7450c721d0a3f5c1e1035d1f5e03680df0325126624c87eb0fad263e22d84e5083d262e11387f28f6b19243da4983844e06ca4b7c251041119ce3a58672927f109c61441f183e206f249dc0f701b524ae17b829c924f0d941574819903217ca468c36b11a123ee16b81ef096923e615e829c91df131c05248d186ee1012467c575018d232e16d81c4918f120c20f48c1879e064a452c46308152276113887e91230acc14f488d88c62226278840e90ff079c0d747b38c8a1ecc6b08645044e37c435587f3841606cc1a087f28f67197c322883505ee3584113887f1c1e118c3d9487f811a20a471e4875800a31023d9c209088619d412587b2907f0ebc3b0483785720a7241ac645104520ce12582089063020c022482985760a72413c33508090c1e1838f56904b0d4c15048238016341a046c69d0119207615c81b290370d4c40bc29f04160acc10e81c4902b197c403481387420912408c4ef09a5203e08080c4901b202442247c984aa1f243e7480b8d560df415748078d3a3a4a402c1510271200e234844290031a343ffc5790ffb124422347f98b0e135a3f9c2b3055d1fc60a880c8887b066c21e47e5872a1f923f7c1991d410c762ad831c8fdb227445247df83323aea369c55b0da5045619c81148aa71e0c2a9470f8f0a1c3a386c7850e1905360cc814c829706640a5414f8332053a3b3c7810ecd1da63c087688ecb1e043b2470b8f0a1c2a04ac19d012903fe0cd80fe81f7066c07d40fd833603f23aac7830ea91d5e3c187568d231e1c34847b98fbe1ee23edc81d0fb51fae40e87ee8f9320743e447d990521f623f4c8290ff11f9e41a87fe8fc720d43f447dd907e1f72325c8150c951f76407864a8fb7204c32547d99022192a30ac80d0c291f5e40386148fab201430a47d3900618523e8c8010c290f963ed83e48f9f1f641f2417d832e05f2049c19d01251e6e332879a8d2717e434946c58f161b1237cc1a50df116361d0858c88eb0e5c23a4091833a02423e6c78b1db11f1e1998ee8814f069405340a1834a0282052c1a50149058e0d08162814706940514161834205820b2c1a102c9064e0cf8192831f067c0c747c58f0e39b208bc1a3022d04460d181108227068c08947c18d3e39e23b0c78b0ec11c663c687188e2f1e3438b47158f1a1c520c6c19f031906460cf81908efb1e243be475f8f161d7a3aec78b0eb91d6e3c5875a8873069421c47bf875a3c4a3dec79917011ede41487be8f6b19146c647b38d1e124434447a987ca185478b87dc8f4f1f4c1f247a387ca1f7c3ee47a18dfe1e76187892a88071e2c3c4840280d3020c034479b8f161e242d786a30e7d1e664e18b5f0c8e2f323cbc5ab08b11e4e3c587890b521cfa3c8c58b088d1dfe4d888fb007621d23acc87f1112018c435473d80be01844a6473b859e0322384c16b00d51b4e0cc80ad064a03fa360c6c10da618ea37cc28d01451ba608480c6822b009c08a4439899a0a540524437886e18a421c46c587621d7a349c4bb1e45184626185d30c6517ce3c3869282cf06840b3458d841e3cd22acc6a709c5154e1ce87568a8f185c30d848a896315942ff84bd0c6505fe30a89a302fd125e31386170792260a243c19d007617340a744758f06171c35c875888e30aec1608cca88831a7c28784e0887b0ca42b086150f4203ea201c6a30e81098e131821a864f2b245608709159507ae19381ea873711f4029431d815a)) (q (ReplayFast.packedGroup 6 0xf443be4bc58cd22f065d7845497731a145dbc68d05121a625d9c5f705d215942b18230975f19041178457083615ac2fc85d1097a0ba2581c5f716052eae232840a972b08e40a68b6b172a07125d3c74d0d7d2b4e56987549733086410b81c1038a2ddc1cf8b98972b0e7c5ca4ba38cc6085a5d0c37f02712e7e3348a7d042e2e661e38b95850a0b9a5c5c5e102cd2e062ee816696ef071419981c096e307d40e14b6f884e102a5b5c239029a0ccc0e24b67800e272c2708b5f8ac6152a00ec08300392d462ec82e8969b0b6c4784b4583820e9c0e1448d846e2c3c1098635073e0712244c48d0c46122259bc3a903892cce37f8705165f159c38c4b2b87460142592c0f7003d2c762fc85ff09c52c662d489ca961f086c1d08216961b095c14782169613198c10c4b058cc61a32581c56508052be6333826515952bce1b48218959f0cb453c4ac9843629e410b40ef879e03bc562c60303252ae633182651572283c1e4800b0325283e3318a0e9573181c304868c94fb19a410c4a7985160e841734a75865a0b9a51ec4f9081928de0cf81a106f204ca518c1a103463b22511c383026528660d081a30189285e35684de941f099410d4a0d8c060632505c563141317fc1744a058eda1bf24f8c6ab055d27be231844293d70f242fe8131031d276e1d6816293ab0a1c10b40778d0a01dc34349bd8cca115a4d1c3310e31266637a89da9327159c38b498d8a821a9426f493d86761c6247ec3230d6a1c2a43bc3af0ebd216e42d803b007e21da42dc8fd007a216a496c295014d243e2ba85690e0523c60ad80c291a315d438c48819156264c05688f08d871b0c1d5863b0cbe1d7a413c5a908ad1ef610b83c704311e6e31186210c2e00242a585450d4a1e643c785d70bba13823ccc5d30bb213823c7c05700a60a3405247898c42057428486338192031419a8ec2805700ac53a46118056209a258c02b1345101601588d0880700ac308438b805612c21c4c02b1e490c9e0158f3285d300ac31942e780561012103c38907ce0e2a017c2e907e20b9a015c02b005e199438d8402805f1ef40178be306aa2e6444086a7064d00be5e987bd110218e43c787890d0e092c1038799043a00ba3ccc799044e2d123ccc8810c721e3c3c486870496081a017c02b110218e43cc878f0f121a1c3cd802f03a60702466c5cb131122fe4ec88bf015a243a447c11d12492206015802f0f83198431d47bb8d5a138a3d8c22904111e863548ebe8f3b1a8c75f4793925a25dc08d89f28f1b16b409a442d885a23fa3c5c8d51292047c4a2477f89e627623a8c66706fe086207cc0f90f5119be35682ae8cd7082c33887288cab0d64106462f85ea0a72315c50d083d00ae017802b179918963518eaa8c3b199c56545cb9402046c49c442d823a251a017c6350f1e1e24343868500fa00bc31786350f1e1e24342861d094d10062c384d487fb13bc20643f782a2015a1f7c20f048100be01787bc87c7116c02b40e988b60162017c637005e18d4100878f0f121a1c3cd80e9064f2bcc5e640e98f1a1e24315861d0f41021e15987f0805f1e6431a878f0f121a1c2e58f4b0c6a10b420083f70f3619ac0178241094603a2017cf4b094618fc31a879307de10b40fb83f7070e021c3c6878b158a2b3c0178ac9064e1d3450440878b9618d421681f70f2618dc3c687890c5e18ac20083f707de016c3cc8387010e1e6c07482410c8206ec21982af03ae001437f888f07c503a6317840100aa001405240878c6a2202017c3411e9618d421681f7005e1e4c3c7862f07fa0fbc04380e91eaa0c5c0eb8f1e8b9719542bc8635085a07dc017879307ee0fbc337805b0f320e1c2e5879b0c4a021c0eb8f548c4b10041fb82450c5e016c051862502ca1dfc7468b2f14fa1d4458c477f88020fdc1228b0915f229e43a8c2290efd19be7a584a3157119ae3c687890c6e285a32ac63508ae10b67a584a30c5e18dc7a5844909c600bc31a878f0f1a1e24315861d0f32152c78f86ff03ae1e6a074c78f0f12021c21680e882fb25944ab80d3114100be31a817d005d194623e845487c71e6404383f707de0e0c3c7878b13de27c44f5866b15e62ffa0bec6350f1e18bc0be800b0f321e6c78f427b891e115a137c24100a105f631a87990f1e1e2400480e98f361a1a015c02b0c5e18ac074845b083610ec323800516bd03a607487890f1e1a1431c868b0f1a191c5798a1716bd03a65e08491088500ae0158bd30c5e1894242862b086603a45e0879917b205f42318baa82fb1e3c3c6878b08020fdc5058a0f141a0f8c35a8659136a05f44ea40e997a600ac3c7878b0c5e18ac312827b04de03a4242843307c619bc3388a1887c71e3c3c58a0b0cda283a137c3e304dd09ee13d83e38d362bca13dcbc100561e343c5862f0c56189436d826f0f8203a424284330c8e2bcc3288b5f175610b4231827b133206d44da426f8f1a1e24315861d0c8e2bcc5af879d07c505f6581899880571e3c3c4862f0c3a00ac32f8685094e09bc3238b5e805700ac5f1414d84720702015c4210e36193c0158bd3160a1c7c38e87510ea626f4329802b0f1e1e3431786250c3a28f45028a230b6216dc09781310916121408c893d131a00dc20e83c30bea053428686550f623d7451b87bb119a03440be49bd97a62c143a6864f0056) (q (ReplayFast.packedGroup 6 0x69443081950c620ffc34c8935050212e474e81a107fe18c434c864d126905f635382b10df6156207ec3930f06067c0d088e7076e0694430871f011e18b41fd81950c620ffc07e80850d321c5c38c89350dca1ac414087651082211c7b687a30eaa0c842e3890d0da224c207ec74b0c5a187c1fd83ed01fa1df438a865f0d3a1d1a07ec19f0342239c38f808f03461bcc378891301e6033c3b68b10811f187c0cf81a107ea189c1f681a30e361d7c38e877d06961bbc37986f101e6023c07e835706b21c7c155811b0b9624cc48980d502f90aae0cf81a301e6189c1fa871b0ebe26244ac898101a605f65838afb15ee1d3415586631f2e2c2a07ec19f0346189c1fa871b0ebe06940ca81a10c620ffc4b388831402247c46289fb13ba1e0c2e7839d0aaa17c418d83bb0d3227f414084b90f51023e38d861f07da1df4372862707ea1d7c0cf8195034615f42c4858307be1a444478783011e0474466817d12ca15543ea87e90a65023e3c1819f034603cc0d281950342237442c8911123a033c18d83bb0aaa14cc58387fb0fee1d4c3d787a70fa2023c07e43df833e0684385434b8e3a189c1fa871b0ebe067c0d0834b07be1c2e090811f0e4223b21efc71b0c3e0fb43be86e5034a068449183df0e16233408e8859097212bc490867912311c2e34885610652189c1fa871b0ebe223c3c185830afa06940ca81a10c620ffc404882d0d321c2c3a787a912d6047442c8281124125ae0d2819f10ce0a044b443df8c4e0fd438d875f111e1a4430f83ed0efa1b947d083de9247067c0d0896b023a248a447c19f0342223a7d0c1a50342233408e83bf10b2241425c867b124123360d2819f10ce12e425789690cf22582348c19f0342068c44b811d11410f7e1ee83db07be160c2be819f032a068431883ff0ac22024416881f0d321c2c3a6869112d20474490434b8e36187c1f6871d0efa1b9431383f50ebe06940cf81950c620ffc0d186991f460d2c4b38883140223144ff89fd0f060e741948561050212e446681490f5e1e8c0b8816d06a3024409f80fa869706940cf819506960d4438f811b130e26244368fa113093e8e0d281950342068c48f8939126e218444d893506960d447d0c7830652158414084b90f46233641788210e161d34348480d8236173c4c4471f833e06840d188a70236226a38ec62707ea1c6c3af81a5033e068431883ff010a1c7c38e8883101a0a047cf480d8342247c31383f50e361d7c50085cf073a067c4b385f507861e040ca863107fe20343d188470ed61b944668f9f8d3227f2466c195034623140d288830c5a0fec25c87a90ac21c5c4ff480d833e259c2fa83c3034623140d288830f0218b41fd819506360ca419089dd13fe274c3ca89fd09721c5c7bd86e50dea27e43b589fb0a9e20323cac63107fe1a62391c0930f2a1f3a38fc19f03421c8c38f88cc8e3b067c0d0871d111f223c4b64f9d834a06841fa83ff00a609227cdcb2314f611a45964f9986121a9c15686a706123e5632f876d0dfe3e547534f978d9e18ea7cac3370ace18ec36787189f271db437f8b2f1d4d3e4619583169f1f0a0c1244f8d8bae058a7c5c5d713b53e261b182ae9f0f0d841574f85844a06ba7c1c5f70a89045e19a80bf0ade045a7c0c6630d113dfe33484549efb013c5c54f7b866e1b4438c40a7851a029a28bc56f0a391446288851705d13de6113820a9eef198c135821a9eeb115c25d84589ee7174c2454f7188d21112315c6410c553dbe05c811f053d29d61bc82cf05520abc31c8637157a08640e18283079a08dc53a4f6b89ca03227b4c37914f93d96304877c9767174c11884c317653d8e3cb85ab1ebb18e42714f5b84ce09641734f59855e0cac1584f5588fa114a7a6c2b903660a7c10e834104313d2e3328a1a975f113c2248bae959f0f140e28acf0969282e25d86a90f321aa44e58a0b09c13d2627884d49e8f140c29c84dc9e870dc418282b09597199c1358aca9e7f18c431384851e053cf61bf81329e672f24796c64716b53c961a0829e9e4709943444a238342067c1fa83ed14453c860d2819f04d63c7e251807e9e2f1a5401a4f13868204ca784c74d09f20b0435f46cd89be1b3437e48bf8e9a0b0445f4f07834a06840284f03834a06840294f0185720a7a77ac6a50c753bce1fd83f507fe0fb453684f115151a561fd83ff0d293bb61ad81aa9dd30e743aa4edf8d420ab276dc40d015e06c276cc4e50566032a76bc42714bd091e09985d702cd090e12183f3048d3b261fc83f1065609140de49d7850212e42f9454d8652158407e89d7012515262a686190a913b0622e84610fa93aee1968f3c9d5718240c940ef8d5a03bc1588ec10792064429f8eaa81df1ab41e780ef03223aae2fe84e29d43162426a4e978bae16d2749c23d047e0b9a745c6651ddd39e633084a308a939de27280c49cdf08e410c4e6d8baa1d7a608c1ef066a06f2606c219043608dc119826105cd2e5611c8b948cfb12fc33e821704661a62605c33105cd302631f80ba972b085c10c87bd17292f662ef8bd8980b181c09a4c0389de103a5ffc239091d2fde2fd87390ef92fce3348bef87aa0f2c10d4bed8ae215b41184be98cd20f341e2821a97c71d0c3a4869d0ec12f76320866916ee07140e08219073e2e7a5ecc8770ebe2f4e1d28218979b) (ReplayFast.packedGroup 6 0x23c31683fb050202b43588718815b067c0d28867034223741fa86271dd225b43b086c90d96258c4a88321072a15f42434095834a0684048811d10b21e5449084b9033e02b40428781012a17ac348808f0c5a0fec0ca83f50c4e1da442280ff0ebe223c2e088090ac2248c07e871881ff0fd4313865f17c503f635888411eda21140ca81a10b821d5440483970ab6242c368891a815b0684048811d0c620ffc0568699124102b604a81a101220474348808f0c5a0fec0cf81a3015a03f449183b70356244407980cf16221db438b40fd834a068408e8859120a017425c82810f0e17ac34881950ac203f440487cb103e095432385f281fb06841fa86270b82249407e875e815b0254056809081fb1cbc07e40ad834a068408e885909721e1c2f58691032a1a04341891900be03f40568923076e06ac488891d019e15540bf40ad8ac202b207ec1a107ea189c2e085bd124a246c07dc6c10ec102b60d281a110b212e414087870c5a065431888090c2a207c0a485f30126195c007843b122d02560d281a10122047442c8691011e067c1ee83c302e205b41df83bb010a2414488867b076e248449184b90a9a0044479834b03a2073c5b986810eda0c4a048c0950c620ffc7cf81a3012a231405689ff0ac20ca407e81a1123e0694441819f12ce06541fa862707fe0a0425c80ff0b961d7c3b0869d01f602441ca8399028205144e989b313ce1b540088997036a3afc12040fb834623140d28883033e259c0b8816d077e0eec2a689c713ba003c0088ebb132d024608d84b905021ea41f28143028e07ec3d6809102d603ea08dc281023503fe140856106520e7407f811b82ea05cc0b783e503f61eb41a840ff873a173c25c82810ac20ca43d4861502e205b40a48091027e10f2056c0fd012a068c46281a1034a220c0cf8967011e18b408d80ad064a0c6c190899713ba274c3ca83b713fa021425c85f5127a068c46281a1123e067c4b381950d621b4436589f90b9617242ad8ad281fb025431883ff0f0e3e7a056c09503d6046c07e81a3118a068448f81a51106067c4b3808f0c5a0fec0ca83e51e521eb47b680ad132e004436989f901fe1c62056c09503d6046c07e81a51106023c3ca80ad097227f20f5c19f12ce06841e183bb010a0edc4ee411b8342025448f819f12ce0fd43138395073a274c2c185ca815b068c46281a1123e067c4b3862d032a0f9479487ad1eda24f407f89f90b92156c05687a902de03ea07fc6b10d92172c2e7875481fb069444182810f2a27f204ac08f034a067c0ca81a10e3e03f408d839110da025430586130c1e156c2aa856112fe26044c380ff035602140f5827d05861e8a13ec62d033e0c94190894312aa1b4449e41eb8c5a0fec0cf884710761d9c37287150d621b241ad41ab8c5a0fec378871681ff067c0d083b3077225641db8084812b067c07e811b034a21b41c8871f011e0fec0ca81a107ea06ac4a1801104fa0c941ed80850a6626143c384b907be0ecc4ac83b7130e196407f89e7012a02a4055879f12aa3c543db870f03d61ac40d382ea81ff0c9413e8011033e06841fa83ff006e00e409f878b01fe09243d581a70db207aa1efc32504fa00441f283df03f61562299c1a5033e21b40ca86790cf625f403f894d095e1cf41da8a4b0e450f6e38f8325034a067c08d886d04fa00441c881950f020ee41ef87a307ca04fc42381fb012a18343b441ab833e03f408d81a510da1c7c047819503420fd4313853303560f6c18d8329064225644c389550f2a261425c83b7010a154c37286f5130217bc3b38845101220342c1c6cb0ec1154e31683fb0e2d0ede31683fb0de61c5a0d5c0fd0236067c04781a103560ed41d983b9129a256404281d10cf626141a58681076e0c4e30f83fb07da1df418986ab0e8d0ede0cf876d0de6261c3268c06869707441fd83f50c4e0ffc3af87610e5e0d2a1aec6670e8d06ae07e811b034a067c43681ab05870a041db41ab81fa046c299819f0722023c31681950f4620ec16189550356261c49e86b10d9620341adc755131106ae07e811b033e0b0c4aa871f034a21b40ca8533072206ac1ad83e503f615f43ca8985017a1e9c75987a30fea20ec1fa862706ba1d8435886d712fe172424342c3832a03f408d8533072206ac1ad871f01560b0c07f4487815a121c20584fc86bb03f41c8811b011e067c0d083f507fe20344c485530eaa1ad433686b112aa1e2c3e381b5052e0904100835c8afb004c25b80ff0ab304fc04a4533833e1e1c1dbc79513090b0e0cf80fd023618c41ff82c30f0e1a644c242c381fa067c08d871f034a21b40098973001e02ac15983910c5a06540d0863107ca02f4243879305863b744bf42c38342068c27282ab81962b8a07ec71f07f606940cf819503420fd431383ff0346239c43083b701fa24e43b086b105561b2c364890d019624c41c68321015e156c52683df11ea1e5449a828103560d6c77880ff0586003c0d381fe87bf004413e8eed01fd0aae31383f5034203f449c875f0ec21a740cf88e7076e1c7c31883ff126e1a6449a82ab0e5e0f7c1c6890d0daa18ea1efc1a1034a2184140856106521e1435881950f4620bc326870e8697201c0fc42ab834203f449c862707ea1d7c3b0869d0cbe1d2207ec19f0342239c1db871f072603f449b83290342))))) (q (q (q (ReplayFast.packedGroup 6 0x239e07b82c109e602da472c37b0431238e27984d491bb161c22348db89e2051a46cc6350eda2edc75246738c6e18d422b873f08b619ca46bc4ef09e2337a469c647144d234622a845b081d22061608880919b1b1c3a0451f8ac6147a45ec6371f0d22ee30b86210a89227e02880550bc2058a449c2e71e5e18b42a2488f8bf22aca43dc0a500b117d632485f490ef0544062486d8a3a2862433c6230bb21e3a430c28f052a015242cc3cb0d19211e31b863506da0ac41e6821a908b0d841d38218908301444778056907b0e9c120483b82a216da41cc3370e3120be19a85691d8520b609e8126901b0e7c7af475387520e9c3a9880c904f0be40ec481f89421df2406c3f307520e9c05280508ff7158c29347ef88ae11542fc85b48fd30c240ec47e384ba07623e5c3a7073e29f23dbc26503b11ebe26384848f5b1d3439447ab879a3d7a3d1c3cd00551e7e1a9820a8f37118c2de4795995613bc652479386a63de23c5c6290ed312143c74767843a06ca3b2c12f0e451d4e02b84c700a11d2e1e282e68aa711e42a9472f93b60152391c3a302c51c7e22c8f7514111c7630b86190a4d1c5631186290a4d1c3e3b6873e8e1727344a780d111751bde2fe818c8de71bbc4a980cf11791bc619781128ddf0354069889e8da7137c36984e2876f00141db46d987a6064a36bc1a30342030a36ac28701491b4e2e885268da3076c17681d88d9714dc17446c980ae0a3402946c58baa1d6a361c1330b6d1a461328b0e8cff129c2fc85ff0f7519ee6568645194d19e610e834114f919b60ae851c8cbb06c4206865d0d7919661a9829e8caf18dc38086ff0ad218042a246158c161472309c5790eda121a307c309055918362b780c28c1717442ec84568beb191c65b45f381ea031a2f5c49b08f211522f4c0f5003d179e29c84de8b970dec33743958b520e5450584588b8732543238cb08b830e4c0a18c0b071916f62c384448b770aec317452586f20aba291c5250c42148a2dcc7630e55160e20386428afb191c64f456186aa3de22afc3531cf9156e79282188ab308643de83848aab0bb41c944878c6e18d42438456828708ec0a1455388fe0ba22a6c5b50109150e15d853386ae0a7a259c28700a1121e23f8f4a88e70f74649443d931632a21efc6190b690f763238ca6833b08d412d821681ff067407f43db8b9a277a1ebc63f159d0ef634f89ce87770cb476443b780161e6a1dac5cf1dd105e631e81788767198c79143998d4a3d0a1cac665104d0e4e3518ea6871b1a8c502435b84ca2c121a8c37902750d2e3568a96822b068c08a43298cd2115a190c3ad1ef90c6e2b68f7a86270f5c7b242c387ae3aaa13ec33d11a109562b3899883f7133449641eb87962fda0d5c5df10ed05fe334821a82eb190420d41738bc61b120b8c5790a52138a0a4c6a11489051e213840c828b0ebc2ed875e8287199c57941418b76185c2dc41378d4e0c2c156411f850609ca08ec285079a0744139411b84d601fa07fc4b300761f4c3f1847281fb1db43a440fb8d061d0a056c1a5034221ec01d89028157128c758409584963c7a048c6670119023e10e8218811306940d0845b1f36016474a8f9c810b067c0d08137164218b41fd81a5033e06540d083f50c4e068c04780910112048408f889310aa1e54474878709720254055808501fe0ee43af876911da210441e85c107263db43e887550ac21ac438c88ea815702540d08091011204840d2819f023e21543ca88e909721e1c0ca83f50c4e02ac05689d7103e20242e085bd11da238c3af87610e5e1b02056c0910112048408f80ab012a06840d2819f10aa1e5447484b905021e1c0d18893011e18b41fd819507ea189c1ff80ad0dca1db43af8c0f11da17041c9866d0fa61f54404878b1eda3c543aa86b10e3223ac194865911fa0f9446988d9076606d43e388db061207e2056c1a1033e18b41fd87170c9a23aa055c1a1033e068c44985550ac223940d588ea812b06840488089023e04840cf83f50c4e02541c9838d11da23643b086d50d85025604480910242047c0cf81a10bd202142f388e10d06235c1da81a31126179447281ab11d60ca40d288550f2a23a425c8281032a193474e4089834a067c31883ff012a219c08d879501221a4404489230ac206540cf81a1012a23742e180ab015a02142f48809103e0694433896913ae067c04a80910112248c3268968815b18c41ff8699033e025405580910d2202244918561034223742e18195015a202440f896912d619342f940ad81220224491819f03420254047861f07ea189c1ff83ed0bca179c4b289610cf225a433f8683015a1d7c607877d180e223c33686f7043619643c5863b128206dc12040ad8eda18b430f83f50c4e150c354874701f61382044c0ab033e025404881a1023a022405685e50bd225940d580848157067c04a863107fe1e1c07e4089833e02540d088dd01221a4431683fb0ab615542af896312ca25740d580850f2a25ac04487170e323dec37a86c912a2255c447839701560c841de87ee8113067c0d28867034223743188627006e00ec044895e823b067c0d288670c620ffc08dc4b901f902b6048819f0342025446e85c3032a18c41ff88090fa6185441c8e9f1e2205243d780ad01fb1a644b440ad8122067c0d0809511ba170c0d288670d22) (ReplayFast.packedGroup 6 0x235a754c4ef1c913a0e32e81210af63b74726866509ce37041a9829f0572338406587c289cf15ec32e812109ce3a9c7d28ce101960d04488c26502fd1e563228d668d8f19146e0465d8af6139c004867a8c27109c0f3801c8af7198432e8ea9099e184c1a987c309e213bc36380cb0af63372363c7951921184e488865d1d52325c6a78edd1b863a2c4038dbf1b7a13bc49984d50c26319232ec66112223aa47f5865d0f8613c436383530f2632a40658cdc8d8f325c6df8cc51dba1a6c05d80cb1b860d043b687490e8215e43638e8309ad3fae6dd87931c753aa600484e69223139c4888ea91dba19a47538fa504ca05fc1a080cb197e235c4038ce29d5319a400484cf19223a9c3cacc090f29244627382650cd205fc10b86d18682087415086d1035d139e48884e71cd7363457dc6451b25244627381210c9d23363238e6a8c9f191c71f44e789ce193c31a88cd1b1a352431f8d9109de24446b98353081e051c22d8c2f00023fd422b49118c7e3ebc6c848cd952e27e432784e70c8e3ebc585467389de3a82327c64f0ce63a2c6ca46738b120d5c797464f9d163fda065c4e502d6032a273cfeb1ff63fac2738faf1b1e36446c68ea90c6e18d4488876d19263a9c3278e8d119a135a327c57909a219cc3278afa9fd73aa427385bb1fd6244417a86370c6a191c2398e3d0eda3bb454288cd8a520d04466838c9d53139c7548feb1ff735cc7fcc7931b1d3aa67fb8d951dba324c31a826b0946085c7c08ea91efd3fde17a86471c820d5c1504ff599263fce2bc8e8c89cf3a2c2734ff18c8e3fbe0008c409fdb191c64c44e79f6e139a7f5ca9713f1376e3238dda9333191c6eb44e789ce26627f4c2651b693f9e14f8fe58682283a7f1c76d06b5023e1a0808f03653f8615985f295f7135c57d840a81973a3409180cb053d3f7e0048c969fbb00146234fdb8012328a7ecc005182d3f363248d7289cf139c7d7c6690a8713bc3e144e7819a3f342a18fae869b0014621434385ea2a1431787f906820d341a182b50a5a139c7ebc24b1b69139e20081cf03ba16f422e84e69fab3b0c31081649fa71e746db4fd189423ac27e7c00518593f366e18a971b293f2e0028c489f930acc0d94fc78cce303a7e2c6451b75173633285cc922f199448b4fc38c8a37c2759c6451c910d7e759835e9f83158c3804fbf838607140f78e929f7b36f43348e288337065c0cd80d69f771e043c187269f73161473a4fb78cc202ea7dacce11f67191466d4fb18dda0a827d7cdbf1a162a5c6c84fad8d363ae27d5c5890b0e38ba7d4c5891c5d3e9e3248ce09f4b13c47534fa38b6a0ca2753c40f08b63a9c26a4fa185a207127cfc2910149367e3228d9e9f3b0d5c54241218a5e0bdc26b80dd0242281a7cdc355140d3e5e4658ecf05cd3df633288069ef716cc0424e5f8c8e397a7b7ce590c8e36727b2c6471901354e3238d529e5f25cc26b4ce58c8e3392794c4ef028d3c9623284448a6b1fdc29a4f23839a0a8278fc3551d0115361f6862707ea0e142a64d998b0e3662788c357140d3a2632f8e889de319e414f4eed82d60372774c6eb0e553b762c48edc89cf13ac27387a89dbb0d5c7464afb8af22bea764c5d90bba1e3a465c23711953b1e311861b098616d42294ebf8a5e135a755c38501093a9e2bc832899170d040bf4c5382b21e3a611c23902ed302e6118c531062322a5cacc0b17293a7e27789329d3b08e40e24db58cce086a6c1c58b088935fe3248e5c9adb11bc41846db8dbe05160a286da9ad7154c174859908a535663328ec69a5b0af45d34c958cce201a5cac6631729303e5ca8c0b84723c1a5fbc6651d112f8e248845b1efd2ede2d780fc962319146864b0b9ac218fc71e4b07857a3592582c21d0ea12bee22d832895ef191c7274af3873e0b92569c6471ba12b3e3238cda952f0d4c542c2f50541299e3238d6a949b191c6fd4a4b9afe19146c14a4585ca06f2371c4f9028d10ae38686e30855282e30d84849413191471b4a05844e08224fec6471bfd27e63238dba93cf191c6c549df89f21fd607b80b68f73109c592414f829e1ee43fa49dd8c8e34ca4edc6471c61197627782bb0cb9274e6a489cf8c8e35822e6c5af08ad032e159813d09a2032c07a80d881ff173407f49cd89e233724d9c6471c7526666c889898c8e38f24c3c6471be126166c489818c8e389a4bfc3af0e8125f63228df692e704a406a82a092d7191c6c44969879a09ca4b2c0b701a6134a2bdc16b06a6048c3cf82a1053e04a4114857a8fcb0d5c6e1457b85e215ec3f2496388de2586115883092bf17dc2d9495d89f2103a4acc3c9031d255e0f181ae92ab0a3c5424953857a0a7a4a8c6190325253e0cc819b01652536277840092870d047bb49418452082a49ece5b0c7e35aa49cc225036524de11581b2926b378c3208d58926711bc207493184563d42496c3ad0431248e237840a90430a3c34c47c59ada190470e47c3881e116c51c845683d31f140f487c31041248615e8658923b116c4f4491983fa06f248bc5af08b1244e15c81b0922318d439cc4a31eee09ac22c87390d1924366da8d2d06a637aa482c2b91305240e675863d19a923f60fa82d5037923d63a68a6691e70d54105453b8a760e32477c635177123ae28988ea91db0af405b48eb88621062474cf6f09a9)) (q (ReplayFast.packedGroup 6 0xb441568eef01e241da5c8c0850c5a187c0cf83f50c620fb48484b85880e3cfc10e83f507da16ac2d48387170a1ab433781bb0c752e162038f3f0b5216ac2bc83fb07ea0ffc1f68b85171a2d5c5ba8b1717260d5c32487ad172230245c74b85970a1e7c4798b34970b2c6c0188ba496c7116c10e9099080e3cfc849909d157e06840d18a310dae031484a81bb09b618ea55fc4072142427c5c290a316c625bc55f50a391120fec1fa83ff07da2a944b78ad6970b0fec1fa83ff07da2e144448adca143101c79f81a5033e128c03f824b04122df284fc62d0342189c0d186d7018a0b7c28e509d800a426e22d840b1daf3b5c5e450938c5a187c0cf83f50c620fb42268665212521a643e806310d142661fa83ff0481425e2bc834101094256316861f033e0fd431883ed010a12c41c05093810a42462588386a11f041428a80c4a11b144c28c82e8a117043406350898676421e14581fca10b0f2c1c3508383de0b1483fd07f03854206311843a919f15b4467507f8c6e0ab282ac64103e6415401a507d88ca103a820c6ad0792410283dd069022541e679c8a7903892036184880d1ffd41de3dd904d0ac617fc2a5507580160764184854aa0e71d743b085930bb64132838c54b0da541be0ea81bc965f1ab44c98fff06360b445978a1693271c5c4c9856d09bd41b600284368a0f1d7473685070ebd41ae19a903ca0d315a42b784dea0cf1a9c37f90451073159c41c50658d4e183a831c7010ef90d961b289f09f53418c6978fa91c49418e3f38e390b1634c23f3c5870b0a34ea2c7c7d30fce163a830c2870d1526560028994a0bf19040e05039898e40e41f980a2a073012c81c505d8006064a2f1c5e30ec1416e11c8212a0b308cc82bc1f303812a9e1458aa6a0ab0a340e050538546413406081389d5f0ea40b345078a0e40b23a5c32b0e9523962798e7e8f470cac47287a31d5d22f631a88451179414617e82c70559413e27280c682cb030c06385dd02c936861a0870b8d420aba379c6f30e15366633387488d8f09a43634d978cc62c343434d218cd20db4130821a9a3b1fec8264d1b9a36368468e858b1b2d346e69085890b0a346a690cd991a41413635684e0a04f182c813504b8cd2085a824c2c505fa40f2823c98d0a820c2c09b8003022e03ca822c6a706121c127c8cf5f1f2219ba496c92d02650f7e2e883df0a41410e0999041879e0ac281fc2370596086431a81c4a06707b4819503d8d5a0ab281dc5dd02c540e62f08164a06708cc8198635038140de3538eb8a06b0db41bd877ca06708cc12b8216a0631a8416882ad07ae0aba817c69f09be18f480c502d8d3e1382815c053098201c43c75029871a268c1c950278ac61c7a387c65f0e1d40962e885630bee0ba280cd0190839408e46786dea0430544029501f8b0a1c9280ec383079204d280dcb0308f60e2c22c5019883e2c0c270501786ae35e25a8c41d0836158c5a8501588fa106a809c5891d19404616987f0a01f08944b7500d86aa0a7a802c3411fa52ede16f84b4837f191c3308543200a2edc17a80cb0c5e2a141598355034e2c2c324863b037e329c251900d122e1a7469b500d9c9602ec72641bf84a225bc0e7821d03b606fa805c07b027540267ba85e1091d40168028dbaa00f128c46850058c923ebc5db81a7161638f47d68e3ea00718fc6eb500182a221027fdc2f51ff52ede0e38bb69d8f12f47634b678d522d9a1cac66507292ece5d9822e8d23198c3484fff8d4a183a472c66711c917ae33085ea976f2edc6b04ffd868204ea306c1510c1a1fc25dbcbb705ea3ff47d28dba9ffb0784150834102fe092c0e74fa583c20bd454287eb0406073a5dbcd8d01963e947fe8d4f150a19241aa8d670cc235a43518bb69ffb3fbc17a8ca71b763fee3178251039e06a44b74fa59f4a3ebc5858d651f5a3f6e3248d669f4b19a40658d331f4a3a9c3178a851fb6336c27282b3068203240bf821902a6096c1244ff582a204ca7f5c33505c53f8e3248c7c9fc315e409d4bb79a26353c542864906820d546b38bb71ad13f7e06d8fe105393f6e0658d330c5e0acc15c87c319b613943f84fd38b5e2012797c00518793a0e0028c1292e71a3433ec67d0d0d1b1e12d82e68af718fc6c843438c8e3102131c28b075e0912090c3a10701032e1a1857b019625cc1a0835706a6098c36381211fd23932131ce3f1c8236ec29782f70cce3bb41318ca681970d0c065896b9c4e1914716434386863b742bd896b12e61e6c1a98dbd1286391a4b5c57b06863b740658119019a0a5c2678e2f0d4625ac6db83531d1a0a842bc82ed0cbe1db43a4873f0e0a1bfc1d285670702151413685ff0d1925ae06583431dba38bc2bd89438cce09947f1876d0d0e12fc58686988af7032c4c2879b1c76191c6c74343868615ec4a1897306a63f7a4a1c34301963f6a2bdc34301963f6c4b9834106ae3fa47bb8cae86870d0c065857b12e60d4c32ec9f91ae515ee6c48a971b6d0d0e06582010af60d0c32e89431aba18fc7e94343819619741a1896b128711cc4a189738b0e25cc3fc43438196389c5e38bcb0686363232ec4731286032c7d58f2e8af715ec06584ef0cba10044b5465d8802389a2bdcd911956250c54244e7891e114a065c57b0cba3b740908e4d0cca3a0c6b384e71b820d4c3e188070196) (q (ReplayFast.packedGroup 6 0x22c04a8251086a22da485cbc310b72bfc59044358116228c54f862d0c62001421a8ed710b522de105822916d1025655b808b034a067c04a820c916329cc5188a7e9147022c0d281a1151a2a7c02c408b84420d043a7866f0566067c0d0813301163c0c51888a3116e22c4002894512162c824a2ca5d0362079c5c348b1833e06841a081330c3e189c04285b71162246e330845491632a240cf81a1068208843a781330116228c4588a31116e19bc313861f010a16dc78182b30af21244251891b162e2a1c558816b024a06cc01c80669237242c53d900f1555242e1ac8939154122de59d8b5306b22c4a451c2211462187c3138085033e06843a781330b6e19bc1598a7d043a06cc5a0408b8c3e189c1a08085033e0684110874f026616dc337892907da228c45b8f9114fa0fec0d281a107ea40dc0dd82eb00a6022a45bc17f03ae3d7a458cb55162a0d645b948a39e060d04042819f034204cc30f86270b6e2f841a080850af22a241fd83f507fe0fb4330845509462c841ac8add150e2ac43e4c13f024b05ac092474f810a187c0cf81a10c4e2afa110c19f03421f247898ba904421f2445888b715fe2e6c3a78a8917362a145b0800915763c0c5f38a8f000a11bc53188a2916f08843e48ba911c215e445b890b12363d2456f491b972206840d18e771d4d242e48581a10346135476c829e92173d2457148b784421f245c88a89173a19a4503829f17f20acc45b86d715cd22de15e82b917ea30245a448b1975222c45c28a8c9147068c0d28851033e228c02e8265116d22c63e48ba9112f11945ff84448f931f245cb408b87ea0ffc04547c987da0fd41c282210c3e189c04285b71efe0fb41fa83850c3e189c04285b702fe2c84544824b09221c243e483571e422b323e4ca89150a3c841328aae844318b41fd81a107ea189c1ff83ed070622c45cb87c905ca149c511894515c208845c98b1715ba2e3c1ab8b1a844306840d1909904422cc4577813f1236225c057890a8443426411089b115a108860d0822115e22c6e09f84f912352b860d08bb516f22c7c57082bd213204fc4854945928a27467818a8a928b288c458862d0c4e1f2429383f507f60b945cb83ed070627447818945153927460d281a115a229cc5788adb214601624a2caa113a22a1a3e4c3f507da0e0c0cf81a102662e5c54483f507da0e0c042857907f60ffc4a290990e9f2ce414f42219512021454285790e5200c474687830e9e08843958a89032a083478c83c105e21f224e8c355136313e415e89d091630fd41f68383033e068409981a5034222c44d88053150d26c64d88a7b170a2c7a4d8c1a5034226c40298aa0936306940d08031043a016454648b187ea0fb41c180850af222c45d28b7516360d647428adf00622d8c1128b3c916302142bc8a8907f60fd41ff83ed116225165c98b1706ae3a345428ab100122d5a458d09911622c7c01b83f507fe09144a28b2c916342644d88bbb1162428e10e8030936342640428579006e0fd41ff8245128a1e7c1128b4f1d0a05dc576494588de08a44d848b19512067c0d18bb104520a844a280cf116142661a98355166942462da808506520e1a83ac26517452e165c28f029f4318fc7d04f3f8342068c73b4901807a24025ffc57911c12e160788f0696cb067c0d0813295ff16ac4704afd884208c255aca3902692a264948afe934f06940d083f507fe0e6c124499192522c7c55a8e8d15f925d62138922920f1aac1bd82b091530dec7af486f80123cca0f2c1e515122d923acc99110de004c45441e583c207945a5405f834a067c0d0805f0eb225d44d38039120d25d602e806112e926d61cd860f1e0d24a60058f32910b1364079485b834a068442d8929110a00e44da4b2f8c1e0162470c19f034204d243cc1a1034614340624873857621b22a6c54d0f3a3a2c5c2486d83c206c242ec62d0c4e21b22a6c61f0a9902de00b80b690af11944ae46c397d62b944ae8bac80bf06940cf86c300be215c01f886500c621ca42bc1a5033e068442b806310a9017e0cf81a1007a017c01d88d48d871b0c01d88e08d8706940d08879007e2172307d091213a4264316861f07f63cfc31286c317fe1a9c1848b2f1d22183c38086ff036a1a0483a4f3f8c6a18dc79f50a18c3e067c0d08627213f16c409a4a6394c603dc5724ed79dae2ea284ecbdb0c8a2f2284dc4a70d114246848800716b62bfc84d8f7b0cbe42743558f3ea13b2c845be8a97172d426e5be821d033e068409990958682082a849c017002a213a848cb7d156e08744b78b5a92133c0c54648e1833e0684484805d11c141de3208eb49ef7187c1fa862707da3dea5c2c61f07ea189c1f68b849ef70e1c2db808497ff0fb430f819f03420fd43138bfe9e7f42641fa83ff0c7609143208f3e8d87187c0cf81a107ea189c1f683830d8602125ffc5b1010a04d41c34b918c3e067c0d08627026a04cc1bf85b0970b0e047bd40f1a136087422d80f115d706940d1840b08422bac01a40f1880e18c431380f117fe2d0259cc2b30dad1c3e351870e9513079c0f28b3894ef2a1c5448a7714f60d4c7464b6385be1b5a55fc1330b6903c607883f507fe0912078d099213a101c79f9093043a116c316819f03420fd431383ed157e2d8c5c28459010a2e44354878d070241343dd85270c7e) (ReplayFast.packedGroup 6 0x24a430f83fb03420fd431383ed03461d3c2da885b070e3adc2098417042e03c4062807d05d60ab4184800c8113187c31385b70112079602f86410c7a0d1c1fd81a503420fd443c904d05d6105c20a8fff00a603c42a68f2d03f1022630f86270b6e021402f86410d2a18b41fd863d0e320d1c353892907ea0ffc1f68089001200044498701063a0a8c29081e511a62d2a0f2c3f50c4e1d841fd81a107fe0fb40d181e50c8e2da45b68b73117e2b5a0f2c1a1034630045328ae903ca2202044c61f0c4e16dc04283411ef61b0c5918b35164e02244d846c380be18f44c88acd15862b1c51187ac83f3017c1fd864107fe07e41fa86270c7a1d840d08c0117fa301c5948a6515d21d340f2813f11ed153602f83fb0c820ffc0fc863d07ea0bac54481a314e62a545418a7f153a295416081e301ee22aa1a3cf33000a0d1a27bc54520510d1e02f83470c8218f45ea8b41172e2f2452f84f5857612be0f381b0886b1a943e0442d888a2efa1a3c61f07ea189c1f6854d0d4a10b475e879d068d10b62a686a50c7619843128f7a868f16dc755431d92520fec1f6831105461b5a110c05f10f22e420cac6611d2105be15e86f281e306940d18f1680bf017c5d480f11e0e189c318848f00bd03fe29484de816703dc059408b8d5a143c16986e0807b00ec01f884c807306940d081a30072225401e884880bf2ea454483f507fe03fc01b816f032a017c0b5824501f1017e045805f0b9a2c820cac05f1cf22ada0b7c08b00be17341948f7f10de15e42488ab7151202b459040ff8116017c2e68a89170a29ec07f83291efe21bc2bc8491015a29ba07fc9770b9a24a41fd83f507fe0fb44de85790b5203fc53b8a6d1e9222c207fca7b150e2a240b58a49087e24a41fd83f507fe0fb42bc85a902de29dc0928e8d14da1aac1a0834713e20ac415982ed130606c40d98eed01ae0c94101852b0a5a0c7403280ff081d05be53d8a87151205ac494857914ee3a34355834113e20ac415982ed036206cc06b820300220192056ce8d0e120d047eb405f815a017c46a808b023605bc02f83fb034a067c0d083f507fe0fb4307805914e606545368ef3156906560d0808b033e1e320b7c05f0116046c3078945034a068402c808b07f6067c1fa83ff07da1e34099885d068205dc5408f791531017e02f89d102dd017e4e8805e8237067c0d0878d1721017e437805e81f3046c43240398342068c01c889880bf02b404580f904422b440ca8ae50c1e017c56d4221811602b407c8221085a183c21a8b8317ce08a41048a2f00ba219221ac60f086a2e3402fc443088a12442bc805f010a092c1a0820c886b287444684e515462f0a216c60f162e2c8c2218491165a017c13cc2291065088604580ad164206560cf81a11e7903e60cf81a115563cf455d80f9156100e60d281a3116600e442840f9888a15e4561808504524252056c08b121203e443780ad044211940ca8279154a257464a8ac684f31194544819f034205ac46f813f15da1e6c573822d8d522842110ca8915ca2aec09f816b0246425c0924195832a2ab45528abb1ce62b0a0caca89033e06840b5811b11be20c409f8a5915d62b520b7cf3f081d05b63e38034823706940cf81a10236237c01c886a823706940cf81a1007e00f442a40f99212067c0d0860f023603e40bb816d17062e3459d8465045610b4222416d82ee067c0d0816d08ca3c942bc8587085a11041128b4882db06840d18be7168e24cc76c893881f3183c0d080f902da2b945f3813f08de08a447f416d8232067c0d083f507da11947928579085a0214112822907023e845a740f98c1e2a240cf81950342068c5278b8315b62e34232813f126623fc46f8043113213d427b844304f208b40b7816d095e03e208dc60f121218b431380ad0a4e046c31686270a4e06940d08ae517d61b0c09f84f91202217a08dc11907ea0fb42328f250af2161c0428381209a2b9c4ae8bf4815b286448484e51266103c2328be6812b0d047f4408b8116025405688c9044210d44a28b850235288e55d858b1599046e54481a5033e2a84547858b1d1a29bc3c88491023525de73c8a6e8443232404a822112ee28dc7818a8692ef232446a80ac928b06940d08b2f150d23565c28a7a9193187c3138435128a16dc056822111922c8c59a8465088a161446a8b26919310d44a28221015a067c30f86270b6e2a240d189d112ee23546c18bfb0b0e23224bbc435177d232626b897701a223224e8c465177d26c62c2844493232a244c88be5128e2fea4c8ca891d1a404c2c38bf0928f162c74649458442025421a90a1146e2e0c056846511aa15e404a8435044228dc5c18f25015923564f4904c886b02541108435146e2df221ace790869216e30f83f50c4e0fb48484435886a187c3138095162e0ca442d85b4886b02540458a8907ea0fb421a838715623fcc04244359512022c19485791d1a2ada056c095011608845bc8a371e062a2c05683290af228dc21a40ad963e2eec30f81a5033e189c5d685b70b1602144c88447088a049c248803f00fe083c05644359e42264204ac095086a274245bc1a5033e08341258447092201fa451c5851d7d21960d2819f0342251c46a803b10c9225e031820c886b0254045820b04522ec204ac8a3012a2efc10088971ef50256045820d1146)))) (q (q (ReplayFast.packedGroup 6 0x109c61f49bd8c6e16ac4de84e2946f39043228e4c946302640294a2384ae035250cc48107ed27c62ca89e493af1e643d749d58a1e2a8a4e8c161018920be41780c4937b18dc31a85ab136b153427049a78ad203124c8c1512055263e2d484e0930717e43498419083e12f431b84a709be164408d4977871a15b4814495b8f76153482649498cc202be22b86a50f3202ba077c6d701de411a4a2c2af1eb200aa496c6ab1eae13dc292492981c2064a485c76d0cbe1a1a484c4cb004a0292480c0eb118123fe1c28207078e085a47bc75d075e2f4a470c3d50ef9237e282841f0a0a234a46ac6471a0d234e31b84e0919308a40d9429b8bf616c2049c9d70536024a121cf8f0c3a090a45fc69f0a1e137a45bc29520c122ce00182c291633edc3be48ab9c2e0d546d748a78cc207da2bac33d0aea3b0a44dc3c9032522660148ec4912f037c16148958bb212e626180f08147131c05140938972024a449c893111e36f41158c649127358c62d82291a9d223e113822518f12206352853d09c521e61cf83c701a921be14f84d50d721ca2435c1b1081a0acc827486589fe03c242fc9170c3a16bc1bf80fa90bb115407c845690b7198442ac47d0341214627f857320d218dc20e45118a1614421f7c3f107f20fba426c571109312f407846e189b21b823d1cc351be21d3e2138dde8e9733f4683842718491d166698cd91972332c0658cbc8e3f154c20e4709897e03c20a5c2250411038e071814a87cb0f9415c82c11c090f9667582bb199d02f61f280bd02951be61a0813885030d043a340938502024a379c3f307f20b92087c335021d1bbe286860e8daf411c2a080a702621eea365c5851e491b1e09a83a307051b0e2fe86030f751a561bc82b08cff0d9c49646318c6230dc1608c188c630aec15c8c2081fb1a8c32f80fc8c5b137c44784e28c4f0fc419981648c3f031427284d28c1f183c26f44c9897a132475245978bd6165c0784039807240c2307c0392031170601c86c68b6700e45a84553807242322a6c039204d148601c871e8a2300e481744f780721e8a216c0392049105601c874a882700e483c44058072406a201c0391f7d0ffe01c8f9687f700e46b5439580720e521fac0390aa50fb601c85c087b700e428843d7807229d21dec0391d250e2e01c8c0c871300e47ad434780722eba18ec03916050ba601c8bb285cf00e41eb42e180722b22155c039173d088601c8a78835700e45cc41a580722f720d1c0391789068601c8bc0805700e4015419f807210120b7c0390805046e01c838a81f300e41c440f180720ba206ac03905cd034e27784d48163354c6a240af80721a9422c8f7509c6128436540a786163d12051c04d014d01f605186f913a9017e31e80ba807b1a9475c403980fa067c0d081350af201f402f81a5033e06840588b97146e2df401c839b151a04cc1a0820b04522f4201cc0f1177e2a2401e852d0a5602bc528807d023206940d081a3085a183c223845b00b212ac546803907b600ec426403d81e202bc294807d0232017c0d281a103462f0c4858879177e2b8c222845b01622e5c51b8a170c1e139402c80b5007a2a32058c05f01e206ac06a8ae30a5203e40b78bc309e62f5431e80d3015e01f430f81a10c4e068c11082b301620ae444d8b410b62071408d860e844301f414f834116c905be571829700be2a2449483fb033e0fd41f681a309be0ef43528bd505ca0c540b741ab81e2035457180af0a52017c47684d517aa0ef45e140f981aa2b8c057805f09ca23b426a8bd50a162f0a06ac05f0342068c43c8bc30e8a0312069c07d023206840d1890b09aa139406284e501e22a2403e8119121614bc5ed8297015e017c1fd819f07ea068c57184f317aa18f4069829d01aa1bbc45382e10176113411740d381e22a2403e8119121614bc5ed84f317aa1a6c02f863d09ca02bc0d081a3056602c415c86e111362d042d781c5035608ba057c0f100fa046454481a10346034c07c8a37172e0884485829d0566135427280af055508860788a8901f201f451b8b9701a62efc1108ae311f22f54751805f0c7a107c4f184e509aa2f0a07cc05f034a06844da80f116fa2a2406883f507fe2a3407c824500fa2bfc0cf8bd10452082c4a483410b5e1d3a07cca8901e203443078bbf1d4603e2078c07d023203c426b890a81e303c403e819f0342135c3c68bc283f3225c22340f18c3e06940d0863101e22efc253844508b607e43078059151a11a45e841f997c201f45448a3716ca2e5c1a0872b150a1d8c1ad8b5a83cb1a6434540f181e2017c43c81e515122b8c07b800114bd079603e8b6506822a245df800916b622dc06d82f516fa28dc5cb40f18c3e189c2d888e100f902261598ef880fb427403e865f068e01f404480f10c62236431240f181e218c41ff867f0eda1a644ad40f18b5241344de805f082e3562044c07d00be24a4316861f0112199404684f6811301f430f86270b66017c1fa86270c4a1c3c31e8760810b16f44c7840080fb01f41a383f507da02240429037070d02261a3807d0c3e189c0ca85b680fb0d1c02f8a8907f606940d083f50c7a1904044839b00fa21e40f282eb0af219bc7ff834101e2000455b8e8d164103c61fd83f507fe0fb42a681f90c8e2c547428ad680fb017c3208089134e18f431a83470d4e) (q (ReplayFast.packedGroup 6 0x19047068e31149238cc31b86350c8a191c71b8d8b143626ec63a8e6f1b720d541a98e391a62102c3b687490b5e118c7124a1b9abe19047068e331c62286c6dc89bb18ea2a4611c90749437357c3208e0d143638cc71880091492102c4dd845b08c631d4712820b0bd608745484a1b83da09740ec89c185da0a824ddca49124526e631b832f066a0ab24d6c63f1ecd0076213801c93573a8c029495986da414406a412b80fe001c4ac812b00a526a631a8217161e0a3c41085eb04911fde31b863514351b3e31e88d90c5240a235cc6cf0dfd0a6e18981330276175c14d46b788d22e3235ac47d1cf11ace35986b513721ae44e046b58d6e1ad44dd46b3935a26ac35989a88bc7120c20c43b18762178a298c7f70a612f560f1891297a70e4c29489a097a3191470a49658c8a37a245ac4f30fe9095e12b884090fb15e407e475992ca0a7208bc1590909043e3208117021e0b54762841c80231d64849887d002222d25e4c3f907e209242ac482f905e03225e2c59101e12f0e2e985470b6d2f061418287113d2efe1578aab1d1d2eee2328b6e8d9f1b3c41c4adf87d62b7a5c8c51520452b263588b90958b16b45624ac7865a2b22558c32b158d2a7611b8ab08e9f1ab454e45a38e9e30d21f6c30920cd0e760ce83ec81c70e7407145978b46165a5dac2d521152ece1b79042882719042094bb186663c2a560cac1156924a62d58404879f0f3c494498f8d52263a173c2df05cd2ebe12b8d96975b0d8481f4731874a1cc255ac5d3156922562b58894833b198c0ce4ab980122ae21ffd03307fd10b65a4842c97531c1437f88bb1692180c2b380f0974b19a432840a1899602825d0c22b0fd52e7e23489b0973b00043494b9b8c9237025ccc5ff0c021a325cbc3f302c52e4e1a9820c934f158c4d344bf897e1a325c8cb5109e613e46f04b07915a37d42388d56895b128c48b43b58bda12b2071c3b50b9e038a4cdccf31b2614bc6c5435f86be1e9a456c8ad05720aec66f48ad960e32fa3e8c3c715320e02256c551095a14d629a87d090e3266c438801311592e3e49f8c26832317f41e481310321214e3a385fb0e81213e1e3802a90970f5401547ed8ba617dc07845c78fda214c4258063109d13ee2e384fa971b08a44184b878a1a1ab43074b858b4203c25c1c6ad0e092df63b6908496f317dc2a586210b6d2116331832b054621142e0821a915322a427b85ca928b0de455e894504312dd60a9836302652dce18682ff01a920be41784de94d316b4551880b06fa197c5344b6d8cca16a42284b6981aa0ef45b2c1f303792d8e2328c028cb70dd406a41e98cb607a25b0c6a706f22a0a5aac61b0cc22d52435c15100a11d0e00f80f510d5177e10c87430bbe20fa562c37f0c3a04ec03c8ac496b7011c207813d1ed52d5e115846910612b161e98ac487cb079c1f24ac18c32188456045ef8bde1e063c08f4096ab12845dc4b53879e03525a8cccd19a213bc6644b4f8c8e319a398c7311cd92d2e18e85f7090216ca5a4c61b0c5215125a3c11b08352d0623b80f087b7199432890151d0e12f41ed4b3d95520b3c5558f3689cf167430d861709cd1b7e16f8177176e422436f4b3b82a2030a59cc50501e12cd632082cf15560ab24b6c74d12d92cc60298f8b00a91b8634f87310dc12cbe31a86390dbd2cb61f483f1058e0e0a594c6231d91127624e8454964f1a943808a1706360ab2592c60311352c8e31a84549643107458fc63709bd2c6e2d580aa962f16844404b1588ee154a589c99108a92c0e2ec80f095ff177428e496985a63b7a144c65f1d4a1a34144896895fb0b3c78d4af1859e04da577c777061a2cca576c2d320c91f1e3e381d895d71d4c1714ae984fa195a573c2cf20c92b767678adc92db05ac4b64ae58cbe1db41c981d70d192b8e77081c095c30f141e7813295bf21e41e9813295bb100c16d80d495b70ef48374ad783de0bfc0ec4ad58c8a307a568d04907792b362c280d295930c5c0f680d4958f0c541f382e483a307441ea8abf04ba03541d0887903a606f20e8c3d5157e097406a82cb055e0f5455f825d01aa0b2c31b8ac703a20aa2563cabf04ba035416581c2958719147204abf85f2420a55dc2c500552ade3148f0c951f020c03349158d562a3a3aac2fb058e0aa227dc755122a13ea20ac39f08292ad62fc84bb01e12ac61198bef01a92abe14283f907d6199c1704aad859e41fa555c3c5038a070c1968220954b15b47e04aa18cca02321edc66507b610442d18456953b41ec2b786f120d52a661f383f304e52a5623782290ced2a3e1bd8a83855e2a0c1584a8d8c8207140e082b303b61fd459284e515f92a2e35284e109be164429b80f0880b143474d86390c6e115c202841c8bcf140c2f34a878b5611f423b847b0a1a13fc0788a871513180c3038f62950f04ec09a83a31715101620884e109ba18e42024a83865605fc53e8be900552a06181836d055129fe46581c3038a0a2c06a4a7b85fe0c341de4a798eda197c7528bb90d2e298253bc5c10c3929d619c81fc94e72ddc2e08ba294df020c00c4a6d8836107425d8552927f24fc69946538ca61aea532c135113604e2531c1510fe200144174a5f81da04ea511c219042e0dcc1b38a2294bb0fcc1fc82e294b3078c0d84a558b5e2e82528cd5f057638d2527c40b1493) (ReplayFast.packedGroup 6 0x30cc6d78e7920ff116c5b74ff1912640bc3f58ff0a05f191c6dd8e3b044e40ba835c6490c9d410e6f98da7044e410a39cc6650e71413e15d81b2a087369c4b78c9ca05f25bc6534fe38c9238527d8c2f519f939b63238e0e874b191c1ca8e30871f09ac5d1435f871e0d7a045c08b08821c2c1d28e6c985708943f947e79fc641ac3f390271a260ccc331805f185534fe5868b64985734a40028d370576413a3f3cd1318561f9c14b8fb08fcf349468987e71a521a9c69f4d4383b61fa2615cd1320d63f8c6a18d252086003c69a822703660aec4db8c2a9f1722746994d438fce3f8c7cc8d289a7f262c69a47e79a7234fc3f38d43205e34a26a1c00b1fc51f9e69f8d431a7234bc7f1800b19da14bc3f384d69a8734fc8358fe31a86344c6988f8b09ca143400580051a6e30a46768cbd20470b043fa4d439a7e41ac7f18d310a163e2a69fcd2f1a72408c6924c2b9a8634fc44e8c2aa0d741ac69550798b0a111a835cfe31a5e34d4231800520cf24fc20550618fb21f52827cc29095e34ca823c21d106107fe002838707d20fac1e381ff0fd1410e0028c28a07f0bb414e503189ca1fd27c5c00b1f1540be67687e5140d409e80d8d38a04b164c4f250238f6634d2198c2d30a1e0cc280dc6451a65406634f8a109fd3067406a4fe393ba34627ebc3410b713cfe352850d1d36263426f882f0a7a3cfa7e0c5fb13453efe240841a9f6334ec6928d350ac234a27d0c19d117a211c06a4f9783623e560e5829c9577150455d44f789ee241a7c8c1e115e9203e356850d1d36285c5bc85390a7e16dc31187990bae1064407843a9f1741345bc8a169ef7323c0008c289ed7118c7b544f78d560dec27b82ae9ed7103c22284e50af241327b3c2df02f23b1479d4f6389ca3f7a2f4c1db0bd12c3e1aa8e7c8b672d2458785b280670b7c0bc80331e752bf63538b3515f93d76113896e9eb70b4c0634a81859e2a0453f4f4587e23b2a7a0c2cf15552e0e3dd8a17170617ec3b68ab295771eec50b830b208e0e4c55d4f3f8bae16da39bc6ff0e6e198c8424f3d8e3a2aca555d03d155619ba799c63f181d2dc616a8b7096db1404545443188622db26b5cd6b16712c0e25d8b028a3f136428f4a41857240321e0c3550b0a22bc520820d088a1cac1e084ab0bdd3cb62fd87049e43208434346c78d8e04ea78bc3eb07e60e0a78ac39f07053c4e112820a822341a40884f0d8106010255dc6c31565268e37e89a30e091eae3d58aba968f290c0ba4a8b8d4a2a2c2ce84e096473d740fb411b963e143408d84188a4314145a3850d0a423a9c59884cb09822c8c20d452189fe14143dd85211eaa046c76c4b478b5626f43dd8b471ea93c2e1d382eb07f2092258fc50d163e107a783c56b0aca285a782c2bd2019237e2c888de9e073dfc07c83289de7198422a845709362f1276fc6390d113b6631a841a9daf19040a64b218a1a2c82764c5d30bb21372432c7bb142e16844324ec180fe001c820818e9d571ab454146d5898e1b52753c4ff17893a9666e8ce30e9a337a3f2cea51b4e1f946924ea59d4a394c1ac8df89d4b34a41aa8d3a8de71bcc749c3a7048939de31c845891632fcc45847e18a1a1372391c5e10e4514c629887e095e73be45bb8af28867130c2194e5386ae0d4c6e14b398ac62ce2409c28b1025378645d847d0ca2115c08d842d08310aae08d901484431ab45418bdb06c20db411082aa9b3f348406a4d979caa39443a68e5293c703c421d85e2897318f428589e3118e12e420e48d38a0a234c46345e38a0a178a463c505118d35fe06a85c10d2e1a22416c82d01912db621780f090931bc42828b6d1092106a5a0ccfb193a05ac69443db8c7a0f6a378c47b1681044e378906b022535ae217841a9aa727a44c64d4585862ea2691c6a50ddd33ae3238e1e99a30b3c7474ccd86b2404a600c1c1168a3002664c2b1073e0ab2633cc670c8e367a633cd7f1b352f162ce8bc491c323845dc490d921a319c1ac83551a4d319e7828d2291c323843be868907d6298261bc3551509309e262848e984317ec5aa4c198c8e34f2318c4390d110f961f28630981b29843444c078c8e386a600cf35048a0a3c3444093812619d25ffc1ed03de035216ec1ed03de18fc20182dd01a92ff6231867694830d547d888ae8f0f342c2778d048e170b4c3854785890201523c1c7870f061e145204b1d8c6e2c7243cc60b0ad603c212cc25904ce00ac43c821896cb18d43438f810c0a1df24d4c28f0d0d1d5e7f18c608e6308cc5b241718c6e3bb40b88e8c835b089c0d6470d81822e0235dc9a90d0d0cc631b84e1055e1cc419843ab8d56197c3a34365a0e60eac1b24333a06e099431b863506121fa474782b106660db417043e1859a3e221cbc9bd03290c8e5fd845d1d821f4c78a8f6d072e1c341f083230eae1afa1cbc6bd0d760e5c3ab4bfb8f061e1435d4bf9827a04925fac2250fd5264e31a894589e21f0a37ac6370c6a211c4a243318d5a137c81e86dd06621bd44c94bf18c6e04dc1858f9497df18dc5084beb890210623f6c52f102115a62b487ec97d30ccc43c4be784762c2251ac04d14692f961d78f8e97c30cd40154bdd80420cbc7614bdb865a0ccc81e4b0f8aca151250dc0ab1cf2128c7bb826b13d62e8c4f3c0a300fd26ee71889bb0682286c4f349bb9abe))) (q (ReplayFast.packedGroup 6 0x72c15b85cb1c1a1d4430e837f0cce200427dcf4d19a50ade6d781cb80d607843f380e305121c6c4c089030396199c3a886470b96087472c8463011e06cc205840f05720adc2ab84fb17f9072e30289031f2e0acc15d81cb02a21fc4272840f08b6015c10e81af03c637444ea8dd692073e5c15982b902f62b3a0e5c647198d05ee0a881a90fe20d0427282a1081e072c22d817b035d21f60a885ad15261e3440280ed164920064028ff5035215e41e984d517c20d7e272887685e70a7414f82f306bd06a63f88a3b1009038e14481a90512038c43e8bd5057201ac0f087e7100206cc481821d0ea22d3a400c8011b6525fe0b48fe0920711940d9840f043a08ac27284f10ea22a8c6e9487d8512038c15c806b03c21f9c43e900f14b2320243ec2b914b206cc5828dc690031d9c3a840e3851206a407141cf851206a6128896f041a3e5c0d48299039d038e07183a48b970dfc2d685cb1525038e400828900d607843f3871b1302011c6de87510c8e087470e84651fc5011e234822b0cee06cc02382bb01c52006628900f00d6339403581e10fce19246628cd319c20dfc43e8f248fff091c09d45e7900a179c7fa474186fe18744028ff50b4e0f4c82e45e78b4e1b622becff50b4e2302144c2890bce15f2370c65f0eda200407e45e78c8e179a327c5050fed179e144806b03c21f9c2f38dff0d5216b45518a051b56199c1bf835d02721b041d845e78512380c0358dfb03c21f9c5028dab0cce0dfc30e87510506381c351876d08c226dc3a08de3075e223450e824914ee333c27282d90fe10a262f3864700d607843f3837d1eae24b40e38cb1193232cc3d98289196d179e3238bf500d607843f3892d1eae191c2f3837d038e19241448dd88bcf39447ae8dc685131db407e87ff0511118632f86a30eda25fc852432388c20c8a2e5ca5f15890eae2d68a6906fa0d941d544ad8c4a39721c6c441117e0cc438582d30dc107861ee838d03c2399c32486470d5238fc256876d0bce150445f89a283c330743278e670b960d0c0f086470d52197c31d891303620aec4818a1119d1172e60e8e67189607842e586470d52333c57a8e050a2238ec5088de28b97197c0f086a90c8e41ac66d886d15ea0acc71e8e3b0b96017c8144c4b8c9e0d0a60ec64f1cce01ac7958c1d03c2244c6724c1d98962f5460e4f2ba12207840d882b3149a191c79b85cb05da3cac6e346fd8ada1bf225fc65f0eda12fc485464f871a193c73346cd857218ba327c6490006193c32384ad8d52341c25685bb0eda189429486cd1c7902b62bc80ac9fe70d047f94e1997a2383a1c6c06b1cce38644c385cb120e0bb432386a9023242a46838eed0a52137c18d838d20d542a655d906aa14f28446f9502994223d746d750258d524092367c65f0c4a017c8148ab70d9d3bfe2e08eff01a942963b686a30cbe03f42eac7410baa1d82851c6471c0f192470350a180d62602848c6471895410e11a80d4a017026c44f4a0584a22812733c9db07ba01ac4c08e190cce13dc3238df11c76023c324879b1c7a38fc02f8e0e9c33191c5fa89f89833191c6e34a6794e20aba4f4c6471ccd25f6312897c935f191c70e495788d216f2472c6471c311ce616088e48c0b0ae47cb44ad85ea3bb2035c39500d50e760008a1a80d701ac5338739095a0e540358ca500d60e743028c1912ae3d74719495794aa2b4a39cc06b073a0e54698406b939e1ce4256806b0e72173423e85af040a27a44ab900b1bbe33f417a82a1106e26ba805ca55040a410c0df8c8d1eba34224abc06b0e7229542e6847d1b5e27a439c820500d629544ab49e980d61ce44f48ffd838e191c2398bf59eba38ea4f4ca550b9a11f422d85af13d11086205840f084213942bb49e99b5e22246628151026a037c4f4887694ab173452a804f0ea103e607c90148e7342444ee406b8e72424403584ad1a2501ae5fa8917092216bc7fe82010e723244449806a9ffb1ce45fa885f1a9d2fd684887391a25286e0038a1a8e731ce4256860497cb16bc48b837d2015255e67b81bf1b4d1ce6302909112ae424430287391a49255e0008bf4840b16bc48b866517ca0812302d09113ba217c302889318ca25bc626460590be224c302900f12ae329a302c9571b750816355837d214218143a4406b84a201ac0b48ffd040942867ab837d118204ea035c25100d52fd662b8bf5185142764a28cbc90bf187442f875097cb16bc7ab837d01d604ea42fcbe510bd42666ad80cb19e1425e0f5868697e32fc43125091873a273a416c6471bc5134627284d110592e5e3c78b97014928163238a051c0542362f588d89e871aac7a14a799cf2128c53c408f8576023c73e502f8b521aa474d4f4b8c023d2a7f8c2b310d93f8e0d982b316b5399e3248e669dd71db414443a58c8e31da1cecff10e723fc448a83a5211a0e744c490970c8e37c44398c40873b3bac48a8665011a39b43238665205e37c4620864901961fac4368e3f0f86264c683821d0566139466d87bd018e039c1ce4eeb8cca3a2c77589890a863f8c23e8f03202942367f88915074a42444c4908d212f000c32390939a0e16ec6f85091922a19940468e6d205e4236323908b98ee420e71d8ba1188140be3238df10196000c6834ff19fe240bc35a8001210642261a187eb044e26ca841c0011b76) (q (ReplayFast.packedGroup 6 0x1461f502f801632322cfc59f21ca40bc7328e2b1c4e439e15d84af1e5d43962cf83951c16001461e87431c4d172e2e583950fcd2c76714822b08de20c479747099872383c27a8e128b3f167c3848e65000a250c6df87a19b7613d46194709887e409487186670f421db4132835b0d0e2adc58e8708a1c700146d78c330e8636ea2cfc59f21c3002c6dad0bd1a19167e6da80cd0d52143474d859f21bf15e47514db59d12001435490df04ca36d41a090e1140e3852870cbef18861d0c71d50df9b5e43765088dbc9f873f0c6fb50db9c7643663228e44a1af255c02350d5812e227a504ca091c61434e7e28dc08cef089c33b50d18f0e33f2855d0ab1a9d13f615981a887cb06bc1f281b2829f053c27e50cf9a5a36fa866c38721970e8c76550c9800a30ca863cc33218b2dbc6dd50c3831216c2860c383073e3d1285fce2b0b0a392a06bc0f701ad42f63228d06a17713c475050b99b5e42de70b85611c2142d660d8cdb198a227466e50b39b76336c4828df0a16337bc71c90af9b72158471950ada07641324bfc52f01ba25fc75f50ab9ace1ecc6b150a9857a1fd284cc00b21313dfe2e6847d112523b627988ec80d30ca475b845b08fa124462d88311efe01a2850c5d70b6142460058cf0a0a71ab41bc86950a4a414c7fa85a11201422e79f880e85d70de42928f5905d52bae2868aeb1cf5421e2bc80aea0a32cc4194503980de21aa814c63d1d79403e3348fe38b5602ba72ec50d11be10144c1859d174a39727f0cabd1f1e3da26ccc6a114cd06660cc869d1b313e9631086190b613dfe125821d2095217e52a885e96bf41345af87ba89cf16ac27084e30ac6152c2ff84e68a9b15342714f638b5605447a38135151203b41fa8b229e7b18645324f2b8a7a2192791c5411d313c0e216854b0c0604d276cc86b00da3fd2575c877066a2baa733c3551281399631e869f0ddd34b62798d2c873711f40a8899107361e3c32884cb1db10b2617e82c89cbb3dfc4e888510de12db633085eb015e2db45e24e599d562d3c1a085791d09388e5e2838d8a062a2a045c38d0115314e2418c52945716142728a2b0889388624085529c0f3b2c1fc90009c0b0d9c1094e0385ee14bc7b184d2983f0b7c60f4aff818e2bfc0614de98af21be26ecc155019102e609f80b8996332c46f44dd7827e02ca1a8cabf06020d42164c2c9055928be2378a2e9ba708745464dd189f2408a386c70d154d371e35681109b670b5406a4dab89ca10326bfc6471c45344615d893699d31e640784ce58b5611023a1c1e7084e1d0a667c3c70d15331e3dd8f3d142d32ee2608b30996f094432a48cd8c922332659c151033a08e44204cb18c8a378a640c1c3210e0712628c6411c41312e11c8164983f2a9c0644c1d8c8e19247324aa783862a9c0e24bfd8a1e1fc21a8d03301aa0b2c1b0866e848f0de41eb8351175a091a5f4c4e505661fd25f2c6ad0bcd200e40184690f6201845174bdd8c823a22044c35504160a7c10e808897ab0d5440b4bc19af62efe5088d808e6f18e439b4af38cc635fa424c64115e5157627f88488857157421547dd8c2e1f72529c40714a5022e198808a97273c0c20d495986c225625c4c3f3178109fe3538bbe83d309fc0f44adf87d22b7a313c3390c4d1eae3d5866e96a311dc20f451f8ba2147a55dc6d7157500ce0198bb6964716ac59148df88f6237a5a7c66912b52c960728bdc885b1364216492f8ae624ba025c04b207108165f282048e1b0ea43864b05850a2fa23b2c5d70ec9177e353905081c7069c07141998cce177a05ec19901791b7e31f86de95df0fa45774ac585ee20da05cc4f901710bae17583a7161129a63318a678dea18ea51dca111aed2266356898a8fbb165444c904c8f4f1f743d348998bba2992439c359128d155e30d87688973185c0ac859514c907863558a6682f70b6444c40e38c8e01ac713817b0c8e29a4071855703c21aa46dd8667011e19240008e3b1c7a38fc50888bf0a7a422c70785370971155e3238a6901c6336c15c80070c5e341a0bdca3b0aae038c3238a6902f638c44ea8fef10e638f22abca6900d6155c3f34a3b81c6001c5348647160a038c0358b250fce2d3c5628aa309ca2a4c29482b9017228ec6834b4f952614a468382f51276336a592c3530cb20ae45428cba960b191c534817b1a221b346734ac981ee0062562c001183d29de783843a94b3262c71d42ef8c8a31f20f0c9db02f7191c071817b05de29a40008c4110da0aec0f042ef8c8e29a407182ef000e36ec6838fa5188105ee3238e0f0c8e4284071817b00d609ac30e87e70f3638ea0bdc6471c1e29dc534806b14b2032c3f3860518ee05ec66d4a778c8e073c6dd4a698c8e29a427b8df094d3261c4fc86ab14bf262c4d94a5981c6001c6834a5396a22b242788e00947704f417a8a530f1928163128d0c82f73e5c159817a93eb169c0c48134920713940434801947e04e22f3c46513ea3c922abc3531e462e4a179c25f01a90bbe00080e2856f08ac144c46f1fc5078e3128c4681c7038c1ee41dd8c4a32b2071c0e30c8e2fd2071c0e3051207743338647011e07860488e3c83bb078438d8b7b136e266415d8829036606c417781dd03c62e2417941cf829607247c240e381c60f720e5c37f0bce1872071c1cf00d607843f380e30512) (ReplayFast.packedGroup 6 0xf948128e9b0a1a03c42bc84c91ee22fac62d43e59a2635944908cbe87b7011c042808707b6344c2678d651aba080485583e51ab6034c2bc870f01fa0d041b5829f0ec20acc45685db1bb10f963b6865f0d46002c367863b11762d243fb88d9156e3e0a1edc2010232133c6b28d5d215625343b68d5b00161b3c312834d9176257c3fb4047810e011c1a68ca3194e32a44db8ca108c61c221a6c0471956329c15d84af1fb106a673e8e12808f011c043808503520d341ed84fd000a26dc1f28e311c1e3a2427acbef1c750f964db865f07ca16b455184e50d8213d43878147188e1ecc62144fd800a0f6c005859f152616b45518e890972158c3fb87710eda152a1edc3db000a26dc34e84fd1c62383c2e4ca111c7513f64db869d04020f9427a8a111886079c2578147084e244c15984e5003e17cc85a44f59872227470843e5987e227471943db8fce0d4c3c987a0869b06a40438e251c4e0d347058f2f084e079c2578147003e0acc15c84e501ea031c66b434d8a220f6a0d4c085010e011c2e483e50f2a1f9c0d48e111c760d3446d84af028e240c66e41a9844e06cc15982b9000a089c100820b068206a485a43e5810a021c02389b70b921e543f3800507ca38ec72184f518850f96113820b03660f941a084fc8f2b0d4c2c38e8d0f26217a2e4ce270b92382c714822703661e4c15982b90fce335c3f884e5028e3cba2e4ce27136e0f6e8738e2a808f021404383db008e26847414047844a06cc15c871b0b92046447487951062011c547c4651c2123a658e8e0a8f2b001411281b30572011c62143db936e0f6a2e4c79f0fcd0f6e04283db18ee02141ed8c7b057612bc74143db844a413c0028794810f02140438c910b9232ac65388e9189a0e541ed8005194a328460b800b191a032c5a08c8e91d317246558ca715423284654846f0e132dbc7ec45c98cca168c6268395194a17242a18ca08b9311f465485cd0f26323a043c085010e1c246b088e9072a0f6c0028d5f1ab630b4213840b08b617342e448e984022a846ad8c5b11d2358a384c6651aca0e546af87090a86356a384c709072a199423e800b1ac217346f08d130c8a0d4c15085551acd23a6449846f000a20c461647098e120e546af47099ac235943848d5b09de051c7e74709800a1c2240ec6a31f251c2662d8201185a20742e68f7f0e11207662d8d1306a625046b14087810a021c40e88e9072a38cc1138793036634c415982b9122e173466c84a10fe214541fa48e995420e544d090e4903b021c00283950b3f29442cf4087810a021c0028aa111d220744d08a8f1a6a38ec7088b41a0fe1732547c201044e2274859820b200a34ca4d0c88f10fe31dc7078d6d1c7520766148c43122e173411384a1036620741598c1b134218341fa49a19886089c6149095011923a63c98e110196217e0058d088ff33de463c4087800a021c042470988b620c2238c00b1a15021e33287f908e2217c38485430f8634dc0a784e5010e235a42fc79510be0aec49c8c1288e31e4c621855f1c2638f40a7814703ce109c159847111591fe63fc879311d211f42e68f8b185123a6113904f0f291fe63fc8c4310be11f42e68d3490bf1e5415d84af127231da3fcc3530f4339f472147959c7a311463d85cb83ce3e122d1c2bb127111c627285f3003d023633285af0b9a402409c4085810a02346ab8df1000a02466ef8c350b46079c00f8edb0e86332a046c0851b4e02346f7809102c3001461a40918d5237c42888df5193a172c6ab800b19f612bc15984711d3639ec2bc8bf8811b02146d3808d01222be469440919bda161c26b85290d9e37dc75f800b19f502360428da7012202146d3885f1bea002c67d8b41011a250c6fb408d8a5e2a6c75f89a101b213942bc8ccb01ea031419485e108fa0582042c085011a353a3a2ca111ac5172684c8d12811b35844a18794810b02340428cc505720014056c0951865023605680850cce02345838fe689f713cc474414f988a12bc71e40ad8cce021405684fb072a0014333814f057225142cfcc3f095e38c20a7c39510be053a056c0850cce13ec04280ad0cce3d32056ccd7015a43ac1c8c119029f002c3a240ad8d52284466e4085810a438c00287a1136e36fa04ac4af1b75021604a90e30b3e002c54780ad194a313465581cb0c7a0f6c6478085194502b60a7885f015a024463d40ad87b62e9423e8d371a1612440568328829f199c20380a917c6435c87781cb0fce10043fc85870a9e43ec0928e8d0b920e440a750ef98aa31ec701805f18f92f8e33390ee951f199c0474095812a00dc0028c33112621fc6dd40958cce438c2cf90f7000a02540478a8f012232aa547c667011e002c86b885f012234dc6228d0b1c8605ac4b08be3151d435e6818e2b1c06017c7164095a1c6167c87b866701521c6c047809521ae32a204ac00b087e43ac33390fb0b0e025474650fb811a342a87bcca5000a30fc87b8e251c6608ac41881b308b6294487cc63d172543de5ab8e32a1df023471a50e38b3e43bc87150f38b5e245c09a860714c943be00290ef21e6002c67e8e0321eb250c70a50f3a1e6032c875885f18521d0c69950f3801630943a18d06a1e3002c62a50ef9c1a43b661f87431c61010e27280c9018e04f407a80430812006a875caf90fcd43a60028c24a1cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a2021c2271be500be0178047008632bc64b85611951033e28d81790fe205ec43b402f800a0c6402380cf008606a413b802f06aa082c14f82b3044e1e845fe888e805f033c0218047005e05cc13b8223063236f45ab8c6500160cf46d78463143a1114272857914c61372111c319008e033c02181a904ee071c61983e51826002c19e822318710c66023802f008606a40b987e50fce162c4a3812903f20bc60058cf684ef0bc430a81c70572002c0d981b1053a09dc18c8f01129e0d541a2834f16fe30cc67b87cf095e2b143ed42f19892338c15c82f088eb143474d8637083d0f0634f850f105d0cf60a8851115d5033e002833d008642bc19e8047005e010c06781730b0a132422384d71e9e11142a785c508ea0d541e0866b179d11d67a78585088a171426b854f088e125424981c716f62dfc66287d30faa3db4285800b19ee380c3ec84af10fe19c423a450b8b0a407c39483b90dd617ba264cc3306aa082c1138c42867b011c02181a99b863124720889d1c8d05ce7178db706aa082c1138e28819f033c19e8173148236e20b9c2b90b0a0a740d981b1088e0c6413b8493092a3c047a7894f06aa0d141a784e909da2dfc3d440cf9c5e29046db40438cc6099483a86d1043500be0028043005e06a402381730a161324067869f038e185485c850f088215e42d5800b105e088c09e8d25024a33da067c4cf19c6033c2208e530af2002c7468d0e8a17011c021802f035205cc330850b0b3f16ac2a6c69f0a9a40b2285c2b90fca0a7a264c63d0a163a1a19ec2b9067905ce002859f07b60acc264850f0192002c06381730aea1b72264ccdb0c8a2db4670433d98920bc62578e40835300140d4802f0086011c19e84c90b9642e430a90af038e002c1118cf70cae3b7431c8d2502a2193c0a88cf71256370414f834102723fd42d289011a89088e1aa820b041a089c111821f04a63eec78c8bcf1886342417882f70e861e9a32bcc3319ee3b746928b1308b64312327c2b31d960fe41f8824120011856662856119b9172e70b8c4919c61d0c72044c9a16242e41c8c4f10cc21f0a19ec63d08fa4054330885c835300140238043005e17cc0d48615099217cc19e86690016172c0a882570ece0acc59d87f11d9604341c845cb8016099483a869102fe0d041c2829f07d22fcc159835b1d9612843df815d1f450cf63348d2b02a2002c12b8cfd0ece0acc59d8ecb067a0cbc2e58e151fca281a2e5c657017513262e58cd3183617ac0ce8ab904ca41d4052817f09921d94029845b16de336a264c4c90651185615c826519160a7a2e5c6691a564274698439189ca23444c88b03158230120d4c1a9000a167c1c8835700160f6c15985cb21da13462c484d11d41172e7068edd19f906a671c8e170196002c687402f808e010c0d48615005e172c384864f0ee242e42d587951ec605443d9c135151229923cace7d06aa36f47848cc48e131c24155c47d0b5626f459188d305563d52017c005005d1dc65878d24805f011c02181a90c2a1dc42e5864f0e12011c017815100161dfc8008793848220f47a2477f87f22974765402f857642e4858802f0a4613bc73e834106aa36f4662874d11c627642bc817302711dc600285cb0016193c384839b216239f41aa8c3319ee239c66247099a4a158469a464f9c8615846df46158352011c72987a10f2639f46df41a9808e010c2e581a90c2a13f469b9075043a413a27ec66909f91856334808f06ae19a40058d0b1e223a348438e488353011c02185f30b9606a400280470be619a447b86151c6a34c45288e330e9a1c247068e3519b200bc29184f913b1185602385f30cd223dc30a82bb1f5e34ac708874d0c9e1c260a8876704ad193e01785230efe334a30ac6691a6e384c4a28cdf02a2095c3b382b316761fc42b7861484af095c82541a986ae19a40d4808f07b638d43e182b3115a1624268c4d109ad17ce334847d174a17cc22b81f71306397465d8ea68be719a423e8ba5000a17cc22b902b025e24422f9c66908fa2e940028457205617e474b45cb9c96390415d84af1f9513f60fb85ab157241d4264c04f0269033e69d8ce319ca38e2022c22b08de0112021c043008e00140678e4107ca31da067c0cf06aa1fe41f2c3551e25033e63f85cb1891010e02190c909923192021c04318ee001427e8c128087010c00280cf0b3e0f947078cdb056e38ea1f2c59f20ea087443f83e51871167e15c83da819f0f6c15d82b90b3e033c7188e3d1cca336a067c08303ce021443f8019043a29f4825834104960a8403280cf10bd167e61f8c451cca306a1edcef10365010e1ed80050b3e17cc83a821d008621fc63b404384ca05fc1a09075043a0a7c15c82b30cd2020c43f8e0f19b6010c3e145f398ca36ec3098dae8b3f30e46198669128a0f9660d8c13056e310a1edc00507b60f946328c7709fb41d410e887e87cb0f94264cdbb010a36f21f2c661011e0f9404289611c7a116c87c43e5a0ea087443f8e3a87b730cc6208669011e3114322805f188d0216115887e808f011c6ab8047010a021e6f98df1113a0582023c087008e0f6c6ae89b71ab6358c2318d61000a2dbc61643db808e0f6c6af86a9010e35746b183e51422356a1f2c047010a08040438d5d21563a243b68d630d9e14dc29e83e50b5a193c55143e58d52) (ReplayFast.packedGroup 6 0x6e00d81e7002a00bc02088350a5e037475f82a709a63ea435084e509e230ac0a7858519c6404463f414f99ae404463940dd9b6e228c6e14041801642f401780411eae0df4176897e808300bc00586e503ce006c35580dd1316053a00dc1e7002a00bc55c826509ee002c26487e7028201046818fa921d2237420085bd0e7a13943c384f10812006c65c80f51eb501060208ebf120e3eaa153c7ed217e3afa020c52f05da3bb43f3837912fd00560208ca5002a010401782a70b2e38da153c0411405005601781e700820052033c26502fe1a44690866105f20a9c06a8d3f0f8100563308db904ca002c264907502fe00146828d31043a0d0461f816b1d1a15e47588457035e124422d8067002a102a13bc3091df60ecc79b40ad8d423af2020c1e7008200bc33080ad0a8632aa056cca7000a305c46d867b15da3222020c27703ce02b401780410cc2150c2cb82e108e106a6330854280830cf42cb866105c2150c66680cd1c9234dc75f8a9b0af201040d48eb085c31a84170404189e22f5c46b800502a231140208c7a867b19842a18e47069e392a056c27703ce02b4178800b20ea001410e833c815b00bc27e83090666001474782b3015913f633084fd1b823934264855d1a7113f633084fd0b3e3afc2bc8457000a172e22d90c68b3f132483a8005043a30a443f8d3284ef079c01784f70d5609dc102800b0b3e3e6427b80dd0d56262c684459f840a3e6427b800b01ba1aac4c5859f029f053c69a459f840a3e6427b800b01ba1aac4c58e44829f14bc3f68a9b1dda273417689691e6e0acc002814e81bb37046928cf702d614bc3f684d301ba36fc27882ed12d233122cbc6a707cb0c241f2455d9d42404c2a184f1068239243858ce08a1719a46cc44fd8a5e3bb426b87ed09a60bb42c484f11c9625a467144fb80163432264c2650cc62af222cc3411ef110f63308eb108aa308423b88e087cb3a3c15883b385660d161a0834483cf00bc0f3867b0d4e0ccc13bc43d192d079e0178277141206b618483331b7238cc0028e8f187e38c415981e703590d3e350898a869317f40c9427784ee00bc35383330612001474782b105660d040568345841a06c41258d42863f198423e85eb08ae04bc3c7427784ee3864005831f000a0d2451b8db521a625ac457852f06890d263308a371b6a434c1a28ebf0c8a15e471d8457044e082c22d87210ced0d1671f8c47113a391218fc00b005e09943318abd000a41d410d821d06820c7c7d487e71d1a0cf6683887f18490c7e01782650cc6086c1b690750d2217cc1248b0d175e207c1d9431986b2162477484d684ef00bc27b8f9904ed0b864c590da84ef434c3558a590d56262c86c42578af219aa10ac265042902163b686a9010a1382126caef03261b1a111c2bd09f507e6332859708ae116425083f482f70dac07e41738a0a16a458c8f4b0ab9058615c893681b30b0c7fa40bd83b63b5205bc13d0df102464de87c0810f0a4443540858e1e176c3fb40618b4a3f4202ece23015d011e5cb872f0f1d010e31a86390ddd00be002802f1aae002c6788085008e35a40218d4f06aa32446168f9b041a082c6b3824b043a3c6414f82ed056607640ed808700ba0544703405d997e22b407b8ac90d360204030805d00aa036422d852908861c143808d5d0eea1c441fa40879a9e0d54449820a810b00bc02380431a9e3244689800b19e2355c6b4835510e63e6c76e8e8d1aba359c6af80698af22522021c02f0086357c6ab8c91185a01a4042866304ca41d410d821d06820dcc150829f05da0acc0ec82e106722cec0618c5b027a3c32042c00b19e232fc331826504360d04150829f05da22b40ec851103b6356c3dc8d60808700bc02380431aba05cc6b44069805e011c6b480431aba355c6488d1306ae162c0058e8d19e1010e0178c2d1922355c33480431abe01a480781f709fa359c22d8c5b001633c44188679140d01a601780431abe19a464880471ad2355c689800b19e20d5c7888e8d210e359a021c669005e30b46ab8047099e010c689800b00d2356c042808718b605445898257046a2ae409a8ac114c20eca043cd6112ea358a042c669128a32fa034ccf10cd232446b480690be615e42d28ebf1ace017c6b2886f068208640bf8f8f0db219fa021cc911ad2002c76e8cf0805f00bc0428091016e010c0028c35067a377c3a18df0808700bc0218ded017a32740238df91a52162c04340b7805e010c6f680851996001461a81611bbe05ec6fa8b07147a13e405b8af482f71a7c8534161805e02140028c350a222c1c2578df0812300bc05e8da718d6089400280911869010e01780bd010a011c0bd81610016198402185ab02a21e5c0d4c4a114c9010e6d38df91a52010c018417b805e02f46d38085008e37e46658661008600c47a88d290b3e37d20b0c02f008e02f46d38085193a31ac112866102f607dc22d883102c105ee6d38c6b0fca3c4a05ec02f017904a643b8feb0fe102f60028c3520ea0874048c87f1be1021e6d38d290fca04a2042c085005e021a020c083044a052c78989391f0a20c4020824d04a60d2418f846d017902160178047010a37b46f781731bf10216002802f186a011c04280911be102162f98df318d602146f84087810e369a0b9c585088e1244331826506b63f5c10d412983f2)) (q (ReplayFast.packedGroup 6 0x167e84489ce8a670acc299435f8c8e0f946f8835f1c79165e167859686bf0d54128c58510dd080e0e38203139e0ccc1af83dd073a00040e382510c8e0f946f88dbb0d6a0d544a08c768b2f2cd4157452f838a3ce4553881302710cce019833286bf276c1af852f07ba0f943238df11c7a389c7bb8585068221ba2abc8cb099114be1af864111960b3c0e2823307ae3ce474e862701aa0db415483cd055e18e410d435f93b6155c2cb83e50a5e0d7c32389dd1be20ecc6dd435f8c8200043238dbb1c4e37c41af8355153e2dda2cbcafd20d50d7e0448b9f18d60544765810f06be3d3a2becaa71d9515763248e368aaf001c1ee452f838e191c2e18c9f193232d42c283550f5913f62e0868a888f111c6244203840641aa199c177176e0ccc1458a7484a3190416781c51e723204145832d06720fa41f8824505522cec1c3420380b600bc12884fd0c8e36ec1018e268a5714ac0ba841f0a3210c2295c47b08ee10c438f452197da1c62101c6630c82232c0d181a503fe11dc10186f110f220842b980c705aa170454e868689fb094432083e513f2191c7188b95173e31da27dca61168d13b6418821d14e513ae63d8831188913262e0866314e6086c24ac23309270dcc06a4459972a2e7c6354447906231fa204c64117290f963238e4084a309443238e411e3e37c21d9c641103509461288641059e071410e8208869f188c629434588fa148219ec6a712b10b2634d82c886670b7c79d431f80120052170cf5d005d0a9e30b855684ef0df47ab857d1385019e033903684a70d9c5f3420397262c5420e41ff8eea2d520f3c6a714cd06b6312906a829f09443d840e98cc21a9431d80e9151618a423b8ef281d313fc20b8ef281bb24a472e40bd89423ada04ac6671dfd019e2ef8fa08083140c4e8402f802a274a00ec6250cbe16a44c780850d821c3a00ac01d002a324200ec02f008200541998d4f008200bc06e8015003a019c020802f0d4e3e64184800b0dca419400282b119920acc1a0836f1abe33c46b18d691282316c18f8d5d0b0a02542ef815101aa26ac12e82910fd102562c28c2d167e32fc3fa8447041a13a427684950926094c3c0872a80cf007400a802f017a03a404a80671a9d0256199809481d313246a740bd805e007410080e9008202561848fff101a025405e40e9803a00bc00a83ab1ac635a407483091ffe3d7c28883411aca1d341f687630e4d04965a78ff31d55007600e804081d3287c6b3401d802a356c017801d002a357c19980951aba1a9c3a2401d802a00bc020801d1921037618486a719920ac41998f9903fd00768488d5b06663e6418486a7000a0ac461683411ad2353c6668d13041a092c3f481db1ac2109c0a3801d0f72007c2728c5b01d232fa020c041002a359a020ca1f002b00bc00a804101ba053c0928ca882e31ab404840dd808219ea033c4f70992019c27b80dc817b3d7c3568b7d170602f437f40dd80161ab4132866301ba2de450b862d156617ec1ad40dd8f762e645af40bd8a2220e2020c02f002a002c02080bd19ee03740928d0881bb002c0208db4817b002c1998db4808300bc00a80bd0082079c06e40e981ea21da04ac3091ebe20347ff86ad01221f045be86b92089010604a80bd005e005402080e9066636f400a8f6b005d03a67b58e44812b005401780e9017a079c04a4125861205c2074c02f002a02f404a80dd9132391204ac04101ba0ccc0028c331ffe0acc04a40dd81ba0a9c21f86ad1c2a370413286630992203c092863b0fce33847d0858b0f9231f206ec2a71b860ccc726404180821c6c06e86ad012206b41998066808301040748f990666370a074c3951c9902f605e86e521b502f6017801501d2226405e417188b23d7a05ec43f017a1b940b887e70992434a0b8c43f023205c47238791128e12441a08f5f05da3bb42948a170f7617442db85fb06b636f20b8cac30b16251c6c183411ebe19bc17682b31dda06cc37586710e4904965ed882681d300bc00a86ad01d202442648db7113238a2074c02f002a02f4372896b203603a433086ad1316391c1ac8e8d0af2256a074c6e521a6019e11080670f6d02f61d583950fce09dc74482e10d5a262c61587f318f203a4176903d1ebe0acc1a081b1017a0832074c21d02d63bb40b8852904061eec032857901020494222813d01d10b8627b8fc484ef0e543228e2683cf3ffc18482b3068a3d7a0d6cdc11ffe203418482b31ebe06c41c381db078e1fa200dc09b10d5005600a802f003606b471b401b9406005600a801b205d005600a802f0036165c33d4015803600bc00a814f8666325a00ac01b195a005400d814f192e00bc26487e70b0e3afa0a7c01b002a328a00dc01b03ce0054017814f05c209dc19e834f0d4e002c18482b106823de4684434f805e079c00a801b029e0b8413b84fb067b165c7268585199a3d3c7928f490fce13942778c7d19c21fc41698e4884ef00bc00d82e10d56262c13b8e4485c3053c00d81e7002a00bc17084fb00160ccc67b42e1854e071c1708309066600147478b7b05662dfc6e18c3320f222bc7a784af0926125429584eb20c10b866e084c90fce1e6c72242a789ee3e646e0414f80360054017814f1c5a1a9c1f28e2c829f006c00a802f01bb36dc1998e2c8083010472b83331b9d01067cc84f71b99) (q (ReplayFast.packedGroup 6 0x66c23680771d4234bc51c858e8e931d2403b8e5e8e93066c23580770c8e39a4236807701a7034c2bc858f1f52034a2f2cad30bca11ac60c858501a636fa393c5790b1d179603b8dda8b1f054480e880488db0b6c793446b8c9200a423587091c2911ae39e86470e4e00a45ea8de2833700a40cd846b08da163c37589db180626222c7cf6500ee191c7288d97152911b6014819b08da301c014897100ee069c0148d7f0c8e2e7c3e2446d80522392235cdaf15a630643758c030c8e400a0cdc19b04a31c24835419b80ee09440cd846b1c1238046fe86cb18d911ae0cd825113fa29345b18c6a8337094403b8749033611ac1068e6088d738ac63d8465136201dc725419b84a21d240cd80771c7208361aa8f19039a08320cdc07709de066c5b18f4f18fd066e63984ef081e1dbc235846d1036192440884d507fa2fec2f285510ee20bd478c819b0b1d1dc658085348edf0334277840f08d611b4324881109aa0ff45fd85e50aa22ef429a474980ee1d246dc8db716c631923a4cddd1baa372c3658c6884a30944014882c84a300a4709872700523834014873d06aa0944705473d805201dc6bf4727805236ba2e4cfd51d9501de03b85c90b521104390c5a917ee021483545c980ee00a42e445d58af211122e4c6a9130239b432385c886f71dcc2ea407793b61c8403b837b155101de03b89868e4312cc03b81a70c8e27e46f882cf15522cf4405834120d61c147138a791d02329a38fc0d5033e1c660c38ff48e130b3c13f46eb88c6119463c462d877a070203bc9db00ee069c014862d1cda1c2432380290dd639b46838c7701961194699862f0ea20acc388c21d16b51bae0d384b30dd61c267e382390ea2191c382cb0b129a34ca375c4b30c8e071c63b8b631c7a1a743758e3b0df31394499462d80ee1be431684b28df300a40e3870518462edc37c89808e0b12cc33386471c7a150c71346f980062abc0fe862706fe0232375c2df14ae1b7a360c8cb20b22dc406a43758d46199c1ba876f0ba918b6323862b9a0e06fc713411d823a2072243c3cd166501de03b906b02ee27e410e8209049605ee48584bf104101de8358487096618ac4ed8a790eda197c32389811c7a034c4a6857913ba1c3c0bd81510f9a1d8402b80530c46208403b462b93b6191c30ace3d0c5a38ea259c0291cd9121e14b81a70052071c315876d0c4a1b0425985eb090e423448586150d311b063238e3b161638c4707862d9d3e31da315c6a3038e197c3b685e3153242941a083c704e60fe44e08b328c2b1a4c43044b3953242943e883c702a2047c25982728bc71db435184bf0d1a2adc25385ff134517562ea874884fb03240618aa50a3a09f408088bb0e0100a601480e3139e41ac75680288baf199442a4569800e05444fa85390002154c1014539890228c2295c23d077a067c24ec1831fe911d6320852a863b1704346420390ee043c3f840dd8c5619040e287bf1cf500a610180290c82348c83540298406143430a904d0d5a285c2fb849d0052037400380010f1220ec41740dd8052080c30a80dd093a1434356904d063a11d4003882f025e0abc1598647139e38ec63b88c91b750c760008029893a080c30a850d142e41342fb80290a723c1c18e85690876188c26590210b6d15a6101850d0c2a413450b849d005214e42fb80dd038e10c42ca864707ca11cc4ee8cb71b7514e62fb850d08322fac2f1856910ee16da014c49d040618540e3802908ea41ac36b800c80531274101850d0c2a285c82685f70af200a42ca84310832116c22289808053143450b904d0bee203c2db862300511276101850d0c2a285c82685f70d5a010c46f89290aca274429c9069093a2f122b2c8df00861baa29cc615040624a40e388df0a1a413435689d120d22f1431686c088eb175c2868f3f08ea159429f85390c6e3a6c5e185b72102106223ac5d70a1a2de427084750c6e151c4f045d796422c7c26185d68dd711f408d86508da3191c1f28df11b7630dc68345d7963e3dcc3f040298a1a1a9426f8e9b0a6e14f47b980f10832175c01446c1a0d61434338c98d001918b6217847708310376101850d0c2a41345c386ad142e1bd42fb80dd000e000441785d7073a16da06ec2030a1a18548268a170bee2e1c37a80dd101e16dc79f85d70ba619c230ac9cf0c2a41aa2b2c50d083e1074261843b0c4218647a381050aca122c43b89c88c2b080c732850d131a191c30a449d8de212722f9c5fb0d1915c65cc854a85c3152c764420384060b8221ec6870d1a131425342e193b617cc170862d0cd21e945ec81790c7a146c5a8843d087618642b888b10dba1f2c16c84a18cd21704790904a887b1e9423d8179086218f42508fb708791ae62fc88eb0aa60c9c338c419005300a4062462d85c217cc33889cf0cd218b233cc6691fc119c617085f30ce2000400183e520d6071c5b086a715060d044ee86778b12191c2398e8d1a0d19c62f982e1139e071c50d800d068641ac7f881368be717cc4c0465786e62cec08480d48be70b842f9863d0c9f3eb483545f393b60b844e785f30cc618b63238e3d011e37c230ad0931c7917ce170906b0cc6019c0f387e70c8e38ec4ab8c768bb7073c63b45c3838e073c3ab42e185c2080e0d382031365167e0ca8cac85c327e42cf86471c76191c00082e1194d) (ReplayFast.packedGroup 6 0x1c743cc85dd16be2b4402b453f9a3a1eea02cc15900aa0164242904d09761296096807e822f0ef486a80d480b31c5402c8051022e015202cc6ad198e40ec3fd879900b10c0e3c2800d13c614fc432428586de0c0c00640498c822aac16282cb0d5a183c27f88c7009203541de809720be227c3c2828513c6219436185ff00fd01263208aab05961ab430784ff07d6291c82f8049207614e44f1869909491b46182853d164d129613884a50ef61a2a024d0410d5a190430784ff17660dbc3688049009e1eac4f1807f097a106a368d04106de168409d4671860a2c9c29e8d6b09022ce2315c0d5077a415a313c3050eee2cca181c3031ebd095e01c86ad0c8e095c55582b30c4e183c2728e891c7a39045d38e3a8c4f095c356863b0cc20e5a2e4c36f05610e5e01680390c8e336c71e8e0f0c4e38ea12bc647005a069c3208b0b1c7641ac66d8e0f09f217247208627072e27744a4835904ae2572313ca33130117261ca8a1d130114be27c893287ab189469c41738a221aa40b9898e867b237c2d5852f0de63abc4248138826f313c63d86e318ed03fe237888880ef13c47a7402d805a03fc167834b20d6412409b807707ae0cb41b083d5067901de07f82cf005a3d0483581370c8e38ec1a5834100ee071c4fc894118ee11ac0cd80011d0211ca246c3f30742246207fc0290c8e383c323848d00ee172431a83e51be203fc00186d11a0e08e447e86151f3a277207fc5c9005a191c6f88e3b0c6e123463b80031a0e24cc17a84e501fe3f7a2e4c5c90ab600b22e4c0770da2000c24642518c7e09442e4461582a61dba020c10b0c4201022e4c50f05be2edc34f8b91022a031a268c5eb00b9123601486471c1e191c6f8864709a200b403b81c70b92185431a8637091a31dc50d85e71301185601680070c92198c7bb8ef506822a1468645c98c8e01dc1f2820d1b7515ae791898d0e4e2aca268c02d00ee00a40e384d10c6a191c1f2906b08e638ec6f88e0f1e3e36ec2468c771266139433844d1805a13442adc03d20d5155e262868a89a3261c03b81c70c8e0f942398f1f1b750cee35285e684a3143c16f88bf01ce031a0a2c5e101da04d2016c0290c8e05143248e0f1c620944277802d07ae01dc19d41458c8e00a471881451c1d13262378b5a891b08e473780d3042e23fc81c8cb2890f18d415981bb0ab51166167832d07ae232c0db8a8104b1084e11981c1050a084a1eac73104b10cb674e8239117a18d431b81bd0f7a085c156832d16d23aea0a2c14520d509f61ab889109a109662e48164836f0b5431381c282a708dc1b38b08828b069c323814502a638ec58580071be213bc50e862a82a7000401688cb00ee054c3318c0f0ab206dc0e181650c4e29fc1c48a9d04360f1436f41b7805a01dc15982d504b2086c50d8341053e37b46f984591bf1054e016864700ee132474e800707ca37c471d8c77173e18aa0a2c647005a01dc0d38029038e051431a8e3b161613bc4998c77047239bc0ce81530f7a034c8008384828b00b446581450d822dc40db831d038906de016827d16e2232c15982df0b8200b403b866304360d040db427d96e2155a0a2c145005906de14f8d291bea19cc6fc41458c8e01dc0e38145172a18520a9c153000606dc1ea863f0c6e09f439d43d587e2042462588fc84fb0f54398899501aa09f411b83a3161106de31a82db037615620a9c63f0c6a1dc439881b702a607d408486e915fe18a42b58035167601f20a9c63f0c6e054c1eac3d5090d054e31f8637132a03540a9827c836f1cc431f8635091a085c10d84950cae06dc08486e915fe18a42b5807d00691dc631a82d505b61dbe2e084948e930f2c599473d87b204ec099877921411cee31a848d042e086c11c8385078a2ba40b247278c3217dc7e046df921e3d8224ac21b092a085a264c2d505b613222f2caa515fd0c7633185c10eee0c744aa8686805b00a4736802d13b5066e1678f1b19a2177c18290cc805b066c01686610c8e19242a182508677191c1f28ea11a65094601c81a716161c24724419b93b612cc016819b0c8e37c4323843f000618aa0cdc647005a066c6f881bf00ee09440bb821d0c92071c0a28d0d000e25bc65642518c7e3edc5cd419b8c8e37c40168029038e06fc0cd90d1001a1984803419b805a01dc4fc81c7000e11cc78f81a91c95051616f8bb702ee18fc0a240d387e60fc416d823f123100b601680390336191c6ff802900ee00b40cd86471c360944069863f08da071c7b78e4f08c6206c22287271a790946569819b8c8e01dc4c084b307ca3ee471d41458d36320436f833b0289034e4ed80d3005a05dc10e82df0052191c0cd858504a23c9463b42518c8e31c47b88e1c8337191c03b8c870e7a11945ad40d3983200b40bb821d00ee191c6fd88f31ca900b603b8029038e066c128863701a60b3c15682af078a11ac1c383f307e208fc0ad8b4d037a1cec2b781fd0a3a00b42ec805888d70b3c31b82ad055e0f140a883e1167603944dc8b691d95034e4ed807704a2066c0d38029130212cc32380d3159a2c2a069ce69129a034c6a082db0fe22cec2b7851d0ba217642c7823f07ed0946128874913fa11ac2f2876f0e92066c2368077103634c42c785791cea38ca3b7caf70e931d242f2846b0ede2b341068df48edf38ac23584ef0e92)))) (q (q (ReplayFast.packedGroup 6 0x664c08019003f00b456786471c76383c23182908033260400c8001079a1904016801f1f4e18940448ce2803f0f343208649003e17d415e80070be117d672483990c4a392a2f8d00d0be218bc50245f19c96312445a8d0e803f001c00f4019800e00042678647005a2b3c62080191a0d14c66fa8ddf199628cc6f944b98046014225bc9cb0d52189432f854b1e0618041d8873e8867320c4468c70879b191c1ddc0491be10dee32081ac86e3189460e42fd88d22a3a148c6471c1e257471e41e193f2012432383e5041a37c20e6cbd519c505365ea8c7e814f293c7184049814e01243328807029905ee35581cc829b41ac05380490cca1aac0e3876d17e229e40f089271e86053415682fd02f600320f9c2cb1f0d012601c898106e21904024802d038e39b40f983bb18cd07ce323802d0092029c1b88291124e069c38280a7029a202a0bdc0d516d207cc0de858d02f50536162814c86e33ad405341cd86e2197c1bd414da14a0a8c40e40a7807207340a680a7009200b48358b6113b627741f288d71d410eee60e888d1f4d05360a680a68523191c0e38f6f19ce393c5198e5a829b191c707906b0c8240da09bc239175a053431a86f5108e085c1968b89026d05365d68239181e2dac0a6863904ae227c14880d506da416c1e682b0868b0de434a8f5916a507261bc8138814f27e40a781c9039a19844a281cd014e216c73640a78072029a0a7c02d159d029e0538001038e191c2398e3b029e31da185cf1d0551029e0e681c7014e0d1425b8637055e0ab41dd83c5091a035421982ad038e0034185906a896f029c0e2821d038e082c1a082a9077632021a2c0a71df23ce4145821d0c8209fc0e38345048a0aa41f383f11e3a001c4b785f485e7106c798841e814f073417986370c8241ac16282cb0c4e035421981c7001a029c1a08e8107b910ce33080ab1cf2128c12f85d3184e1a22179c2f3039901de567807707c910be42b8c74839b00e40e644298c820e620e6c981039200b432383e519b60d9471e41c98092276a00fc02d19b2341461f80198c8e192420380f7151a087410481c9039a007c00c893b01ae154425b85f10a6210a21d5cdd304150e665158f4e872f162447143658b0a238a1a2cef910263ce2181c641154e0ea41814343917216c2181cb811716107a024c04902e20e5c835864115560acc3568049005a183c36b874f060613943238cdb1a0e1fd462043038d5a02e43208aab058a1bf406a860f0a0a41542178f2b0861016624f805881730b2c7c440498172190475a80b90c82156c4ee80b90c820124179c19520d50126024802d0c8e0f944c08dbb18ee336c2c583591d09099e3938880817302e44ee4137858a035205cc02d009202e435680391cda04dc66f8c7b0bce39647154137809200b41d28acf10ae396427c89331c5102e64fc89dd026e00e402480b91c2631ec1338e4b05e638ac4c784e51266390a179c03900922f9463d426786b200047408caa817300b41338acf05e639b401c830309f200e449980b9056619bc1a08e3b1d0a19141b285790e1e3912181c0490e4231ca179ce6d09f241f402483a484cf04dc016826719c6000465b8c8884cf04dc736804904ce13e449989b284cf31fc1ac80011d02313209bc1371b5e099c01c8dbe826f04dc024898905a219bc323834118ee250471d41379cda00b41a18acf0d62012401684f9028e04dc4998e3a84cf0124632802d198a13e44998dbc80b3097c45b807e80931ab401681c704ce095c02c86410c1e231c55584ff05960b14024862b20820dbc09d85a1050b10c47df80f08093190455582c505961ab430784ff118e012414280d5077a417c148830284af1bd41bc8bad16d61a5482d8213079a035202cc02d04ce0eac12b805908662e6a02cc25704ce016436b8b9a80b3095c5cd8039038e099c006802d20921bf41de85ff0a4e16ac2ca8485013201440ab82f300b1099e01684b90c822aac16582c50dd20d1411c8ed71d2a008c14880d510820db4133905a868b12e41a2864115560b2c162862b0d5a183c12b867117350d1625c8345073112e636884b9065a08e482587cb058a170225cc6d104ae00b425c8737173512e612b86d1005a071c25c8b9a8da300e4356802d0da21c74196800304720b2c454889f0dd2331c371809d00ae14dc29e8ce88e3b095c01c802d1b5e36dc6628dbf146636f2368c6ad005a0e6419682390596227c37489d700ad0e661cc825717350e6636881c7157600b4493904907321c72368cabb209200b40e386d11ebe19bc18287308da34124368836d06c23fa2368c03920921ab40e386270da11cde82487371ebe19bc18282cb077a402c06a4737a0920e5401c873b0e6e0ef459583868e7741241ca803900461cdc1de8387059606f239bc6ad060a1d221a2c6ad0c820d1430744b9872a00e482484b90da219bc053873185961c7608b800c8da30e1c165848c89731ab41f383050da21ba481e82b1164e14dc41c83f50e6e40ac22a44338072000c00084b90a7e1ab4824907b0dfa0ef438e866f059618ac06a81b90136015421980348e3b0d8c3b280d50136014237ec6ad0de70c142e444339e0e10ca374cf8d21591b8e36f8b79198d1b7e826871d16bd149e02b805502ae025c06a451f8a3e1bf429345ff800e00e4356904d0a7e) (q (ReplayFast.packedGroup 6 0x18fc47d82dd0c5912861f5826d14d612fc34c435b8eee0882089cabf0225088618f82650cfa0d6a089c1ef11f62b5c76781d91562070a083c237153a128203ec31f20ea09944b98bf3153a2b5c3be405d92b616747558361044201f4314849b1de605bc26384c5006a041c089805d0212128a083c36101de041c251d03509f901f64ad807d178a1ab41108f0720d200d2246c7970b5607dc24d8a6502aa123a243ceab1fe6256a204c7350e661cb4204438b9b1e08ac630406b803201aa1b4c38b06d2196a22ec29700ed111e2c6905f160a3be2219c83f142a3be2217c0191ab6038c70b442b8032353c0718dc2881305fc07d8eb6879b189431f8084873316a435484e3131e158c2a586171e950e36545838d0a1203c45e288808647089c6c742bf834e0c7a127c69b2051077e0018c2e80bb1a9c0ca8a8306c2211c33185df00ba126c579414f845639c2049c9f900ef261c0d6814f00ee077c32380930d422962049c64717ea006404986490d4e3aa432486390c6e2344251859e8127160c3e0404588de024c02241df83be06b210fc4a304be1a220efc6471c621ab452f40779302053c0d6821f049e077c071820100ee25a4169870b078a0afc27280e3064501de071807686473d3c1f242bf8fe21024064424f8c8e176a10fc14f13b63dac4d941df9302191c32480e303be38f440883fd09de15447a784d5081e28745ef857f0645077e4ed81df1c563dac72141df83be2aec83541df930210bc0ef86470c921ab40718019038e087c2398e3f1a0e39041338e8110e6177c1a087e70c4e0f3210fc6ad0fe6087c7b5842f03be02a401b801900020e643f380e31c8e310c1ac858b0caa21b43948127049e0afc3ef41df9302191c3248433001e2b3c57a82c109f2257451e81df08561af2219c64711aa336c6e88c40885f1ab4615898b18f110260ad838687ab05447b185ab0f650f360c98ff4874b0544000800707810e660a883e117660e641638ed305590e6676580d505661d9c4e2429196da0a421bdc15107ee014c04d82d686e301b404c8b850269053e00c814f1ffa00ba0a7c987029e39b216bc241107a3bda0eec9b901a9053e0a781dd05ae170c2ae86b501c619240148e4d1c5a33842c2839911c618f472442d780323f6c0eec2d7035a1ad400c86a70402077216bc14f06e20dec16b80e30c7a1a9c4c583a51c510b5e35382d6874b0e64723437b8c7a00643128d5f1aba0e646b44371800206b435380291316310c7218f9119b90b5e4c58e328523198405584a31cf217ac2ce88e084d7177c35285ab0dfa0f840a887bb100a220406a81350a6e025c03c807b07ea04aa0f1c66109a1077644987f2829f07740a741e18d4a262a0a7c001029e26bc11387eb1871077628881ad005226cc1138647159e3d4471e41ad8032273a0a9c75b0d8a27920a7cd5b00330064835402d8cd23cca00cc02d003218fc7db402d829e054c01680190c7e2e540f0402d930200b40a9c0190c7e06b2016c02d03c239b41d28465003218fc323855b111238c2024c69f0bcd00b601680190c7e193a01ec1f505ad00b61e6864713f20dec148401f847229f401e81e28033053c00c81530cd2007c6078239209601240ee802d007a17040fa81bd090e37d2016c1dd003e054c00c8669181e08e40d2802d132633aa0f1c3f10f9612320eec01902a6007c3348e6f0682254c1e6403d8cd239bc11c87cb074606f40118e94805b00640a9801f0472412c135819d0bd619a47378c0f005a029442080550e4626f44ed401f8c8e38f400f84f30c8e31dc71d803d1266383a01ec647009237c483586410c4a34b41f2401f93b6191c324801902a6069c01e864718ee007c2978e3a8333173448b85af06fe18743418198817b167405e41539302191c204801902a607740f18371111a398a1b8c1a7127a2e520f1c1530c8e19c20eec15303ba13c483e84070c8e10242198c8483bb054c204842f1c69054e00c8153005a012473682390c823be44248b6b17ce0b920a9c6470812054c72d8e1f003219040ee879d13d1077663d8e43173e392a0a9c3cd057a11740a98e6d003219043ce8649038e0dc43ab84690c5e16f468683d5000e000c3a881dd208e078a0a9c3cd08ba13cc0a98f4f1c2d054e3238e3b0c820af427980191e9e31fc234862f0b7a343c69d80070006054c6578a73043a111a22ec647081201246ff82bd0c92191c25681c708ba3dba256ce1b0c8212b222ec0490c8e37fc70d8641003231d471c84690c5e360c6828d31000e000c0a98ca509da30fa204c019034e1924323803d130211742048e6d0ce328cc71d44098812006222ec0191302069c3248647007a19c434a403d9c922c2c01e442b88ba10aa34ac6471c1e215c63b4671803219042ad46018c823a745b5825305c917fe31c8637181d006600c89f882e719040b943bb97aa38e200cc3cd077600648358647005a069c7188b0b159e0af478283e50beb40fc5e945f18c82383a00cc02d159e00641e6864720d638f474585f087770f343238019005a069c1dd8b0b0e422b3c2f8cf0507c90eee1dd84351f4d0eee5fb84350c9223347828e48803f191c8358e0f0c8210d200cc9f91302006400f435f88b62222148c20d1c8100664c080190c8206b4024835f13b500665ee80190c8e0eec6538f1f1c81) (ReplayFast.packedGroup 6 0xf3a072c6a1054a15fa070c0710d2a11ac0a880291b1211f439f407182a211ac072843f06f60d1413b80e110161b441b1826f16760dbc06a810904820fdc800806f00e210465308ede84ef03940708b3b02a20f845d9827705590dee07280e116760544356903d07c22ecc13bc32f01a9039607087f1167615bc21f815101ca1ab432d850d207a1bf459281350af226aa072c43f01c2202c07287f10e3a1bcc24085530d4e18e40a882770af204d41898607177109de0a889ab0e3a1fc41fc8b3b0ade05440108287052a3b2c06f8135156a3b7a072c0e1055a1c7422d83f90fe22cec2b78151164a03940288ecb05060a3c4d584430af2124409a800111661a2a070c43f02a20b1c166827706f62ecc06a80e10e390dee35582a50da103861f5827701c202fc21f815106f618843148619020a15cc2088193138a2f841478485083a01ec31a8688882318643108f53213d0dee07080bf02a2437c09a837b00020604319437b858e038405f843f21be054409a837b01be054409a88050c66299424b8a0a86f7120c240892f01e21074303860911dd0a2e2e9848484ef038405f82cd058e0544356904d176615e406a8ea30e39038616682c702a209dc3568bb301aa1c7443b85090a1a139434a80e1056610fc2358485013e014410e81b31a8e28746a5427790ee0b34163843f08d605441a287490d8a000400182770da20a941b7837b01aa1cdc04d841100a20a2c01a4749868a0b3423585d90e760fda362c877087e1b1439b82cd058e0544289853901e227d40c486d1026a0dbc2fc80d5012e2714141807e8e6f0b4c16682c702a21bcc28e8bb30c52035439ac4850e391b1621f834510ee0b4c166846b02a21b1428e87350e6e1cfe02b873b8e3a090239bc87702a2105c24080f1030a3fd409a82a3169603ca39ac69500191cce7a78d788d8b10fc43b81510c52144c3b440e1887e054401486c50de60f845d98705058e0b4c06a871d01c221dc2ec851d0e6318a4242472d8c421864393c5b114c90386362843f01c21c12391c15101be04d2070c0bf00521bcc1f0815117660b1c06a871d01c23d5c39386170c42174c391472782a200a43798bb3090a186c31485b10e4704d406f87218e42064a070c0bf02a20a8c4028ff50ba617f40708485118218a4390c0010c651c760a8871c8e0b054401486f317660f841568b3b065e0354382871d80a60a341fb470582a200a41a286f30dfa04d440587f10ba2282c2d846fd855a2cec19787f10ade0abc23580e11d86000424b837b14160f3a379c1510d561a8436882a506de1fc459d856f0a3a185c31185d10bb212c43eb80528da305444028ff50bfa16c431085d10ba621dc02980df004218ca1a2c151125a0de40e48ff50bfa16c42e885d310ee1fc41fb8335059a08d41a280d50c722b7c55e46c580520a5c03b865b1b5e3dac32d829700ee36f232dc6ad02a22ecc32d90528d2b11ac18f426b8a0605442d583d51ec61eec1358f02874b1fc443b8335074a04a4773839f1db1034e2c7831101a5187e2a18d9086fb008443542b7856e363a10cc663174608641b385c0862f0394154431182b60fc41f383bd05b612e40de42f78ece2102080c12902a21fc443b83e7073e1d4c0808348853324146c740db82a22b84188832f06562cea066cd8b019a364c4cd80db1afa0df43558f5717663d6418b40db85ee187c07a80da81af363c4828d4881670d0409c813b027a05a4059829901ad1a0e3208d8516de363233ec3951ae631846ca81711a320d64338c9411b1d196e1f0852506f20b1c8218ed88cab11dc76145e38b5a0212123c5871e49084e3208379048e084c1a24137826e0cb6167832c8bb70b7c5ad45c3857a24aa2d4c74d1401167e278840c8b1b1a9c379446b82a20b3c23581c31676071419c83bd06de2b84154434982720d24099458385aa030a04ac143033a02522b3c29f1bbd024e14b809287db0fb4832867a87db159c00a867b03a30b2c16886a707da0744158457f82a21fc459d856f0a3a185c31185990962037c532455189e62a6a1eec2270f3e01da022c22b00890d4635683dd192600541a8857f207a3d7c664867b0aa20fb41e58bfe8aff0f746498567861219ea1a8c0150ace0d440a445678aba324c14b80771fd9157601c80148177006464980050aba144411682510d3e18fc08884370cf602ec6508caf191232746538c8d191e305c21380f706ae230c33182068abb00640058c928a5f1ab43e0420d841a01da0e8c1d107962ffc3f442ab8a2224a4155833c84af19042ff8b6b1d3a1bbc12b82e4845b14bc6508ca9072a08b4651452f8a5e2f7400a45519ffe1fa401c81d107d90e6631f8398810b197c0428ef48a5f324c27ec01901c600ba276c353202d13467448e2e897f10ac6b944ad9b16300c6c84477866a0ce40e144478c52186c37881a081f7069411b86411d7a10244db81a10f9a11dc5dc8973068e111c07d407d870a018403e44a3a0662eb455f8d9e870b0c7c13290750d2208840bf8bf3153a2afc1c244a1943617ac0ce847d014a41421c9cbff157e2ab41678adb04b1047600a84a105ba178c12e811d00160e4a08ec01503de04721c9c6a309420b743b684a307e20bfc85283930dfe0e041db85670ec21c3c2d68f8289471db4351881d077a06f420a8a7085bb))) (q (ReplayFast.packedGroup 6 0xcac30a82e281cf02fc073904b047200540068ff50cd219fc073904b046a02fc11c802f043a3f2432b416f946a225401a40e79fea0dcc1a086690cfe169405f806102a2083c43583f7050e116c23e83f50daa03544d3810b0cae0acc19b84210acd02fe52a8669013a05440008007162602fc56080e71fea05bc037820f00a105be4f3904a81cf01e44f5817e817f02fc09a409d80c2054404e83950b560f547b18805026a00041e490c1017f01ec75b409d80c2054407385090a06143c04e8001000e0dc402880bf031205bc40283a10322163c0b683cd16cd06460a880e70a12140c04e837100a602fc0c480f1098a01e403d8f8082df054407385090a0602741b88053017e062407884c5030e01e40288009000e000428785ad09b613644f58f7700c2036c0a8816d077a0b5459d84770aea18d4831868682db1dfc3c940bf82a2039c2848503013a0dc40298051000e00040308ff50f1a04d455a807f041e0f1c860409d81ce140c284806102a221f40c8826b017e014c010809d167603c41d385a11102201409a858f0626084430380e1841e1a3205fc26b01c20644001887d01ce14242868a35061602fc45984850976155a05fc50f0a0601840a88ff5026a0e842d0816f04ee08d432b80bf02d90c2e030830b1fea0e841e3820f07050c2e50586d884d7039c284850d03930fdc12b848481c30644073850902a203841fb825709722b8a070c1c903220c44001887d01ce143c281850900c2054411c80d300e21684078809d00a62e740b784c504d63fd436c80e102da2cea135c3cb199d06460e4887d01ce140c284850d00c2054400682a701e2095c0c880191b1208f411c823f01a615e40c18ff507060f1c1e5826a8307037c0c18db316750646073850d02a2072415385030a1203c412b887d001a0b4c59d87530a1e018452e82410a1a190c0c8855b1b090646287850d0c86140c28480f104ae018443e800d05a62cec773815106560c2c076875314ba0904272840f08b6014c4c88eb90872136c40283ef03223b7c271430b910a04d2169c0610206037c7fa83a104ee0b3611a849284ef0e8477183828393002c002801510fa039c28785030a1214340308151054e03c412b82390391095e43584c707ed072611f807107d22b8413687c71d95039e0308257074a04040a88877117e039c1e084410d3e41a43f883350bee152c0e4837d046a094c18e80d484af07243f8815104723a540bb82db0bfe0fdc12b89f10f5d07263f88877066a05440e4886b07ee125c26381350b4216540788851090907263f88877066a01840a881c904ee0e9400383bd105e18cc0c38adf0c7218a47fa882107961a1a13bc7f110ee0cd40a88277002a06d41de8ae1054b2b7c0ec427783922a8c03087f1074e163c2ca85a10af221dc19a8151001a037c07381051fea22fc0788383109e0f2c09480191b1209ae4d5843909821a2a0e4caa300c21fc41d3858f0b2a168443b81510002000c010810b00a603c434984c500e22b7c0708ff507961a2a070c8970d1501c61c1834880c30a5c34a807100c2196c07080e59b1201dc60c40e180c216ac135904c80c30544030837903920d147fa85fd1ed205fc11a823b00f21b641e9875501a9018634a806101c20f9c1f882cd16ea0d8c47880df06150186038869508d60a5c0308d8900ee35446e48db11b8a038c38284831b9d018607286a100c20b4a072c0e50fe22cec14a857f0ade185c311847f000226441fd40e5840a054416382cd01ca0a94036818700a2014c06a828f0156113410f40e5852e039403b8277100a3fd42fe890105621a9c5cd4277859a0b1c14b80e500ee0dbc06a871d08b626645698c031b5d039610283cf0d2a11ac0a882771fea2dd409a834106de1694208802f01ca0b4c2bf8d9105660b1c06a871d08b60dec36282270f5a35e2169c15105a61fc42b9851507ea014a208c151026a16641028001000e0a9459d8ecb052a0cbc4b442a59fea0dbc0a8813516ea0b1c06a871d138a025c560884f00fd0a563f88517167509de0a882950fe22cec2b782770afe1474036847f00a509de0a886a10e1615cc098827700a10a561028151058e0b3416986f310ee1bf443583f700da11fc28e861912020a5406a836f0b922b7c4028ac108210a5637e886b00da1bcc43b82d307ee11fc28e8619120215b40a889a708d600bc34a82b3040a0fac143829503661c8c40282a520c61c0c19190d28e4704c45608edf05611bf634a82b308d608740d989d28de70b4c23582cd058e081424b824104ee1c74141828f158211343218edf0c75125e06f815110d60df403688411d860fac4a843cf8d2a11ac0a88579100a270c09a836306de03841e7886b07ee116c24b847f00da00bc0728573058e0b4c15180d50136024c379887701be3cf476146f39b2215e4402834102a2147430c89a70ada418c38190d31ef21b166c38c031b3915ce3f88b3b055a15bc5924497879e21ac1fb84c70af220141b180e106de054409a84850c2e18842ec88770e461c821e7c579100a0d8c0708151026a270c0388695052e0f3c6c486f300ee1bf46e48dcf1b623714241c2b305a623d46e543cf8af2024c13bc0ab100a0d8c10e80e10682054409a89c30d2a039413b82b305a636441bdc20b1aea35e46bb88f51ae109de59d82ad00c2) (q (ReplayFast.packedGroup 6 0x194000809d0ba63b8405185b108da2ddc38f407580a20194011800102a2014c2e98075090901460118001013a054431186290a7202640298007097618cc028851d16763b345db40658046054403c85a500ca11e4518406580f2166403280f105b6183203cc0230012006c0308151026a034c039c07b122d0196011859901e239e4011860d0b5e027416a8ac1089a014404b806f00da035442c8ff480a30544028802305aa0ef40c38adf00fd008e00d809d00c20544032802300e60144029823f0b1e174c040848500f2169444583f5052a042c0da816f10ed02062e9861b08f216c203cc15100e6014c00d80610046014411f858f0ba608f403284850b4a0fd44d38079020a060c59d8ff5082a03ca03cc15100e6014400d8061004608fc006807107d22b8476581b5054901ce03c80730046018400d808101a6174c26380650909020603984c70046006c0308151000a02941f583f3001601c203cc073003601840118a3502ee019404e857f05b6163c2268ac100f2000c36a863080f30544039801b00c2008c51a817700ca02742bf82db0b1e1134560807107d62b7c60640738046006c04e806107ee1c7411f858f00e60294311861b0bd616c2039c01b00c2008c1fb823f0b1e019404e815100060014445802100e2036c43b8b3b04d614742b6842d03763e94039870307960362039c6af1236113c31d402382a2008c03c8052804701cc00181510046185c2e98a648047008c11e807302a2222c032809d052a0b541de819f15be20147fa8fd3173a22cc2ab848480f3008c11e80730006018400280db02a2222c00c8cf300ca027401088770b0609ac28e856d033e269c7fa88b30e060332011c0730006054443583f704ae0df447e8023013621dc0e0819f04d63f4c770407380ca054403980790c4218a43c7808114ca16bc242408182a201e4314878f0c42006403081050102423c59d8b4d0a560acc4358f9f0382002c77087611fa616bc1a0870f053e292a03cc07302a201e4040852b07ee095c07885d90ba621dc24b81348103040c16a8b3a80f3019404e81510c6629942e8851d05be2edc59d83391d9501ce03281510b4e04d43038917054d01960a8864108da0194039834f00ea18642d38805026a0ddc0c2865516760b541de80d5010e18b203ac15100ea154c0788877020a080a03ac48100a6132c0ba40738c8211b45b8862b06ee20142cd85a708621074710841a80cb1904236801b00c2163c032839b0b4a11d2032c01b00c21904236858f013a1b441a183830c3617e42fd83eb078e079200dc09d02a202fc00d807300ea14640328ff5026a0dfc1b985b10c36042400d806502a204d42bc8029017e0c7c6c48ea302a2019409a80bf003601d428c809d1fea0dfc2d885fb0bf2186c03980570f1e000c03c4065803601d4039815102d20384005818508e6154c24080530102039c30e824b00c9039e030801b00ea146c04e80e101be2cec0c28553143208e4773833701d603b4240815100a601cc11a8909083618dc31a84cd017e039c3689063041e1a1a070c073003602fc04e815103961b441b9889b0c360384084ce950c823b5c3608f9e81c301cc05f809d0036072c368889b0c0e180c1b382c300ea146c030831f01b601e407082e3092e2cea070c07500360fdc20b80730a36027405f86d106ce01840a883f91082195c19b87030d5e3ae203cc073013a02fc0e586d10422038203ac01b00c221dc3f8833500ea037c4978497019e08c411d812880eb21dc3f883351fea0d9c1b98fe880e7006c05f809d02a20004003807300f204d403a8fa50a3218ca03cc0bf013a006c03986d106ce001c06781510a7201840c4806d0aa63a54094407580ea027403980bf0da2054409a85b10bf217ec1c782110d1901d605f809d00e61b44107903880e718741bf80791fe9006e05f809d02a204c408488771676006c0e5861d02860dfc1c488051fea0b642cd80730a3a1cc4029401b821221dc0a8801b04a6072431085d90ba20fdc03a8134839302fc0e480bf021221dc12982d306e60d9c59d809d02a208d406a82d90a3a18a47d28485026a09de036805284a7006c0848877026202fc04e815110ce0a9c393401b82122cec43b8131017e02740a8800104a61b441b9826b0e5a147416c80d5046a006a135c6170ba22992084c0bf013a09ac000837d02121d0412982cd0da109ae09880bf013a054413581cb054e29942d88fa510ce18ca135c26b047608d405f809d15960c2c086827686172b2c098826b017e02740a8863305a608441078075026a17442d885f90be501d605f813102a218cc169820f046a06241858f81160601d4029430b9042298451842d3813a20147fa85d1218509de7d280d506e62012135c131017e05441fb8257090a064631085d90c6504c609880e7000602fc04e815110ee2cec0c882350476035416c800710ce1e2c28e419190ee02fc1fb82570bb21212098c0e7020604c41b38fe88263037c7fa40e786e6127205fc09d02a219a405f80e7100a04d41948eb71eea0f241b3847d08fe181c078905d0326423c14a82b3033a21040c1821d036600ba073c0bf14aa19a42d280e7026229f410d8e6f043a1b6401782d31f922cea073c5a50b3202fc334809d00c2054433f80e700062c4c1cd83f5211e269c082829501e6) (ReplayFast.packedGroup 6 0x11142bc85bd136234646ca875106fe0d7409c83af0762325412140e796b216147a788a3115e26c427285c50a9e116c22f841f0c7a36443a687ad0e4a0ee42f740d38d5a00040698d8f1316286c6b940d39b12034c6c8851101c3361406fcf6b1b1d034e358806501a635ca06dc82f123a015a069c6ad019b262c6c740659b2204dc6a480cd19261ab40d380d301be0acc03280db19e6000c0ce884505620db406a82c70dd20bda06dc8a91926034c6ca86ad034e037c68c858b01b5037e00d82ea81b7324c68c8e8d068221147af40d39152365435682af0a4a0d0468c858b01a603667468cf281a71ab41578361055a0f1417d8fe8819b22a4356843f000230bc06682b305821494661908b019f36143a18d8c819b000461784af1b1901be6c8806f1a9235f4331808e80df17fc11c80cd019e36143208ef91f8e2dac3778d9505ca01bc1d483e2819f363c2ff8a10819b363c2ff801b0c0228446c240bf8d4a183c6918cc30a22364427280cd185e02fc67985111b22408c3fa8d4905660af45558d7c817f330c36b8d7d057a02fa066c001019a324a05fcf230b5a365436b8d7d0d4a0a7c1aa80be819b2c5c27f85050d4a10c420d8a871b1e0a146308d89100602fe75c8d72816b1a9430740a3801600243ff83490326185c0b3409d83da070204dc31f1a91021e71f8d071442336a040c341153e2122016c201003600b46ca82050b5e19946be85431b2218fc0bb8bb70d3a205c1318280805b006c6308d8f045200b203dcd7d0e1239aa016c02d05660b7c47a8d90805b006c2648c608047008c0168cc307ae35f403a821d18c211bc26785db095900b601180ff18c1008e01181a91b21008e0118cc306be00b46b980391afa18fc2e6807997aa365203aca7d0682363c03a863f1b2213bc14f82bd198602fc4998c6080eb19a40d54073986a0eac67d406f9b063462032c3a7073e2c22030ccc3057235f2028c0f7016901363538626804301dc6be401b80c2006c026886b04ae01cc0108051167602041be8ff51e2e029403783e900c901be028804d16760df443581510102095c030801b00e63fd478b80a5000e4302028c02100e6013412b83f710d6006c03080750ba603c42fe8ff5165a3c541f5805106fa0194052405180c201cc026802107ee01d412b85d301e2006c2fe8ff500462cb41cf82e310ee169428d8484804301cc02683f70046027403086210c32183403a8fa508fa01bc0108ff500f221dc28a8a5d00a24174800407980423fd402680790c1900860378073009a1834435802300360184596839f1e2a0b8c1f585152002008443b406f8c1a01bc03ac07300360184402839f0b1d01be306809d00c2013403983f710d6006c5608fa5089a3b6403788591e2901ce026825707ee01cc2e985af090a01d403985a7009a095c0118061000e154c76c80cf06d604a203ac04d04ae0fdc03985d30b4e03c4011806100ea154c43b8101020a033a03ac04d07ee01cc2d78257051501ce0a88135010220141bb804d00e601d403d8023063e006c02683f70102095c03085530a3618243038a5d04e629843454081809a095c1fb886b0fe22cec30685d906fa03c40c48185014a0fe4761407582a204d4026807300ea01ee43b8079866a125a03ac80506ee0dac0a88135009a095c1fb802300c2176403a82e30a2a03c42428607122d01d602683f70bb202741fc82d92002147430c905c80e7054409a804d00da21aa026c02300363b94026406580023d82028c3e907ce008c04e806105c60a52026c01b00c20544028806506920e841c190f300e6013422d805100460c7c030815100ca0d241d0801b070613f408f8d89088a15e409a8a650c0e09bc147807880e70144011815100ca0d241d0801b0e750196028800300ca01cc3a9807a80e7008c00d807300460c7c04080650036014408f806102a20b8c06a908f0e3a0a3c0c283f50006054403a80f110ce037c43b40758c4612ec03c801b013a018403a408180ca01ee06f8b3a80eb16c42c740659fea0e8400d802300ca01ce1fc824080cb0144011831f00c23fd41d0801b070613f40a881350b5e36242bc80d5051a26aa028c00700a20e9c0008023003601840a880651fea43044fa80730a72033c2a9812880e705440328135003600040308ff52182166c2d7809d00a201d40008629013218cc029851d09760b64015807e80cb00040a88065032209da032c189013a01440a8806500e61c8407885390132147402982d90976131401580798cbe1a22039c06500e60004028862900eb008c00d806102a205b441e80cf0e6901960c4809d0046018402883a7003605442c785b100da014c226883d051e087a028c0010046006c0a880071d960fe41f882408047006c04e806102a2008c0008051100a04d40c38181218215a4032823d077a184416a8b3b0c1a3b3425a851d00da1764029406580a220140a88023026a061c00d800100c20604860836b0ad202741fb89c502ee064406a82d5052901460328023003215e402883f708b600242228d8880a301442fe8ff50682169c30c80650046000400c801b013a054410e8009000e362431984e504161ccc6ba4051804600040a880510c421744003863280a301e41fb802300ea025c0288065013a16c4078860d05aa067c38c83bc80f3008c03a809700a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3462024c0410d5a007c6c480231b1e11a40248cc30baa3a6a024cd8f1a92008c28889311b21010607680231afa007c6c48d8f08d2111473585790cc63bd474d8641198605846a440258a8226344bb856a8047007c6c48d850046318401280491b21008e6c78075004500960128cc31b0a13e402040758d5a361400f805d9b12010e5088d8e804f3c942c580ea804b009c2bc8d85004a318402084e512f639aa020c01f20fa3622013cd85004a318400f811a804b00940118d8e804b007c6c4808b00c9008e00f8d891b0a4064037401f803e00940118669198601040138579169e15346be89531b21010600f802500460e546ca866906823aac53e8d7d06ae34642d581f7064204e2013c025003e008c6618669004e36442a685ab1cd634645b68e8518c1009e01280231b1e0e543d68d94803f008c02085ab004a009c50d847300fa010c1ca801f18c236146a48d8f12c630ba020c02300fa00941ca8669169e15340578d9100821d5c00f8d491b1e34446be40418cd2115c011807d00863dd42478ec9017a18840a280ac804f009403e8023000201d433480410006010c1ca8d95017a017477980ad09363dd42628579012a3bd434280270d121d8c0178bc90b821f2c07c8a7d043a1efc06484e50a1e36440d982bb18ba36044998d7a81f30d0439540ad871a0b84078407580060004021866900ea1232020c0030002010c30c848d008101f603e8095804a39aa03ec1e30047008c0128d8a80eb185c30d85a504f500d631084e109c6140c3fd402380460096012819900f90096082831e8047008c27b8d9500ea0de41a08035004a101c3348e6b1d220e742398d8f0c860b247d08d191b1a31842c48e8d12ea077c679407580ea008a012c0231b0a00d42678025012a02b41bc8d18815b13dc3348a8314fa05fc31b8283015a092400d8150815b0f9c1f883a7075a030c15483171e39025627b8d950b12009401a866900ea0d041b0809509ee36543348e6b0bbe17042dc86ba812b3a44735407595061a9c735403d8c7a02b2012c03503f219a40128c61198639ac0f38d190e72093c6c8402589ee133c334865108fa0ca41ce80f90c7a1bd42508b3107be009420c4035804619a47358e9103ce009a011cd7d00ea025414b84cf0046069410e8669034211ec3208c0f088e31841ce810701f611cc51a8ebd08ee20c4617803d03ea1abc01a81ff0861008e03a80951b0a36346c780231a32032c67980030816109c6174075812a19a422d81a31b0a06bc03a8c0e835f31842378d8e80eb01d404ac1f903ca02546c2866903b902560fc80950cd2006c0fe83db03b60ad410e81af073a11cc6308d8f124611bc4b181e90ce907f60fc8d8503cb19a40f241f9873a00ba04ac669012a079604781e51b2102566c2839d08e619a420381fd1a32032c6798003185e0f6c3e182b309ca025463086131b190256063827d1b2a07e4086809483fb19a40ee8f4d198101d63208239004e01d46c241e58cd2069c18f805f1cd5076e1c781a71b1e076c0eec9451985076e017801b18c20e2c144411b9e4a3622021c8df080a010c28689290b3a274442886f1023611520cdcaf10335072e4de82aa8217042c24a41c99ff601da0e0c66306b501f6330807c836f191c679417b87ce05ea0d5c6630edd01361f4804c833f0f9c1ba419d854201da0c8ca9700ed062678f8076830f198c1104185a0de0c7a0c1ca91063d060600c8d8882df1c2c4b482e7063d05b6004801520ca0c240e8416980b600ba0b3c6a11b210546743847d0c161fba0a7cb2f0dba201c3af4143a06230ca019c0331ecd04de1498686826300bc1ce8d4e82530fe41f8824516ed047e819866706d1042e11b8e048213338c723814f18fd041608280270cd218ec204822081eb252c4348886804f190401380f50212383c32290f48213009c082c669070903d6013866901ea0e541c240f581ea38c407a86690c7e040e2a18e3c81eb03d40818027094618fc6fa80270c7e34dc06584708207009c00284a3034e04064dd8dee81eb009c00284a3034e19147d789bb0cd237dc4a1807c804f18fc00c8d9101ea04040138d191b1e362c2778147185e000c67980cb126635f409b8c60804f040407a80190c7e36446cd8d1f0ce6009c6d1410180323634080839501ea006431f8d910cd2346400f8cc309f21ed41ce8d93192602bc0a38579185e000c67984871d1a0d5c6be4101872a00646ca40f58c8200646c24027803218fc6c88915072a190468c8d7d1b0a36346c580cb09de33cc0018147185d007e6c78d191b2a007c0798c61043a08cc11b81011afa14cc013864109923612013c1c303b6007c6ca80f3046e31840b281b7004e03d46178259000e29bc6494101859e0594080882b08b1040642381dc81e71c6c68c8d8f00f6362400f86692096096c0798a730ab2170416789b902c903ce53e83f10f960e8c0de81fd004e030a00fc669003e08e4196855880f701ec6c8810106820d5c079410180f636440bb821d05be04041058d731d3a31842348d8280f7162c3d6810106ae01ea080c6411b0a118c6c140f38e1635f2075cd951b1e10fc0758d730452119422184910cea1a3c32f82790d1103ae6c4846501d603cc6c589b11b2a1a8c73540f381d603b63528e6a81d7362423280371b1e03ac5088d8a81d7) (ReplayFast.packedGroup 6 0x4440708cd6828b1a7c056805d0c7e008c0a28e890aba1f9405d816502a2370c4a38d2482a318fc002825102ca008c3f2820702a2205c69441518d3e04440b0815082cb1a7c2888cfd142234220b0c69f0a2205ac45080f7187228446214151997221cc671414580ba00646498d1919e6008c00c8d7310e6041e40a8d9481c303dc450405d820e00543f3802300ba35cc25f8cf71f3a024c6d3405d820e005401187e70a220174010807701c20392099c02301f300846d3405d802a008c02e8d73097e3e7467b405d802a1a7c28880f900ba3ec46c2405d802a00bc02e82f507ba342207cc353002a00bc34f8511026601740118f1901f104ce0ce8d84820f00243f3810702661a7c3a28d5c8163008c05841338d3e008c099813521ba008c60c4135804628ec6c441338d3e01741ee81911a11041e08387e70a22008c0998d551a8e353454b8cee8267144408387e7026604d46bd879f044e361a09ac51107ba06446804133804636ba092c0931ae1047e14b80771b09046e6a3845d1a99042e361818e820f0a5c2888023063e039408380d39a92034c6c28be518c1041e0118092817b0d4464d408f86a23272011c023003e071c239838f043a191c00c8d610fd63fba011c01f0c8e00640b4808f017a0a5c2ad811b003200a42888b07004606c205ec01f0c8e192471f808f087e007c00c86470d4a041c08588d50ab629a43f380bd023713d470740bd803e016c27e83e5087e00640b48647005202f47d0894706823d62085c987003d041e00f805b01de261a047c05b003e041c047898720d603bc46a408f803e016c27e83e5003e00640b481050cd2041c323906b11aa403c2a08d3306ae023c7808e3d117e336a083c01f1302041c00f8125130e007c02d84fd1fed041e082801f0ab6007c32389bd1a6504164c0801e81f3038c65780e30856072468740bd9c76389c63b8e7319b5008e7ca8986803f008c00f8a0e81170c04158401f803e022c011800b017a083c08980f8817b041400f80bd0046022c81981c516ee0e7c06a836d05c90416011808b11f603e604580230cc641d454e818681e7220429e8f2c81cf186c3149070803f039c045863f0c8202f400f80f30a6237b2079c023000a03e4079800b011618fc00486410c6a02f400f867b12d6060c13290750dd6086c10e840b09d625741a0874b140e302a07cc0e701e6008c005808b0c8202f40d380f90c7e19045e88cd518a2387c2e18cfe81f3259449a40e7908e039a079c023011640cc348826503822b5c06a40e78c6e008c0459033157e07cc06a40bd8046060c01180090046022c05e80e7003e03cc07c863f02ee23ec5db83ff023e09841b9810b0c72002c36d8b910e2e07546a2873c81f3008c04580f301f2232c76781aa81f7122c2a9822e81f3039c05e80f301f6022c011863501f208dc13281ab030e2be41f4877d16ca186c41040fb8116041432080fa820b008c0459033003e232c1ff8ecf16e609840058373033e042c39e86391a8903ee011808b206618d431b800b01f208dc5b98ae90bca031a07cc08b004606f40f78a2281e7008c0058023011602f407983f103de059419787b681e7008c0028023011602f47658259074608dc4658635042902f6011808b20660b5416d80d504c2039c00580050cc6070407980bd0c7503ce04582cf05be0b54011811f0d5d039e011800b01ce022c1ff86350c6e190431f8023011640cc348818704ca035410d8ad703d6138c01a857081cf008c045800500160f9c1f480e703560962076c26701e2140c8348537119e15da073c02320ea022c0da86630046098410d83c503b102f631a810b042e06ec12c40ad941a1bdc27140958c821bba045c31f004501f63128d9480cb330400d8c5e808326dc6ca40238046007c6c48d8b0082022c661807d1b0a18f46c780951b2a019468c866300be36646c98d7d017a35245ca80ac817b22bc3768836815b2e7c6304065803e36240118d8b012a36546c7807d00ca361204ac07d1b0a26dc020407d8116330c0118d8b003e01f46c4408b803e36240458d8500ea007c6c480951a32008c2de8d8a812b02540458d850036318400f8d8908ca02b46a4838b16b502b604a808b1b0a007c6c4801b18c21194020871102ed025602082b305b20b7c6a487670431022e020801f02f21e9428d84c30116006c7b9848b0bc204d406280c905b224ba045c0231b1601043d2845b003e02546c44041803e36240208c61011611a46c7408b803e36240118d8b011602562de8d188117008c6c58d910082318404a84f319861394056875106fe18740458133018a03241e98be0815b007c6c48023015a362a04ac01f1b12008c6c58095015b26c46ca40958046362c00f8d890b7a34640208c610ea20dfc0458a390271022e10e8a3e808336440118d8b003e36240208d8500de346400d8cc300fb222403ac4631b1d01be4a68d888083008c6c58d91003e36246c780411afa13dc6ca858511c6330c00d8d1900cb16145ae8b5909ae16f446e840101ce17b42a7845f08ce1ed429a40419b220104331808f1a9101060118d8b003e362432082391f8e36547a784f31986006c0794023803e3624011851100823184032806e809335243208d231cd5010601b802300821ab402486410b2e2aac3078cc305660b2c27282131cfe)) (q (ReplayFast.packedGroup 6 0xd4c0b5881b0f3e24840918637043a335c09e80da8157009c00280aa8193001401340ab808600fc0138107052e008c0558c651b7e30cc0048c9701ba032400d810f198903260118dc31a4a1f944a340ab804e010c2038143007e041c00480c901ba058400d81790c6e2f5440b818719c60af40554179942205e47218f0519b905860a18107052e008c3f288170c6e28447238d3510e632a206ec29700461aa432f8a11023a436a064c0c90c6e1aa40a640c9942231e201fc03f1d12050c06e803f0c8203240b08e0a8193032406e86411c2200fc0138009045a1adc4d241518be2358206ec0b101ba358471d80c9007e009c0b080091c4e200c11640dd807e1aa4013814302c203742f38f2e82870c7c01340dd828e2dbc5dd84e508de263c71440c9804e008c0648daf1b7a36ec2378b6f2191032605880231a9e2f7401fc0b1004e041c011803f1a9e032406e85110c8236fc0a88cc5057a24ac6e086a50c1e00140a141518162008c01f8d4f020e009c06480dd0c82348c767850d1b8208c40028ec5018e0acc49540dd804636dc6d785e70d4a434a064c023007e00dc06e8daf004e0324002815109ce18e42e581f682a316ac21f8fe312f61be47de40c9804600fc06e8daf020e0a5c69287e5053e281c1598dc10d4a36f449984e509c215e40938e85027a032466240dd804600fc0588d4f004e0a5c28881cb1b7e1f9400280dd12a6331201fc0b1052e008c0a8803f1ad205fc0c88e170396067e3f288168323054401f8e47045211bc3cf820b1a760d042d5880082ff00fc0a88297004626f472387e5128100fe0a88027020e0d5418f8009000a05fc32089bd0322399c1058e111c7634d46548b6f02d600fc091417f804e2f5418f415182fe0544013831f033e18dc5ea419f833e06842f38e0e8343009c0cf831f0342399c70841a1804e0d545dd829f1cce082c1598c43043a07c20cfc0270333022418f41919cce310a0a8c0b1004e041c6b48ac31c9a1a940a885110c82001404a860f1c96312467184e52151054601b800502a105fe7178355128238a2058c2bf004d02ae0118c491156277c6714027816205fc0838027016202ac0c881c90332073c62b8b1b189906660e481910c8e066400d862f0572336a0ccc06b1ef6323c43682bb052234da055c0190046353c01780ab0b56064468940b1804635cc01383951b2a0d540588d490646082a058c0231ae6009c05883951b2a0d545ea863f1cd636440f189531985060e3038e76823726f440b40b1804e31840118d7302360d543384027820e060c0588d89033235240cf8c61004e30bc00084731006363a013c0271a3231840d08d9506aa02245038d850676364a0d0cc6100462a8c2d68d8f128211a41a086830e1a04e2013cc610766009c6c2419f816206646a481831b12041c6c7819f1a320d4c5038d930d4a28441d98d84833f02c40cc8d490306006c661819f1b2a0d545ea89530af5067e0588d89033235246c786a915262a8c2d68a110ac636142888641096d067632080bf1cd506660c180b1020e06646ca80431b22267473e855f1b260d0468c85ad01f906660c180b106aa39f40218d908163060c083801905ea02c40d681910fce006c78c80e30c0a338a058c10705ea00640c18f19033223e42dd8cbf1aba316c6b480b10d52179a0ccc019030e038c0218d64830f010c7254183804635cc0bfc02313f1043e15e89de81bb237c28680dd0aca043c4e841079a0e041c6468009036d041e0838d0302fe342c1ca8d0f0cc2008c67b818919e626b418f417f82fe33cc0c18c55020e340c18f802319ee34247338d0f02c305847444183804633dc0838d03072a17ac6878f051972341c1c68b1082ff041c681802319ee00640358cf1161e343a0b0c01d0731046e1ca8d94820f008c67b810719e6006467880e3041a343a083c31f020e341c684864119fa00144528c24820f341c322802319ee041c679801919e2038c68785611a11041e08380091919041e0118cf700b628146848d0f0ac22f5401740e58c8a385406fc147188d02c66a480291ab501d6021801900ba002c0c081070032144431f802300ea35ec5ea8d7080eb39ac03a8d5280bb00e4288831f00ba008c08f8dae80bb008c14b8043063e039406f802315763f346e0404380ba02c4021811b00720c7c06fc45d01bd046e0218039008602c422e869f0a22008c18f811b1316361a021c0b100ba010c31f8e890d3e14440b090a71bbd0586288863f0d3e05145ea8178828b008c45588168087010c02e80b1028a00bc0d68a26828b051407189d5063e05946be4145828a1a7c18f8161041a05e65088e4682c335f40b081658532330a0b0c01b056e31820a2c5111bbe42dc28880e3063e3612070c0771af502c60a280b10046024c6b940b1828a03840588161004605946b98cf70d9a33120b2c0231b4d058602e80430a2211042bc801b004611140b084651b5d05860118c64828b0c7c070c01900ba14440118daf1ae636f40028dbb08c62dbc619405d804636dc4c2831f007218fc7448e2f1bda18fc5ea404380ba00640a280e10a22361434f804281c3002407041519c2e39046248bbb18fd0516070805d003200246c440e180ba18fc00c869f004602b40a28d891a5e328c6818db709a23a240b58359000a15741038251187a) (q (ReplayFast.packedGroup 6 0x11c04a878903c603cc011808f015a0764136825d15ba18d408e87a3040e054c2db805d1b561382023c0170016018c021803f00221a9400a8aef011e03cc01180ad013e07bc0f68bff103a0ef410380a31df21e8c057875b00ba103402384e50b6e1382057c063002e1a94311815f0f3221ea051c75300c5027e0318015011e005c00580430d4a00440ec825d013e1d4c17283370e021bfc1db868102c63bd40dd8840813f076412580170d4a002c0888063008600fc008801515de023c01180ad1e7206f410e823f077a048419f84610e26141c10486d300ba0edc0238106811f005c005806300861a94008801b000a023c26f8009002a027c57780a301221c04552831b1e721b4a048c2ff14f62912047c009011e136400b86a50122002c01f8011002a0ba46f98ded1422377a04fc3f3047e027a051c01503de07b45ff83bd013f055c420408f802e2c5c00580630086178c35280110046002412640638012005400b800b007e00440578df3011e31ac0318641086a200c6f64063801600fc0088005004631ac6d38c351be6023c6ef846f1719017601f802319f2349c48680bd1bd637944b68de6802f0044005801680b72ddc1724017807e3f0a008c6ad0176002c09d830105f200440b8805d063e02e4004800503ae075406a87dd01ba005c02d82a301460ef4316905f0c6a039c29f84850b420154430809e80b702ec0058011063e04ec35681d705f2001406e801700121f7418080b901aa07540b8805d0cde2aac0c28f390c6a0a3c84b853e802f0d2c1678f410186031c31a812f0a0615c43dd40139d6638f2008c31f002200241a8401180b61574008800b02760c0417c866f002e104c05d86df03d6004c06d80d4802f0014865839280270044337813b0602008c1f9825d070e061432f89a8802304ec180800b05f202ec35682b305960b44167800501aa002412e835100220e543e086610c82256c07385790b3a2f345dc86870892218481380c9146e0d64746812718aa04fc65c401182760c0417c82cb01aa097405d800b158e00241a882d1000a0b3c3748dc720e60a8c159810b05da1ab408d8eb50cbe19040dd88530e8e039c83684a70b263b84344805703f603d400880b509ca137c2948b8f1dda3092008c5c701ea004400b801310e2018c43140b5816a2b545c78e7f182502d661d80b51829046e35686e30c82183c31685050252046a09dc00b01761ab4004903d199200540028149058a0b3c09183eb1dfa022c13686e903b206e40da87c110821b8c08d86230253186c2db8b5e8247002400a8bff0fc60352057c023017602ba08dc6ad0c82183c2828a77091605d2083c0231b5a28446d440dda0d23b0a06dc3a1030903260118c6519ee33146eb8c3281170dbc04540bb86123ffc0e8831e815f02bc6d34027804e04ca05ad07d1879027e143809f2135009601280b3a0d639aa058c007007d02be005803e81572ffc316404396da010a023c0050d4a17ac04881e31516247402340698252417c79c8b451d263cd41f589be807f009c004803f015e313401f8023015e3194055814300d226f41ca814c80d300fc01180af18ca315c1a981070156281c746806918f902be0558143004e041c14b8023000a00241ca80b1019202bc00d82510fca081c3ad80b3017602d440b863501b615e44da84e281b7036c06e8ca881b73a3469a8d3b0cd6036a087cca11c22385c695896d1c2502ee0118dbd192e370c692896d1b7d02d631b8816816702b40c686f7030502be05580af114e02ac0578027028600240648297000a0e54083802308f202cc6198c97198a03dc05a83411e2e029405d89531b7d02ee002869f05ba26b408883c70792112c2e340b588f216ac4de81390276013c0ab8a8916ee071407882e50a0240b2059c0ab015e16ac4de8027000a050c083839517aa02d40598c48816b050c055811b015f02ac0138005052e050c00480b10192041c1ca80230fca02d402380af08b615e406d8e8d195202ec06eccab0f5a32ba06dd0671a5502d623c80b4815f0a5c055839500461f9401380050286002405880c9008e116c06d84e501ba02ac14b8143004e001400480b1020e0e54503840f028a385431a80ae81bb008c2078dae81b702ac1ca8023052e1f940a184e1151618dc40b90d2819300142c883b71652137205ac297072a008c3f28623016a115422986350af2032402b821d0416008c64b8e8d1a4903260b183ad166d02d6311902b09821cba058c023039611f42b288df02ea011c26584bd16623d52055c143004e041c01180ab016236bc0028c33004614446df8641016a331469190d2816b008c15e87f509ca02d486940b1804e00fc0a180ab020e02c463780050a2231ec3208c130766315c0648c4f057a1fd45ea84e501b5032663b86411a460bba059c0b319c502c60138143016203740648e89020e043c6248a370a221a945778d230c1e100c5f48ce2821f050c04480dd828602ac0588bd51d12385a058c107004e050c00480dd015602c414b80230c6a18fc32081511c263284087811d17a1043e0118e17115621cc695801b12a6334a06ec1430156382c3208bd509a1036e5518c7e815700fc0138107008602ac6398e2b000a30f406d8d2f0036043c66b40db820e02ac0138143007e31cc0048ca3004636dc0218e2b000a) (ReplayFast.packedGroup 6 0x4017800d003634640148d890036363c01189b70f4a365422d8d828047001c0118d950c4a1b3c3b6834c804f001c6c5400d800e11f400a831f00361ad42f586610166194422b81ff0d72154c006878f08320574193884d0a7616d2011c2270061005632080270c4a009c57e8029002a0ccc6c8864108da006c6ca875d10b6001c00f82070282346c01180891a2a35dc1ab85a88067007c6b94023800e346c0a0801f004635ba013c0150165008e00f820700ae28043a68d80802b001c320846d003600a400f8ecf001600cc29080ab07d6008c2a4801510b6009427d8a6a804b001c00982070eba05047d487e5146e27fc50089fb0e9a1b9c72240238c8211b476780ab001600cc00ec30d04da2bbc3bb81d90c7204da00bc65d063e331457390d2802b0c7c3208005157e002c2cb82cf0c723ce40e28ecb075a1efc5ff822f02ea09b42898a431e1e1a22008c0391b21001e003801108e6005401189f9002d005600b80151eba001c00b84fd0046391c6de81891951005e00a80110046009c02180170a2236446b980251afa00fc41485610039009600a8011004607846b94017808e005c00880b30022008c6b98d8f002a1a94012898b0041009600a8011007e158441b801d8a8215546ca40178022005c6be803f19860074287898d0165007600880171afa363c00a80231ae6089c3cf85611a3236542f180b2802f00446618d8f002a101c0d386ad1ed63624330863b0662190a00ac0270d4a005c0088007005e006466180151b0a363c5088d890cc200744d68d8d1b22365451e84f90e9a194a00ac007005e19040248019002200d401380bf002200643208d89004e18946ca8025002a0044003801908e634644398cf2804b00443568511004901260088049000e00bc00c819c8093001c01780190022144401a8d7d00a600fa01ac007005e190428880170046216c024833d00690126320852e806b1444003802f11be10cc008801902e63654011801710b60c0c6c88015040e015c01a874d124a330c68c813f18c1005e003802f00320044024801680af0d541ac8d16802f005c01340358032010a00bc0110032363c00c80110152001c011801701de0d2c7a08cd1078a18d402c8d89006a017402b80631b2a1ff477540638032004403d405d9ee239d40324035803200441288d91000e005c077834b19a20f147a0863500b2362435282670326412437285791d3202144f280350df609546ca815301e21d342c585810952015c00d83e114b6122406a8979145228b413a869707861dac51288430c9a206202cc3410022001c2398023003a3f8c1c68057070e126c1f98a9901b21a242bc8a6108a1005e0088019002a008c00b80591b1219840f1801d1fc6015c276894118c1016600c80111b0a00fc4c684e51439005e00c80111af900560088023003235ca003c015004627e40034015800e02c403b40078022363c02c80150162005c3568007002230ac6a44015802a02c400b86ad00b20044003898b18b1001e058800680b300440118d7280af004468c4053802202cc3528024800f000401380530c8200442888d910d4a1894691860f1b2a001c2728d7d15560acc6618ba7002230c43fa8cf480a700440298d89002a008c33e8d7c80a7005400880531b02318c5f28d8680a7011c7b58016808f00446c240438022363a00ac015004f00440594015802a02c400b4015802a03a42f58a8b09ca39e422d802301260044011840f023e35c200ac0010022005400c800700ea00fc0138d7d00ba412402189e301321e1402683bc8087004400a8007007e00640138d7d0c8209fc16590490d4a025458b80f3060a045a013c015000e00fc008818100321a945e08043004e005403a8001002241241de804701aa045c12f8097138a149c0ac84850976129429f404787e60b2c48c4043804e0054008818100ea001c00c86a50002008c00d87890086066c82482cf02161db4493843701da016406a4027802a00440c08075000e006435280010046009c00d804302f6066a021c03f00222f02013c015000e00fc008818100ea0064352804309c22f043bb80270a7a0f9c352817b060a16347af86e90b6e0d043cc8057043a082c0234043802a01d43bb80270a7a14dc0088019000209c46c880070d4a139426c87fb0e2a02143cc85dd1b2a40ac02b80530d1a087403686350962010c13f830505661bfc38386bc808700fc00880231ade00c468b40278d4a138c26f85d10a3d005600a86a50a22001c013826700ba000402189e280bb14dc27f8a1680871a94011849f013214e4240805505ae097c147807f1d8204ac345812d02f9009e0088026802f004409940158d4a001c00a8043002d011e0088023026a35c2021c6a5000e005401f801100ee36240088007007e01dc0694015807e004400a807701c22efc6c44015807e008c00a40178022008c09286a50022008c0498134802b041c6d240118012011c0ea800500ba005c0058063008600540238a7b002202443a981bc80bb001400b806303c6002c02186a5002a011c53d826705fe0c340478011004603743c48b4d1da22ffc06a90a50c5a06f412e85b70c6a3a6427086fb018210f43644047802a005c005806300861a94002804700ba07bc0f68aef01aa03745a6405d802e002c01f8063008600443528015000a)))) (q (q (ReplayFast.packedGroup 6 0x1a64136868707a20762012c001063e00241f583e9005618a400d80271d961a6401286390c6e070c0e2804f03a6001c3108a6b0d121fbc55b4025805618a41f580010d3200fc31a826d0d0e00941e582ae80a7001c5b98ae9154a031a012c007003600ac31080010062002430c818d119e18a41f58699007e18d4029821d07d2009c76583b1014a071c00f8aef14d6009402a845b0026015c2a180a680af00040e3801f040e00340244053800e00041f480271d960ec40e3801f001a2bbc53590d3040e00943f787bf00261acc2728047009324340878cfc807f00ac31483eb00020c7c34c88cf0062006c0e3801f038607541568aef14d61f0401240318c420c7c16e82df0a2a0f9c467814e8057006c0138001063e071c00f800d00562d3401f8bff006205bc16f8177018e087427281d503a62054103804d21a6011c024404d800e1ddc34d8ba907b10126013800d01ca383a023c047127e1032023c79f0f461032018c001063e006c0158b4d007e07bc0f6800d00620acc16781b90087001c0068001038e007c01380470086013432c80491b710136000831f038e007c692902716e620740cf40498196196467b4043800e010a023c00d00020c7c0e3801f1b5e377c40d8d2a807f000418f801b00562d340e3801f001a2edc01882b3059e00fc0ec800905da3b440228daf1bbe383c67e8d2b0c8a0d4c70a830d214a062c3ae810e808b009c0068007053a010e3d18def07fa37d201fc001063e00340158bb700620b545a681d7000209b40914031800e031c33680c28057001c0138001063e071c00f8ec30caa045447d8c11065e08740ec8ae9049608248694027800a000200ac63f183d000600a81ad002a191c0008df1002a009c01580e30c8e0f9471d822b18ee006c13e8d3280570054323800d1c1e005432380011be2009c00a802b037e005432388d500061fac620402b804e00543238e2701c60f942c286470fd631047928c770036000c69980cb11a9009e00389db002b007c000800d1ae6008400a8c61003634640138ff91a91009e003801f1ae6006c68c83531b16361401388170c6a18fc30f40278036346400f8d73004e364431f881a802b00dc00f8d73000200840068d85002a3624015834106aa0d4c6ca808d1a3100ae00f86711ae5005600380311b150006003800d000200546c48d851b1600ac63080318d9603aa015c0071b16362400d8d190f36363a013c0071b1236146c58b6318c2006c0378d18802b02cc00080a908ba005c00a84f7000e02a4006845d002e1a9c53481051f523c94706842f173e384200ac0a908ba005c323802b016500060598015004e35240008c2f001a033a013c00d002a36140008c2f004e00e46c68f291b21009e0138015800e00043238e310126191c00a802b80ce31da00ac6a71d7a19a42598647002a150c5858e3b1742011200ac0190c8e420c0b44001800e00543238e31002a024c00a906b0d4e00040358b611506000c1a089dd0cee0f9200ac03300020054015802f01661a9c066402b80720b3c05985df009a31841888b68802b000400a802f059e02cc78d83410ce1005611287f30d4e02ca006c00d000a0052006c0150016001c015803f002a0c7c3208ecf001a00c42908029003e010c149857d05b60b3c5ff8a6b0d5e1f0401280470c3618642a3843b02e9011e003831f0c8200340188043052629ac35787c10052007c023870d02aa08bc11884c301f5011e003831f0c820034021829314d600c435787c106862992012c0070a920092021c31f0c8200a400f8f39059e01a201fc009002900ae0068015063e00c4004802a80631904014801f0a36307a015c0150016001c015800d002a0c7c3208ecf0a4200c4014801f0b661c0c3bb831f1d9e00fc091402b802a0c7c3208ecf001a00a400f830f005600fe16d857c8057005418f864100620c3c01f830d118200345738029003e2dcc5ff809d00561c3411784c30bc21efc2458e8b0d8e0d1c2268c0080770c7c6dd8df117aa3902015c007002a0c7c1868ae70c823b3c01f830f1d8a00c4014801f018a154c0158e8b00e23b1a015c0070062005418f86411d9e00fc1878ec5018a0c345ff8f3915ce2dcc04e85131e1e14642198895005609d42d988c1001a0284014801f01522b941a190c100e2001c3f28fa913e6259c5008997138e247c44188c5077e0c9401d87de807f001c00a831f0c823b3c290803102ea08c453685190a26154c21984c50f0600fc186830f118215145728007002a0c7c3208ecf0052007c006823100621c3476582db0a26151432a81750de229b457386e50686430403880070fca3ea44b38a0113da27ec4fb891f118a065c2e780d1076900fe0038015063e05d401882310aa613142898029003e0034320870d14da3b3c290803f0a8a3b2c38187010c721a2418f81d31096417a01fc00b002900d63208c9d0c4a02246574031802a0c7c30c861b087605d40ff800d0a8d00560148015016600cc01880211a92008e3208022806302cc0148afd1a91008e044807c802b02cc006802918c200a401980150052008c330802100be168c6c84023802a00a46c480211e26052c1a0835504961b846ca4015802a00a401940158d4e30aa006c029002a003418f8033063e36346a48c2f113a363a006c0030052005418f80330166) (q (ReplayFast.packedGroup 6 0x13a42f684988007007c0128029159e00d4001802b020a161400f8647005600941008027006500d600f84f707c9000e012803d00060ca42bc802b003e191c019c8e31c79000e00f8025005213dc22d847d000600cc0848d3a806700ac0018025003e080432380271c7a238c27982c10d7e16243a68d348007009423e845b003e00a41ce86690032071c1bc850b1ed22af433c821d1e1609a41f882a91e3a000c7a884eb195500ae00f800713b50096003802513b6007a012c01f20d6009400f80190056041433180350fce161c00f803309a900d6007801f03ce261a015c01f004a19a40158001003e006410081310c92003c01a90a31a723e9c2858f691c9208747a84035803e003c4c3801f0cd2191c0f38d32805700cc0358ea1005500ce00084f1159d00ae000894519c50096736801e802f007c0e38016803736846c8400f8036005c0e3801f063e003c8698025006a36d407b8031144223b401580131c2a26dc0448a368063001c504402b8036003c01280350002236c0434025802e00943228874804b3f7400b400f802e002c01580250062006c00784f1080e1b9400b81c70b3e3d2444484270e96108c21285bf178e2f2c32584d30a5a2022015c0250062006c00784f1184a00ac62282bd0eb100ae012802b002e0c7c31f8bd50c4a3122007c007002e4394003802b002e0c7c0d3800f137600ca01ac00b002d00c6003802b002e0c7c0188e0d0c8200ce31283ba806300ac00b81c7003e0c7c0188033115600d4709863f102d00d601880251872005c00d82bd09e61fd44cf40338062006c0198e13057a17d2019c017102a0c7a018c017063e19043128017005606640188017063e1904002802b00360a5c6248e2f001200d440b83410016343c07b8a8d11da0874725820911f6092c72386b718fe29ec02683bc8063005c18f80090c8200ac0e3801f052e000440b885b1f6e0d043f28303003a002c1a4402b800e006c00b81c7003e0c7c6dc8dbb004a30cc0158daf0c8218946e184291b6e3edc8678dbc8057001c0e3801f11b636e2012c005002d006e000801700360024644401b8002006c32f802b004a334a00dc0070002005c0e3801f198a006c66b8cd9063e338c2c2835517aa1ca431f8ea48057005c000801b19ae33740038001038e007c6628cd9063e28744f7880311ae12446278ad905b900960008017038e007c662831f0c8202246718eef1f69006e00b81c7003e0c7c0008661198a0094669864110b6022440b881b19c60d0400d8cbc804b001c000802519be150c66c40258002005c18f8f7d0c7e073200bc001002e191c66d8025057200947cb8016804f18f432789f8804b06b400bc007002e00046618d8b1b0a13c40128d8f111a362433287c2804b00ac0138d490002330c15e80251b2100ae6ca801f201a35ca013c01f1ae600040b240258c7e007c03c8d72802f001c6c580251b22000466180170af2238a00bc025052e007c6b980011b22330c15e86591a32035c0408017000e190409c815902ae0bcc190805b1df1009602080331b1e02242b08d48803716bc00bc303027100560ca80208003001c00a802700020c7c0d3800d004a00c401280010012006c0138017007e00ac6358c35193a020c5178df2802f0054012801b001a0d4c00b804518dd005e0038015019600040128353002e0c7c40b86350c7e002c3c387c2804b001c0008015038e007c0068db91b5e00ac01d8da6802f001c00a8001038e007c00680a9004a005c6d38db91b5e00ee06582f0804b001c00a8001004e0c7c0d3800d004a00c6706802b1bde040440d4025804a005400d8587006200fc0158f2518d500c600a801b000200340188c6f019643c2018c015004a161c0068f711c22091c00a4025800e00540068e0b1c4a00ac6f680cb004a340a00ac007004e010c00d803b002a31d4524803117563892018c0070076191400a8e37004e00c4000831f034e26ec0e3801f1b723a2c1dd4015808600ec000831f004e191400a8047084e006c1fe814709ca012416f8bb70bd2031a024cc7b12ea390a023cc470cc230242a18c44802b010c00d80270002071c00f831f008e304c61e907d09ca13bc00a8c44808f00ec021842707fa010c0a384e5003600040e3801f063e011c00a8e2a808f010c213801b1756229463c403b8002010c00d831f038e007c01d8e27000e38c463b81a720fa13942778b0b183e38f201dc007006238c400081c7003e010c14b831f0016341c7018e3f008e18d4332803a808f001c7188c090205010e018800d1a56003470786451c2a006c6378001038e007c6d78043008b2504708404398de0d04455808d01fa382c2bc82fd088900c6018803f80020c7c0068ddf15ce3862018c01b004e00ac6358c351be22dbc2378df28057001c000831f15ce002c6da8a0900020c7c573816f002613bc013802b0c8a037a015c7ed1c7d006e000800b0035009600580008037009c000831f00360fc416d815b1d95006e0158621000200c418f80250ec2006c30c818f17fe009c0e3801f001a00fc4678403037a18dc10e823d077a0e4c0298bb5021a0cfc86984e505da011c65888251a5500fe000831f0012071c00f800d05660b3c16a838102460bb418a8045214a0122012c001005600c4314801b063e0fa41f5802505660b3c02186350372) (ReplayFast.packedGroup 5 0x1c00c8d8b001a36246c78001198622346c28d8d0026364427980151afa008c57d40158c82006475a8f4f1b29004e00c80031ae6003c6d3816d21a500360018013001a00e400a400d801e004c01c843f001a00b4014801b18d6216c6ef87a30b3d006e009802f0072003c6f9801b1a5200b421f800d186a00a40548003006e25041a080ff1bbe0024181800b069233ec1f383eb048a2a32017c00f002600e4010402d801e00040098039199500a600380288027001c00980298032362c00fc00f004d004e00f80290026006c21f800d0006003c0128df51b4e30d469484f309aa002c2bc8cfb00e602dc02840298026003c6fa81a91bbd0096000802e803f007c009c013005200940b68e49005a0004670402d82da10fc0068c470006370427981a91c2a002c68680510756238c09e8de8804b001c0098029004a10fc0068019185e36446ca8d931b1a1a9c05c802d198613cc0ca8d8f0eba19043a68d85086e148c2138a12805b00640018d7315fa00b46c240138f6a00c4372800b002615446da403180023eca014c01b0032346469b816d1a72000465e84f300162a6c6764025803600641028d1902da409a00dc007004a006c01c800f1bdd006e0128119087e00340018029003e00c400d800f00022a8466587e5001601ca018c029006200ce0078dde806300040148025001e3df466590bb1bf100be0078cca805300e4012c019005e00946c8816d00250096003802f003200a40128d8a805310fc0068029003213bc0188c2f028e3632018c029005e00cc3398030806719942a1403182da28da017c007005210fc0068001001e294c61a81471be100a6014802f001e37d2017c0291c2600646c8864102da39240038e35000636fc18c8d591c9500a600c8001005236140078ddf005705b470c4029887e003400c80290056007c004802f001e30d46f98ccb193a0e5c6fc85d718d608a409f8f0c805f000c6d382231989007e00c801e8057006432080290056330c1cb8eb51b2900ae32087c1003200a400186ab005633141cb8dc2805700241f6801900521aac0b68a37199a4382014c0070006362c6dc8cd91242009e6f7802582da00c200bc1c70006003c00b80f8801b000c00689f9001e01da006c00d000a362200dc003002b003c6d3400d800a000c6b980251b0a363c0068cc3002a352411381b31ea2082c159801b00c100560128d85000635cc320800f002a02ca012c0250002330a012c0070722362a00fc00f1af9005e0498003802e007c4c3802b003e00940148019040213dc001802f02d22cfc5a181311aba35a465f8f770b0a0de43f385bd0802135c46e85c50956))) (q (ReplayFast.packedGroup 4 0x36246c5802116c60042004c0070032002400780130042361401c8d910c82362c00d8709198613cc00380191b16003400a8d8880370064735400980360074015907702da0024011801f1c8238fc2c28ebf1045008e83b80390852392a00fc00920ee05b40008a370c8a0d94670401d801e00346f6800d02da25aa00dc01d0036007c0078ddf000e37bc4468024803f00340078dec8037003c0038005001a37bc6f68c6b08d2006c4d88df8803737c4320897c800b006c0028009800e007a002c01b001a0014007896b02da37b2002c009000a00760078df28013006c0b690db000b006c016802f0052008c00280090c8202a4009800b003a1d4c1728b7702260874419401d803600b401780230c82100c00e800f1f8500be00d802d0c8200a4054800d000600bc01883e706020014136803303b20aa4156829306de421431c86868067001c320803106020fac1f3802f02da002413681d905262ec4420803301160dbc31c829b0d0d00ce44f903b009608ba018cabf08060b2c055402f957e3bf449380aa805b00a4016888d0056006a016c033111a00a600d802502da00047da40238072006c0118005001e377c6f888a51869008e01c89b7001e10a46fc401b800e004c00680191b12362c6c78001198622346c2801b007235f404480408037) (q (ReplayFast.packedGroup 2 0x31840b68c7d0c8a31da003c007001e004401380110012003c0068013002a37b466b816d001605bc7168d030fda38aa00ac0150072006c008801502da002423280130002337c6718ce10b7a1fb465e83071971006e3658008802b0094009c009002613c483e800880270074008c0070012003c009800d0032) (ReplayFast.packedGroup 1 0x17000a0c7c0018d730136363c1138001001e330c01081b30fe60b040b34005800a001c004800f18d500260028019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37736 : (runProg 6 (evenMask 217) (s37736,get4 s37736 0) p37736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s37736 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3758,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1042,Z5745,Z1042,Z1042⟩,⟨(R u96 Z1656 96),(R Z6662 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z7715,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z353,Z4848,Z353,Z353⟩,⟨(R u32 Z1221 32),Z6048,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,(R Z7010 u116 116),Z1963,Z1963⟩,(R u119 Z2828 119)⟩,⟨⟨Z593,Z5095,Z593,Z593⟩,⟨Z1397,Z6261,Z1397,Z1397⟩,⟨Z2165,(R Z7357 u118 118),Z2165,Z2165⟩,(R Z3049 u115 115)⟩,⟨⟨Z761,Z5298,Z761,Z761⟩,⟨Z1513,(R (R Z6460 u35 35) u99 99),Z1513,Z1513⟩,⟨Z2309,(R Z7583 u118 118),Z2309,Z2309⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3832,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1098,Z5801,Z1098,Z1098⟩,⟨Z1818,Z6761,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R Z7757 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z401,Z4926,Z401,Z401⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6098,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u119 Z2017 119),(R (R Z7128 u35 35) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u113 Z2928 113)⟩,⟨⟨Z634,Z5144,Z634,Z634⟩,⟨(R u32 Z1425 32),(R (R Z6314 u35 35) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2185,Z7422,Z2185,Z2185⟩,Z3115⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1547 96),(R Z6516 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,Z7617,Z2334,Z2334⟩,Z3395⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3882,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1143 u118 118),Z5869,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1873,(R (R (R Z6850 u35 35) u99 99) u116 116),Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R (R (R Z7786 u35 35) u99 99) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z5001,Z504,Z504⟩,⟨Z1327,(R Z6148 u116 116),Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z7217,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2978⟩,⟨⟨Z677,Z5197,Z677,Z677⟩,⟨Z1466,(R (R Z6366 u35 35) u99 99),Z1466,Z1466⟩,⟨Z2231,(R Z7478 u116 116),Z2231,Z2231⟩,Z3153⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5506,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1581 32),(R (R Z6572 u35 35) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R (R Z7658 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3512⟩⟩,⟨⟨⟨Z310,Z4763,Z310,Z310⟩,⟨Z1185,(R (R Z5996 u35 35) u99 99),Z1185,Z1185⟩,⟨Z1929,(R (R Z6962 u35 35) u99 99),Z1929,Z1929⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7831,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z544,Z5065,Z544,Z544⟩,⟨Z1354,Z6194,Z1354,Z1354⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7263 u35 35) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2997⟩,⟨⟨Z719,Z5260,Z719,Z719⟩,⟨Z1497,Z6418,Z1497,Z1497⟩,⟨(R u48 Z2261 48),(R (R (R Z7533 u35 35) u99 99) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3210 u118 118)⟩,⟨⟨Z992,Z5679,Z992,Z992⟩,⟨(R u32 Z1632 32),(R (R Z6598 u35 35) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),Z7690,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3762,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5750,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1723,(R Z6672 u116 116),Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z7731,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z359,Z4868,Z359,Z359⟩,⟨(R u96 Z1236 96),Z6058,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1973 u118 118),(R (R Z7044 u35 35) u99 99),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z605,Z5107,Z605,Z605⟩,⟨Z1401,(R Z6276 u118 118),Z1401,Z1401⟩,⟨Z2169,(R (R (R Z7365 u35 35) u99 99) u118 118),Z2169,Z2169⟩,Z3054⟩,⟨⟨Z765,Z5305,Z765,Z765⟩,⟨Z1517,(R Z6471 u116 116),Z1517,Z1517⟩,⟨Z2314,(R (R Z7597 u35 35) u99 99),Z2314,Z2314⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3861,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1105,Z5814,Z1105,Z1105⟩,⟨(R Z1839 u35 35),(R (R Z6784 u35 35) u99 99),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2481 112),(R (R (R Z7771 u35 35) u99 99) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z459,Z4938,Z459,Z459⟩,⟨(R (R Z1301 u73 73) u81 81),Z6108,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2030,(R (R (R Z7140 u35 35) u99 99) u118 118),Z2030,Z2030⟩,(R u113 Z2936 113)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5148,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1432 32),(R Z6326 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,(R (R Z7435 u35 35) u99 99),Z2189,Z2189⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z894,Z5436,Z894,Z894⟩,⟨(R u96 Z1557 96),(R (R Z6534 u35 35) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,Z7635,Z2338,Z2338⟩,Z3434⟩⟩,⟨⟨⟨Z287,Z4733,Z287,Z287⟩,⟨(R Z1147 u118 118),Z5879,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1899,(R (R Z6855 u35 35) u99 99),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7794 u35 35) u99 99),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5024,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1337,Z6160,Z1337,Z1337⟩,⟨(R u112 Z2073 112),Z7238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2984⟩,⟨⟨Z692,Z5217,Z692,Z692⟩,⟨Z1475,Z6374,Z1475,Z1475⟩,⟨(R Z2239 u99 99),(R (R Z7492 u35 35) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3157⟩,⟨⟨(R u51 Z943 51),Z5543,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1601 96),(R (R (R Z6578 u35 35) u99 99) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z7662 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3540⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4774,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u119 Z1189 119),(R Z6012 u118 118),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1934,Z6979,Z1934,Z1934⟩,⟨(R u113 Z2726 113),(R Z7841 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z548,Z5069,Z548,Z548⟩,⟨Z1358,(R Z6210 u116 116),Z1358,Z1358⟩,⟨Z2140,(R (R Z7278 u116 116) u118 118),Z2140,Z2140⟩,Z3009⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨Z1501,(R Z6430 u118 118),Z1501,Z1501⟩,⟨(R u112 Z2275 112),(R (R Z7538 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3235 u55 55)⟩,⟨⟨Z1014,Z5707,Z1014,Z1014⟩,⟨(R u96 Z1644 96),(R Z6612 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z7695,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z158,Z3787,Z158,Z158⟩,⟨Z1077,Z5760,Z1077,Z1077⟩,⟨Z1749,Z6704,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R (R (R Z7736 u35 35) u99 99) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z377,Z4903,Z377,Z377⟩,⟨(R u96 Z1244 96),Z6074,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,(R (R Z7086 u35 35) u99 99),Z1977,Z1977⟩,(R Z2864 u55 55)⟩,⟨⟨Z613,Z5127,Z613,Z613⟩,⟨Z1407,Z6290,Z1407,Z1407⟩,⟨Z2176,(R Z7377 u116 116),Z2176,Z2176⟩,Z3081⟩,⟨⟨Z774,Z5330,Z774,Z774⟩,⟨(R u32 Z1522 32),Z6486,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R (R Z7602 u35 35) u99 99),Z2326,Z2326⟩,Z3331⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,⟨Z1121,Z5847,Z1121,Z1121⟩,⟨Z1859,(R Z6813 u118 118),Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R (R (R Z7776 u35 35) u99 99) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z478,Z4955,Z478,Z478⟩,⟨(R (R Z1306 u73 73) u81 81),Z6122,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),(R Z7146 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2946⟩,⟨⟨Z660,Z5173,Z660,Z660⟩,⟨(R u96 Z1446 96),Z6338,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2210 u35 35),(R (R Z7454 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3141⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5455,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1561 96),(R Z6550 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,Z7644,Z2342,Z2342⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4742,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1160,(R (R Z5919 u35 35) u99 99),Z1160,Z1160⟩,⟨(R Z1918 u97 97),(R Z6911 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u51 Z2635 51),(R (R Z7803 u116 116) u118 118),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z519,Z5055,Z519,Z519⟩,⟨Z1342,Z6174,Z1342,Z1342⟩,⟨Z2084,Z7245,Z2084,Z2084⟩,Z2988⟩,⟨⟨Z702,Z5236,Z702,Z702⟩,⟨Z1482,Z6392,Z1482,Z1482⟩,⟨(R u48 Z2247 48),Z7504,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3166⟩,⟨⟨Z967,Z5601,Z967,Z967⟩,⟨(R u96 Z1605 96),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z7667 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4791,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u119 Z1194 119),Z6032,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1946,(R Z6995 u116 116),Z1946,Z1946⟩,Z2754⟩,⟨⟨(R u67 Z558 67),Z5075,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1363,Z6230,Z1363,Z1363⟩,⟨Z2145,(R (R Z7311 u35 35) u99 99),Z2145,Z2145⟩,Z3031⟩,⟨⟨Z738,Z5269,Z738,Z738⟩,⟨Z1505,Z6444,Z1505,Z1505⟩,⟨(R u112 Z2285 112),Z7568,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u119 Z3251 119)⟩,⟨⟨Z1018,Z5715,Z1018,Z1018⟩,⟨(R u96 Z1648 96),Z6626,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7699 u35 35) u99 99) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3828,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5784,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6753,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),(R Z7742 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z383,Z4912,Z383,Z383⟩,⟨Z1255,(R Z6082 u118 118),Z1255,Z1255⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z7112 u116 116),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R (R Z2892 u116 116) u118 118)⟩,⟨⟨Z618,Z5140,Z618,Z618⟩,⟨(R u32 Z1418 32),Z6304,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2180,(R (R Z7414 u35 35) u99 99),Z2180,Z2180⟩,(R Z3104 u116 116)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5373,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1533 32),(R (R Z6500 u35 35) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z7611,Z2330,Z2330⟩,Z3339⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1127,Z5859,Z1127,Z1127⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z6839 u35 35) u99 99),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u113 Z2515 113),(R (R Z7781 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4971,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1315,(R (R Z6136 u35 35) u99 99),Z1315,Z1315⟩,⟨(R u48 Z2050 48),(R (R Z7179 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2965⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5185,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1456 96),Z6350,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2219,(R (R Z7459 u35 35) u99 99),Z2219,Z2219⟩,Z3147⟩,⟨⟨Z924,Z5491,Z924,Z924⟩,⟨(R u32 Z1576 32),Z6564,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,(R (R Z7653 u35 35) u99 99),Z2346,Z2346⟩,Z3458⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4757,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1177,Z5962,Z1177,Z1177⟩,⟨(R (R Z1923 u69 69) u97 97),Z6946,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2646,(R (R Z7818 u116 116) u118 118),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5060,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1349,Z6184,Z1349,Z1349⟩,⟨Z2110,(R (R Z7258 u35 35) u99 99),Z2110,Z2110⟩,Z2993⟩,⟨⟨Z706,Z5253,Z706,Z706⟩,⟨Z1486,(R (R Z6413 u35 35) u99 99),Z1486,Z1486⟩,⟨(R u48 Z2254 48),(R Z7516 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3184⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5636,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1624,(R (R Z6592 u35 35) u99 99),Z1624,Z1624⟩,⟨(R u112 Z2385 112),(R Z7676 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4805,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1215 32),Z6040,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,(R (R (R Z7004 u35 35) u99 99) u118 118),Z1954,Z1954⟩,(R u119 Z2821 119)⟩,⟨⟨Z568,Z5087,Z568,Z568⟩,⟨Z1388,Z6248,Z1388,Z1388⟩,⟨Z2156,Z7343,Z2156,Z2156⟩,Z3041⟩,⟨⟨Z743,Z5283,Z743,Z743⟩,⟨Z1509,Z6454,Z1509,Z1509⟩,⟨Z2295,Z7577,Z2295,Z2295⟩,Z3256⟩,⟨⟨(R Z1037 u116 116),Z5733,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1652 96),Z6646,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),(R (R Z7704 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3759,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1044,Z5746,Z1044,Z1044⟩,⟨(R u96 Z1657 96),(R Z6664 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R (R Z7718 u116 116) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z354,Z4854,Z354,Z354⟩,⟨(R u96 Z1229 96),Z6050,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1968,(R Z7016 u116 116),Z1968,Z1968⟩,(R u119 Z2833 119)⟩,⟨⟨Z594,Z5097,Z594,Z594⟩,⟨Z1398,Z6264,Z1398,Z1398⟩,⟨Z2166,(R (R Z7362 u35 35) u99 99),Z2166,Z2166⟩,(R Z3050 u115 115)⟩,⟨⟨Z762,Z5302,Z762,Z762⟩,⟨Z1514,Z6462,Z1514,Z1514⟩,⟨Z2311,Z7586,Z2311,Z2311⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3858,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1100,Z5811,Z1100,Z1100⟩,⟨Z1831,Z6762,Z1831,Z1831⟩,⟨(R u112 Z2478 112),(R Z7758 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z403,Z4928,Z403,Z403⟩,⟨Z1281,Z6100,Z1281,Z1281⟩,⟨(R u119 Z2019 119),(R (R Z7137 u35 35) u99 99),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5145,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1426 32),Z6318,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2186,Z7424,Z2186,Z2186⟩,Z3121⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5416,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1548 96),Z6528,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,(R Z7622 u116 116),Z2335,Z2335⟩,Z3397⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3884,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1144 u118 118),Z5870,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6851 u35 35) u99 99) u118 118),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2574 u116 116) u118 118),(R (R (R Z7788 u35 35) u99 99) u118 118),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5002,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1333,(R Z6150 u118 118),Z1333,Z1333⟩,⟨(R u112 Z2067 112),(R (R Z7218 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2979⟩,⟨⟨Z678,Z5203,Z678,Z678⟩,⟨Z1472,(R (R Z6367 u35 35) u99 99),Z1472,Z1472⟩,⟨(R Z2236 u99 99),(R Z7480 u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3154⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5507,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1582 32),(R (R Z6574 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R (R Z7659 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3515⟩⟩,⟨⟨⟨Z320,Z4768,Z320,Z320⟩,⟨Z1186,Z5998,Z1186,Z1186⟩,⟨Z1930,(R Z6966 u118 118),Z1930,Z1930⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7834 u116 116) u118 118),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z545,Z5066,Z545,Z545⟩,⟨Z1355,(R (R Z6198 u35 35) u99 99),Z1355,Z1355⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7264 u35 35) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2998⟩,⟨⟨Z720,Z5261,Z720,Z720⟩,⟨Z1498,Z6422,Z1498,Z1498⟩,⟨(R u112 Z2269 112),(R (R (R Z7534 u35 35) u99 99) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3211⟩,⟨⟨Z993,Z5692,Z993,Z993⟩,⟨(R u32 Z1633 32),(R (R Z6600 u35 35) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R Z7691 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3763,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5757,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6680 u118 118),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2457 48),(R (R Z7733 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z360,Z4875,Z360,Z360⟩,⟨(R u96 Z1238 96),Z6062,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1974 u118 118),Z7051,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z606,Z5116,Z606,Z606⟩,⟨Z1402,Z6282,Z1402,Z1402⟩,⟨Z2170,(R (R Z7367 u35 35) u99 99),Z2170,Z2170⟩,Z3075⟩,⟨⟨Z771,Z5306,Z771,Z771⟩,⟨Z1518,(R Z6472 u116 116),Z1518,Z1518⟩,⟨Z2315,(R (R Z7598 u35 35) u99 99),Z2315,Z2315⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3862,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1114,Z5815,Z1114,Z1114⟩,⟨(R Z1843 u35 35),Z6790,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2482 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z471,Z4939,Z471,Z471⟩,⟨(R Z1302 u81 81),Z6110,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2032 48),(R (R Z7142 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2937 113)⟩,⟨⟨Z647,Z5156,Z647,Z647⟩,⟨(R u96 Z1440 96),(R Z6328 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2193,(R (R Z7444 u35 35) u99 99),Z2193,Z2193⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5440,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1558 96),(R (R Z6536 u35 35) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z7637 u116 116),Z2339,Z2339⟩,Z3436⟩⟩,⟨⟨⟨Z288,Z4734,Z288,Z288⟩,⟨Z1148,Z5883,Z1148,Z1148⟩,⟨Z1900,(R Z6857 u116 116),Z1900,Z1900⟩,⟨(R (R u51 (R Z2600 u35 35) 51) u55 55),(R (R Z7795 u35 35) u99 99),(R (R u51 (R Z2600 u35 35) 51) u55 55),(R (R u51 (R Z2600 u35 35) 51) u55 55)⟩⟩,⟨⟨(R Z511 u66 66),Z5028,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1338,Z6164,Z1338,Z1338⟩,⟨(R u112 Z2074 112),(R (R Z7239 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2985⟩,⟨⟨Z694,Z5225,Z694,Z694⟩,⟨Z1476,(R Z6378 u116 116),Z1476,Z1476⟩,⟨(R Z2240 u99 99),(R Z7496 u118 118),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3158⟩,⟨⟨(R u51 Z945 51),Z5583,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1602 96),(R (R (R Z6579 u35 35) u99 99) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z7664,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3542⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4775,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u119 Z1190 119),Z6020,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1937,(R (R Z6983 u35 35) u99 99),Z1937,Z1937⟩,⟨Z2748,(R Z7842 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u67 Z555 67),Z5070,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1359,(R Z6212 u116 116),Z1359,Z1359⟩,⟨Z2141,(R Z7280 u116 116),Z2141,Z2141⟩,(R u51 Z3016 51)⟩,⟨⟨Z735,Z5265,Z735,Z735⟩,⟨Z1502,(R Z6432 u118 118),Z1502,Z1502⟩,⟨(R u112 Z2279 112),(R Z7546 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3236 u55 55)⟩,⟨⟨Z1015,Z5708,Z1015,Z1015⟩,⟨(R u96 Z1645 96),Z6618,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z7696,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨Z159,Z3789,Z159,Z159⟩,⟨(R (R Z1089 u69 69) u81 81),Z5772,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1750,(R (R Z6722 u35 35) u99 99),Z1750,Z1750⟩,⟨(R u48 Z2466 48),(R (R Z7738 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z378,Z4904,Z378,Z378⟩,⟨(R u96 Z1245 96),Z6076,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1981,(R (R Z7098 u35 35) u99 99),Z1981,Z1981⟩,(R Z2865 u55 55)⟩,⟨⟨Z614,Z5133,Z614,Z614⟩,⟨Z1408,Z6294,Z1408,Z1408⟩,⟨Z2177,(R (R Z7402 u35 35) u99 99),Z2177,Z2177⟩,Z3088⟩,⟨⟨Z775,Z5345,Z775,Z775⟩,⟨(R u32 Z1523 32),Z6490,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R (R Z7603 u35 35) u99 99),Z2327,Z2327⟩,Z3333⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1122,Z5849,Z1122,Z1122⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z6820 u35 35) u99 99),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u112 Z2487 112),(R (R (R Z7777 u35 35) u99 99) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4957,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1307,Z6128,Z1307,Z1307⟩,⟨(R u48 Z2045 48),(R (R Z7158 u116 116) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2958⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5178,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1450 96),Z6340,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,(R (R (R Z7455 u35 35) u99 99) u116 116),Z2212,Z2212⟩,Z3143⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5459,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1573 32),(R Z6552 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z7646 u116 116),Z2343,Z2343⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4743,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1162,(R Z5930 u116 116),Z1162,Z1162⟩,⟨(R (R Z1919 u69 69) u97 97),Z6915,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u51 Z2636 51),(R Z7805 u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z522,Z5057,Z522,Z522⟩,⟨Z1343,Z6176,Z1343,Z1343⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7248 u35 35) u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z2989⟩,⟨⟨Z703,Z5241,Z703,Z703⟩,⟨Z1483,Z6398,Z1483,Z1483⟩,⟨(R u48 Z2248 48),(R Z7506 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3167⟩,⟨⟨(R u67 Z968 67),Z5603,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1606 96),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z7668 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3614⟩⟩,⟨⟨⟨Z334,Z4799,Z334,Z334⟩,⟨Z1195,Z6034,Z1195,Z1195⟩,⟨Z1948,(R (R Z7001 u35 35) u99 99),Z1948,Z1948⟩,(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨⟨(R Z561 u73 73),Z5077,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1371,Z6236,Z1371,Z1371⟩,⟨Z2146,(R (R Z7323 u35 35) u99 99),Z2146,Z2146⟩,Z3032⟩,⟨⟨Z739,Z5272,Z739,Z739⟩,⟨Z1506,Z6446,Z1506,Z1506⟩,⟨(R u112 Z2286 112),(R (R Z7569 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u119 Z3252 119)⟩,⟨⟨Z1027,Z5720,Z1027,Z1027⟩,⟨(R u96 Z1649 96),(R Z6632 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7700 u35 35) u99 99) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3829,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5785,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6755 u35 35) u99 99),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),(R Z7748 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z391,Z4916,Z391,Z391⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6084 u118 118),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u119 Z2006 119),Z7118,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2921 113)⟩,⟨⟨Z621,Z5141,Z621,Z621⟩,⟨(R u32 Z1419 32),Z6306,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2182,Z7415,Z2182,Z2182⟩,Z3105⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5374,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1534 32),Z6502,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2331,(R Z7612 u116 116),Z2331,Z2331⟩,Z3341⟩⟩,⟨⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1129,Z5862,Z1129,Z1129⟩,⟨(R (R Z1869 u99 99) u116 116),Z6846,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R (R Z7782 u35 35) u99 99) u116 116) u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z497,Z4979,Z497,Z497⟩,⟨Z1316,Z6138,Z1316,Z1316⟩,⟨(R u112 Z2058 112),(R Z7182 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5186,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1457 96),Z6354,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,(R (R Z7460 u35 35) u99 99),Z2225,Z2225⟩,Z3150⟩,⟨⟨Z927,Z5492,Z927,Z927⟩,⟨(R u32 Z1578 32),Z6566,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R (R (R Z7654 u35 35) u99 99) u116 116),Z2347,Z2347⟩,Z3460⟩⟩,⟨⟨⟨Z300,Z4758,Z300,Z300⟩,⟨(R u119 Z1178 119),Z5964,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1924,(R (R Z6950 u35 35) u99 99),Z1924,Z1924⟩,⟨Z2647,(R Z7820 u116 116),Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5061,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1350,Z6186,Z1350,Z1350⟩,⟨Z2115,(R (R (R Z7259 u35 35) u99 99) u116 116),Z2115,Z2115⟩,Z2994⟩,⟨⟨Z714,Z5257,Z714,Z714⟩,⟨Z1487,(R (R Z6414 u35 35) u99 99),Z1487,Z1487⟩,⟨(R u48 Z2255 48),(R (R Z7522 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3205 u118 118)⟩,⟨⟨Z989,Z5649,Z989,Z989⟩,⟨(R u32 Z1628 32),(R (R Z6594 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),(R Z7677 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4808,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1216 32),Z6042,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,(R (R Z7006 u35 35) u99 99),Z1955,Z1955⟩,(R u119 Z2822 119)⟩,⟨⟨Z588,Z5091,Z588,Z588⟩,⟨Z1389,Z6250,Z1389,Z1389⟩,⟨Z2159,(R (R Z7344 u35 35) u99 99),Z2159,Z2159⟩,Z3044⟩,⟨⟨Z746,Z5284,Z746,Z746⟩,⟨Z1510,(R (R Z6457 u35 35) u99 99),Z1510,Z1510⟩,⟨Z2302,Z7578,Z2302,Z2302⟩,(R u119 Z3257 119)⟩,⟨⟨(R Z1039 u116 116),Z5738,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u96 Z1653 96),Z6650,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),(R Z7706 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3760,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5747,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u96 Z1658 96),(R Z6668 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R Z7720 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z356,Z4859,Z356,Z356⟩,⟨(R u96 Z1232 96),Z6052,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1971 u118 118),(R (R Z7022 u116 116) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z595,Z5104,Z595,Z595⟩,⟨Z1399,(R Z6272 u116 116),Z1399,Z1399⟩,⟨Z2167,(R (R Z7363 u35 35) u99 99),Z2167,Z2167⟩,(R Z3051 u115 115)⟩,⟨⟨Z763,Z5303,Z763,Z763⟩,⟨Z1515,Z6466,Z1515,Z1515⟩,⟨Z2312,(R (R Z7588 u35 35) u99 99),Z2312,Z2312⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3859,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1101,Z5812,Z1101,Z1101⟩,⟨Z1833,(R (R Z6770 u35 35) u99 99),Z1833,Z1833⟩,⟨(R u112 Z2479 112),(R (R Z7769 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z404,Z4929,Z404,Z404⟩,⟨Z1287,Z6102,Z1287,Z1287⟩,⟨(R u119 Z2023 119),(R (R Z7138 u35 35) u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5146,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1430 32),Z6320,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2187,(R (R Z7425 u35 35) u99 99),Z2187,Z2187⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5417,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1549 96),Z6530,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,Z7633,Z2336,Z2336⟩,Z3399⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3885,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1145 u118 118),Z5871,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6853 u35 35) u99 99),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R (R Z7789 u35 35) u99 99) u118 118),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5007,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1335,(R Z6152 u118 118),Z1335,Z1335⟩,⟨(R u112 Z2070 112),(R (R Z7229 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2982⟩,⟨⟨Z679,Z5211,Z679,Z679⟩,⟨Z1473,(R (R Z6368 u35 35) u99 99),Z1473,Z1473⟩,⟨(R Z2237 u99 99),Z7489,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3155⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5508,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1599 96),(R (R Z6576 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z7660,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3528⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4769,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u119 Z1187 119),(R Z6006 u116 116),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1931,(R (R Z6973 u35 35) u99 99),Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R (R Z7835 u116 116) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u67 Z546 67),Z5067,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1356,Z6202,Z1356,Z1356⟩,⟨Z2136,(R Z7266 u116 116),Z2136,Z2136⟩,Z2999⟩,⟨⟨Z721,Z5262,Z721,Z721⟩,⟨Z1499,(R Z6426 u116 116),Z1499,Z1499⟩,⟨(R u112 Z2273 112),(R (R Z7536 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3233 u55 55)⟩,⟨⟨Z999,Z5704,Z999,Z999⟩,⟨(R u32 Z1642 32),Z6602,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z7692 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3764,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5758,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6684 u118 118),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2458 48),(R (R Z7734 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z366,Z4900,Z366,Z366⟩,⟨(R u96 Z1241 96),(R (R Z6066 u35 35) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1975 u118 118),(R (R Z7059 u35 35) u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z607,Z5122,Z607,Z607⟩,⟨Z1404,Z6284,Z1404,Z1404⟩,⟨Z2171,(R (R Z7368 u35 35) u99 99),Z2171,Z2171⟩,Z3077⟩,⟨⟨Z772,Z5307,Z772,Z772⟩,⟨(R u32 Z1520 32),(R Z6474 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2317,(R (R (R Z7599 u35 35) u99 99) u116 116),Z2317,Z2317⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,⟨Z1115,Z5816,Z1115,Z1115⟩,⟨Z1844,(R (R Z6797 u35 35) u99 99),Z1844,Z1844⟩,⟨(R u112 Z2483 112),(R (R Z7774 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z472,Z4944,Z472,Z472⟩,⟨(R (R Z1304 u73 73) u81 81),Z6114,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),(R (R Z7143 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2939 113)⟩,⟨⟨Z648,Z5160,Z648,Z648⟩,⟨(R u96 Z1444 96),(R Z6330 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,Z7452,Z2202,Z2202⟩,Z3132⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5441,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1559 96),Z6538,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R Z7638 u118 118),Z2340,Z2340⟩,Z3437⟩⟩,⟨⟨⟨Z289,Z4736,Z289,Z289⟩,⟨Z1151,Z5887,Z1151,Z1151⟩,⟨Z1905,(R (R Z6892 u35 35) u99 99),Z1905,Z1905⟩,⟨(R u51 Z2633 51),(R (R Z7796 u35 35) u99 99),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z512,Z5051,Z512,Z512⟩,⟨Z1339,Z6166,Z1339,Z1339⟩,⟨(R u112 Z2076 112),Z7241,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2986⟩,⟨⟨Z695,Z5230,Z695,Z695⟩,⟨Z1478,(R Z6380 u116 116),Z1478,Z1478⟩,⟨(R Z2241 u99 99),Z7502,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3163⟩,⟨⟨(R u51 Z954 51),Z5592,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1603 96),(R (R (R Z6580 u35 35) u99 99) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z7665,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3564⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4779,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u119 Z1192 119),Z6024,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1942,Z6989,Z1942,Z1942⟩,Z2749⟩,⟨⟨(R u67 Z556 67),Z5071,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1360,(R Z6214 u118 118),Z1360,Z1360⟩,⟨Z2143,(R (R Z7298 u35 35) u99 99),Z2143,Z2143⟩,(R u51 Z3019 51)⟩,⟨⟨Z736,Z5266,Z736,Z736⟩,⟨Z1503,Z6438,Z1503,Z1503⟩,⟨(R u112 Z2280 112),(R (R Z7552 u116 116) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u119 Z3248 119)⟩,⟨⟨Z1016,Z5712,Z1016,Z1016⟩,⟨(R u96 Z1646 96),Z6620,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R Z7697 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨Z160,Z3791,Z160,Z160⟩,⟨(R Z1090 u81 81),Z5778,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1752,Z6729,Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R (R Z7739 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z379,Z4906,Z379,Z379⟩,⟨(R u96 Z1247 96),(R Z6078 u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1992,Z7099,Z1992,Z1992⟩,Z2866⟩,⟨⟨Z616,Z5137,Z616,Z616⟩,⟨Z1409,Z6298,Z1409,Z1409⟩,⟨Z2178,Z7411,Z2178,Z2178⟩,Z3101⟩,⟨⟨Z777,Z5362,Z777,Z777⟩,⟨(R u32 Z1531 32),Z6492,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,(R (R Z7604 u35 35) u99 99),Z2328,Z2328⟩,Z3335⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1124,Z5851,Z1124,Z1124⟩,⟨(R Z1866 u99 99),(R (R Z6830 u35 35) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2507 113),(R (R Z7779 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4969,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1309,Z6130,Z1309,Z1309⟩,⟨(R u48 Z2047 48),(R Z7160 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2959⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5183,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1451 96),Z6346,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2214 u35 35),(R (R (R Z7456 u35 35) u99 99) u118 118),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3144⟩,⟨⟨Z920,Z5464,Z920,Z920⟩,⟨(R u32 Z1574 32),Z6558,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,Z7651,Z2344,Z2344⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4751,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1173 u55 55),Z5954,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6923 u35 35) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u51 Z2637 51),(R Z7807 u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨Z1347,Z6178,Z1347,Z1347⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7251 u116 116),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2990⟩,⟨⟨Z704,Z5242,Z704,Z704⟩,⟨Z1484,Z6402,Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z7512,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3181⟩,⟨⟨(R u67 Z970 67),Z5608,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1607 96),(R (R Z6590 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z7670,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3615⟩⟩,⟨⟨⟨Z335,Z4802,Z335,Z335⟩,⟨Z1201,Z6036,Z1201,Z1201⟩,⟨Z1950,(R (R Z7002 u35 35) u99 99),Z1950,Z1950⟩,(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨⟨Z565,Z5083,Z565,Z565⟩,⟨Z1374,Z6240,Z1374,Z1374⟩,⟨Z2151,(R Z7327 u118 118),Z2151,Z2151⟩,Z3035⟩,⟨⟨Z740,Z5277,Z740,Z740⟩,⟨Z1507,Z6450,Z1507,Z1507⟩,⟨(R u112 Z2287 112),Z7571,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u119 Z3254 119)⟩,⟨⟨Z1029,Z5724,Z1029,Z1029⟩,⟨(R u96 Z1650 96),Z6642,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R Z7702 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3830,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1095,Z5787,Z1095,Z1095⟩,⟨(R (R Z1762 u66 66) u97 97),Z6756,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),(R (R Z7754 u116 116) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z392,Z4923,Z392,Z392⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6090,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2007,(R (R Z7119 u35 35) u99 99),Z2007,Z2007⟩,(R u113 Z2924 113)⟩,⟨⟨Z622,Z5142,Z622,Z622⟩,⟨(R u32 Z1420 32),Z6308,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z7416,Z2183,Z2183⟩,Z3108⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5381,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1535 32),Z6506,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z7613 u118 118),Z2332,Z2332⟩,Z3393⟩⟩,⟨⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1133,Z5863,Z1133,Z1133⟩,⟨(R Z1870 u116 116),(R (R Z6848 u35 35) u99 99),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2556 113),(R (R (R Z7784 u35 35) u99 99) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z498,Z4985,Z498,Z498⟩,⟨Z1317,Z6140,Z1317,Z1317⟩,⟨(R u112 Z2061 112),(R (R Z7193 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z671,Z5187,Z671,Z671⟩,⟨(R u96 Z1458 96),Z6358,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,(R Z7468 u116 116),Z2227,Z2227⟩,Z3151⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5503,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1579 32),(R (R Z6569 u35 35) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7655 u35 35) u99 99) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3462⟩⟩,⟨⟨⟨Z308,Z4760,Z308,Z308⟩,⟨(R u119 Z1181 119),Z5982,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1925,Z6960,Z1925,Z1925⟩,⟨Z2648,(R Z7821 u116 116),Z2648,Z2648⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5062,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1351,Z6188,Z1351,Z1351⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7260 u35 35) u99 99) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2995⟩,⟨⟨Z715,Z5258,Z715,Z715⟩,⟨Z1488,(R (R Z6415 u35 35) u99 99),Z1488,Z1488⟩,⟨(R u48 Z2259 48),(R (R Z7531 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z990,Z5658,Z990,Z990⟩,⟨(R u32 Z1629 32),(R (R Z6596 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z7686,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4816,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1218 32),Z6044,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1957,(R (R Z7007 u35 35) u99 99),Z1957,Z1957⟩,(R u119 Z2823 119)⟩,⟨⟨Z590,Z5092,Z590,Z590⟩,⟨Z1390,Z6254,Z1390,Z1390⟩,⟨Z2162,(R (R Z7353 u35 35) u99 99),Z2162,Z2162⟩,(R Z3046 u115 115)⟩,⟨⟨Z747,Z5287,Z747,Z747⟩,⟨Z1511,(R (R Z6458 u35 35) u99 99),Z1511,Z1511⟩,⟨Z2305,(R (R Z7579 u35 35) u99 99),Z2305,Z2305⟩,Z3260⟩,⟨⟨(R Z1040 u116 116),Z5743,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u96 Z1654 96),(R (R Z6654 u116 116) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z7709,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3761,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5749,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1712,(R Z6670 u116 116),Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R Z7721 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z357,Z4860,Z357,Z357⟩,⟨(R u96 Z1235 96),Z6054,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,(R Z7026 u116 116),Z1972,Z1972⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z599,Z5106,Z599,Z599⟩,⟨Z1400,(R Z6274 u118 118),Z1400,Z1400⟩,⟨Z2168,(R (R (R Z7364 u35 35) u99 99) u116 116),Z2168,Z2168⟩,Z3052⟩,⟨⟨Z764,Z5304,Z764,Z764⟩,⟨Z1516,(R Z6470 u116 116),Z1516,Z1516⟩,⟨Z2313,(R Z7592 u118 118),Z2313,Z2313⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3860,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1102,Z5813,Z1102,Z1102⟩,⟨Z1834,Z6783,Z1834,Z1834⟩,⟨(R u112 Z2480 112),(R (R (R Z7770 u35 35) u99 99) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z405,Z4932,Z405,Z405⟩,⟨Z1293,Z6104,Z1293,Z1293⟩,⟨(R Z2025 u99 99),(R (R (R Z7139 u35 35) u99 99) u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5147,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1431 32),Z6322,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2188,Z7434,Z2188,Z2188⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z883,Z5422,Z883,Z883⟩,⟨(R u96 Z1556 96),Z6532,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,(R (R Z7634 u35 35) u99 99),Z2337,Z2337⟩,Z3433⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3886,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1146 u118 118),Z5872,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6854 u35 35) u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R (R Z7790 u35 35) u99 99) u118 118),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5020,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1336,Z6158,Z1336,Z1336⟩,⟨(R u112 Z2071 112),(R Z7232 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2983⟩,⟨⟨Z680,Z5213,Z680,Z680⟩,⟨Z1474,Z6370,Z1474,Z1474⟩,⟨Z2238,Z7491,Z2238,Z2238⟩,Z3156⟩,⟨⟨Z936,Z5537,Z936,Z936⟩,⟨(R u96 Z1600 96),(R (R (R Z6577 u35 35) u99 99) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z7661 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3533⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4773,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1188,(R Z6008 u116 116),Z1188,Z1188⟩,⟨Z1932,(R Z6976 u116 116),Z1932,Z1932⟩,⟨(R u113 Z2725 113),(R Z7840 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u67 Z547 67),Z5068,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1357,Z6206,Z1357,Z1357⟩,⟨Z2138,(R Z7272 u116 116),Z2138,Z2138⟩,(R u51 Z3007 51)⟩,⟨⟨Z723,Z5263,Z723,Z723⟩,⟨Z1500,(R Z6428 u116 116),Z1500,Z1500⟩,⟨(R u112 Z2274 112),(R (R Z7537 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3234⟩,⟨⟨Z1005,Z5706,Z1005,Z1005⟩,⟨(R u96 Z1643 96),(R Z6610 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z7694,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨Z1070,Z5759,Z1070,Z1070⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6686 u118 118),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),(R (R (R Z7735 u35 35) u99 99) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z372,Z4902,Z372,Z372⟩,⟨(R u96 Z1242 96),Z6070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1976 u118 118),(R (R Z7073 u35 35) u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2840⟩,⟨⟨Z612,Z5125,Z612,Z612⟩,⟨Z1406,Z6288,Z1406,Z1406⟩,⟨Z2172,(R (R Z7369 u35 35) u99 99),Z2172,Z2172⟩,Z3078⟩,⟨⟨Z773,Z5309,Z773,Z773⟩,⟨(R u32 Z1521 32),Z6482,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R (R (R Z7600 u35 35) u99 99) u118 118),Z2319,Z2319⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z185,Z3864,Z185,Z185⟩,⟨Z1116,Z5834,Z1116,Z1116⟩,⟨Z1857,(R (R Z6809 u35 35) u99 99),Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R (R Z7775 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z475,Z4951,Z475,Z475⟩,⟨(R (R Z1305 u73 73) u81 81),Z6118,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),(R (R Z7144 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2942⟩,⟨⟨Z654,Z5164,Z654,Z654⟩,⟨(R u96 Z1445 96),(R Z6332 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,(R (R Z7453 u35 35) u99 99),Z2205,Z2205⟩,Z3133⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5453,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1560 96),(R Z6548 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R (R Z7643 u35 35) u99 99),Z2341,Z2341⟩,Z3439⟩⟩,⟨⟨⟨Z293,Z4737,Z293,Z293⟩,⟨Z1159,Z5907,Z1159,Z1159⟩,⟨Z1911,(R (R Z6908 u35 35) u99 99),Z1911,Z1911⟩,⟨(R u51 Z2634 51),(R Z7797 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z518,Z5053,Z518,Z518⟩,⟨Z1341,Z6168,Z1341,Z1341⟩,⟨Z2083,(R Z7242 u116 116),Z2083,Z2083⟩,Z2987⟩,⟨⟨Z697,Z5235,Z697,Z697⟩,⟨Z1479,(R Z6382 u118 118),Z1479,Z1479⟩,⟨(R u48 Z2243 48),(R (R Z7503 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3165⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5597,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1604 96),(R (R (R Z6581 u35 35) u99 99) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z7666,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3566⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4785,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u119 Z1193 119),Z6030,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1943,(R (R Z6992 u35 35) u99 99),Z1943,Z1943⟩,Z2750⟩,⟨⟨Z557,Z5072,Z557,Z557⟩,⟨Z1362,Z6222,Z1362,Z1362⟩,⟨Z2144,Z7310,Z2144,Z2144⟩,Z3026⟩,⟨⟨Z737,Z5267,Z737,Z737⟩,⟨Z1504,Z6440,Z1504,Z1504⟩,⟨(R u112 Z2281 112),Z7567,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3250⟩,⟨⟨Z1017,Z5713,Z1017,Z1017⟩,⟨(R u96 Z1647 96),Z6624,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R (R Z7698 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨Z161,Z3827,Z161,Z161⟩,⟨(R (R Z1091 u69 69) u81 81),Z5783,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1755,(R (R Z6739 u35 35) u99 99),Z1755,Z1755⟩,⟨(R u112 Z2472 112),(R (R Z7740 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z382,Z4910,Z382,Z382⟩,⟨Z1254,(R Z6080 u116 116),Z1254,Z1254⟩,⟨(R Z2001 u55 55),(R (R Z7109 u35 35) u99 99),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 Z2876 119)⟩,⟨⟨Z617,Z5138,Z617,Z617⟩,⟨Z1411,Z6302,Z1411,Z1411⟩,⟨Z2179,Z7412,Z2179,Z2179⟩,(R Z3103 u116 116)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5368,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1532 32),(R (R Z6498 u35 35) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z7605,Z2329,Z2329⟩,Z3337⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1126,Z5857,Z1126,Z1126⟩,⟨(R (R Z1867 u99 99) u116 116),Z6836,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u113 Z2508 113),(R (R Z7780 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4970,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1312,(R (R Z6134 u35 35) u99 99),Z1312,Z1312⟩,⟨(R u48 Z2048 48),(R Z7161 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2962⟩,⟨⟨(R Z668 u69 69),Z5184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1452 96),Z6348,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,(R (R Z7458 u35 35) u99 99),Z2218,Z2218⟩,Z3146⟩,⟨⟨Z922,Z5480,Z922,Z922⟩,⟨(R u32 Z1575 32),Z6560,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R (R Z7652 u35 35) u99 99),Z2345,Z2345⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4754,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1175,Z5956,Z1175,Z1175⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6937 u35 35) u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2645,Z7817,Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5059,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1348,Z6182,Z1348,Z1348⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7257 u35 35) u99 99),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2991⟩,⟨⟨Z705,Z5247,Z705,Z705⟩,⟨Z1485,Z6404,Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R (R Z7513 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3182⟩,⟨⟨(R u67 Z979 67),Z5624,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1608 96),(R (R Z6591 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z7675 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3616⟩⟩,⟨⟨⟨Z336,Z4803,Z336,Z336⟩,⟨(R u32 Z1212 32),Z6038,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1951,(R (R (R Z7003 u35 35) u99 99) u116 116),Z1951,Z1951⟩,(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨⟨Z567,Z5086,Z567,Z567⟩,⟨Z1376,Z6246,Z1376,Z1376⟩,⟨Z2154,(R (R Z7334 u35 35) u99 99),Z2154,Z2154⟩,Z3037⟩,⟨⟨Z741,Z5280,Z741,Z741⟩,⟨Z1508,Z6452,Z1508,Z1508⟩,⟨Z2292,(R Z7573 u118 118),Z2292,Z2292⟩,(R u119 Z3255 119)⟩,⟨⟨Z1036,Z5727,Z1036,Z1036⟩,⟨(R u96 Z1651 96),Z6644,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R (R Z7703 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3831,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1096,Z5788,Z1096,Z1096⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6758 u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),(R Z7756 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z395,Z4924,Z395,Z395⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6092,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u119 Z2013 119),(R Z7122 u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u113 Z2927 113)⟩,⟨⟨Z628,Z5143,Z628,Z628⟩,⟨(R u32 Z1424 32),Z6310,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2184,(R Z7417 u116 116),Z2184,Z2184⟩,Z3109⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5389,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1546 96),(R Z6512 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z7616,Z2333,Z2333⟩,Z3394⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1138,Z5865,Z1138,Z1138⟩,⟨Z1871,(R (R Z6849 u35 35) u99 99),Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R (R (R Z7785 u35 35) u99 99) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z501,Z4989,Z501,Z501⟩,⟨Z1322,Z6142,Z1322,Z1322⟩,⟨(R u112 Z2064 112),(R (R Z7206 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z676,Z5189,Z676,Z676⟩,⟨Z1463,(R (R Z6365 u35 35) u99 99),Z1463,Z1463⟩,⟨Z2228,(R Z7476 u116 116),Z2228,Z2228⟩,Z3152⟩,⟨⟨(R Z931 u81 81),Z5505,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1580 32),(R (R Z6570 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z7657 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3510⟩⟩,⟨⟨⟨Z309,Z4761,Z309,Z309⟩,⟨(R u119 Z1184 119),(R (R Z5994 u35 35) u99 99),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1927,Z6961,Z1927,Z1927⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7822 u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R u67 Z543 67),Z5064,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1353,Z6190,Z1353,Z1353⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7262 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2996⟩,⟨⟨Z717,Z5259,Z717,Z717⟩,⟨Z1490,(R (R Z6416 u35 35) u99 99),Z1490,Z1490⟩,⟨(R u48 Z2260 48),(R (R Z7532 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3208 u118 118)⟩,⟨⟨Z991,Z5671,Z991,Z991⟩,⟨(R u32 Z1631 32),(R (R Z6597 u35 35) u99 99),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2388 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3620⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4817,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1219 32),Z6046,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,(R (R Z7008 u35 35) u99 99),Z1959,Z1959⟩,(R u119 Z2827 119)⟩,⟨⟨Z591,Z5093,Z591,Z591⟩,⟨Z1395,(R (R Z6258 u35 35) u99 99),Z1395,Z1395⟩,⟨Z2164,(R Z7356 u116 116),Z2164,Z2164⟩,(R Z3047 u115 115)⟩,⟨⟨Z749,Z5293,Z749,Z749⟩,⟨Z1512,(R (R Z6459 u35 35) u99 99),Z1512,Z1512⟩,⟨Z2306,(R Z7582 u116 116),Z2306,Z2306⟩,Z3264⟩,⟨⟨(R Z1041 u116 116),Z5744,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1655 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z7712 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37736 ok37736)
