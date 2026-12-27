import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29171 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 9371864819434403758126) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 891802896977936420) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731607728) (lf 1107976775717404692) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95117487743109) (lf 7379535378184181071888) (lf 95117487743109) (lf 95117487743109)) (node (lf 168228903354419) (lf 8043744288718243676218) (lf 168228903354419) (lf 168228903354419)) (node (lf 46734814781461) (lf 111061479817290) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 90164517175322) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801155093) (lf 7379481341585722294300) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 725157614459142152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 9076437672385918910476) (lf 138003542139091) (lf 138003542139091)) (node (lf 3350935) (lf 1107975676206022692) (lf 3350935) (lf 3350935))) (node (node (lf 120958896832669) (lf 8043618172535514284062) (lf 120958896832669) (lf 120958896832669)) (node (lf 17114325175) (lf 1098966829294845966) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 6125057700878335901710) (lf 1777825) (lf 1777825)) (node (lf 3227975) (lf 1125997771565662258) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 981891933365026870) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 9297996781644673400884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 1157533967026012198) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131093) (lf 130849266565140) (lf 8121131093) (lf 8121131093))) (node (node (lf 3154255887) (lf 7379400274593406222360) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 9371900864724097204300) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 47834326425623) (lf 135250735710316) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663513274) (lf 1125991174495322138) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 118208171548823) (lf 8855274910680699322396) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 725157614727577612) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 7453223273088327909388) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 9076743930354720194596) (lf 3211543) (lf 3211543))) (node (node (lf 999887088878010510) (lf 8043744273325080887326) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 2105533) (lf 111061479538708) (lf 2105533) (lf 2105533)) (node (lf 1892551) (lf 7453286324582622838798) (lf 1892551) (lf 1892551)) (node (lf 3318163) (lf 135247849947204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370119) (lf 7379382255796850196496) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040468655) (lf 9298077847537477845046) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 1157540564901183538) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 738672809508896790) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113811198828687) (lf 7822320290746845429784) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 9298140911126400680014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 9076437670186895654920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975676) (lf 115455969345562) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31337759301641) (lf 9371927859933582409756) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124061) (lf 1157533965281181708) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 909804095509397516) (lf 8523604047) (lf 8523604047)) (node (lf 3211559) (lf 1071947978161815590) (lf 3211559) (lf 3211559))) (node (node (lf 99517413531813) (lf 8043618178033072422952) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 1157533965952270358) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136355549855912) (lf 9002920913168100835342) (lf 136355549855912) (lf 136355549855912)) (node (lf 3482023) (lf 1098989367538319434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793767399558) (lf 9150296708473952649232) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288670225) (lf 9150566945342316298294) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 141303619682372) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310323415) (lf 945838390623371286) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 82209907429036952849072136) (lf 6715326497336932417564) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 9298276023513268551766) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 747672312182259720) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 9076545771971115532324) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738724379) (lf 9150368773764572102686) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 141296773840910) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 1107962482066817036) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 1098969576329019430) (lf 3391797) (lf 3391797))) (node (node (lf 96218610196615) (lf 9371927868729675431980) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270279) (lf 10805084186) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735783) (lf 7247970324) (lf 140203907735783) (lf 140203907735783)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 981891931620196380) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 9150512897748741242926) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960038027404) (lf 90170758889508) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662515) (lf 909824986230177812) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552868493) (lf 7822320286348798918672) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617462112403) (lf 9150566947541339553850) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 1157560357721391178) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 90167201529882) (lf 2056315) (lf 2056315))) (node (node (lf 1243039680132513813) (lf 8043591149838238384156) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639541) (lf 1157507576733286408) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356811) (lf 891789696731086860) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 891802893421166628) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 9371783745845017919518) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 1157562552718147598) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 738668411462385678) (lf 1990887) (lf 1990887)) (node (lf 3490121) (lf 1107994367903711300) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13356032135) (lf 1144026468625399884) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 9298113875234985246772) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 141298385125414) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 738672804676976662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863553039) (lf 7379409281792660979736) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412517) (lf 9298239989218691383372) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 1157559260625666158) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 111055641018394) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 7527172387765978988572) (lf 118208171532435) (lf 118208171532435)) (node (lf 67624193450011) (lf 725162012774154252) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353243) (lf 9224110704167666089996) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 1107975676206350372) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 9150566932148176764958) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 141303216979988) (lf 1450145) (lf 1450145)) (node (lf 16040911015) (lf 909805195021025294) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 909835983628353606) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110510650499205) (lf 7379400270195359711248) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226767) (lf 8855364996966898057270) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 1157559256599134258) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 9224110709665224228886) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354318991) (lf 7822347312344609701912) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 9372062995410194464846) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798001593970114710) (lf 747672307484540936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 135247849947162) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 6862945487022662680606) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 141296640294924) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 1098955282677530636) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 7748524314949199642662) (lf 3326247) (lf 3326247))) (node (node (lf 98967590600869) (lf 9371909852132142661672) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 141297311383574) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 1071934784022609934) (lf 8389533805) (lf 8389533805)) (node (lf 3228023) (lf 9076897073632771997770) (lf 3228023) (lf 3228023)))) (node (node (node (lf 614413) (lf 7822176171160722800656) (lf 614413) (lf 614413)) (node (lf 11879702697) (lf 9298276005921082507318) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 1157536168196784198) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968363702) (lf 7453376400973216923670) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 114908697059465) (lf 7822131141761518780444) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 9372026973210245202010) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 945830694041976840) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 7453286336677250744356) (lf 1056895) (lf 1056895))) (node (node (lf 6107389979) (lf 7379508364282998194206) (lf 6107389979) (lf 6107389979)) (node (lf 4228309039) (lf 1157516373229092878) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 909805195020632078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 97863783186482) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981531660455) (lf 7379508373079091216430) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 141300800765978) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 891802890870751252) (lf 140203773452495) (lf 140203773452495)) (lf 3277179)))) (node (node (node (node (lf 11074084997) (lf 981891932693938220) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 9150548926545760272430) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197556295) (lf 1098968479837356068) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 111055641018388) (lf 16846315731) (lf 16846315731))) (node (node (lf 112711552966797) (lf 7896134284241535614992) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816619585683) (lf 9372062984415078187066) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269854716114) (lf 1157555960211685458) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 1125990074983677978) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447000599) (lf 7527091322972686172188) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 141296371531784) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051474) (lf 675616917167456268) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260681) (lf 9224263839749136498724) (lf 3260681) (lf 3260681))) (node (node (lf 52228882915343) (lf 9298077834343338311710) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 90170758299668) (lf 1564861) (lf 1564861)) (node (lf 958573) (lf 9224110705267177717774) (lf 958573) (lf 958573)) (node (lf 3277139) (lf 1107996566926999620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 963886881576763476) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189316623) (lf 9372080995515052818484) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1157560355305472038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576181) (lf 1098960780235325462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863667727) (lf 7822176175558769311768) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 9372081008709192351820) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 1157562559563251828) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019261) (lf 134148203773978) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7895918115861830975622) (lf 9371864809538799108124) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001394393267) (lf 738678858970333196) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353229) (lf 747674511205515276) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 9224471005331995918372) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 9372080983420424912926) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 141297310711830) (lf 1630403) (lf 1630403)) (node (lf 16175128777) (lf 1107963581578117134) (lf 16175128777) (lf 16175128777)) (node (lf 3244399) (lf 9224317901636362715206) (lf 3244399) (lf 3244399)))) (node (node (node (lf 92919001391241) (lf 6641539514444890226704) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458745999) (lf 7896161326730020814902) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 141300532297796) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537855774774) (lf 747680008763654166) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 26939175854093) (lf 9371909843336049639448) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258007) (lf 9298140914424935563348) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 6125057697579801018376) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227999) (lf 6567788577942053109796) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 972865490711134344) (lf 6862963501421172195358) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 1157559254048997388) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 891789699281633292) (lf 17114587351) (lf 17114587351)) (node (lf 3506473) (lf 7748542329347709157414) (lf 3506473) (lf 3506473))) (node (node (lf 1368103) (lf 8043618180232095678508) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 1107974029086474262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792233005) (lf 9076897040647423164430) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342711) (lf 1108000964973789266) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8043699252721969889338) (lf 11879686289) (lf 11879686289)) (node (lf 133605361344659) (lf 1157555959406379078) (lf 133605361344659) (lf 133605361344659)) (node (lf 9372058511608756486326) (lf 9076707893861119770646) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7674638256168252850312) (lf 9150296715071022415900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 9372063014101892137072) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626206978123) (lf 9076707886164538376200) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105599) (lf 9076599815166644076580) (lf 2105599) (lf 2105599))) (node (node (lf 51129237069845) (lf 8043600158137004769310) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 891801246435426318) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 7453160223793056235534) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 1125997771565334578) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 9150404811357684154414) (lf 1384489) (lf 1384489)) (node (lf 119860593516738) (lf 17247862810) (lf 119860593516738) (lf 119860593516738)) (node (lf 1144046262788341934) (lf 1107975676205760532) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3441021)))) (node (node (node (node (lf 10134560903) (lf 1116999922052169780) (lf 10134560903) (lf 10134560903)) (node (lf 1523884) (lf 9372062977818008420398) (lf 1523884) (lf 1523884)) (node (lf 114912858300615) (lf 1157522971909570598) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 108858899480596) (lf 2007157) (lf 2007157))) (node (node (lf 918828892453707908) (lf 9298275985030361579536) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 837769598330101906) (lf 9372081006510169096264) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134155184283858) (lf 130852689133676) (lf 134155184283858) (lf 134155184283858)) (node (lf 1702429936633724986) (lf 945847186716147738) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1252047979033116695) (lf 9371765730346996776988) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 1157555955245629448) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 1125976880844062732) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 9076707901557701165092) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550765582) (lf 9150512888952648220702) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 10805084180) (lf 2105535) (lf 2105535)) (node (lf 958501) (lf 9002758783581515202574) (lf 958501) (lf 958501)) (node (lf 3424597) (lf 1108000964973576260) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188989886728962057) (lf 1135026965952036954) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 61026049777679) (lf 9297996782744185028662) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 141299190104114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863572) (lf 738672806824542230) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 96217938927759) (lf 7379517368183718068248) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859460787) (lf 9298122896727891165262) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164759) (lf 630578719186059272) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 945864778902454298) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7896026205551422750854) (lf 8043744272225569259548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16845856947) (lf 801729253753634828) (lf 16845856947) (lf 16845856947)) (node (lf 8523604059) (lf 801717706734059532) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 891803990382641190) (lf 3490079) (lf 3490079))) (node (node (lf 1319057) (lf 7379517376979811090472) (lf 1319057) (lf 1319057)) (node (lf 5704851525) (lf 1157516373765963798) (lf 5704851525) (lf 5704851525)) (node (lf 16712081577) (lf 9224263827654508593166) (lf 16712081577) (lf 16712081577)) (node (lf 3342703) (lf 9076897071433748742214) (lf 3342703) (lf 3342703)))) (node (node (node (lf 6198790635083801870468) (lf 7600770206279531741200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 8855401025763917086774) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 17247862852) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 7453286328980669349910) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 44533509398537) (lf 6198817663272125448220) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 9298140915524447191126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 8781388844198808289288) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711701987074490430) (lf 7748380198661611896868) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2080612379) (lf 7600842271570151194654) (lf 2080612379) (lf 2080612379)) (node (lf 12685058205) (lf 1157562552583929868) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 9076707888363561631756) (lf 17114587295) (lf 17114587295)) (node (lf 3227955) (lf 945847188461338662) (lf 3227955) (lf 3227955))) (node (node (lf 161631296618535) (lf 9371873825534146887724) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 90170758299674) (lf 1646665) (lf 1646665)) (node (lf 62129856700463) (lf 82470620020756) (lf 62129856700463) (lf 62129856700463)) (node (lf 3449251) (lf 1126035154961088620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 7379508356586416799760) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 9371873833230728282170) (lf 16174686353) (lf 16174686353)) (node (lf 8929206032956583854226) (lf 1157560357452955718) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259286072) (lf 1107967979624955926) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14161436819) (lf 8043537106642709839900) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 141303216980001) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 6124958620587021942796) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 945846087204765732) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 7527109338470707314718) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 1157540562485264398) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 78069889187854) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 909824988512075826) (lf 3547567) (lf 3547567))) (node (node (lf 92919941079177) (lf 9371783754641110941742) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 141303753916442) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946257) (lf 945847186716147732) (lf 62129856946257) (lf 62129856946257)) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 7822347324439237607470) (lf 11342766217) (lf 11342766217)) (node (lf 120960239378634) (lf 1157533966891794468) (lf 120960239378634) (lf 120960239378634)) (node (lf 16577896691) (lf 1125991174495322132) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787525) (lf 8043618164838932889616) (lf 112709673787525) (lf 112709673787525)) (node (lf 168229171789875) (lf 9298122885732774887482) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 141300801044554) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 891802890870751258) (lf 16712114393) (lf 16712114393))) (node (node (lf 46732801187861) (lf 8043564128240474112028) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 1157503178686709768) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 747674506507747340) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 1125990074983940132) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853224588) (lf 8855274911780210950174) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 1107974028549603342) (lf 12819226783) (lf 12819226783)) (node (lf 2105553) (lf 738668408778031118) (lf 2105553) (lf 2105553)) (node (lf 3260743) (lf 909835981346619460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 1144021519950659638) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 7822320306140008218676) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717255) (lf 1157536166049300518) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131061) (lf 134148204101652) (lf 8121131061) (lf 8121131061))) (node (node (lf 5301739535) (lf 7895909108658213191704) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 9298122895628379537484) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 141303753916524) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663316666) (lf 97861098684442) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118207768879239) (lf 9150422815860589019164) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622809) (lf 1157503178955145228) (lf 16711622809) (lf 16711622809)) (node (lf 8389369885) (lf 738667311950757900) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 9224317882944665042980) (lf 3293463) (lf 3293463))) (node (node (lf 999903581619609750) (lf 8855401012569777553438) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1515697) (lf 141301337702420) (lf 1515697) (lf 1515697)) (node (lf 1892519) (lf 801718806245687310) (lf 1892519) (lf 1892519)) (node (lf 3375457) (lf 137447141638212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110512261111943) (lf 7895891089861657165840) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 9371864823832450269238) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 97867340283954) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 8781388851895389683734) (lf 2023543) (lf 2023543))) (node (node (lf 783713206245908614) (lf 7896107267041817853976) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098981675520925874) (lf 9371927887421373104206) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061571222) (lf 74774038609928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 1108000964973576218) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107210772) (lf 9372026939125384740892) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 909815644810723340) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 945832893065232396) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 1098969576328691750) (lf 3227943) (lf 3227943))) (node (node (lf 95119098552453) (lf 7822320299542938452008) (lf 95119098552453) (lf 95119098552453)) (node (lf 179225630408775) (lf 1157536164975558678) (lf 179225630408775) (lf 179225630408775)) (node (lf 131956832010408) (lf 9076707889463073259534) (lf 131956832010408) (lf 131956832010408)) (node (lf 3506545) (lf 1107996566927278154) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7379454317793767399556) (lf 9297870661063897497616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703081) (lf 9298140897932261146678) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 135250735710276) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310323383) (lf 82470620397590) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 82209907429036952849055752) (lf 6862900449926877265948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669463) (lf 9372062999808240975958) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 801715505026449416) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099197104318) (lf 9224119724561060380708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3959676955) (lf 9297942726354516951070) (lf 3959676955) (lf 3959676955)) (node (lf 4228341807) (lf 738678859104550926) (lf 4228341807) (lf 4228341807)) (node (lf 729169) (lf 1125976880844734476) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 1107976775717978150) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360903) (lf 9372026947921477763116) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 108862456250394) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735759) (lf 747687700647411732) (lf 140203907735759) (lf 140203907735759)) (lf 3195259)))) (node (node (node (node (lf 1597587) (lf 878304192522305566) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 9298086850338686091310) (lf 12416524453) (lf 12416524453)) (node (lf 120960239378572) (lf 141298250907684) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846348531) (lf 97863783038996) (lf 16846348531) (lf 16846348531))) (node (node (lf 95118293049477) (lf 7896107262643771342864) (lf 95118293049477) (lf 95118293049477)) (node (lf 133602945179827) (lf 9298140900131284402234) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400518164) (lf 1157562556744679498) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979483) (lf 1071946878649925658) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1237015) (lf 9371756723147742019612) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 738678858701897736) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855819) (lf 909804095509004300) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 8781541981979301953572) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870935) (lf 7896107270340352737310) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 141297310679060) (lf 516145) (lf 516145)) (node (lf 1892547) (lf 8781388847497343172622) (lf 1892547) (lf 1892547)) (node (lf 3162451) (lf 945866977925742660) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 981897981551394894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 9371909858729212428340) (lf 12684992653) (lf 12684992653)) (node (lf 122609439662223) (lf 1157555957258895398) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852433461) (lf 747680004065935382) (lf 7852433461) (lf 7852433461))) (node (node (lf 3154370575) (lf 7822131139562495524888) (lf 3154370575) (lf 3154370575)) (node (lf 64324987412501) (lf 9372026965513663807564) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 1157560360137310318) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 115454224400410) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118209782210711) (lf 7822320292945868685340) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 1157507577001721868) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 747674508521160716) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 1125990074984267812) (lf 3473689) (lf 3473689))) (node (node (lf 270367) (lf 9298140884738121613342) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 141303619682324) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 945833992576860174) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92919001325701) (lf 8043483056850111528976) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583343) (lf 9150512902146787754038) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 1157560356110778418) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 747680006079299606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837191354310790) (lf 7896161310237346398232) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 9372081009808703979598) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 74771354304520) (lf 8120901719) (lf 8120901719)) (node (lf 69827243729007) (lf 137447141638170) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 119307280507017) (lf 7379454321087469649950) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 1071945231396356108) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 1107962482066489356) (lf 17114587355) (lf 17114587355)) (node (lf 3408169) (lf 891803992932794406) (lf 3408169) (lf 3408169))) (node (node (lf 94569275629700) (lf 9372026945722454507560) (lf 94569275629700) (lf 94569275629700)) (node (lf 113812943986823) (lf 1157555956185153558) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930637) (lf 1098956382189486094) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 9224471026222716846154) (lf 3252619) (lf 3252619)))) (node (node (node (lf 221199) (lf 9371720687753653223440) (lf 221199) (lf 221199)) (node (lf 11879702673) (lf 9372062982216054931510) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 1157540566243360838) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968232630) (lf 891795196839772182) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 97316510998665) (lf 7895918118056491204636) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968418983) (lf 9372063002007264231514) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711884953) (lf 74774039003144) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 7748434241857140441124) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 8043591150937750011934) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 1157522970298957838) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 78072573493262) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1071954575231582258) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583082487942) (lf 7600869301964008489006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 981897982156300482) (lf 115459526115354) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140203773452463) (lf 909817289648668692) (lf 140203773452463) (lf 140203773452463)) (lf 3342715)))) (node (node (node (node (lf 11074117765) (lf 981891932828155950) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 9371909855430677545006) (lf 12550791341) (lf 12550791341)) (node (lf 43435743043599) (lf 1157559255659610148) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 115454224400404) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907479523460) (lf 9150512881256066826256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 9372080998813587701818) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960776315090) (lf 1157559258746617938) (lf 120960776315090) (lf 120960776315090)) (node (lf 1702429936701104218) (lf 91264028819482) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 47832447049751) (lf 7896026204447548293148) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 891801246032773128) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967399051466) (lf 747674506507796492) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408145) (lf 7748542328248197529636) (lf 3408145) (lf 3408145))) (node (node (lf 52231030431771) (lf 7896134291938117009438) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 141298250317844) (lf 1564857) (lf 1564857)) (node (lf 892997) (lf 747675608032788494) (lf 892997) (lf 892997)) (node (lf 3293523) (lf 1126010965704917060) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926016521) (lf 1117009268907638868) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026184060967) (lf 7896044233139708969014) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 1125991177113255974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 1107967979624284182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87420906365063) (lf 7600842268271616311320) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 8043744299713359953998) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 1126035157578367094) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366109) (lf 135247849619482) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7896026205551489900690) (lf 8043708243428550230044) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845873339) (lf 1157515273583230988) (lf 16845873339) (lf 16845873339)) (node (lf 14832738461) (lf 9076545758776975998988) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 9224480012531250675748) (lf 3440925) (lf 3440925))) (node (node (lf 1319071) (lf 7600842277067709333544) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 738678859641421846) (lf 1663171) (lf 1663171)) (node (lf 16711999657) (lf 891790798793261070) (lf 16711999657) (lf 16711999657)) (node (lf 3260783) (lf 1098987168515063878) (lf 3260783) (lf 3260783)))) (node (node (node (lf 110511187435657) (lf 6715326490739862650896) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715618958) (lf 9150539923744552026166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 141300800766020) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672243) (lf 8781397859094644441110) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 26939175854089) (lf 9298140881439586730008) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633159703) (lf 9372026969911710318676) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 738665110243147784) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634747966) (lf 747687702660694052) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 972878685320454294) (lf 8043555122140730982430) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 1107974028415385612) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 9002902897670079692812) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 909818391442309158) (lf 3522857) (lf 3522857))) (node (node (lf 30239724216359) (lf 7600977387255553949740) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 1157560354231730198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 9224480000436622770190) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1126015363751706706) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1946296333) (lf 9150368766067990708240) (lf 1946296333) (lf 1946296333)) (node (lf 16174686381) (lf 9298077849736501100602) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056162730178) (lf 1098987171535028294) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 9224281846451064619030) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 9297870667660967264284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 9372081028500401651824) (lf 135802505322647) (lf 135802505322647)) (node (lf 67626206978075) (lf 1098953083654602760) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 9224173767756588924964) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025421) (lf 9297978755151535980574) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 1157533965415399438) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 675618016679084046) (lf 1826977) (lf 1826977)) (node (lf 3473729) (lf 891810590002561074) (lf 3473729) (lf 3473729))) (node (node (lf 22542605918217) (lf 7600896323561772761134) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 141303216979994) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 1125990074983677972) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3473789)))) (node (node (node (node (lf 11208302727) (lf 1135014320561684532) (lf 11208302727) (lf 11208302727)) (node (lf 1523886) (lf 9372080992216517935150) (lf 1523886) (lf 1523886)) (node (lf 114912858300559) (lf 91270270189606) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 1098987168514752532) (lf 8389599349) (lf 8389599349))) (node (node (lf 7527046286980976582788) (lf 9372080975723843518480) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1089973376620331187) (lf 8855365009061525962828) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134155184308437) (lf 141303216980076) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204578660539) (lf 91266713174042) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421443301523) (lf 7600896313666168111132) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 1157559253780561928) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 6125057699778824273932) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 9224281854147646013476) (lf 3522833) (lf 3522833))) (node (node (lf 105014031999119) (lf 9371873817837565493278) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 17247535124) (lf 1548473) (lf 1548473)) (node (lf 565285) (lf 9076545759876487626766) (lf 565285) (lf 565285)) (node (lf 3359063) (lf 1126015363751493700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92918464454791) (lf 1144034165206794330) (lf 92918464454791) (lf 92918464454791)) (node (lf 61027123585039) (lf 7896107283534492270646) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092016033906830) (lf 891810593559330866) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863540) (lf 7305649325995941199894) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 113811198713999) (lf 7527091320773662916632) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573477) (lf 9371909873022863589454) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068439) (lf 6051171642093026263048) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067245789) (lf 108858899480602) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1253401) (lf 8855419025868775440412) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 88520081833996) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376087583) (lf 8781451896792614846476) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 909818389160558630) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 7896026211044618059816) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 1157522970835828758) (lf 5704884293) (lf 5704884293)) (node (lf 16174882985) (lf 7748542316153569624078) (lf 16174882985) (lf 16174882985)) (node (lf 3408241) (lf 9224471024023693590598) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7379382255801213173892) (lf 7895918111459421437968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703087) (lf 9150548930943806783542) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 130852689133636) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 801723204292198422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82208726765350394861289480) (lf 6346391615862070296604) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107957927) (lf 9371927891819419615318) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 9076536749378697986056) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889967) (lf 747687705345048612) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 32437673631771) (lf 7822203200455068467230) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 141296773791758) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 945832894810177548) (lf 778329) (lf 778329)) (node (lf 3277107) (lf 9002956955159259398182) (lf 3277107) (lf 3277107))) (node (node (lf 161631833489447) (lf 8043735273822407524396) (lf 161631833489447) (lf 161631833489447)) (node (lf 40136939708425) (lf 91270269943834) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438094895) (lf 91262015455252) (lf 69826438094895) (lf 69826438094895)) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 7379517363785671557136) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 7896161328929044070458) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1126008769299300422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125068344) (lf 1125982378402873366) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 115460667523219) (lf 8043555121041219354652) (lf 115460667523219) (lf 115460667523219)) (node (lf 9076653869361651925142) (lf 137449759055994) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694811) (lf 639588117464072204) (lf 67626072694811) (lf 67626072694811)) (node (lf 3252619) (lf 90167201792036) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 7600896314765679738910) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 88520216379406) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 78072573542414) (lf 1810593) (lf 1810593)) (node (lf 3178821) (lf 8781560004074392862770) (lf 3178821) (lf 3178821))) (node (node (lf 11342766245) (lf 7600977388355065577518) (lf 11342766245) (lf 11342766245)) (node (lf 59928551710733) (lf 141304022384666) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242032) (lf 91266713174036) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3383707))))) (node (node (node (node (node (lf 1597573) (lf 981891931351760920) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 7896134300734210031662) (lf 97318121808009) (lf 97318121808009)) (node (lf 114362968260748) (lf 909817295487451172) (lf 114362968260748) (lf 114362968260748)) (node (lf 16846332147) (lf 97861098684436) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293082253) (lf 9371783738148436525072) (lf 95118293082253) (lf 95118293082253)) (node (lf 168229171806259) (lf 9371909862027747311674) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327672045589) (lf 1157555959674814538) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114361) (lf 909817289648668698) (lf 16712114361) (lf 16712114361))) (node (node (lf 1243039678521868309) (lf 7379508363183486566428) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 141296371138568) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066955) (lf 801717702841499660) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 7453376408669798318116) (lf 3449251) (lf 3449251))) (node (node (lf 990895282853224588) (lf 9150422816960100646942) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 1157560353694859278) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 7305649321597894688782) (lf 1712289) (lf 1712289)) (node (lf 3293511) (lf 945864778902454340) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 981891933633462330) (lf 11208417415) (lf 11208417415)) (node (lf 11879686285) (lf 9371864822732938641460) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 1157540564095877158) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 135247849947156) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25840603766799) (lf 8043483061248158040088) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834773) (lf 8855419052257054507084) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426780905495) (lf 137449758998636) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045111048782010) (lf 97863783039002) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 118209782161559) (lf 9297996768450533867548) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 88520081440780) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 8781388846397831544844) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 1071946878650515492) (lf 3326231) (lf 3326231))) (node (node (lf 999903581619609742) (lf 9371909846634584522782) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515681) (lf 10805411860) (lf 1515681) (lf 1515681)) (node (lf 16577847527) (lf 9002812826777043746830) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 1108016358136594500) (lf 3408225) (lf 3408225)))) (node (node (node (lf 84122371432581) (lf 5829873768000938803216) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419407) (lf 7896134305132256542774) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 141299190431794) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 9002749780780306956310) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927828394321764486) (lf 8043681219631762702360) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296319140) (lf 9372026966613175435342) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 675614718144200712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606779068) (lf 130849266565146) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 84628054252200188107210760) (lf 9372080982320913285148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 945844441829752844) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 76973062258700) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 1107976775717650470) (lf 3260711) (lf 3260711))) (node (node (lf 99517145063557) (lf 9371864816135868874792) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167279687) (lf 1157540563022135318) (lf 179226167279687) (lf 179226167279687)) (node (lf 136354878521512) (lf 945833994321805326) (lf 136354878521512) (lf 136354878521512)) (node (lf 3539313) (lf 1126010965705195594) (lf 3539313) (lf 3539313)))) (node (node (node (lf 122893) (lf 9371657637358869921808) (lf 122893) (lf 122893)) (node (lf 7583703057) (lf 9150666024534118629430) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 141303753916484) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 1098960780235669526) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724190736521) (lf 7379409283991684235292) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841255) (lf 9372081014206750490710) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 7453286321284087955464) (lf 14564368537) (lf 14564368537)) (node (lf 9445881518900173848766) (lf 801730898189238308) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6107160603) (lf 9371729702649489375262) (lf 6107160603) (lf 6107160603)) (node (lf 4228341791) (lf 1157515273717448718) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 801718802353127438) (lf 1056857) (lf 1056857)) (node (lf 3359031) (lf 1125991174495895590) (lf 3359031) (lf 3359031))) (node (node (lf 127005875364007) (lf 9298276000423524368428) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819656) (lf 141300532297754) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735727) (lf 801730896981164052) (lf 140203907735727) (lf 140203907735727)) (lf 3219847)))) (node (node (node (node (lf 106662426886276) (lf 981891931754414110) (lf 106662426886276) (lf 106662426886276)) (node (lf 11342749833) (lf 9371873826633658515502) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 1071946882073083940) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1071954575231434772) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093893) (lf 8043681215233716191248) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816485367955) (lf 9371927876426256826426) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704738771155) (lf 115459526328402) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 1098968476816801818) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 6863008536317934354460) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 747686057956655112) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675210) (lf 76973061865484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 9002902910864219226148) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915351) (lf 8043681222930297585694) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 10804740116) (lf 466993) (lf 466993)) (node (lf 1990851) (lf 9002749776382260445198) (lf 1990851) (lf 1990851)) (node (lf 3195219) (lf 111057922768964) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 1135020368882270286) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 9298140896832749518900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532684431) (lf 1157559255793827878) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320629) (lf 82467935698966) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301854223) (lf 8043492068447412797464) (lf 5301854223) (lf 5301854223)) (node (lf 64324987297813) (lf 9298276018015710412876) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 1157562559160598638) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084829) (lf 7248314394) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 118209782145159) (lf 8043681221830785957916) (lf 118209782145159) (lf 118209782145159)) (node (lf 11585104751533025091634) (lf 88520081489932) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832804045) (lf 7305658327697637818380) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 9076870031144286797860) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 9371927861033094037534) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 141303753916436) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 78072573886478) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 9076707920249398837318) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 9371648630159615164432) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452239) (lf 9298086854736732602422) (lf 16040452239) (lf 16040452239)) (node (lf 16174948559) (lf 1157562555134066738) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537923153974) (lf 7305658333195195957270) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1187857) (lf 8043744270026546003992) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9371909876321398472788) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 74774038659080) (lf 5973401625) (lf 5973401625)) (node (lf 69827243663455) (lf 1099009158747635738) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 119309428007049) (lf 7822176178857304195102) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107741) (lf 1157555955514064908) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 1125976880844406796) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 9002902911963730853926) (lf 3424553) (lf 3424553))) (node (node (lf 98967322140804) (lf 9372080988917983051816) (lf 98967322140804) (lf 98967322140804)) (node (lf 118210990497927) (lf 1098966829831716886) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 1107963581578444814) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277175) (lf 9224480033421971603530) (lf 3277175) (lf 3277175)))) (node (node (node (lf 614415) (lf 7822203192758487072784) (lf 614415) (lf 614415)) (node (lf 16174686383) (lf 9372080996614564446262) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 108862456561734) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 909809595349286934) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114908697043081) (lf 8043492070646436053020) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418967) (lf 9372081016405773746266) (lf 135801968418967) (lf 135801968418967)) (node (lf 9150562459341049888920) (lf 1098953083654275080) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 801730900873592868) (lf 1056889) (lf 1056889))) (node (node (lf 15944730714125) (lf 6863008537417445982238) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341879) (lf 88520216051726) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 1107963581577723918) (lf 1827033) (lf 1827033)) (node (lf 3375425) (lf 1098976173398458418) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981128999046) (lf 7600878309163263246382) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113263389532354) (lf 141301337702426) (lf 113263389532354) (lf 113263389532354)) (node (lf 140203773255855) (lf 90167201529876) (lf 140203773255855) (lf 140203773255855)) (lf 3391869)))) (node (node (node (node (lf 90169349832837) (lf 954870335466537012) (lf 90169349832837) (lf 90169349832837)) (node (lf 12483674284) (lf 9372026949020989390894) (lf 12483674284) (lf 12483674284)) (node (lf 61028197556239) (lf 1125990077601628196) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 7248314388) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095555379332) (lf 9371873810140984098832) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133602945163411) (lf 9371864833728054919240) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269854716114) (lf 1157560358258262098) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306041455445753914) (lf 891803990382395418) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1252047977422454807) (lf 8043600157037493141532) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 1157533965012746248) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241098) (lf 76970377560076) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3440913) (lf 909817291930681380) (lf 3440913) (lf 3440913))) (node (node (lf 52228882882575) (lf 8043708244528061857822) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 91270269943828) (lf 1564849) (lf 1564849)) (node (lf 892965) (lf 7453232281387094294542) (lf 892965) (lf 892965)) (node (lf 3342675) (lf 115455969345604) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926082057) (lf 981902379597906006) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 8043618185729653817398) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 1157562554328760358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028021) (lf 6125057705276382412822) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 96216999387271) (lf 7822203197156533583896) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025331) (lf 8855401038958056620110) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 1157562559697469558) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 137447141310490) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026202252887867526) (lf 9371873816738053865500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325107) (lf 747686058225090572) (lf 12819325107) (lf 12819325107)) (node (lf 6376087639) (lf 801717704049704972) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 801731997700866086) (lf 3359007) (lf 3359007))) (node (node (lf 1319069) (lf 7822203205952626606120) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 1157515274254319638) (lf 1728707) (lf 1728707)) (node (lf 15503794345) (lf 9002902898769591320590) (lf 15503794345) (lf 15503794345)) (node (lf 3285391) (lf 1107994367904022598) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261177481) (lf 6862900443329807499280) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719405) (lf 9371900852629469298742) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 141301337702468) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538391) (lf 9076545764274534137878) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 26939175837705) (lf 9372026936926361485336) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 9372081013107238862932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 7453223270889304653832) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 7305658340891777351716) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7969822190145161576584) (lf 6862972508620426952734) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 1157560353560641548) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 9076689873965052117004) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 9076707902657212792870) (lf 3391789) (lf 3391789))) (node (node (lf 1324087980348211239) (lf 8043699245025388494892) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 1125988427595989014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574799) (lf 738672804676943892) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408249) (lf 1108019656671527020) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5167521805) (lf 9297942718657935556624) (lf 5167521805) (lf 5167521805)) (node (lf 11879653521) (lf 8043708259921224646714) (lf 11879653521) (lf 11879653521)) (node (lf 8043744303020015894674) (lf 1157559257941311558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 1071939182069121046) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 9371657643955939688476) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 9372081032898448162936) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626341195803) (lf 639588114645499916) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105593) (lf 891802890871013412) (lf 2105593) (lf 2105593))) (node (node (lf 51129237069837) (lf 9371765731446508404766) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325111) (lf 1157536164438687758) (lf 12819325111) (lf 12819325111)) (node (lf 1810649) (lf 9076473702282449567758) (lf 1810649) (lf 1810649)) (node (lf 3506497) (lf 9002902918560800620594) (lf 3506497) (lf 3506497))) (node (node (lf 10920724719606218145800) (lf 8043618181331607306286) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535388921925) (lf 141303619682330) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788145326) (lf 91264028819476) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506557)))) (node (node (node (node (lf 13355786375) (lf 1144021519816441908) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 141298384797734) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 111057922768916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 5829873772398985314328) (lf 1171471) (lf 1171471)) (node (lf 1089971177462849682) (lf 9298086866831360507980) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 134151224066156) (lf 1761367) (lf 1761367)) (node (lf 138005018534075) (lf 1098969576328445978) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 100615582834835) (lf 7896044218846057807900) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622837) (lf 1107974028146950152) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 738667309266403340) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 945846088949710884) (lf 3178773) (lf 3178773))) (node (node (lf 122606218043535) (lf 7896161313535881281566) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548465) (lf 108862456250388) (lf 1548465) (lf 1548465)) (node (lf 1958119) (lf 9224119712466432475150) (lf 1958119) (lf 1958119)) (node (lf 3424599) (lf 130849266565188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110510650499207) (lf 1144046259834699888) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702695) (lf 9371846809433940754486) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 1157533967831318578) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 7453223278585886048278) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 113810124955783) (lf 9371765728147973521432) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025317) (lf 8855419053356566134862) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 639585918440816648) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 1126008766681628698) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 9150566931048665137180) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124085) (lf 141296639967244) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 9224173754562449391628) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 945847186716393510) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 9371765736944066543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 88520752922646) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711753897) (lf 909805197302775822) (lf 16711753897) (lf 16711753897)) (node (lf 3441009) (lf 9224480031222948347974) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7379454313395251101828) (lf 8043492064049366286352) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288702993) (lf 9298122883533751631926) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 141303216980036) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 891795194289618966) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907356971112272592904) (lf 6420178592157042720796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 9150666042126304673878) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 9224110701968642834440) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889919) (lf 8781397866791225835556) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50029859676187) (lf 8043564129339985739806) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 1157507577135939598) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 1071933684510982156) (lf 778321) (lf 778321)) (node (lf 3309875) (lf 9076743931454231822374) (lf 3309875) (lf 3309875))) (node (node (lf 161631833538599) (lf 8855419034664868462636) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460473106039095304) (lf 141298384551962) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1648386740367253550) (lf 97859890528276) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3506553))) (node (node (node (lf 42334217707533) (lf 7896026197850478526480) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 8043735281518988918842) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 1157562556476244038) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 747687700647411738) (lf 16712130805) (lf 16712130805))) (node (node (lf 29139004497941) (lf 9371720694350722990108) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 725156514947497992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 67626072629275) (lf 7453124193896525578252) (lf 67626072629275) (lf 67626072629275)) (node (lf 3285391) (lf 1071946878650187812) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 7822257243650597011486) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 141296774512654) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 1098956382188814350) (lf 1777873) (lf 1777873)) (node (lf 3342661) (lf 9224281861844227407922) (lf 3342661) (lf 3342661))) (node (node (lf 11879653543) (lf 8043699246124900122670) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 90170758561828) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323012656) (lf 1071947978161569812) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3441023))))) (node (node (node (node (node (lf 1204359) (lf 878288799225069596) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 8043708253324154880046) (lf 11879653541) (lf 11879653541)) (node (lf 990906280989769868) (lf 1157540563961659428) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662547) (lf 891810587452260372) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479126669) (lf 7527172381168909221904) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816619602099) (lf 8855419042361449857082) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 1157559258209747018) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812229816) (lf 945846087204503578) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243039680132481045) (lf 7822230220953321111580) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639449) (lf 725162012505718792) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356819) (lf 76970377510924) (lf 138003676356819) (lf 138003676356819)) (node (lf 3482023) (lf 7748524313849688014884) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 9297996769550045495326) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1125988427059118094) (lf 17114325151) (lf 17114325151)) (node (lf 9445732885817342951584) (lf 7453223274187839537166) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342663) (lf 108858899480644) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 981894683016511560) (lf 13355901063) (lf 13355901063)) (node (lf 12684992677) (lf 8043708256622689763380) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 91270270517286) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566517) (lf 137447141638164) (lf 8389566517) (lf 8389566517))) (node (node (lf 43432789811215) (lf 6862900447727854010392) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 9298140910026889052236) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 141304022384748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052310303523002) (lf 108856349327386) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 100615985488019) (lf 9371783744745506291740) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624059232283) (lf 141296639574028) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853197) (lf 9076536751577721241612) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 1098968476817391652) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627843072142) (lf 8855419026968287068190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 17247862804) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 891790796243107854) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 7748542346939895201862) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92918464454789) (lf 6862891436130552741904) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040452263) (lf 8043708257722201391158) (lf 16040452263) (lf 16040452263)) (node (lf 7583965201) (lf 1157555958064201778) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 9076536757075279380502) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837190414786694) (lf 9371864807339775852568) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675319574692) (lf 9298276019115222040654) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061472918) (lf 738665108095582216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609204125884) (lf 134148204101658) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 84628054252200188107194376) (lf 6420223629252828135454) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 1157540562351046668) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 1071933684510654476) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 1125991174495567910) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499013) (lf 7896134297435675148328) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167328839) (lf 88520753250326) (lf 179226167328839) (lf 179226167328839)) (node (lf 136355549610152) (lf 9076743918260092289038) (lf 136355549610152) (lf 136355549610152)) (node (lf 3211639) (lf 9003083075740035301450) (lf 3211639) (lf 3211639)))) (node (node (node (lf 221197) (lf 6420223621556246741008) (lf 221197) (lf 221197)) (node (lf 11879702701) (lf 9372026953419035902006) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 141304022384708) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363734) (lf 1107967979624628246) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 97316511015049) (lf 7600770212876601507868) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015642841239) (lf 9298239996915272777818) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 801715507710803976) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 50031738740763) (lf 6862999530218191224862) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 747686058359308302) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 78069889138702) (lf 729121) (lf 729121)) (node (lf 3522871) (lf 909824986230325298) (lf 3522871) (lf 3522871))) (node (node (lf 819750800968704134) (lf 9372080991117006307372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663051) (lf 111061479538714) (lf 1663051) (lf 1663051)) (node (lf 132507191861423) (lf 90164517175316) (lf 132507191861423) (lf 132507191861423)) (lf 3244411)))) (node (node (node (node (lf 9463472261) (lf 981891932425502760) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 9371900848231422787630) (lf 12416524425) (lf 12416524425)) (node (lf 44535523106831) (lf 1157555957124677668) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 1125997771565187092) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835717) (lf 9371864802941729341456) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602810945683) (lf 9372026955618059157562) (lf 133602810945683) (lf 133602810945683)) (node (lf 134705007206611) (lf 141301337915474) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731871803) (lf 1107975676205760538) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 7379517370382741323804) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 88519813398536) (lf 8120639513) (lf 8120639513)) (node (lf 999920078253867210) (lf 675616914483101708) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 9076689887159191650340) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 8043699237328807100446) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 17247191060) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16242229442) (lf 9076536752677232869390) (lf 16242229442) (lf 16242229442)) (node (lf 3227987) (lf 1098989367538040900) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 1144027568137027662) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 1107976778603741222) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104664576213) (lf 82470620053526) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 7379454317788934766616) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337380) (lf 9372062994310682837068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1157560360539963508) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019293) (lf 130849266237466) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6715326495144419672198) (lf 8043699236229295472668) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107379) (lf 141296639623180) (lf 12685107379) (lf 12685107379)) (node (lf 16980353237) (lf 7748380185467472363532) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 9076897052742051069988) (lf 3522841) (lf 3522841))) (node (node (lf 270361) (lf 9372026940224896368670) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 88520752578582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 1098956382189158414) (lf 15503777959) (lf 15503777959)) (node (lf 3539297) (lf 9224281872839343685702) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110512261111941) (lf 6420178585559972954128) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 9371873831031705026614) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 108862456250436) (lf 14027448465) (lf 14027448465)) (node (lf 1684412239320891446) (lf 7748380190965030502422) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9346855575561) (lf 8855401009271242670104) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 8855419056655101018196) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 1107960283042889736) (lf 8120901717) (lf 8120901717)) (node (lf 69827243663423) (lf 1108019656671526938) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 828750302635278472) (lf 8043537107742221467678) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 1098966829160628236) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 7453376395475658784780) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 9076689888258703278118) (lf 3457321) (lf 3457321))) (node (node (lf 98967590576260) (lf 9371765739143089799212) (lf 98967590576260) (lf 98967590576260)) (node (lf 118211393151111) (lf 1157559254720086038) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722466349) (lf 1125977980356362254) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309943) (lf 1098993765584830546) (lf 3309943) (lf 3309943)))) (node (node (node (lf 614427) (lf 7895990169053459496976) (lf 614427) (lf 614427)) (node (lf 11879686313) (lf 8043681238323460374586) (lf 11879686313) (lf 11879686313)) (node (lf 120410953375891) (lf 141300532609094) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372063017957162926262) (lf 8781559988681230073878) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7674638256168252850316) (lf 8855148809891132719132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 9298276037806919712880) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 8781559980984648679432) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9002812838871671652388) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025429) (lf 7896026205547059920926) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 141296774184974) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 675618013994729486) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 1107983372787417138) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981531652230) (lf 7896026214343152943150) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119860459299010) (lf 10805411866) (lf 119860459299010) (lf 119860459299010)) (node (lf 1144046262788341966) (lf 1071946878649925652) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 981891933230809140) (lf 9597689991) (lf 9597689991)) (node (lf 1425580) (lf 9298276001523035996206) (lf 1425580) (lf 1425580)) (node (lf 61028197523471) (lf 1157562554194542628) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224480056519836713138) (lf 135247849619476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891648401540) (lf 9372026932528314974224) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213598867) (lf 9372026963314640552008) (lf 133603213598867) (lf 133603213598867)) (node (lf 134154915848402) (lf 1157562557281550418) (lf 134154915848402) (lf 134154915848402)) (node (lf 1702428837122097210) (lf 909818389160312858) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1252047979033067543) (lf 8855256896282189807644) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 141296371859464) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868874) (lf 76973061914636) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3457297) (lf 9002920925262728740900) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798350) (lf 8855364983772758523934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 141298384551956) (lf 1564833) (lf 1564833)) (node (lf 958533) (lf 747675610717143054) (lf 958533) (lf 958533)) (node (lf 3391829) (lf 1071972167417741380) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188972293469110281) (lf 1080983770423492698) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 61027123585063) (lf 9150422830154240180278) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297806) (lf 97867339956274) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 6567779563046216957974) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113809185431687) (lf 7379508360984463310872) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915996995749) (lf 9150548944137946316878) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 6124949611188743929864) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 909835981346619418) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026205551489900678) (lf 7896161312436369653788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16845889723) (lf 1157516373094875148) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 7305712370893166362636) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 801732000385220646) (lf 3408159) (lf 3408159))) (node (node (lf 1319065) (lf 7379508369780556333096) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 747686058896179222) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081609) (lf 9076689875064563744782) (lf 16712081609) (lf 16712081609)) (node (lf 3309935) (lf 1126008766681940038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110512261243017) (lf 7379409277394614468624) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 8043744286519220420662) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 10805411908) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 801723201607843862) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361882121) (lf 9372080980121890029592) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 9150566962934502342742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 738665112927502344) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186097745982) (lf 7453232293481722200100) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454280) (lf 7379481342685233922078) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 1125988426924900364) (lf 12685058221) (lf 12685058221)) (node (lf 14966972575) (lf 909804097791148044) (lf 14966972575) (lf 14966972575)) (node (lf 3195187) (lf 9224281855247157641254) (lf 3195187) (lf 3195187))) (node (node (lf 1324087980348211239) (lf 9371864818334892130348) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489704943750) (lf 1157562553255018518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574767) (lf 82467935666196) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424633) (lf 1126034055449444460) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5167620109) (lf 9371729694952907980816) (lf 5167620109) (lf 5167620109)) (node (lf 16174686377) (lf 9298086856935755857978) (lf 16174686377) (lf 16174686377)) (node (lf 8929188018558074372242) (lf 1107994370789785670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955258445950812216) (lf 1098960780235997206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 7379454319987958022172) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 88520216551438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694859) (lf 6051171644292049518604) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 909817289648930852) (lf 2105585) (lf 2105585))) (node (node (lf 51129237020685) (lf 7379535385880762466334) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 945844441963970574) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 738668406630465550) (lf 1810641) (lf 1810641)) (node (lf 3522881) (lf 9076689894855773044786) (lf 3522881) (lf 3522881))) (node (node (lf 10920724719606218129416) (lf 9297996778346138517550) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928551710789) (lf 135250735710234) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712428351662) (lf 909818389160312852) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539325)))) (node (node (node (node (lf 10134610055) (lf 963877534855512118) (lf 10134610055) (lf 10134610055)) (node (lf 11068316686594672459788) (lf 8043618184630142189620) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405666967695) (lf 891803996489564198) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867061) (lf 1107996566926999572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080514063) (lf 6862891440528599253016) (lf 2080514063) (lf 2080514063)) (node (lf 1089973376486105234) (lf 8043735291414593568844) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426781003847) (lf 141303619682412) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663513306) (lf 1107976775717404698) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 118207768879251) (lf 8043618171436002656284) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 1125988426656464904) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 7305649320498383061004) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 8781596025174830497828) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802154638) (lf 8043735266125826129950) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1548449) (lf 141300532297748) (lf 1548449) (lf 1548449)) (node (lf 2023655) (lf 801718803561332750) (lf 2023655) (lf 2023655)) (node (lf 3539287) (lf 134148204101700) (lf 3539287) (lf 3539287)))) (node (node (node (lf 92919001325703) (lf 1144052856904466556) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702671) (lf 7896125297933001785398) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 1157536166854606898) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 7748371183765775745046) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113811198697607) (lf 8043618169236979400728) (lf 113811198697607) (lf 113811198697607)) (node (lf 846777897163571364) (lf 9150566958536455831630) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798002144061571270) (lf 639585921125171208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067049149) (lf 111057922768922) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759301653) (lf 9298140883638609985564) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124077) (lf 891801246301208588) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 891789696731480076) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 91266713419814) (lf 3162407) (lf 3162407))) (node (node (lf 1315079681447624741) (lf 7379535391378320605224) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 891801246972297238) (lf 1630279) (lf 1630279)) (node (lf 136355549855944) (lf 8781559984283183562766) (lf 136355549855944) (lf 136355549855944)) (node (lf 3457393) (lf 945866979670638666) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7379454317793297612932) (lf 8855148803294062952464) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703085) (lf 9371909859828724056118) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 134151224066116) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 135805995245751) (lf 909809593067536406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82209907429036952849072140) (lf 6641539521041959993372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 9372026971011221946454) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 747672309497905160) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106334) (lf 9002758795676143108132) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3959660571) (lf 8855220868584682405918) (lf 3959660571) (lf 3959660571)) (node (lf 16980091053) (lf 88520215707662) (lf 16980091053) (lf 16980091053)) (node (lf 761945) (lf 1098955282677858316) (lf 761945) (lf 761945)) (node (lf 3326259) (lf 9224317884044176670758) (lf 3326259) (lf 3326259))) (node (node (lf 100617059377319) (lf 9298140892434703007788) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 141299189956634) (lf 14027399367) (lf 14027399367)) (node (lf 1648386740299874350) (lf 4563615764) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539321))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375436881971) (lf 9371900854828492554298) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158341) (lf 1157540566511796298) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130777) (lf 801730896981164058) (lf 16712130777) (lf 16712130777))) (node (node (lf 46731190542357) (lf 6715398554930970476572) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1157502079175065608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 639588120148426764) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 1098968476817063972) (lf 3318163) (lf 3318163))) (node (node (lf 103364831715468) (lf 7896044219945569435678) (lf 103364831715468) (lf 103364831715468)) (node (lf 12819292319) (lf 1157555955648282638) (lf 12819292319) (lf 12819292319)) (node (lf 2105561) (lf 1107963581577773070) (lf 2105561) (lf 2105561)) (node (lf 3211591) (lf 1107983372787744818) (lf 3211591) (lf 3211591))) (node (node (lf 101716168335497) (lf 9298077843139431333934) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 141298250580004) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188794928) (lf 1098969576328445972) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p29171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3e08772a0cf1fbc3dd50658f1e1f9e3e587e6a0c708a4049479b8ff61e6a830c5790ae20eb41cc851101ee068a500c6f70de61bc450d8a150b96280282fc5790ae203e4288505d8b0615e400c800d20b7003c205505989f640fa82bc583075a0eac04480ee93f718344fd427f8de61bc413f90558c26414e19c86a09fbf3f7c1e150518f421e12380c74908ca1c043ca504f802e0312819c7010e911bf63a483c70df31c043c3427f84fe074437b86f50de61bc42bc85710dfa182c2d2869f0d4227ec2f786670cd213bc192850f081a1274165842320660a14811875718d61be43bf83c6a067310481c8c3ca02340cc0ee46fd84fe1bdc3789043202209fc37b86f30de21bf4351869f064a16242f8822f049a413c816c2cf205a294a820c6f70dea16fc2e083d903e20f0c0ec8fdf8f0a1e843a346fd881a40440e88399074e0be413f84ef2082142c21484230dfa3f7c827cbf900d62e12822c59d0b7d3f7e37b86f50de61bc416790450df21d5c14283250d4216242f8822f03ba1d1c37f87851fbe0f0a822c6f70dea1d043bf81db07861d6e0f883d90b8d1bf613f86f70dea31ac63c82cf0dfa294c3ab86f90b3a17043a090368dfb1bcc37883250d42181410d8c75045e1d6c0ee86fd0e89410613f85790ae24124287501184fe1bcc37885790ae2312c80886050d3e4114820850f209b0ed48235041881a13bc285842320823102825cfe3078d4116822827ea0930ed430890478b3a163a822c6f70de2410e2ce85eea08330f481fc49f20730f1c7fac4651fc71dfc488c7e50f1909fe37986f104fe1a8c34f86050c16184430990110af215fc248839903a20e9c17c83251fc640f481c86f50de2294c167875d0dfe1e4c2c8891118b1294e1678284922311fc2308a530c8a295213fc5790ae2244428783b304fe3fd42c786050c264042817c6130b1d3fd637986f10b121a8419c8ff48ef71dec3c54ff584fe3fd4808cc490b2231127fac9110b121bcc37a8639113315fc2bc84928e3b1f8438e427f922213bc37986f11fea162435083251132404480d8c9304fe0b3c2cf8c9484ff162437986f50c760a8c13d827f0eae1be43a0877f0b3e40ba524c5db0bae2922817c1d1074e0e6417c902ea037162437a86f320361194231847d0c72167c657849f0b4231d280dc5890dea1bcc3c986ff0eba0a1414182cf054618ec2cf8caea0231bd43798c91195218e431d847d0546285a44cc32509de40fc44c859f0b4232ac6388aef859e127c8114ac78c3e187450bc283190e118a4f2c7a10f252266192903f09de22643ae86ff0f26118c23f859118b122661cc83250af215c428781d10dee1bd437986f107560a0c80d86270c462bbc57a85d70baa285c563821304a602ec1f489e511322ab403e85cf1692404460547918f6a1e4281fcc910b3e09ec0e883a707320be464a82cf050a1d5c37c87410efe40be37b86f50de2168463581db03ba07c42e383d9078617642ed8a669feb244481786050c163fd47f14a658dee1bd43788a6b14ca17545254ff59fea40f664f859318c13fd681e81d104f60e641d382f909de1bdc37a875b0dfa1d147fa503783e2076a3adc6f50de61d6c3c88281206e118a81ec2cf207732bc81cc591194540be48885790ae2143c812c3b30b1d408e2328285190f1e4c3d0875c96a308e40ee4911876a1844488858e93f71bd437883a70732199c33484b905ed244637986f10c221a84285833912222f7c0378c3e821305b408449118c22142c37986f10d420ce44fd9005205e184428586f30de21a8419c89fb03a240148119025074e0e642cf82f90af2160c20383a1075a060c2c88bf5190e2d445d583fb02da244281bc6250c5229a281ac1db20671d0437c8757050940c60808baaa05f0b2c16782cd1ffa184437a86f10cd612e42c88bcea0531bdc37a85830afe16841f285c6a03315fc2bc849a93f740648028325204640941da86f50de615fc1d683a70c7218ec233846b054640a44fd8001038e004410b8157045e40bc37a86f105960b3c166866b026a2f4a817c27f205b07747ee875693f70c942c18571075a0eac1cc81cb042600344fd801f0046005c0d1843101e603224fdc5830ae210dc81789fb059e40b2817c6f50de219ac165902d84fe1d5c37c874103ba08e42c98b6ea0530a8c0f881c12052085a815c2810eae1be43a081da93f715e42c1840719122e145aa841504720fec4fd5029864a08bc0ec87410df21d5c1415027859a2f4a812c5830af2100c8085023a04216442ca8c12a00b401464150118af20eb41d0801304524042810c6f50de60e9c1d0901f857e18ea80ec2a30505406e1548282a033400c64d50178f6a1d6a80ac03d01e1404e0728017018d40460c08098a01f167c655500d8c962862805c6491591402637a86f3057618ea803c023001940160378bf08ef71f843bd50038b263172800c6f50de212d43334fff809a055a0ebc1f103ad314e2c98c529ffb16446574ffb8b222f227f7cfef18e93fe600f800c9fef005c0064ff583b607c42e04ff38fca1dfa7f8cbf3190a13e46484fef8b2231ba7f6c6f50de627ac504861f14153fae56185d715793fa633382ed09813f9e25b847a9fcb173c2e88ae69fc7324c2c88c8e9fc30f147efc3d90b7d3f763f287409fb71bdc37882470be1) (q (ReplayFast.packedGroup 6 0x1bd42d181fb0b81299e37a86f1155e1bcc55886f7074e0e64151861f14ce327c3f0863b188a162430185c1194607ec51eca3d1851299e37886f315621bdc2e48aaa94ab09ec1d383990b46167c6168caf147b0be450ec2cf01211fbe39887ef0e4d273e38387be937b0eac1d0800d038e05ae007822c813705ac10e85cd00f2026c5a449198dee1bd42e080570b7d242e37b86f5182608342e3487f820203fc48548238026003205cc0b914351c4e0dd82c8877703dc00640918776406404843bb8de21bdc53386f5077628f422186f314da1b9c2bc86190b7e162431d8713139e097c2e6834b0bfe1eec38187ed0d72148c84f89188e271bd437986f7077616fc2c4863b0b46171c30c86f110460eac1d383a121520704016822d001e1c4c45e8975057d1c4e03886f10dee299c37a8a6b077628f426984430dce0c3c33d87d70e0a1c4c0d787151232021443f826501c51c4e03886f10dee299c37a8a6b077628f426986f314da1b9c85f87130b9621fc0448a4292eb15fc1d683a702a642cc1dbc0f50019024637986f114da1bd45358a550c3a1bdc53383bb147a160c2bc83a707420edc521840b00e217ec64f85cd139e0224048887f12324174186830912ea26f22fdc6f70dea1bcc31c85890b7d0ede2e583b718b10eee37886f714ce1bcc53690b51486172c2fd8a55077631624baca1d03820b222fdc5fb005a15fc2c183e512ea1bc437b8a670de629b485a8a430b9615e41d683a7174e055c24988bd027a2f2407b90bb896e04d24bac6f10dee299c3798a6d216a290c2e585fb005a15c41d683ab074e0e841cc8023004e0f340d387331792297c4ba810f117942d62fd802d0dee1bd485c90b52176327c86486f10dea1bcc52a86390c0e323c62c8481174d432685a85b52176327c37888230afe15e424990c58c0e163a85dc6f10dea29ac3798a6d0afe15e430c861d0936295285ac5fb005a1bc437b8a670de629b42c1857f0af2173486789cf216e21fc20580710122246482e8a55216a293c38950b58bf600b437886f514d615fc1d683a709ae42ea389c6f30de229b41a685230dee299c223826503621bd453586e7075a1c4a82ec6f30de229b41a685230dee299c223826503621bd453586e7075a187426787138cf61f543eb87030e0a1cc438a87a702f6037c2b48191013a428c4ba45fb8de21bd453586f714ce1bcc53688230b0615fc2bc83ad074e17ec2e685cb139e290c86790b5081601c4044809110fe24640d882650a460d3486287130e061cc40bd817d2192124c26584d714be22f423490cd20ba054a867c6f10dea29ac2bf83ad074e0c3c86a90baa16b1bc437a8a6b14aa133c3798a6d0c3a1bdc53385fb0b96290c2e689cf0dce0eac1d0867b0fae1c1438a90cf216e2c6c43f82650c8218e48628589216a08b2867c6f10dea29ac52a84cf0de629b430e86e70cf61f5c38287150dee299c2fd85cb148617344e785830af2433c20590c580e2022443f81b1218917ee37886f514d61bdc53386f314da1b9c58b83e3219e17ec3de87050fae43548698a550c3a133c33d50d38de21bd45358b1721aa0f8c37b8a67219e17ec3de87050e9a316486984d7117a015c4de859b03ed4356186830f137a015c45e50d3962e0f8c37886f714ce433c2fd87bd0e0a1f5c37a8a6b0dce15fc2bc90d18cf6293e30c849a8bf71bc437b8a670dce160c2bc85710bfe17ec220843d088e174c5218a4f10fe102c0728438a19f098c13289bd00aa21fa866c57f075a0e9c0ab50cb894a297a864c6f10dea29ac37b8a670de629b437385830afe15e41d683a10936060430c89190cf642fc0b687d70b9a172c38289cf14861c54205808910fe431e13290c5888e038a861c4fd18fd430613284470bfd42fe1a685230cf61ae43ea90bd8fde1fb285dc157117942de2c183ad075642da85cd0290b8142de04480f28e5f1c2c397404f809e003285ac1c10b8142ce2bf83ad074e054c00c8156a16315e41d683a1030942be1d0839904fe0cea804cc7d082232b23f0c60920111d262d285ee8e7f169c853470f8e7e1f8438746f98e921be41e250ad896e429a855c027214d42a613781c10421429e1d883d6a14b11441f250a3873215c40d250878ad2421c3d350a18ad21b543fc87a2a13f0d6484ec1b50301426e1da84c0a1331f5c33c5097836a0d4c1ba83aea12b138424a4b3d96762cf41d74b938c160bea5c8cb9317220eba849c76f071d305660a838e805719ac01586690b1a183400683cd098142463018668a11f0ec41e5800c8cd719ac2c4866ea11b182c333508b8e161eba844c1df05ed421e33c90858e0a1f5a10fc38f043e1dbc3f787549e4706d429980910305305e3f787968f571c243d58568982b1db43fcc7fb0ff11c863f2872096673c8c27c8f1a96632ccc59883ae8ec7305460b83ae8e6706dc83d857f075d0ac60be82b10e661f643b150838c16163a840c6050b1d41fe0e0835705812e5e1ab826f075d053e0db814e833f06cc0cf4b95972a2e5c1d7507d8b46163a488c9110e4141ee0db81548057162c2d685ab00560032380c70103b141e648887409feb12847fa83c4a0ef08bc838507587660fc2839c5a50b1d1da63fd8768a0e30ce410d506f8b3a1b6c33843d187620f4236cc6e90db141b63f78730a0d71bbc2fe9069871e) (ReplayFast.packedGroup 6 0x2ee45e08ac5045e1bfc1e68013045209340e58bcb03e207643a186fb0f62177237fc09d01661bc437a86f715e243ac46a830f09ae06bc038802d001e03940a2889700b2016c39481f107b21c140ec87150e8e037437f843f0f0a0f0a562c6f10dee285439a80db813a1bc437a86f715e243ac46a830f09ae06bc038802d01ca051444b872904b21c1438a80da8e6b0f341148216879b2c245dc86f70de20eac1d38211176a07cc4e540b38de21bdc41e83cd0076008c00f80b5016e2b142fa80b317822f2c2088bc3042e02241f640b38de21bdc1e690eb11aa00ec05989af016e2b142a180b5142a0dbc0118021003e027437a8af1061e135c0d780710de62bcc3738579075a0e9c1d0839921e2043432180910cf20bdc3e987d50e1a1c0c39a8731032e06044a1852302b605f454780fd050e28ba01dc6f50dee160c1d683ab01e200f401d85c6879b1bc437b86f507560e6444b90ef079a00b400b8019003a006c0218a97088a2c5450a904504a52c5637886f70ae20e641d681a7135e1bd457890eb11aa0c3c26b81af00e21b9c12c80a501c62d7438a90f10e0a190c84c43cd8de21bdc44b90eb11aa0f3487e8a97006243fc58a8b198dee1bd48224b1596062c5437b86f10b0615c421c8b19082e2b1287fc6f70dea007c0108b0921e2167c2df50f581fa43d287ec6f10dee43ac46a8897079a43ee2bf858307c943de37b86f107560e640f085ef04a50f3600380010dee1bc437a8571075a0e640138023034e26bc2d083cd0b7e2b7c847810f158a029c5ae50ef8de21bdc44b8007000243ac46a81af00e2272c017826121ee289487d87050e2a038c06d843f013a2b1484790eea1f7098401786f10dea1bdc578830f09ae06bc37387290e9a1f5c0a2810b21f607d433c81d10c8643c287dc00700021bdc3788571075a0e648478023158a2c0c0d380a7135d43de37886f7112e272c13090eb11aa00bc37a8af1061e135c0d780710dce005c00c801d003643ec07187150e0a1ca43eb90f7028943ee37886f70dea160c2b8843f158a10e487cc59d0b8143de87886430cf143d60c08942a1e706bc0a380e30e521f6438a50f18dee1bc42bf8571074e0e6426382ff079f2b7c0888090879b1bdc3788583075a0eac1e7801d079a2b140788a97112e00c40538b02a1df1bc437b858307560eb407888970afe11141f28a96a1d742cc87390eb21db042c37b86f10de62bcc37a8af10dce046c85a811f023a03d407b89af12862b7c048866b09961924182836b17f23254625815d02b62b1c5478677215e1f7c16c870b0ecd43ae87486f70de220f400647fb8ff61d92874c57f075a0e9c0078156a1cf0eb41d3857f02a543961878677028e438e3ee90e18f5a1cb286fcb1b07b6318286ec5230ad1436e010800c82fb0d340be50d9985a2f3c1d3839905fe32bc16980908e2f1ca43ec87a68e0f1c1c38b50d78ff61cd2310c6f30de2327c37a8af50c422b5286ac1470fde05f2869c6510eae1f1e3f287c6a19f1bd437986f10c06199c334863b093a0b2c15190c988c2321c14050bf8dea1bc42d58668a0cf1bd437883a707320bdc17c86030b5612f4333505d8e8a405c1405031841a0732557cc6f191e127c65145d18dee1bcc37885d1155e2bca813c59b181528f66228ca3074e0e6451e4bc981e6225a5d3cc6507ee322258bc6f50de61bc457a864915c92abe2e789e69557286c2ec8aca8ba31bdc37885d095430eac1d383a10732006c0128732952b312c8138c30944b1bdc37a85c68ba3172c2e889e293af1bdc37a85830afe0eac1d3821107ca168c2df49318676086a463c61f2061026e37b86f115561bcc55885c90136223e1578c0a90531bdc37a85a3040617023b0c6f1216224c437b8aab0de62ac41d083ab013608b44eb85cd0eab2d245d3816d17e11c6e02380490b8d0d1e385871a856318242c742af8b36316204dc09b00260abc0e5822901350abe04d807103761bc437a8aaf0de62ac437b8aab0dce0ac454a84d3088608844eb81c1144a187c1a383090cf61f543818761055e1d2c52a85be8e971bd4379857f0af218ec32086070925088612f85cd069608842ff90670ea90ac637882b100aa417444742b18136004c37888290dea2abc3798ab10dee2aac2c1857f0af20eb41d583a707420ac430c861f0c3a289455081c113ae173458b8157092a0b0c5d388c701f204f404b800d1792007c07842b18136004c03881bb0dea1bc455786f3156215fc1d683a7216a24c404c8523069a07045128309056203f43a542b1835a0ac285ac3ad0af20e840c0505d819a026c0098229012d299e3738a018faa19ea11dc583075a0eac02a80f281371bc42bc83ad074208ec04d8185126108ee37886f5155e1bcc558861b047527166228c190d5609fc626423b8dee1bd42e0859d0de22abc4e2830d0b8e29ac0dd86f10de62ac41d08579075a0614498834d0a4606b42bf83a714ce223c11d802d005e1d2e0ab88c684771bdc3788aab088e098c3798ab10dce0eac1cc81f70e961d3438187050fda1c543b887bd0d7203841c785fd013a08ec1298a0094cf1bdc3788aab04c61bd455786e70b060eb41d580f3005a014c0fb88c70e9e135c38387db0cf5026e3788a67144a1bcc55886f71556160c1d683ab0382071410689d701e6026c4474a6b8dee))) (q (q (ReplayFast.packedGroup 6 0x132c2bf83ad074e0e840ab811d00220b2430c867a823b42cc1d386f10dea1bdc57884cb107a1b9c1d0800d12ea047416186190ced046e1d683a70afe055c85986f10dea1bdc57884cb0f4a1bcc5798523035a20f4373805700962a5c22285690a7e26bc08d800c81a71bc437b876f0de62bcc1a681ad0dea2bc43738121023e049409189af01220c141b5838f0de21bdc37a857f075a0e9c0ab80d3024e225c02885c6824f1bdc378883d04c2272c025800c81a71bdc378805300ae225c13089ca81a31dbc39b87270de61bc437b8af3069a06b405986f515e21b9c2c183ad07560c2409388d50bba156c26584d315be2a5c8738121024a26bc048836b071e066404e80ef112e034c37b86f10afe0e9c1c5826101a2272c0cc8057135e048483d40d38de21bdc37a8af10bba134c54b84cb15be156c393812711aa0c243b787370de62bcc1a681ad01661b9c5958121024a26bc048836b071e066413080d31396015c57f45dd8de21bdc37a8af106121bcc579861f14cd08de373867a823b1bc437a86f715e2047c08e8adf0c920242093c309035a135c07e814281671bcc37886f715e61bd4578807121d623540d784d7061e177451780b3216a1cd2059c6f30de21bdc57986f515e21774517861f024e26bc87588d5061e135c03886e7074e0e64085810d012202cc17d86430cee1f54381873101b642d44a140db835e148c07e817c81671bdc37890eb11aa049c4d7810f15be042c11b80db016620f42bf8571158a1d942614ac58dea1bc42d682eb0c1e19a22eec0db074e0e8453582c90bba1bd437986090c7208dc05986f10dee20f450ac57f0af22806249876581f200323a7c7c10e9d1c360d790d48bbb036c1d383a114d60afa16ac6f50de2424212ac7d90e5108de37886f721d623541d383a10026087c3a582bf0de21bd437b8af121d62354009821f0c320c3c26b86e70bba19ec3eb87050ee21f4c38687650e96049c4d780db03a209ec12a8091021a0dac16a421f8de61bc437b8af30dea2bc42bf8579074e0e8410f412781661bc437b883d024e231c006801321d623543798af30dea2bc42bf8579074e0e8411b821e918f15c41d6839901ea068a11bc237024e18243f0861901661bc437a86f715e243ac46a830f09ae1bcc373857f0af215c41d683990006003c2ee867b0c72275c3eb84930e0a1dc412a90bb0345095606d86f10dea1bdc57890eb11aa0c3c0d786f315e61b9c14381df151e28541a18363071e096412a88970102278a2eec00f0dee1bd485c4237824e182437a86f30c75049e05986f70de21bcc579883d0dea2bc41d383a1073208dc2ee82fb024e003400982bf145e187c3a5887f98262eac1538c488bbb0e642b883ad046e036c17a81a2846f024405986f10dea1bdc57890eb11aa0c3c26b81af00e21bcc579883d0af20eb41d383a1046e0034009800f057e28bc30f85dd0216060439ac9430a4603f40be87ef02851c263b8838e8bbb1d2c5e78b1b027a2eaa11bc6f10dea1bdc5788571075a0e6411b864915be04a40d142378ae20eb41cc81a30216036c0e886f10dea1bdc57890eb11aa0c3c26b86f315e61b9c2bc83ad07420e642ee81810c32250c33b8523069a1f4c3ea870d0e061d943f682d90d6a0d84344833b151d036e05986f70de220f437a8af1046e036c00680f50e1226bc093812901222b7c335864917f230c4625827f215e32d41958a8e8e131bc437b80db046e02cc41e800d21d623542ee86190dea2bc418784d70dce1c243818a008e131bcc37886f715e60e8406d8237016620f40068579075a06044a1834d0a4643ac46a85dd0c3203dc0d780710dce15c439887ed02f61ad40ae86890a222ba22eec6f30de21bdc57986f515e215fc2bc83ad074e0e8407a80f7058612540c08a2f15a621fc30f8baa81b708dc05986f10dee43ac46a883d0ae20eb41d383a10732036c00687090e6a0f3c2ee82c2879f1bdc37a86f30de215fc2b883a707321f841e782f70c7202440888adf08d2130485f84c28e6b1bdc37a86f30de228bc39a86f30de21bdc57986f515e2187c2bc83ad07422b12384c6f10dee43ac46a80db016620f411b800d0de62bcc37a8af10af20eb41d08709145e187c4638ac5a1ea2eaa463d0eb01b61bc437b88d5016620f411b800d0e121bd437987358c760f3e37b86f10afe15c41d383990c06181c17f84c3079d1c2637b86f10ae20eb41d383a107320afc2eec2890122068c08689ae879b0e9c1d082c8869730b460981f3163508de37b86f50b0615fc1d583a70026003c1088a2507ca08ce2d085c0843f126c1648ad3118e28ba06dc6f10dee0eac1cc85dd01b6087c5ae82530b4e17bc211806d1785087e05985dd21d6087c00780e507c6016a10fc0b30bba2ee437b86f1107a0f340098229001a08642d0858f039e0a3c85740db8bba2ee437886f50dee2bc487588d5061e06bc03886f315e61b9c50a86ff179608e411b823316ba036c1e681bb0452278c1a5821e8dff1bdc37885a70be1177605986f10dea1bdc57890eb11aa0c3c26b81af0de62bcc41e86e70afe15e41d383a10bba00b40078145001a1cb438487dd0cf6186430e861f15a628bc24a86fb81f20b0a2eec6f10dee15c41cc83ad0bba069c4d78b5d17822ee42c183ab01e21cd444b822f04a6029c2ce90408bbb) (ReplayFast.packedGroup 6 0x3dc1a484bf01ae02e409b473387fa102c5584731861a0c3c4e6805711ad1c9e17d87048e17181c8104705891229b2381c6030d73167c2c740d581aa026a244c6f30de22c5c2448ae48cef01ec04d465f8c06433c23e86388c8306bc18784d70286438c33d453b980e166c62a44cf8c06163a1ebc3b10b420f5a119c6f70dea08ca244c11117a505e61d883a1073205e41e7833b060b182418243cf8c0a0da208dc11b1282249c0b388f482f30ec424483cf02f2086c10c85830af20eac1d08399080e08b483a821f084629ac129411b823626240ae8a8c82f315e41d083ad030600f437986f101360fbc29d87550b96133c0bc453b807a1bcc37889451282249c34785cb194d133e57681611525122637986f10c0a1a821e7c5790ae214441ddc60706d30ec4182c5a10b1d08de2cd8b30843f0ec421283f082f70ec407b86071fcd049e385873a82470c3483485fe823705840ad89ac81a713f456140b38b4e17ba03ec07d109a01fc435407d80f601f447e403d8dee1bc42bc83ad074202cc01e8185128500f605986f10dee160c1d683ab074e0e841cc803d0216034c0798733112e2354182809b00f62bfc09e8b2681ab17445a440d381a602cc2c18579046e0da40d686f30de21bdc5798523069a00b40918ad3024e087c0bd83bb11aa1bd457884d7061e046c07e8a2f007a042c059883d0b060eb41d583a100f601fc44b89e301de005c11680110fc2070400683cf048a07ac06a81e686d31bc437b802d0246406456943058af2034c0598583080d08de2038760843f1bc437b802d02462b4c2bf8579149e1cc438187d50de21bdc1dd88d50dea2bc426b830f046d05e65f483fb165d046e0d6811a824f00f408586f70de215fc2b883ad074e0e640d189af02ba087c574412381a600f408586f30de21bdc579834d0a461bd457886e70afe15e42b883ad074e0e6430e84cf0246068c4d7815d15d2144c287868908ba1ad43f887050f32122407f812682471bc437a86f715e21bcc579803d02160d34291857f075a0e9c09384cf035a0c3c07f811b828e1fbc0bc40d7860a0da41c740d5874e0e6417b85ad05f5034e01e810b01661bdc37986f10ae20eb41d38399034626bc0698ae902ba14ec59783bb11aa043404880d501fa28bc06b8bfb0d461a7c1438b9281af1bcc37886f715e60e841cc86890d1e2a3c143833a81ab1bc437a86f715e20c3c26b86f315e60d3429181ad01661b9c2c183ad075605e439887030e4e1e940a38569005a035c5e440d3807a042c37886f70afe0eb41d381270de21bdc069811b15a603fc5c740d38de21bdc41e80d301aa048a1ddc03d0216439a10fc11b024f054c46a41238246003208dc6f10dee0e642b8803d02160eb40d189af107a15fc087810d15be0244233811b0985034e37886f7073215c401e810b075a068c4d7815b151e0e84069833b0a1603ea06ac6f10dee0e642b8803d02160eb40d189af02b62a3c0c581ad0de62bcc37a8af10dce15fc1d3812707762b4c30e84cf02a6035446a802d021a03fc872821f0122190c320828705f50eee37886f7073215c408583ad034626bc37a86f30afe15e41d383a102a623540878adf08ce144426184950c160ce480f4127807a042c37b86f10afe15e41d683a70022054c46a810f15be0354569811d88ce124a06ac6f10dea1bdc57883ad074e00f4085857f02a623541878583075602cc07988970de62bcc1a681ad0dce049c08e8703164e2c143b780d5071d034e08586f70de215fc1d683a7052202440a980d282471bc437b83990ae200f408583ad034626bc01e81890166048c591816d16b5048e08586f70de220f41d583a707420e6400b802300421ccc46a810f021a43c456f80910237167c32f858e81a7043446a40bd817a428a01ec03d016603462c18579081500f601e80b30dee1bc41d583a1013608b44f185d100fe2d2201ec0b30b0615e4205811b01a6004406887030afe15e404d8123077600f424980f7171605b45d843bb81a21c0c069812300221bc437b80b3107a15fc2bc8b2b003205f61dd8492807b1bdc378883d00f6225c01e800c8247026c00887ed0de61bc437b8af3069a148c37a8af10dce2b4c30e84cf0d72048c3cb87310a4606b40be83fd0915048e37b86f1107a03fc46a90b3024600322eec5d10135048e1d683a70afe43b40a9411b81a6083451240d38dee1bc40688703024e2b4c398811b01a61bc437b83ad074e15fc0ab88d501fa28bc2c183ab016603cc44b8a97144a048c0e0807913c5046e37886f70b060eac1d680b301e6225c3798af30a4606b42bc811a824f1bc437b858307560eb405980f3112e1cc43798af30a4606b42bc811d0237046c0be411d8dee1bc42bf83ad074e03fc08e41238de21bdc2c183ab075a02cc07988970afe0e9c57f8031023b055c46a40d394d61bc437b858307560eb405980f3112e15fc2bc83e501a6046e03d840b0ec1034e2bf8579075a0e9c595802702ae124c24d80f7096e1f84833813481a31bc437b81ad0dea2bc4373857f0af21c9c3ea80d111aa135c187814301fe434456940d18afe0eb41d3815301661bc437a86f70b060eb41d580d1112e03cc02880530b8d034637886f50dee2bc40698adf01a20c3408d89ca81a31bc437b80d1145e034c56f86f10dee1b9c3ea86f515e2)) (q (ReplayFast.packedGroup 6 0x1cb42b48147090a00ee24d8ad480571bcc378857107320eb40218019034e26c40d5801b003a00b401e86f500562a6422186f70dce160c1d5803b0b8e226c01f826511ae02342fe85d3008310e41298040811b1bcc37886f515ea0c3c269803d08861b9c2bf85710f7e1f0c3e087ad0fb61cac3c48679028a0f7432184a502f1010e37986f100562a641d685830afe15c41d583a7073203c444d80430052009c0aa81a711ae26c40188b03014a2c641298a1a80871bc4379858307560eb4078889b00561bdc37a85710732171c58c84390082078412940418de61bc4565803d143617640be402b80560f2c87d802b02ee174c1e5803d0de21bcc046889b088e09940d886f515ea1b9c1d6857f0ae20e640168019008601040d389cd11ae26c418684d70bfa1efc3e087db0e5619e40a28643046500ae37886f3011a226c37b83ab07322b2c01580d7004a05f4821825282fb1bcc3788acb0dee286c2fa80a916fd035e37986f11596035c015808d11361bdc1d6857f0ae20e9c1cc8155034e235c4d880a716062dfc01785f5139a16d487b40d7805600f421e86f10de6023444d826503621b9c1d68571073200b400c81a71362029c2fe80e10f8602de3d68718811b0eb42c183ab202900ae00380010de61bc401e86f50afe15c41d583990ba6176450d82531542078c012801b0052235c536802b01ad011e37986f10dea2bd401e86e70c32011c85988d7035e0c3c26b867b0fae1f6438a87bd011a01c405b803b1136099422385fd01c6174c018802f153227342da8177159643dc0be41778b0615c41e58438816f023403886f30de21bd457a8619008e42cc46b830f0dce135c33d87d70fb21ef438a81af007a027405c889b016a02dc50d8acb04b610f42ec85fc8173099422380de811b1bcc37886f515ea186402390b311ae0c3c37384d70cf61f5c3ec8715035e00f41d6857f0af20e840c28945009a226c1328447011a02e404e802301be038403d80311562429454c40b9807a1bc43798047009a226c13286e70dea2bd430c90b311ae0c3c26b867b0fae1f643de84470bfa174c2c1857107560e6405c8177004e009421c8253155505f62ec8a1a82ef05dc0678b5b027a2d720bbcb27027a2caa05cc6f10de6011c026889b011a00f422383a10af20eb40c289450dea2bd430c90b311ae0c3c37384d70cf61f743d6872d0fae1f643d381af0ae20e645818aff160a05140bb810b0ad2069c0ca89b0811b00f413286e70de61bc437a8af50c32011c85988d7061e135c33d87d70fb21ef422385fd0ba61c540d783ad0b0615c41d58399005a007400d8019002e03840d3843904a626c456580b1143501361d68583075603cc00b80ee808f186437986f10dea2bd437b86e7075a15fc2bc8571074e0e841cc808d005a20a4023804d07c60bdc0c28945035a05f446b830f09ae19ec3eb87dd0fb21eb438a872d028a042c05c823b0b82167c26382ff0e0902e60d6802d007a1bcc37883ab0742226c02c8265088e083405c417d8de61bc42bc83ad011a011c37a883f0afe0e9c0be42f7811a011c37986f10dea20fc1d6857f0af20e9c17b88d702fb054c48c858902fa18e217bc071011a00b430c86f30de21bd457a803d0dce06bc18784d70cf61f5c3ec871505ee431c44d42f78de61bc437a8af509ae0c3c046802d035e1864373867b0fba1eb43968145021601341f186f7075a15fc2b8839901ca01540d385c11362167c119c10f02f3131c572404d87420e9c04686f70dea171c10686f30b7e162431d82bf0bf61bc4023883f1429011e046802d0c321bcc37886f515ea20fc01e86f70dce0eb42bc83a10006003c3a58185128a06b40268a990b8e110c269804b008e235c44d830f04ca19ec3eb87d90e2a038c03c89bd13cd013637986f1074215e41d6800f030a25140d68011005a186437a8af5007a1b9c1d5804d0092235c44d830f09ae0994223867b0fae1f6438a80b981c601e411689e6811b186437986f10dea2bd437383ad0b0615fc2bc83ab074e0e840ab88d70172023408586410e960f940bc823305ee000c00982bf042218241748639026a12dc24942f78de21bcc46b883f075a15fc2bc83a10302251407f817d15a9097e0c08944811b02e42c1857f07ca097c05c86f30de21bd457a8619075a0e9c2bf815711ae0c3c37384d70cf61f5c3ec87710f4e06bc01e83ab074205e411980130e960afc1088609158a18e444c808d091229b414381df1526286c12d8363071e0d0419f89450116279a046c03d0de61bc437383c908ce2b2c576843d0a6e15a428f851b128a0234558425f8de61bc437a857f107e15e42e882330b42097c17b86090c72124c234800c85ef1d2c37986f1107e15fc2b883a707420e6415f81fb05ee0b5486284c284bf17442d086f10de60eb41d3857f02ae235c41f86f50af2097c3048a010c71174687d80b884bf097c301866684bf1bcc37883a707321c9a05cc6f30de21bd457a8619075a0e9c2bf815711ae0c3c37384d70cf61f743d6872d0fae1f643b886f70ae20eac1cc8a990b8e16fc2c4859f0b42168c31d821121521f840e289e705f228f453685d1156202e406bc4c7091102e637986f114da00f412f86f515ea235c26b830f035e20fc37383ad0b0615fc2b883ab02160514018889b01e603c4043800d128a) (ReplayFast.packedGroup 6 0x15fc2b884c717ae12941688a588e2f2b1c80d47058e3603ca37ec63b18591bee54a82cf05a62eea35bccb5205a3132317c4a51489189636585de83c71bd437881e28c432aec2eb8ab483c7078c31086470c8a27ba310c6f10dea078c0488649142517fe37e81dc8bf730941678c408bb32b643468ada8ba330a465182cf1889173e3798091146a1a2c51c45638d221a3c01545618a362b0c3468ac08a371bcc3788a7514f21a2c53b44898de6026c539868b14e112162ea8871014e257a234c2cb03b9110e5a683fb193511064e8868d13bd0f762ed85d900790f365f984fd19590f2e05380a912b90ede5ac85830af2101c65380bd87f602f219fc6f70de2266c4cb85d712b10bde37a86f10056186c5644263954e2a942e689d4817b026c37b86f3153617544e985cd1539018e1d680bc80c3018c0008060835b06b407f830b028d097e317858e847709c407742338a961b920f1c9f1201a28420f0c4510a4e161a0cac6ef0bf90616379831d0c6a1a1a0bec1390266006418d815681af0d3435b40cf89b6153c2258586811b007c0614053835a1bac86e404785520ab47034043861e135c2b48717028500fe00c83b680570e841d385790afe0eb437886f3107e011c021803f11ae126c067802b15aa06144a2810314620b24161801112e900fe01f802b8056010c00b80470de61bc441f817d17560034008808c807f011c37986f1075a15fc2bc83a10936033c01f4043808e1bcc37886f515ea0eb42c1857f0af20eac1d080cf01e6226c0d880430216433446b830f09ae014c3ec87290286126c01fc185007d010e37886f30b060eac1d680cf01e6226c0d886f515ea1b9c2bf83a702aa235c18784d700a61f643eb87290cf6010c54c80311622035c0a340438afe160c37a86f707ca16842e086f10de6160c1d680cf074e15fc0aa88d707ca00ac01186f515ea1b9c26b830f00a61f643eb867b107e065402181e0832b008c2c183ab075a03cc2b883a70732084412281a30185010e02386f30de21bd457a81c52032010a029c6f10de6160c1d583ad019e03cc44d803d036200ac04e871500a602e2067c0cf00561bcc378883f075a15e41d081e3002e00340ca825e83c71bcc37880470afe15e424d8ad5019e00ac41f83ad0b060e9c0ab88d7216a25140ca80ff001a2e6c582802307ca2e7c1ed8a98819f003c00980ce83c300348588945032b011c37986f1107e15fc2bc83a70742126c56a817d020603fc51888d712ea0b0a0bec6f30de2011c2bf857909362b5437a8af5074e0e845d58b9b0c4a11fc51886fb174505e637a86f70b8105de37c81da810f091410d403f95aa03fc4a2403b8b56021a015c02b007600fc1f180cf808e1bcc37883ad0afe15e41d383a10592055c046849b1462235c5d5810115a9014e03886f30de2160c2bc90b10816251403d8ab080830c340fb403f80761bdc37a803e805700ec37986f10dea1bdc1d68583075600ac44d80f107c600fe2d085be805700ec01f83e3007e0044066802b041a017201fc02b008e1bcc37886f515ea20fc2bf8579074e0e8401f801300a62eac24d8b9b15aa11fc3128ba3008228c2043c60d2001014e37986f1075a0e9c2bf815711ae011c2bc90b500a500fe37886f3075a0e9c2bf815711ae011c2bc83a1030a00fc029c17d128901063b282c2807f2c9c58280cf16b500ee37986f1216a25142c183ab075a00ec078889b0de21bcc1d683a70afe055c46b80470b0615e41f2849b15322b5401880ff160900ee37986f10dea2bd401f8731007e05e40ca86f10de600ec44d81b1005a014c3d6871901c2038c04387c50ef21d4c3df87c10fb61bd457a86e70082273402b820d11ae135c046867a810f01c401e86f30de21b9c2c185790bfa17fc0bb873318a101060f886f70dea07d40e890f90081014e37886f30076226c01f819502f200b437a8af5007a1b9c3a887c30bfa174c02081d10406273418681f4807700fc0bc802d008e1bcc37886f515ea0eb42c183ab01de01540298071139a235c18681af09ae00ec0438ad503c6279c042894501fe07840a383450e5a28c43d683cd0ea206ec0fb41e38de21bcc5588047007a173c3104087808e406201dc6f30de21bd457a84d700e2011c2bf85790112021c4f38945069200ec0f0c0ff0a421c320cac02d008e1bcc37886f515ea00f41d685830afe15e41d585630ac2111c220889b156203bc02a80530112021c03889cd11ae279c4a2830d06921c340bec0ff007505e601e86f30de2098c13289cd00aa226a0bbc6f30de2160c2b885d3082e10e456540d7808e1bcc378857f0af2121c01d403f8de21bcc01f88d70dea1bdc2e3820300a2226c82280418b0615c41d58399008100fe01f810b0de61bc437a8af51532134c01686f70dce06bc18781450e5a1eb43ee867b0b8e0834046c0470de61bc437a8af50afe15e41d383a10592126c021ca310c4a2b5201fc6f10de6439c46b8a99005a1bdc37a85c7041a00fc37986f1008e15fc2bc83a707420b2451880431756040401d403f8de21bcc87388d70ae20e641d681a713622a64016804712162ed401f8b6480871bcc378857107320eb40d389b1055a2e2c5ad803f832a06ac37986f10dea2bd4269803d0886011c373857f0af215c4187810f15ca131c32186790fae1f743ec87ad0f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x85c2bf84bf0b1603440269075081a018c09180850d961cf42c486f1074e0e6400f801705fe1cc414e81e3012242a40e989c882471bc43e08c2a810b324482c8bf280c741d41d6857f074e0e645fc8c9509f61e0400f801700c60bfc3988bd302aa268452b810d119901362bf8571097e16241d68583074e0e6421885df0e0a007c00b82ff03461cc414e81e3019242a40268085216e048c3938c2b07ba1882393c1d305a6271c1ee8bca8e0b162c37b86f5075a160c1d5800d0ec61c1406345df8dee1bc46558c89192a104427b87d681a315c42bc85110b121bd43798cb5192e127c0689075081a0f1c3bf87e50f1a118423e872681a303448048c8a8bbb32240348b54837f309482c8bdc81a332d464b8bfb191602f627c903e80fb162c2c485790ae203e405e847708f606fc2ee87ed0426144c03e80bb98e231f463c8c6f0d9600ac2e4803c80fb1bdc2c586f50afe15e41d583a700fa005c05f83ed214a171c10887e1093501f62c583ad0af20e84006876303061c2c3f783b704b6034403e86cb0bbd01f62c586f107da02ec06a807d0135096e1d3839905fe15e41d083ad030630ac6558bf31796096c5d48b4d05a605b448947ef8ec6162c068813101820fb2385c3ad0afe0e9c38547ed8b16162407c86b7874e0e6410c82a105fe007c39e45dd81f21adc2ee47818b161cf600687630e351ade2c480f9042e0e9c1cc801f002e0bfc14e90a9205119de36586988bbf19dc5fc43b797f6019c5ac41bf8dee1bc42bc8571049a17d42148512817b03e42bf8571098e007c2ce8763017a31c463e8c790d9600ac01e85df18dd02f607c85710afe131c00f859d0ec612740df83b7017a30c461586cb005600f461485df81a2172c04d45dd8ec6162c39e40bd81f2007c3b1858b0fda08bc10980d10d6e0fb41e6844308220f1c3c087cb0f62177c3658b55017a328a221cc8919061b2c2ee43cd8af215c428986f70de6326c64283cd0886098a35bc22f0b16007c006840d01820f1c3c287a10e8e07740ec82cb03e21adc09747ed8b1603e439ec00d042e1c6e1d583a1045a070c0089028876f03e400f87630b1600342c483ab0742086414f81c7045906fe07c85710afe131c00f859d0ec6162c006849d0b0615e461a81bf17f61cf438d8213076e10c420583ee876f32b42c583f1191640241db47638b1600341d583a7001e004c10890288e37162c00f800d0b0615e42b882170e3610c41f7875b811e102a38dc58b003e003438d806f19151cf62c486f50de6119c393c6390e4d1c6e10b858b0dee1bd41f680c70e3642da0dfc5890dee1bd41d583a707420e6410c821b05420a7c10e822f05960a8c0e381dd0ec61d1c3a087a10fca1e1439e83c50eb606fa3dec59f0f791f5e7f58a068bb31bcc37885d915011ef65c48b850b3a2dfc365802b007a17245be40d38b3e034a3b7c5911925034e3b7859d01a61ef238bc68b0e2d1efe1cc83a705f21bcc6568c2b1956311c64882cf093e024452e868d0d16408a3dec57f0ae212fc0af86f10af20e841cc833b0a22086c11787970f7a1efc3eb82cf186a1f0661287c117b91f5e2b885790a221bc46268bdf18821f06365849f09f62b6a3dfc5710af214441d0839906761bd43798cb51862312c64a8bf909f60cac545871715111ef61d083990676086c11783a705f21ef439a470b8d6e012c0ab46b78dee1bd41d6857f074e3ffc2e340d3887a08bc0af8399074e0be42c58589075a15fc2bc879701a61adc3de86fb003e03dc09a800d08ee055c008870b09351ef62c486f50de602443658c35189a07743a087e50eae0a04151863b0e4f32c42c88ca68d6f0e641d382f90b162fe439a86fb003e03dc09a86b7001919de0338b5482bf0e641d382f918e231f463c8c210e4e30f2069c58b0ae215fc26380f7003e003424e83a107320cec10c843d045e0e9c17c86f1075a160c2bc87970116057c069840d0862030405d812f21d2060c3de8c3518322f7459b86cb0656046c493888507d219da3dec2cf078e31343ccc7810d961f2c3d885de81a70e841cc833b0b121bd437986f101a630d460c8bdd0d960cac0158a9114f21044611907508ce18e453f861d14a9034e2c586f1059e31345ef86cb00561e641f88c3f0822034a3ccc5890dea1bcc2338639138a31220afc58b01ee007c00683a107320cec1d382f9196a312c5fc832b02be030409786b780ce43a45aa415f996a162c0af83f10a361044644415f8b121bd437984670c7240ea045c399074e0be437b80910e6a1b2c61a8bfb03ba1adc3a387a10f0a0f1c2ea806702be2d6404589168e6b32d46188c4b0e6a2fe23cbccad185632ac6238bf30f130b3c39ac32b202110f61cc83a11261096e65584a51795048e04886f70dea1bcc3738a5d148a27bc52d8a5912de244c51f89bb087a0dc412d81ab069a172c09147338e621cd463c47318e661cc23b7c59f0edd188637b86f10c4228123b7cb890b3a1ca23b0c22f20211d5652287538c8e2ada39dc6f70dea2b743238a588e6f15fc2bc8495075a0e9c0a98571097e31e464a8bad17a632bc24184a1133a294408688ca8e6b31ac2518bc08e67127c2528bc48df71bec5dc8a9505a23062398cc9509422f4a396c69920ca1192394c399074e0be45bf8b69170a2dac393c6cb14391c6665a8c7d0dee) (ReplayFast.packedGroup 6 0x18e40158a19141e187463a47d78f9a27b23dec7bd00991f3637a86f1141a191c504433f84360cfc3e5d0af009a1f060358bdc8eab1914525433f8b4215c42c1804d013a167421c82170b161bc41d683ab0e52428c3e08c2b0bbe30d45ee833f0d9602940c48895177203c43aa803e8f8301342ce82390f7b01ac5f947b58b0615e43d8c22908151e6607b81388f031ed43e647638f6a1fa23aac3ad0b060eac04080ee80ff168403f473d8dea1bc4506864514111cde1d690a280ff168c03f47319956311c1688bca8e37264c05288908e2f1d5455d40d18ae215e4288857f097e1bdc37a86f1045e034435b8443157e2af456186450bae32aa068c6210e3632b203fc59f009a02741cc83ab0b3a094c2b88583087201fc1d382f90afe12fc37a86f30de2086c19280d102be1cc43df81230d6e105c11c81e3141a28245058c4b0e2e3252068c04d013a0e641d5859d04a6086c03f80d1215e177a398c09d07320eac12985710b0610e42bf84bf02be1efc20b86208d6f31f435b8cb48247048c61840d180fe162437986f10d3e13bc8578c2101a230c203fc59f00fd177e61084171855173e2b88583009a027421c858b0de61bc41f88415141a282c5038fed0d1632c220ac4150b9e31c203fc07f18f2013404e85830af215c41d583990e5232d42ce843904a6144483a85de8e3715e42b8851101a9176631c8ca882fb0eb42bf83a7000200440ab81308247308424f8c2481a340fc612407f8afe15c425f804d013a162c2c1857907560e642ec87e10e52167421c8253042e086c114871b0a2241d42ee807f02fa00fc1658287024610543108aaf01a2308463a82391fd90346026857f0ae212fc2bc85110b06027421c90750bba034486f86cb0d5600aa20ac415082e31a203fc5710af2144404e83990756094c1d382ff00fe08e40f1417d81ea013404e8589075a15fc14e90a302f91ca62c486f30de2414a393c2d3178a41645d8470590fa02944b745d9809a02741d583990bb21bf62ce82528d6f127c64b4649986a0b4c5eb45d98afe15c425f804d013a162c37b86f5075a160c2bc83ab074e0e6410d90710a22428c2ec82cb05fe0a44143859d087241d42ee812307b2171c1088019007e012c09845dd8ae2160c04e8439195a31c464285dd0c5f104c06a41238ae215e42888583009a027421c90750b121bcc37a863b024630846348c75047210547f641238ae215e4288857f097e013420b80d1024608e405a45dd98e2127c64845d98ae215e483885110afe12fc02681e30bb2174c11c8c21024630d22ecc5710af241c4288804d013a160c2ce8439195a31c483a80850b9f104c642404d8b46013224ac081045901362d0804c8887110c8618bec888713ec27b8be8880f1ca45c443cd8b9e158c37980910b9e1a34531434b874232b46158cab188e0b3c19d8bf30656173a03fc5710afe130c3788c3517ba30ac6188bb900fe3092069c6f70de600f4573868d150d0136026827f16d2167c37885890de61a8419c827f18322f74610869f09de0c9461880d30696142c612849f20461bec00f876300ce2cda1a5c06f1845034e37885890de61a8419c827f183230c4610869f09de0c9437a83ab074e0e841cc859d01a6142c612849f08ca1e4c3d0875d172a0a0c15182ab0df9034e6158c3107320e9c17c8c210b0615e42b8850f0862308c07b846f08221bec3178bb8809b034c3de859f0099096e2eb85d50bfd074e5f9806f1909035637986f115722aec3458ab2816b3f7c0ee407d8de61bc42ec8563150a1a2c5414063992212845e5404d8de215fc2b8807d097e013482f80f50b3a018c6388c7d016a31e2031c0d5045e16741d38399009a03d417f88c720be15fc2b8807d097e162437a86f301a21cc40319075081a074c5fc8c950e6e13ec31d828d0bb1074e04281838f320f1a0c0c7cb0f61018e02680f500fa1cc42ce905f0afe15c425f85830862018c6558c8917f23254208815589f22aca031c04d000e231c2c1859d0ae210c406280f500fa1cc4068905f0afe12fc37880630bb23fc42b186cb1509018e03e857f0ae212fc026905f0b3a034409180f50e62035411780030b121bdc37a86f307560e9c109828d0c76073c03180e50422171c1ec83c50f0a1e843a381d903ba0d2c1698ffa81ab16741d38399009a03d417f88c720be001c2bf857100fa12fc2c585890dea1bcc3788583042e086c06580c3051a10c431d83ef0e6e02240318c7118fa02d66358be5178201fe36584fb09462b6a031c57f0af2162437986f50c7612542b884bf0de2034412d87310d9600ac86c8acd0c5228aa026c04d049a15fc2b8807d097e1bc41d68579074214440318c7118fa31e46358be50d9613ec56d84a31782007c3b18183168225040b68b9e80c715c42bc807d0a2201342c5858300c641d41f780bf0ec6102a031c07d009a093406885710af214442bf84bf075a160c1d0843100c60554109807f0ec6000405a8181012501fe37883ad0b0615e41d08183080e0f3422186cb0822276449a80d500fe026a0aac58b0b121ada031ccab1912325420884f715661cc400f87630bb901362bf857100fa12fc2c486f50de61bc42bc821b0a2216740268c7118fa31e46358be50d9613ec0158adb15d6192404882870c76186c63a404d80fa16742b885790a22)) (q (ReplayFast.packedGroup 6 0x110e04281e30766013437b86f5088617f607a804f82f216fc2c1857f009e0f92221c5710afe12fc39985fd076601342c7860908861b2c81d44438056186c86c4085825a32b40428caa83c704b402685830ae20e841cc843101a219d404387290676074e1d6857107321cf206acc35189a32d416781e281a304b40e981550ae2160c09684310afe12fc06a84430ea6104406847539912127c63f40d18b0604b42b88431009a0344820473d85d2068a394c2450042032a393c6f31882312461f8c4509ee1aac56041bf809a1bd4378857f0ae206fa38dc245087905562c185710862322c80485710af2143c2bf84bf1916325c35b815517f51c5e308858e8b9f173c37a86f10e2d1c661da804d08e2163a385c3b5009a08d2382c41508222dd237ec46d0b1d03562bc85710d1214342bf84bf0246308c20880d48ceb091401081ee8c8f15fc2b884bf025a01341d685830862110c399802505d203d40f78139048a428a221c5790ae21a2428686f101aa104464484430d962b6a2fec6890dea1bcc37885790ae22b84571868b0a222b5a2efc2450042163c14981ee8ac7024465a8bd70e32129412d41e3812232b437b86f50b0615c42188c8b149240240f141d3825a074a2b0c3252045034e2bc85710d1214342c1812d0862146c2088c3f0af215c4344850d0de2110c5f480d306561754546451b8a36158c2b045d98de61bc4415882d0d1620ba2b0c6f30de215822dacc47059e32aa269c0910bae2962027c019009d12163818fee867f3fcc3ab430998521644616412d8b061bc402686f70bde15c42f8824d08660ecc117840d1fb61bd4379857907420e64096830913f61c0c2428c1917ba3094616833f0c160cec61a851108cd121637a86f30af215c413f90af0a22103c63e8c3d17ca31d46358467865613ec5448ac71515103e02690408613013437886f70be209347ed83090f822da2184c12d009a1bc437b85f1045e17bc206904104fe0c221eec4fb08c50db61d9833f809a163a184cc7918fa30f43c48be480a70e641d382f90df60244857827f0dea1bcc39a80530c8a1294534868d17ad04b62c186f1009a1bdc2f785710be2093421983b3025a08d630a858e846312941e3412d809a1bd4378857f0ae204b40dfc60f1fd219a2096c6f1009a1bdc2f785f1049a06fc117840d1fb608c40968c31208231e2096c235025a308211ac04d208201ac5f24179809a05e2118cb7316c22de45c49059170906fe37986f120a904b60df8c34816b17fc393864880ff13ec232404d8b460132029c399074e0be437a857f0ae21bec26380911466191451b404d8732014c026809d0756167412987cb0435014e2d185a10b3a15c42c1804d013a10e41cc83ab04a6162c1d683a1042e428c0968231082a0fb482b8f2300a6167c19f841718f1014e37a804d013a0e641d58253046a02d42c585710b0610e420a83f100fe162437b86f30de216d402980a710ee21d4242864510de119c30d85d880a71bd411a86f70de61bc4373884f12ca257c4b1895711ba111c1328541090a134c02985fd139e1ea211ac961014e21ca118c04d0462167c0358bf8846304b4394804d013a16741cc83ab04a60db2096c3ad009a02742ce83990756094c10d90a3042e15c42c184390b161bdc37a86f30de20e8409684150bbe02a405883dd07da08d41188af918e2415c791840f10c6211442f886510c20d3419f864710a60a1c835830910a104b6026859d025a167c320cc31047232aa096c3ad009a02742ce83990756094c85182170e5215c42c1843900fe03e42c586f50de215e41d386430c82144c1f690570cea0bfc37e87050c8a1c6c096875b00191c164cd80a511291bf64cc80a5112519d6026809d0b3a0e641d58253042e162c2b8858308721ca42bc86430c82144c1f69057075a428c03f80f9016a16242bf83a7053a42a433a84c7003200fc025812e8ceb173c37a86f10e0a1d4c55d46418b3a013404e83990756094c10d807f01f2162c2c486f50de615fc2bc857108f611e42638641050e18ec24d4641875a013404e859d07320eac12990a3042e01fc07c80b50b1616241d3829d2152006401f870b025d173e37a86f10b9e402c04845cf8c8a192c525436d8ae2160c026809d08721bd4504807f0b121bcc37383a70732190c3eb87cd0e7a0bfc1b68a0502160a1c092863b0b9e3fb44f588b308ce19040808a0286db1bcc3788a0d141627cc39e868d186a17fc63e40b58b46013404e83ab07321bf405a41e38eaa17fa05ac5a103c61ed410d80b5215d0c360368c88816b01343c281e3013a1bdc37a86f30de21b9c1d685830ae209ec851859d0872167c2e3833f18f22fe41ec8417141a282450589b312b202d41b6830d03120b5c3b387790c361f7c33a478583c61e143dac59f18611e160f1804d04720cfe2ce900e83c7168419f8643009a027437885830ae20e9c1cc81e30b3a10e461585df141a1f5c36582f90e5230d20f1c21b215e01fc13f804d067e085c10d809d0b16162437b86f50de6160c2bc857101f216742e3843907b2078c165828703ba18ec3a385cf0f42144c3c283ed0f7a12743da83c51806166463a47bd80fe162c2c4857f0af2126c23b41e38ae2160c026809d087201fc13f858b0b121bd437986f103c61ef43eb8415082e0fc463e84670d96) (ReplayFast.packedGroup 6 0x1bac11041ad89a206b206bc6eb01ad180618c8b968bfb1bb433d45dd8dda19e22ecc6e90da9173e37486d68b6b1ba436940dd83620372071c1b101c5037e0d880de828f06bc0a34143835e050a0a2c1af028915a637586b48ac71eb439c451b8ed61d7a269c76b0e4912163d0872288f71e8438f44798fb21e7223bc7af0ad111d63d4856888e71e9c2b444678f4a15a2221c7a30ad10e3e3ba838e887b1dcc1c741978356065a070c1b101c106660d5819884671bc4119423b837208ea05cc1b1017110ee37790c0886b009c8564415863242a2207c01320c5101e18c907e81e706e407940f1837203c2077c1b901dd05fe0da817e87db0ecc1f641a78366069a0d1c1b303450fc637b860087df0ed423b43eb876a11d21eac3b508e50f4e1d883d487830ec41e943b7876a11e21d6c3b508f5055e0db815682a306dc0a84153836e054a1a5c3b307d50c361d983ee86131bcc36342f78de21b9216ac6f50d0d06860d981a0834b06cc0d242c18de21b8a156c6f10dc109fe37886de84b71bcc36241e38de61b0a0dfc6f30d8105e637f804a82bf013416a415583ea0e3c3b8812d8fb21d32091c38f0ad2422c3bb40d58b2a3efa069c76d071d02ee1c787790eed02d62d3842d0123008c853408b81ca030a042c49f09ee40e2031c43b0ade10d2029c6f3195a303c64d8c5d19522ea43558487055a28a2025c0630096013430683b50b1d012e03183b5009a1c5c05a8063076a04b4026804b046a057a025c12d07560e841cc80850096013e1298930809702ec03183b5009a013c1f886fd00c602ec04280d3009e0ed41f683f107420e6419d8219043608bc02983a705f20eac04586fb003e05e409a800d0096070c108408b87320e9c17c809114ca1cd432285cf0baa1cea029c399074e0be400380f720c2031437d808901221cd436583b6809f034c1cc83a7010a0be403183b5009a0e84027833b0436086411780bf01821c6400680530dfa04e2029c6fb01161cd425280531771013e03183b5009a1bdc37a857f0ae2035426380f7009d035604283a107320cec0698399074e021417c8063043602fc060879907320e9c17c86fb079a31342b18c3481a7021409683a107320cec3cb80d1845e086a05dc583025a15c42188063076a01341d583990176094c0428407082a034406986fd025a160c2b8843107320e9c05d808505f2101c20a812281a70e641d382f901a6035418683b5009a1f5c365823905ee43146164123809a173c6188641208103562da8c2a81a71bcc0488a4d0d16291a068c399074e0be406a40bb8ae215e42898583025a15c42188085017603441cc83a705f2018c1da857f07420cec10d8219045e0554069849d098e03dc00f800d01160b3c61a81231845055665a8c890247104428d40d38b9e10446458c23059e0f32068c3990742313461f841102a902ee1cc83a705f204b41a540858e16018e37986f10af215c403180850c161a7c1b6850e810b021405aca6b009a1bdc37a85c11052275a042c063010a09fc610408580c6013437b86f504fe048c612808509de078a042c6f30de21a7c302830880c7018c04280b50766121205ac08500c631f4635812d0b0615e42b8843118d2143427b812d18e231f424286f70de2176441d85d5106d0216031812d0175018e09685830af215c404280b501a210e40e98085016a034412d804d0dea1bdc04286f1016a018c17a85bf07b229ac337849d05aa15e42b8850d0b0604b40688439037e0b0438280d307820c943bf87e50e4e1d5c3c683ad180e166464943ad88c20a0c315887e85830e841d382c1188e32446428b7f1952303c27b84130552289a031c5790ae214342c1812d010a02d40688439037e013437b86f50de215fc1d38399098219ac2df85c107b242240318cad192e2f5c38284a10c41018e37a86f10afe15c4260866b0b0610e40df80630e0a188428d83c3064a1dfc3f28757075a31042508bba80c732145bf80630c5d03460df871a816b103c61a8085037e034405a84430879103e04281bf01a202d420683b30e061bd437985790ae20e841cc85110676086c117840f184a3064616846717b902d61d985790ae202d21d6c2cb050903460968085037e0e841cc80d1186a322c804840f045e24c2068c085037e04b41d0839901a20cec06940d1809a1bdc37a8c2b188e324464284f701a212740f1c4650f1a1f943bf8fe081a3013437b86f50de2199c33586030596170465481f103b61d1c3a087a10fca1e4c3ab84630c560a02042c12d0b0615e42b88085087203440e981e304b7322c0368b8883c704b40f187050af215c4286858308720e841cc81558676146a068c0d10ae2160c0968085087215e40e9812d03c6191c0aa41e38af215c4286857f097e32ac2ee8b7e81a3021409685710b0610e42bc80d103a70ecc05a4085809a0eb42c183ab03c60ecc0428245004219d4043871b042e07ac14881d304060034061808101e502162bf8571097e04b437b83a7073202143df82f909a630d46268cb50d6e0b3c048825b14b1134e1cc80850afe15c425f81e30af20e84288833b043601f40919075088708bc026840d208102160f183b30ae215e404280b58a220fc2042c1e3076615fc2b884bf009a1bdc37a840d010a110c35b85fd186a32d437b83a707320bfc32484d30169))) (q (q (ReplayFast.packedGroup 6 0x126c0e1801300a616fc1e483eb07d2098c3658ffc83870eac1d08399067608640e1822c82fb012c014802b048a0e841cc817d06760862147ca6b0f1105f601d83b3001a13c4186836d0af215c41d583a107320694288846d02fa04c4874822c80570e841cc840300561e8c2f7402b86da0e841cc802b052e0cea015c04b005201341e98561080614ec015850c80fb1f344d5402b80561174001836d02be00ec1d986f30af2182482f8975052a0a3c84a807d079a192c5fc8bad09f617ea2b0c4030a76026c1b6815f0d5617e430480f520be0a5c3d18caf0ac22f3a2fcc3a1073217be19d850d86da14ec201845d0c2e0eac1d082190a1a08a43c4440381360db430185ef02be1aac20145ef86da180c562853b0bde17e22fdcad1145a040446945f9989211740af86f30af215c41d0839906762fd428884fb06562a2a2f7c591013514ee122809b00960db429d86030c1a1dba2c1c15d124914ee1b6815f0de60e9c1d083990a7632543038615058632bc6258bad06762fe435582ab0656288229dc73707f60db40af86f3074e0e6429d8b7f1922185407b858317961cc417d8bf30d5606244b9453b82be1b2c01586ab0b0629ac29d458386da057c1d383a10732181c30a847101ee31245e782fb06760b441e64561894601f2286ca6b045913c62c185790eb50db61b6803a899727dc4fc868b13e912263c28194880716543c943fb8bde00ea0afc15f194d00ee01d804b076201342c786050ba240121fac54506e64282157c8eb021a228a01dc03b0faa01bc5fd4221925e263c0ad8a70843b236c4a9816112a105e6072805a82bf164c633409b855e29ac605403d8b2e316201dc5830af2100c0af817918b200f404d86cb194600ec813403d8d1215e42b885130faa05e401e84fd17e100f60bc8c59007a29ac813403d8faa012c1fd817918b20fd41fc815f0dee013437a85bf07c6170437883ab074e08440dd803b19461b2c01e802b044208a44f0403b82f2012c01d8c8f0fca1f8432f8c4482f3057c2c185790096100c37b804d0dea16fc1f183ab074e170434487d50ae2098c3658489042208745d383fb007614343eb84f7045205e210ec15f0b0615e4025840304c61b2c344857109960874286803b0b263192265c48902be160c2bc804b0806098c36786cd0ba61bdc02686f50b7e1f5437986e707560e6427884fd0d162aa455685d70bf217544ff8a9d04a603041e4809d13222a8c0d5819709961ea2244ca6b0b2a164c5ff42638f7a026a0bcc6f70de605e44ea89df0b96277210ec6f70136098c2448aa50426175c4fe4179843a1bdc3798fe504c5057e0af856102f216545ff415f8ac2057c2e8c5930b2231820bcc5930ac1057e2b09003009601341d890c5009629ac3f0906702be160c2bc84030d121f5437985710a1a05e427b87d7192a026c2fd868b148105e60258a6b0fc2419c0af85830af2100c3ea817909120f341fb8ba7183a0b3c61c41798b0615e402584030dee013437a85bf07c617043ea83ab02f2093410980f104c61d2c1fd81c5012d1586344804b0faa1bd42bc85710fb2143464784f7111e29ac3f287e1188a419c32f8ca30ba228f453083cd0c8a15823f2c1bb0faa323c27b85790d1215c42868c590b06100c37b86f30afe327c248847f153e2b4456783f907ea0fec110822913b51f660258c59009a0ec42c786070b2e327a32fc04d0dea1bcc32f47d7991e0fdc62a47d598a6320a3e6ca8b02b624fa3e5c4b707591226379809b154e1a3424442638dee1bcc13143fb87560e9c1d083990f960fec59e83f70f9731641fc8b488f830ba409747bf830e08bc06547bd807a172c015472d8d961cb2088c97f12da044445347b580520f4a3d7c2290026072a3d6c60b09851e9e00887a68f53049c23b47a783f2072a3d2c49d059610342ff470d81fa1c323d1c57f0ae203e407a84c28f43429c23690748bdf013437b86f1084617ba3cec2fb03d91e6607c83ac8f2f42f4233479394d6304a3c4c3a707420afc3a54785939e1ffa3bfc1f90ef3006c0f5438d8bda0bda0d8c1b108ea11cc383825501c20e340a347778a4a144a136c26d07e10c7e01481ee80af015c18f81568eeb138426c83d08ee72db45b785868ee309ac079476d8ce6193a3b5c1fb0e3607b40e6831106fa0bea3b3c569217a424a3afc2cb03d91d5616882848ea7068c0654723894a1c8a3a6c35704ce0eba3a0c5a707811cf65a38b45075d1cee16782808e7316446a4473588fe37fa139c27307e11cce3c087448e4f0aec0e6471b8b461c6a392c4a305a60462391c2d30ca11c7e24f83c48e3707ec0f54719982a173a385c2bb05390af610582bd03991c1607c82a08dff16841e046fd801e0032283c4b7086a0f4c22583d30dc60f8428342338d4a1a841c082328df71a9c34f835506111b9618b82d4860303e414f42fd86020e4c17e45078a02141c2c346e38c220eb2370c20103d51b7e2d1820105be07b236bc45307e11b5622683f08da716446c646c789061182362c5931df91b0e01180271add1b0616981dc8d6f1e3435ac7210231158e2b1838e8d0f1e040d7467b8b263b4a33cc3c50cdf3f8c230466b86260bea324c28102021182323c45501e119063ea90bd0ad118be3d588008c4313e423241af8ca2119436484ef0d4d010e0d780428443) (ReplayFast.packedGroup 6 0x215c472883712962c9407e859b12d20714598403996760e941cf83a9072e00e411b810080732c943878581074a06e40da839f0af6075442488810072040c07f80fd10f6222443c849b0c6e0a1c2fd82be83ab2cec1d2839f07520e5c1b68039020304040ea4837837206dc0f8802f00c22bf2387c1b9036606d40db8841114222a41b68038846f056c59641038072000c00085810ae606e40d981b7059604bc594810303e201840f68afd0b5a16bc5a984c7167e12943f8802f1185040e0008003036e06cc165812f1652040c01c81fb16760e941cf83a9072e08da1b6c09f164200042bc4103836606dc4a5810d115d00e659281b9036e00e40308afd166a2cec2c083a50af60e5c00a8837107a213408182ff0b3e171433e870e820721344278039037206dc0308afd166a005441b883d1676000c00083a503660e5c098811d1182121c2408103169e2d1445b836d107d04762c0857b0239213e0db81b3115223140ae8b2c909b00e40dc81b700c22bf459a8015106e20f400180010b0206cc2bd80ff01fa04f45948131093a213401789c302ee124c25b8b3e909b16041d281b90af60e5c44488790926126c25c883f85760be241ec1b9036e26e445c802f10f520de59d8003000216040d9857b036e0b2c0978b29059a0b4c09e8b3916a6183c14e82bb0e1f126c5a78487118100e659a8005000600041d281b3073e06dc5928039059604bc59482cd05a62ce45a9860f053a071438182c8807307c400081b9036606dc41b8841115200e411780a501862c8201ccb3b074a0e7c1d483970072075657e8011046d00e601c870f03a920de0f88b3b000600042c083a503660e7c2bd83a9072e06dc07f80fd0b362cc400881c515fa288c09e8493165204c424e84b702ee2cfa080c02d000600042c083a5037206cc0da857b075206dc42488a1005e23dc41b822f107a0b2c0ef8211166a07140ea8b25120a1d1c09e810120a22ca449581310926127425b83c5167d20f60db81b5114206cc4728003000204bc487810d165120de0da81b311ca06e44248001018624040528b2080ef0e940d981b5073e0ea41cb8b3d18362c3c0098bfd042207cc47b894b02b22f8203ac1b9036a01d403b8848905f184c19886a0905b0c6418881ec90530f8c00e83c08c5b17042e184e7063a18b416a860f05851ffe02c805f08b208ea3f8c85b021a210a3f7c05f00b2136c22c804e899309942238194898b13242b684c48fdb0ed41d884db097d1fa600c813889c3138426c83d28fcb10941f647e18b5a420a3ecc42907d91f5e25084608fab07e4008801b0b461c6c0e687a70f8307b41be831100551ef611482188f5306fc184856b0a520bdc35347a3870e15640d247a18a52096a0f4c22303d11e5e10c821b044e088c121804c8deb168c0fd831d062e1bd40e641e9844e168c0fd82130e3607a40008375039a0c44026474d84521d323c9c31700991e262cf90828e9b085c10c81d30e991e161c2837b043517be1be85ee8ef31a8c353860506111dbe1f690750782429c32fc5470cbd1d3600982290f5e1d2c3a681ce8ecf1e5c2b4474d869e1d323adc219042e0ddc3a6c26900990826008820903991d2e11480130f5e0c640e747378aa60692286c0290a191cc600881f903960d5c0e646f783f6168c0e586f5800207b2204c029214d1016204857708091bce2aa82c0871b15541c641ff803607fc0f3431f8b5e0c7a378c5a321011b9e10d8351042d1b3e10187788d9b116c13c83f08cbf136c0af464b86660862322c353213918c62d78029043607ac10b83750c030c4c13741a7843609bc10b406380c600a41bf855700c610dc0d385af089604ac1e9426f84de0d4402645fb83f6168c2e245f983ce17be1ba821a8ba3088c10b45b1804215c22bfc1b9036e006c008857e8b0f06cc0db87c08aff07e402c4579837206cc2b8c2450185159e25090388ac306e444881b3015a216a29dc61507dd14362d783c08a0f154c0d044f182320f1c269878689d7136424ac54f009d11b62d286db0ccd100e309829e87f70de42a681a2879b09c424a43af85760a6a1d5c0f304d6085a1d3c65b0dc90e862ce90808733157c2b285670d1a0d9c3b3436d81ee12e430683ee858f15441c0866505590b16275832302ad0a5627581528527096c2d8828fa1020c2209bc6310b1d04ce0998007026d098e2c585c083c3142c18641d3842e0ddc10c41c38a4e14b41db402b80561d320bec02b0a0d057e01581e0819f00ac067409b80561802029c02b212d013e0158586809b00ac1d7403d858e0e6c162403b801e007c0a58178805700f4015804d00760ecc2c78605207900f6015804d00760ecc2c786050b2200f2025c4ef081a41d2015c36d0076013437b86f50af215c41d5839900960fec015804f0c2a026c129821704360a5c288907500a60c3204dc36d009e185401d804b0af215c421281d2807b00f464f404f8076012c1b6804d0af215c40278425004641d43d08510809f00ac02583fb07560e841cc804e80a713c484785be80570db4015821b07320e840258029009a07bc149833a8057026c1b6802b0c121742015c02b01360db430185d08057012c014802b013601341d3839902fa0bec0f6828f009600ec1b683b3001a0fec0af804d0dee1bd42bf8579074e0e8430b87a10586)) (q (ReplayFast.packedGroup 6 0xe601c8077014200d2051c1fb03d902860dc81b30b6101de01983e9037206d404a801300ee216c050409f89461cb203bc1b9036a16042bd803307d2025400985730b0a01dc3f8877280ef01ac424403980660fa401c87e500ee2d9c0358bda80ef00cc1f487e50846131c01a83a9072e094c22e8581074a06e40da857b012a0004009800f0422124c0518571037206dc03b8b6317fa2c2c11c8481136a22d4017886c80ef06e404f807710d221b40f98239160101de22e81b900ee120411c8b0f03e6219a04fc45d0366029403b84810472027c58781f3128d02960d980af03e625344da859b014902be0d98b01038a027c4ad40a398b6166c606403980660fa426380a3183e11742c083a5037206d42c2857b075206dc0388095189e004c007821118022e742498b1307ca07cc240803910d200c445840a3967e019c5f140a1909a313a03ac6db0e9101ce03a803880670ecc263845d0b0215cc1cb84ef10b200cc03980a1098602bc05185a30b42167417b8561094611943c68ff30e021cf41188a4505a6307a39ec58507520fc4251873d0baa316c2c98c988e7b06cc0db8a59134604344674701836606dc52f89a5021a2342051c3b3006615cc263845d0af6028a2b0cbbd0b262f1a0ecc4a3204502be1d2839705f60bfc304907c814300cc42c83b3098e11742c08573036615ec0db80a1026612fc2d080a28143131c42c8033076611742c08573074a06cc2bd83a9072e06dc0508511074242042d185a105f212fc098801f04a641c2051d0810a21028607a85110de20be2039c073170601ac5fb407398c611742c08573074a06e40d98585072e06dc42d8851018a12fc1f28c77163a008400f883707b60bfc5e88a3b131604344614033837206cc019822f014203245c0859116f500ce39e81b9036600cc01a801f018900d642f885680671cf4019885b10be1eda019c4ef098e216439e81b9036600cc01a8021018900d62c08573098e117426184ef015e20dc81c885f1642028c2b04033837206dc019885310a220dc232878d1fe63f741e283d900c207c40ec8b3500ca2d9a019c853106e0e5c1d282ff08ba16042b984bf0e0211943c68ff31fba00cc6178b5317a201cc0ee4033837206dc1e28861160e00cc01a884290c306e43608b35161a01cc019887c90a70e5c1d282ff08ba16042b984bf037206d459f8c77177e307c25182d310a51c0622e85810ae612fc4308c77177e307c251870090c30e5c1d282ff037220dc232878d1fe61c847ee81d9166a2edc5868073078a21f40188116906f127c2508bd08e7b21642c083a505aa06e40da840f0e7a218441b8c5e8e7b06e40da840f0b020e940d985850752216c42885b10e7a0f9410883f10b8d21661d9859f10b2163a430c57b0b0215cc2c285970ee601ac5f04859898e11742b9857b0c16144241bc59b18211fc62cd8b6280e706e40d981b5036e01ca057cb3f00ca2dc2050c1b9036602ac05780a110b10abe1ec81f10b8901ce15780730fe1131e2b9857b106e0ecc263859f0b1e182c306851090bf019c0328b5e90af2c840358b2c90a306e40d9904e8f6f2d3c2cb8b3a8f4b0ecc3814075837206d403a888700e624a239ec1b903661eda263c851106e15cc1d281b903660e7c1d483970f4a01ac0338b210e7a216c2d8850b16ae0ab42638b4b0f6f093421480c8898f2cd459f8b530b0215cc1d283970d961edc00f8b2905fe131c16990ca8f6f06e40d981b701860314117840d0c4a1edc3dc9051206608c40ee8b29059603dc09747a590a220dc0dc81b3036e2cb40328b5f10b616c45f58be317b6215c00f808d01ee04bc062822f0f4a04c242bcbdb17c62fdc2c08573074a06e40da839705fe131c5d782d310ad216e0dc81b3004610940624857894a214e43e8073122521460dc81b5081e08dc427cbfd0b2a315a426c59b180121265f0859317dd20de41b806900de210659681b9036a103c1b6483f80d22cb241ec06717cd20de0dc81b517ce019c5a1840f180a165464045878cfa18ea08ec5a50c1a163a03bc5810ae616142bd877309022dda01cc1b9036606d40db8001000600e400980771092210442b858701fe222441b811d111a05741b6c36d17c120de0dc81b310ae06dc42081311116043c5d9859b17791c3e12a8708832f15141b981968b0f00e4009857197320e7c1d283a9072e15c203bc03900260e941cf83a9072e01dc5cc85718b362e42080c34d0ad101de01c800f000216042b981b9036616142bd81b7020222a404f858700ee15c43b94587836e06cc08088a9036a228401c815900260db62cd8bd8846f166c2c98c0883ab166c58540a58b0215cc0dc81b30b0a15ec11780a5046d04060008003036e06cc0ea8039001e2c3c09e8bbd025e00bc00981010b0215cc1d281b9073e16142bd80770b0e30dc15f82a712d226dc04f81df046f030c3b941d58002000c01c8013001e166c08041c5837206cc11780a101862c02081c609053904061d281b9036606d41d481b7161604f40178bb3025e040447288f70422077c0618103120104060db81b3161604f45d9812f005e0e940dc83a901fa04044db89690422077c06189e9020702945b14101836e06cc09783a5073e0ea415f8587050e08444df894b02b62f6201cc3a5037206cc0da839f07520e5c59d870f0072) (ReplayFast.packedGroup 6 0x1c0c2b040a7836606d447683650372212c07085850d520d0c053893d061e135c06c86a3021a097412c826511f6240c49d85e504e5043635484d7061e1bac0da83a503520e7c05d87df0bfa186430f89090d4a184c16140d9836a06cc03e8573072e329406c82ad023606cc0da88ed0a8a1bac0dc884b0352043449d8265088e02ec09187df0d6617f2086c1b3036a23b42a286eb0372212c0d4858507520fc42e985cf0ffa20044019085017617f412c86b312061eac2f3843f1265036637581b50372212c03e81b30352161432185dd0fa61f7c3fc80bb04ba096413288fb120624ec13985e50ba616d408d40a78d52038405386a300fa32940da81b9109606cc47680d91276172c2e6822111f6043458f8031005e24b42de88f8821b06e42c2857b036e043408885bd20b60162088c1b9073e0ea40db806100b608340b5410d802e00645c3818917a903660da81b9109606dc2dc85b711f201840178b1e814f1aa42c08573074a0e5c05382ad05aa181435240a78d5206cc0da88ed01c201f40db86530cb2195c48a8133021a1a945ea407d8ae606d41cb868900fa0ab416085a5014e194c32c865701b20444089815b1012163a089c1b3101a163a088c1b3036e04cc2bd839f0d12096c4c08a8b150228d40898bc70d5619f45e640d98d1215cc1cb82ad0c860b042bd839f04b606cc0d481b709e613ec27a81b105ae0c9c37580d902ba0b64088897f099a11cc23c84a681b31bac0d981b7026606e40d481b511c6211c486891d021a0c0c1b584cd094e2f1c3cf879b0d621cbc069844301b205120d8c1b3036a1102053c07d0af60e7c344825b036606d405381b10883059c0b0868f11e506c63448573072e0ab432182c1037206d419481b105b205744238447087e24842f1891a836306c416b443d837206cc42a826513050ca60d981b5130a05744914327836606d42c142d9837206cc42a8447087e260c2f1897a85af06cc0da81b7113e057445341b189ea13cc0d480dc828302e40b68142814f1a242b9839700fa0ab432182c10af60e7c12d81b3036a029c1958327065205040d8893d02b626a20d8c0e10c8606e40d481b50dda0c3c26b85dd0fa61f6c3ef87fb139e02ec0d880dd05b2056c2a1853f031a212c499893905ae09642f6866511fd0b662e981b9036621742648259134e17944ae41b18ba606e40d981b102b62174264843f134e178c4ca41b18ba606e40da884b099210fc49d85e3126505062bd839f0d12096c0d981b5021e202449f86ad0d5e1c0c64e410f82b6148c4d540e1836606d40db88ad02b6229206ec6ed061e135c84340a78ba606e40d981a9036a06dc4c088831516247c45f8a890dd6148c18784d70bba1f6c3ee89cf09922a1c2f18a750a8610fc3d5407d8af60e7c344825b037206cc0d481b50b0a06dc08d86e900fa1cf44c088831516247c45f85450a460384087825d04ca098412c8441150e270426582730b7216ec2f38a8914de29d426b8031088a029c23a81b10e0e05b406e410f836a247c2bd839f0d12096c5458523069a06cc4c0854506e606dc45f81b911061ba40d4810f01761f7c0a08a8705b22a242db8a6f088a135409142d98af60e7c344825b151606dc45f84d70c3617f20a0c1a901761f140dc84c91105043e0d989810a8a06dc45f81b911061ba40d4830b061e270454485b9150e111c2de819514de1f0c26a87aa81c315ec1cf868904b606cc0da811b00fa1cf448f8a8b0a460d344c0854506e606dc45f81b911061ba42b981a90b0a0ea42e983f1150e175c13284470baa132c53a810f086210dc04e82d908ea110c091870721ae03840a0819885b3133426a8a81079229ba0aac0e10e0e10f2087c57b073e1a2412d807d0e7a16141d485d307e22a1c2ea81b9110609942eb86cb036626040da891f15160d342a28373036e22fc37481a9072e043c12981d102aa27040ef8a35021a0c0c06987fb05b10556132802f06160552087c5d30372220c2c283a907e22a1c13281b5123e0d340db88bf036626040d4809d10b609143468a350b9231b46508c27202217fc621810f05da2f1a346c10d0606158c0cc407d836606d4348868d00f91cf60d981b50d16160e2c18986871b18442859075071a1a9a380c4e1009d1b8e133822c8c0311fc2418de68b630c6c27281568ae309140f54561855a0e8417b44eb8aa6068a263c27101e511a6126821a88931cfc32f874087cb0f4c22590a684230c34224907483ab00447fb41c5849208fc02641c386ea073c30081cc815f112430881c30c221b8c27583b6814312042314077801e3fda039c46320ca1a5a01cc2b5053500d61c883370f0a1de2019c57b0ae6131c22e850f006a13bc263803307d200e403b80a1015d00d603b8039077e00cc1f48581037206d42c28035012a003c1f28073109e0f6c0ea40af881a0e940dc81b5073e0ea41cb9039093a128405780951662166c59d40af877e16040d98585036e0004001813116522ef400783e5160e0f6c03940a5878e3f8c22f4077807200cc1f4840d0766131c2778077006a028481c845d0ae615ec24f8b530f121442050c0330072103426381b9036606dc277806717c20284046822f0b622e345ed84812072118c24e878d02663f7423440a1807200cc033840d098e13bc2b38bae80ef06e40da80130129))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36406b86190c3e172c2e6896712f2038410e40d38b0a0ea42f183f0817f038c0d980791016010c0da80db017e034c29a853912fe03f408d40e3836601e440581b5073e15ec37486eb023608844c340bf836601e40da880b00860b5c03e84cd09aa25fc4bb80fd023601ec2db843d0366260c40580fd01b606e442a8573073e16142bd83a9072e06dc2de8949005e0c2c0718715016e04b43e181f503ee06540e881bb0ba6175c2ea895512f6094c1e480bf086208643bc830d045a2c7c047805880f706cc0dc8855036a238c2c2857b00e201ec205897881b706cc0dc8855088e11144c185b712ed034e02181b3036a01e4471851f0372215416b81a90f56119c23b87f520da305c1a3872f01a6260c2dc85b7129225dc130830b0289034e02181b3036a01e4471851f0372215416b807d073e16142bd826501a61864184832701ae172c2e68979043a03844b380db00e2102a070c1b3037221541d2839f01c201c4071802f059207044a440e18b0a15ec20540d3836606d4471839f0af604044c383090c6625f407f848b0b262e92053c4890b9d01e60b28043836606d403c898100862a1c053837306de046c0b589f4814f06d403c891f0366260441285850752010c54383f101721f341a685230ba606dc45f80a71512135c18780d30372220c03e81a901c2046c2a285cf1002200c3d580bb087e096453a85e713e903862c283a907e206e444181b3130206a40b585e313ea29d412c8543087e048a06cc6410bf902e61cf857b04b60e841844043836e01e445f80a71512135c18780d3104a06d448f81b9110606cc4c081a9073e15ec132844700861f3412d83090c0a036405c8345069205bc0b98a1f13a243cc016802f138241f420a40d9904a06cc4c081b506e6036408d40b981c2111c1328123071e05c40ba80b721c202e40c4814281c30994070404384ca135c187834d008603860c98191031a0e3c05b90e10281010e1a68523088e099426b830f024611dc0c7818b068e02e40b68042814f034c03c8825036e22fc0da891f0372220c0d9898100fa16041d281a9073e15ec08780a706160c0c18389c1146a287c2dc81df150e046c223854501c20c2416a85bd0f9a190c537852309aa0fd2070c1b7117e06d448f81b3130206a430c86370c6a29f43e6852109a21d9a069c079104a06cc4c0807d036a0e7c2c2857b07521bbc37486eb15f62a1c08d87cd07e2178414740a780f2044408780a7036e22fc0da891f0372220c0d9898100fa06a41cf857b07520e3c8498709016e438407090bd025a29bc08689c1005e06b453e80d306121f342db852301ae07dc54381bb088e173407189d100e208b2086c0790222043c053810c822320940d98981036a0dcc1b5811b03be28d2087c1b500f2247c0d98981073e15ec1a2834d143e09543e6410d836e22fc0da891f0372220c0d4838f01c216f453740e1a1c202dc26a814481a7186431987cd0a4615a2053c1b91106098413289c10b722a1a03cc07d037206cc0d481b501c2029c0ad8341101a217403c855b0aca157c26884cd09aa135c4cf89a1131a26a406980fd0236043408780bb04c209944a785bb134d043e0d9830b0b7a253a086c581074a06cc40187f70bb2190c16a86190c66057207ec5810ae60e941cb86570ac20b52069c1b3101a06d41b0836712e2077c08d40798366029c0ad81b910ba20341a080e100fa0e940d481b5073e034c4a7802f04c20c2c087811b0222269c3778447021a0d844b881df135201e487980e301fa1c544b59085025a17f402086190e2501e61858261005e06cc0da839f075201c403c816d043a051c116872b03761d3c020410d86160984017838f021a02dc0894111837206cc42e81a90b0a0ea41f885e302d62654064895d087e0f2c1b18af702a9043e070830b037206cc0ad885d04c200bc1a081a90b0a0ea43748367021a02ec1c7816d100602dc071855d088e173c4d385d307e1034e0d980a702b606e442e880d01c201f40d481b5073e15ec08880d307120c0c187830712e226a44b585b9134e111c0ef811b030a190c32d89a10a7a176440087ab021e095631a8308830b06cc0da815b101a077c08d81b910ba111c1a0858103520614372810f13561a8c30c8cb30ad21fcc3fa89cf0f561b4426441df8b0215cc1cb86590ac21b92069c0a702b606cc406807d036a034c1b1836106ce25744b8811b03be05ac4d38255135606c412e8573074a0e5c15682f90c261a9212ec6db0b9232920d8c573072e06c212ac39f0af6088606c830883630bdc160860b0d4905ae2c283a90bca0fc2069c0a702b604440dc81b310ba01f40d481b5073e16142bd83a901a60964132895d134e0fc42dd85d30bce17944c6899502361de4222854104b6173c087862e81a7029c0ad8111037206cc42e834101c206a4384838f04aa02dc0a2898d01a616f44d4415d8ad226aa069c0a702b606cc07081b910ba06a408883410e1209541c780b7028a26342dd89a701a61da405d87f70fbe0e7c2bd815d061218642fe415d814e0d040ad807d036606d408789ab01ae15a430f85cd0c3225ac10e840704f60cb20a2c031088a04ce0a3811382da038a088c1b30dde1bb44d385b91351043601782610e1e051a053c1b5014e24fc0da857b073e096c184860510121a9c06cc573072e) (ReplayFast.packedGroup 6 0xa3e21084b307ad09961ed83c484c30dd41bb831e84bb41d4108849484b315ac2b6849a84ab1b6c34f422d803607b2110c54d0341087625483e1022107d61c282c083bf091c37341b78d9219a20d9c42320ea11241f641b181f20a720d6c02707c212bc1e941a98a4a14b4186404b878e012c232419586720382057c50b03c202bc83a4193826606143c9812c832300741f183d2831f12f401383d2831b12642ba849683170a140ee80d1864a03420c2c22b0c9505f619584fb204505e6200804e82ef0cac27d8a1682eb142c0f084010df505ce26f83d082e315b4288416f844a090410b40d38626034a0b5c5890c59059e2d0817c82c30e3410d415d848617e20adc4c707550556318831e828f08f42e84145801e05e2021c59f0085050e0108570828318543cc413781ee1f2a099c60b20dd04b6305846c824718241d740b7804a02da054c0f5015101f61bd807c823716bc20441138b4220a2088c5af0f69043e2bf87d4821b13741d3410181f214ea07fc3230529015e274805681fb185438240e3804a1b7a070c6150601037e1af80dd8a5e096a06dc34f0591036620b82390bfd035e19781c481a716241be826905fe0be402680f5065e0a7c04d8218817f145c2b58514817712941e240b983021d0a05bc5ad05ea07ba054c60f05da0a72053c6090c7901f634d807b8a960b0203cc60d096a0eb2030c42920e901063658650805f06d40178bef037201045f3859517b2103c41f40438cfa16fa020c02f061a161410c857b0f620db2018c66f078d00be0dc81b3036a01f4021807902ce0584422802f11de099422380310082174c030811b06ce029a030c0410ba600c40da804300f2059c0dc81b302c2211401788ef088e1bbc40381a9073e15ec030859d09921f0c3d5851d0a3223cc474825f061101060d981b5008601e40b38161100e15cc1cb807b00821c0c17b404180f618640208031036a010c03c8167037206cc0b08845005e23bc22382650dde06dc44e807d03520e7c2bd811b0ef20d9c12d88f30a3a0d0c2b487f50fee168c2d087ab017630cc63d84cd09aa0c2c181817680f7010401881b5008601e40b381b903660584422802f11de111c13286ef036e227403e8581074a0e7c2bd830900f623cc08d851d06860d9c05484d70b3e0b544784041806206d4021807902ce06e40d98161108a00bc477844704ca1bbc40381b7113a01f42c083a5073e15ec020830911e614741a1807b02360d9c05484cd09ae23ac47882d50caa163a054c1b3036e06d444e85810352110c09187f906060c3c2ec88e111e2190c372407b8af60e7c18481b080c306d40d98807036e227426684d711d603f44784041806206d4021807902ce06e40d98161108a00bc477844704ca1bbc40381b7113a01f40d48619008223cc28e83430ad21fd43d584d1099a135c47488eb11e218dc07e88df02360c1c1cc4041808601e40b38161036a06cc2bd839f04b61814403858e8063010c03c8167036a06cc0b088070ae60e5c29a853911d6046c06b81b5008601e40b08167036614dc47385390236201c1cf857b0bd200c41a1833d11e6237c09b8308806301e4021816702c206cc0da8539023614dc47385ed11ba0d8c2e981b7113a201c29a88eb01fa23c418781b9108a00bc477844704ca06a4835402f808601e40b08167036606d42c283a907e200bc29c85370236178c473402f808601e40b38161015201ec0d981b5100e16141d483f1017223cc1a1851d0dd606e442281b7113a01f42c083a503521eac3fa87510ad2186401788e50062010447885b905aa018458f86db0d45010630c81b3036a16042bd861d093623a2017c619036606d4403858507520fc405c88f3037221140db889d074a0e7c2db85bb11e2236430f802f04c2010438988de815306cc0db81b5113a135426b88e50b6e23c203dc0790366010c0b38161036a201c2c283a907e202e447983430dd6174c0dc8845036e227403e81a90aba10fc22288e711ca034c2f385b702362374478836704b20c3c38c4079808601f40dc81b3035206d41cf85850af60ea416b80791016238c42a80e3017e0ca4187807b0aba111c21f8445130625ec4bb83f101a6179c14985d302362554193837104b20d3438c407b80860b5c05f832909ae0c3c07181b3036a01e4471851f0372215403e81a90b0a0ea403d811b0a721eac23b8801068e1cbc05483f10ba6173c1c5814501b225dc01785bb129102a602182d7017e0ca426b81a9036606d403c88e30a3e038c03d811b0a721eac3e187dd061e06e442a89830bfa164421d407b80860b5c05f8329036606d403c88e30a3e15cc0d48397016e01ec17b864301b901ee071804305ae02fc19484d7036606d403c88e30a3e06a405b8477068e06e442a80e112f6036c0b5895504b202a403d80de81b706cc03c85d301c6010c16b80bf0652135c0da88e30a3e06a405b87ab0f86036a070c5d301c6010c16b80bf0652135c0d981b500f2238c28f81a9016e1eac3e180d301b7260c21e819481b31cbc1a3813281af0bdc330865d0b1d02de03c81b3008614dc4bd80d30a6a25fc4058573073e15ec1cb80b705ee0b0432e870306121a9205bc079087a06cc4c1804305ae02fc19484d7061e06d4471851f03722154405807d0ba602e426483270f861eec1a680b7217a)) (q (ReplayFast.packedGroup 6 0x166c2c9802f1e3a164c0178f590b2600bc00180070b5e323425341ab845e40b2017c59b0b4211042408631005e0c3c2c9800b000e17b42cb851f0bb201ac09f8445032f01bc78a413f9b2242046c640ab859a128c230878d0f2a1c847ee87c70a361c9408b86c103b6194439d875503560d9409f80ab04ae1ba40cb82a50ac518fe251848513ca1c940b284648c63166c318802f0a6d157e0be855e8a7318fc31d81a90a71191e08580fa8c6f164c6c4463385a2128c0be46318b5e00bc1878007088212042cd86310c6618dc19584fb07ba1e3c3ca87e70a360a14165814f0cea191c33b806b1b15191e2cd864180d6363a31bc59b0c6b164c79546338b3600bc28f46318b5e00bc005858f0c0a18be2cd862d8b26165c793461b8b2e3a322ffc2d1094643222fcc59b0bdb164c79445e98b2637b229bc5931db5147e2c98e888887166c73e4441805e075e2c9859b1bd900be2d0830f005e110400384450b26000c22185372066146c28f82cf14a61cec19282a303ae086a28fcec900d63732221cde100d635aa220c02f0886001c22285930882365c0358e9a8883001c22090250006051c36a851e8bc70b3c5a845dd865617722f0d0370399177627d872c8a6f120400387950efa028423084ef093a0c341e983f307b20ef217acca10e9a3582109c13d022d00be17a802f0b4212042c9800b00063afc2cb80671f82355c840822904263f12017c5a100de0bd401785dd0b2e164c187800b1d920b3c763908100d23b2c68b84f70a6e1eba2eec06f0ab9176619583dd190e294a2b9c5931cd9143e2c98f5285eb164c70e859300de378208fc5931bf503fe07f8191041a047c17a402f8b5e001c00184a70e3607ec2bd85730396143c01745d7800e000c3b545d583f6072a2e8c5970b7201946e545358c0614d22ddc5930b75173e2c98f148a6f02840f885368b9b01bc0358dba8b97042c2b245c98b363c4a2ddc59b1e3916e67938c9d0e9a357a2dbcca51e561d346b143e98b560fa22dac1f10f5d16962c98dd88b07164c6f04581854e12040bb430f8b56164c005830f0b1e180c2b5c5971f9d0c3e2d585930016163c30586030ad60c3c2b4806b0aff165c6e545698b2615a22b5c5930ad515c62cb8fca8ad70e5c2b4857102ee15ac03782ab1f8115c62cb8fd68ad701bc70e45698b2e3b1a2b2c27b01f515862c985971ced157e0358d9c8abb164c74d455b8b2e3a722a1c5931ca1150627c8f568a7f0aac0bb453d87f2344229dc06f1ea514e627184928a6f41e40ed42c18aa20b02244c2d1091114d633e84f30c7614bc24944eb8b4e13aa21dc43b0ccd010e33e80430b8a09dc36a4533985e1d34699453193ca0e62290c78100811106220876e8a3f129c0fd839f02d6073228ec5770ade1144288834a8427073c1518176805f084c017451980d2344a28bc4a305921d520fcc57f03f1145612381548333180c27941278db20664093880289eb13bc18644f38cfa18f2275c4230366429c2c783030ae616043d644d18452073a266c67d0ccd03fe10683e301fe0bd2144c007000607ec0f682890399132e31e80df81be18ea264c63d0c761aec24944bd87be0fc2257c00b210103fe07f85c483f31cc43bf81f90f4e07b40e6826706fa20b402644a78e3607ec0e687c10395126616981da87d319b433383e9214d125e1bd82f6892b14c420542d98e9a08a416c443d848a055205ac0b50879122e00182290e96073c14682b7038a0852244ce33059a3a7a0ebc22f03ae073223cc2ab1e1904a66ea80f51bc902d6003842d049a02d409480ca88ef08a46af4475845211243de4107827a041a239c007085706cc211803320e91076215841d009d11b60338d5688cf019c67e430f800e111204ac0e501290c0618085090a060c3a224c217064a1d82223c9e50f9d0c0683a830106191116212885b0edd110e0038423036611061f6857b0b0a06d40dc840f081510fe1668398823741d408d83ec887b001c2168469016a0934065837909d50e0e0038429070510ee33683e987021bca08dc3e90a1a197c08d443185a2010220ace0501f2384a1d4c3a901ee03e471b44098906118a203c37903450ffe74380f71c510fd677c80f71c710f2e1c68284875f3b0407b8e2e87573c7407b8e40831740cc28d818a87533bac07a8e3e874f155c0d1417f8db61a9a0b6c17f02d90d7619e8fe30fad05b60b6890682ff05fc1a9835d04310e663a3875d03150e5e240847f1c450d0e1a19074871f129416884f087070e0c83a438d8d6a1d5a1c5c0e501250b8617081ee87131e1c3ca804a825b12c409640b7848a02da1c1c469049a0dce1fd80ca86e30f6c1e1436d8f1a408c390836b82c604621b3c2d121a50d8e101875e86c3146c3f543578672086202ec05d00b10d0e00380e506861534062434d85d619d21a1c00706850d2623f84811c350d1e250904b0fad0d0e0729013018a0d061c181a2867b12841e2414f848e07ba02ec14f02a613a402e432d89b2124a194c56b0aea130204bc093012e14cc84e43278a921dda18fc4b707a50c3e0bc804f08320fb2181d07507da151c2938510860310840bc40998126191c04c42f5800e000c1f1805e85b306d40dc809285af0d5c1a782188593321c230429586fa00aa0fec395074607f43ce429386ea01320bcc3ff02f1) (ReplayFast.packedGroup 6 0x3ed22e5c59f1e31129e0378ed68927165c2c9859b094e172c052810f0902002c76d87e10bc2127c03584610f1a3fcc1328d890926335a2f0c6f11e5d129e2e580a508da002c00380030b36165c2538ed48b970294087848100160a2423b859b0b2615963c48f28851311b40ebc59b0317164c784410f83160a242b2849f0b96075c2f085930c421e347f982651986043c6fd45e19bee001c0018ba10d1d062e2b282cf051211dc0c5878707721c7a2e5c5930b95175e35d87b08b970a242b2838d014a002c6fd85970de2388a2b2c0a50016164c3c48e2489af15e412280870286085c19b820104dd0e3624f82cf06db062c1c4430f8006165c25341f78016175c2d1902e82e307dc0b8810b08ba0c3c07d41f78b0605c60b88067014a166c2c9859705ea1d1c1c681f702160db434884d700060ce483885cb0b71135e0529071045e3ca43608eda871b196c052436d80161f842d1858f2102184c03586611b490c2e25082d104ae05a40b2838d0ea9095e250836d08c905c6236859302e2120470c41f7821611742b2417188da02942cd85970016001c00184a708da02942cd85930b2e196c32e85e1094611843c687211fba1f1c7a582d30d82076c03381170c9e0c2c12b84d70bfa1f6c3a781f7027a05c22f0c0a50cb6178232ec00b000e000c32e84a783a2168c84084a68cbb3ed4251846113ca10fc7a5465b80161e222f0c46d0b263ed228bced5183e1d3469643639e9a3ee428b806b064a021c6da41719bd205c41ab82291a110b267868c730e9a354a0b8cc3b0cb9029605281710b263b2a13ec49f059211843c687951fba146c13e873a83bf193c1ec86730b8905c6052817103be18c213ec2a304fa1782164c49f0592294a19ec2a32061077e32d85970b26166c19e8481014a05c4005866f1d1a0d8c3818ec51d1e077c23b8e7c8cdf002c003800317de3b1c3818ec908ee1a3c74d43638b2e166c00580071d1a1c0c747849f08ee118473e878d0b463fcc3e3826500820d8c663465b814a192e23682f18b263aea127c2f1049e07ba298c00b1f661c0c7da44a79e9a3c3463984a6867b02942c142f5a0a2279419e83b90fad09de2e2827707e10a26236828882b301bc7e240a582e202942cd85931c4e12047c0859702b2001c001853108ee0bd4035864b194a1a3a325c66f1b2114c60058fd70e063f6223bc49f059e14c423042f5814a164c7b24159814a11b42c98fb6814b166c2c980a502e2047c62180670e9a34e208fc5931dd9029623b86930b260cac27d80a10f1e1f9c34c81710cb601ac3c68ff30902047c22e81df05ea127c365826500de02940ac864a85eb019c2cd82f48d2711dc08f865b02e2164c19584fb03be388434986ad893e1cb2355c7e70d2e1aa4346411f8b361aac08f859309f6019c32d84810d5611dc22e86ad1ec6127c03780a51ea6056620681588d5b190c17a46ab8b36196c27d832b15de11dc2c9806705e9161e301858685eb1a8c17a8f288d47002c381469380161c0c71245338a663b82348c45d0c8d11de2cd859700061a4424081770546164c0338f2708ee073a348c5931c451a3e2d184a68d1b180c33e86388cbb34dc3a68ee683bf001c0ef82470b52086c32e81ee8cb711b432d82888baf168c2eb466f8b46197a332c06b1b6d197e12286e70cbd198633a81430bde19aa0ecc2d103b1197e04386750cbb0dd419d465b82e2120423680030b36164c7848f7302ee019c15184d11aa10c3e236859b0b26165c187800309023aec1ae83db0cb63a220b8c1710b2619742408de08cbb164c0b8830f08da3aec2cb800306ba0f6c1a3865b999a196c76343478b36147a187c0f51c5d0a262c98e1882e311b40b882890b26386418783b91fea13ec713430f88da05c4144859b0b263864250845d068e1034037806b00ce05646b48d0b1742122c6f542898b260c3a0b8c2890902165c2c9859b08ba0ebc250834700de1034035806702b23c546408dbd0916355a0acd07507da0c0c0b885270a2215344ce816302b229ec3228936875f120407a8e770cba0ebc32c806f1cd9197607a8003093e11843c68ff304ca3904662865b841a1c9a144c46d0b36164c2cb84810caa0a24146c06f1f510a2607a845d0cb213147da828d1e96168c14490250c123c3232cc60f0caf167c812465581ea39aa0b8c52502e1194e27d84f91f5d192e6778dbf0927168c1018142852313ec7d7417182e2124a146c4a305a61174230878d1fba1f1c360864f045e19cc10b821b05220a3414b8a5101be0632236c45d0b4211b22e8c6cb0d25172e091872706fa0c4c17f446d800e192c23685cb204a111430485d10b36165c0358d8c8ba34094304859b0c35172e236864b0b26166c0cb85ca88db192c2c98007037611b481284450c121742236c64b0b26172c236806f00d636f2236c59300de3204245846c8253166c094464b805e164c003863100de3de4222806b1b4518c62c98ea48bb3165c2cd8eee8b97164c5f78ebf00da01a46bd8d170916166c74445b58b363bb2082c1590209158e13a80f08893154413f43e98c0619f41f44441922211821d7c0f51cf10d96705830f81ea3762017c5cb005d0a962248218805f16842cd82a50b260c3c0178fd1059e002c1d78f1d0b2e3f3c8408fd30656294c3ab8fdd00ce076c2da8d5a854b))) (q (q (ReplayFast.packedGroup 6 0x3a6427e8f50887b10f427d84f71d2d10f62a08ea0879b185407c83b684bb06a412e43cb889a179c13643af857607221d3c6990ec61eca1b2c365017d0e967218f2d094a3c2a0d9c027036500e6304803886db0db479e8f43090637d21b6c36d0e6a37e21b6c48709023d6a1b2c5110a4e0fb21b0c22704310d7606183a7018d06c630a81b0869b183c15041e7804a0ba40f34349800e000430482bb053a070c14f433d8c0e0eda17ac589061a0edc1d6852d04bb136412e428d86220c5c31d413f8b263542055c2f50b2e0a3416682a5045202ac19e83b30b263ecc6a8870300ca3ed409f8db2867b0a342d38423059a0a941cc907507da08a44f284ef0a4e1194205849d08a20f42055c33d021e0ecc2c985971f661c0c7da80ab1c310cf614682cd021e0ecc15282290b2e164c18581bb059a0c3c19e8b5100ca1d146af87810e0616846b09081094601042db433d9b9616842678dcd015635aa187cdc900ca3572185c5a1021102ae24080aa85eb1284166836c8087167c02141fd889614720f2c5a303f9034e0f280d282cf009c0b342e187661c5a0fcc3b3205d006e00d81f881ff168407f41758c2205d2164c5ad06990b0e1da8716829f16a40a74145802e05120d6c5a1035906462d08190831f16ac0c7428d8b36164c0878e8882e713a40b9415f87c2057a139c3b3001909861d8900684af091c2d481ea849f19d40a1808702b20dd433542418766420a0ecc241009905760148579087905662d68021048a15e4170824e827f11a4214832520ea13bc0ec410f8b36164c2cb813f021e059417a806f0eba0c2c7a98fc300de0564301867d1e2a17ec1ec835d1fea11f40b4825682b30f2c78b410f82b2043c0ae806f027e166c05280290b46042c13d826104e601ac6c3415d827e164c146415982ba043c0ac83b10b424204037813f05863d543198f56858704fc2cd80a505120cf20acc10f027e164c16182891e95043e0ae859f021e0ec48418158836f0f8c2e2415988c204fc2c98158832f164c2cd8196821f057409f859b036e0b24037810e859301bc78241b780de194c0db8fae84e707ec38d81ed06fa091c17d882d0dea07242fd85c107be09ca0fbc5931f65057609f85970b2601bc7e0413f8b2e164c2cd827b061e07dc2d1813f00d6019c18585b9073e197c164413f83ee04fc1cf85a3061e164c13d865f02ba0ebc25182d100d605f46e7415d84f60d8425182d100d605f41b2413f83ee168c18783b30b2e166c085827b08ba409430b868906c60d2401484eb027e07ec0f6815d05f60e9441686f5023607242e0841904e504fe035813e869307dc1878597069107de187859b03ee0594033830b0a650c3e2cb85930b36019c1d987030b7107de22283b30b2e166c1e681f7088616840849081061e11b425182d10abd11b60358d9a8887110c033851688870a2463b80670bf907de0fb85a10212110c144806b1ba10f36222859b079a1684084830f00d63602187c59b05120c3a230c4fb036d11162cf83b30b2e164c2cd870303ee04240358dca888701ac6cc43cd9daa0a2478743cb8b4607ec0a1806b1b81095e80e84f282cb1284166825702d205941e543af80520ec4052800d00d6374c0338d010026363c2c08d6c84c300a41d885a30286091433a81fb0402003417d839104c20dfc10a83cd01850e7e1d986f0845b168c101822c86c700842d184d6869307441a4836286cb197c6dc436184f60ecc840865f0cc90cf61d8806700de01ac6ac8f191b86004c803430f80ce01ac164cb831b1e1d34680428985a218fc3a3875d05120772161c06f1f590a26068875483ef019c16441b7836e11f419581f684fb083400881cc821f167c841800500ce043a127c143048a093c0d341b78cfa180c19584fb0b3e0f740bb878f0f2a0a8c3f3851b0b0e0a1435482cb036e1a520fbc60309e61a3415186a905060d8434b41718766436a048c425012104260118444814b029408481710b2638bc07a8ea4814b0a2413d80a50016001c001827d0fc20b0c0fb427d867a0a2418784810212000c2c9836504fa3a6a1b2c00b014a04242c987891d910cf6084864a85130294084800b0512166c2d190810c350a26144810908850a26144830f014a1204084800b0b361e2423b8e8e861f160c084c59302110b660378e68825301bc71e410988da05c40848129061e06ec16c836502e20e7a16cc00302520b6408480671a710c3e32a8f7282530c3c0948171067a166c1cfc597075d0cf608485b4825304240b88128861f11b40b8830f01ea166c71d430f88da04242cd8ee6821f0b646a741098212124c13d845d01f60294005800700060b0a084c593001602943c4830f0212124c087848100060cf413e853a867b01bc7e1430f8b2611b42cb85310212043c236864f13ca028427c8fa88213164c00180070016029413d845d01f6124c08482c38d1e07ec2d180e3073e073484082c28213000c24980a505b20c3c087848100161e2419e849f04fa11843c6878b1fe61c741328108867b019c6b041099a62338419e8108861f002c052847b092606ec2368007061d11ee2cb8593014a124c087848108da000c22e82d90bc2193c7d9847b13ca0284277830d042214e415181091aa114e630281cf0bae14e2327cf4b0c430b3c1cc45fd8e9a35522f0c00b0f12) (ReplayFast.packedGroup 6 0xf40c6830102da3472083c0a501ea07e471c8de71e060f743c5871d020e334c08984250b7f01ac6c144df89be05121e6c0070799154e16685528a53001c072864909f30de406143cd9dfa10ac77b4381a0ea1ca41fd808684ef09dc2df426b89fe013a03dc67d079a19b41c0807a83db07b4150426784ce09ac04b4489843606140e241c3853e070c27c43098a520c22222c0f7088911e624484788223139c08840b5804602d2244c10b0911064e0b7819282cf03dc0b343cd8c060f32319c00b0b1d0816008820486c30cbc1b0401b8022006a302c3130c65158e216864a899b1834266434d81ea0d322a8c5a30d9d132630284c888b319b42a8866880ab116402a85628d8b007400882728d773cfc2ca8ed28d6b3da42ca8ee48aa70b447a242c18ce219a419482c10aa6137402746b39b061ac62ca8dac8d5f1a14026469d800e000c68e85831a551a5e00380030b0504563c5871d0f1a1c8409e8483020a04520e9c26b03a6094a34ac54f0aa217da217c2cf05a2394a20fc0c5085e107a154c20f0abd011e1548f75008e3b9a349cef10b363dba33fc67f21191a463628f248d1f3c1c346c59b1f0919ee3328f208c2f185c33d8f4f09423d7233dc4a3094a3d2223cce2b059e38ca154c479054e0aa470d447988f237a2337ce570b26396a335ce570b3638da332c59b1f31107e20f804e8cc30e141bb86a0892f154424b454b8d4a152c350465f8a4e151c027465d8b36397232dce3f0b36398229dc5ab096a0f4203ec0f905da0d3425c807d0c2a14ea271c0fd052a0652225c02707c90ae615a82b900990a2e25a8421083216ac027844b09c60f4c003828a8cab008c21546538a86392a327c24d042e14c4063464b80461d02324c01701ca0d7222dc3b1005200bc00643f1894a0b4c06c436f80c21a742344341818a0d0406340b186de02c213cc45b04f216741f842c18ade15f426041ef8cda19a41bd82c083db07b40f7882d089d18f62c4863c8883128c22087248b8b12740c8454980220ec400e800c8a8b164c2cb8cf28a7b0acc01543b78c260eda270c49d0271133600180010b5612d41d684bd87de429c1f285490a4a138402744ab87420fc2149c34f052510e62d085c5097a17021fbc26907460e540d340438cfa180c2cf843b0792010a1e6c59f09990ede19c8287853e0a1c150433f84620cfc3aa428b8c1a0edc1f784ff0956013a143c311043608642f7802a84670a1c1458232855b0fdc29e40b38be60ab40594387828209741e641a3870e068a093c313009902c62a280b10bb6049a088c57d09ba044421c463f8a9210da2fdc33b06ee085a156c385055907ce0f982cf0bf518ee26d804e8c670dd4137462986aa01322abc0090016155c2a781308c3f0d4430ec337009915662ac88150c3e20ca2acc6290c3a20620d1c559034514c622a8530889f0d3c1bb804c88070b4c25281168337113c20140c18336030410d86e70675111617a8211096e009c0d9842508420fac0d4844486cf0d9c3aa444b89ce112c027461b8aa612fa30bce4d1caa127c72745fd834a391a2fdc2a7205506962cd8e66834306840d242ab8556379a2f0c5030619063e1f1818e8bbf19ec76d45d78b26345a23bc59b08ed0f5e2cd8f8c864f15241eb431f804e0c7a0b3c5a1086a12dc0b383268b7315342a981408b6f1d5c3c6864882ff182c0bf45a98b361654756432787de0c9c1d645858b2a3a021a4c5931e3900ce019834883b300cc0ec425d8066097217ac03305e90a560198294852700cc14941b3806606ca222c0330889057e019815e8b0700cc3474515806614522bdc0330e99122e019848a823700cc08d441d80661072180c033060102be01980ae82f300cc0bc41938066064a069c03301a5035e01980d68af300cc3cb455f80661fba0e2c0330389070e01981c283d300cc0f441a78066069a2a0c0330eb509be019826e8a7f00cc3b7415580660552015c0330055059e0198166819f00cc067409b8066026a027c033009d0136019804c8a731c943df86c0869b0bb41a645318112131a11bc131062a055a0dcc61107a906d630685ab204900ce01985390b0a15ec298840a806706e40da85390a7e1504019823700de2d0a2a0c53f108108de20782368a7f00cc034883c8a77167c33845398a722cec0338be08a7306e40da840f109d00ce019830c8a6314c411b4533848e085a298c1b9036a103a297c3b10b4240ba28ec61306720a8207ec33901f9145e37c81dc8a030ecc3c440a3805216bc05144fd811e003212ac60b04a913e6307829c89e7182438544938576029a0dfc1bf0612140429783cc83db07b413481ee84b706fc3d0849304b513ae3f387c889cb137c27283ee880709d407941a186fe04d40d043318662100a148c4eb1d6e0a447d344eb89d63ec427e8eb889d713e427b8ebc89b31154205423b86ea0bfa077c0ef047609ac10a44d784520852102c223040a072a267c50b0d4d124e247833c85270c44149429586220d5c14a9070890f120c29f447b8c4a0e9e36583a6816b02d4006424b8c120a7a0ecc24b03b111b6236847788ee13e427d8f9288ef3e6c27e8f8a88db3ad475584f71d510b6e16d8e911d0e13dc74242db966613f427d8f1283ff0b6c0ff44618766177c04344458e0210e2221c3350486086a21ec43d1ebe)) (q (ReplayFast.packedGroup 6 0x166c08f810f074b02ac73e42b18b4e108c83a83ed0a4e151c1e883d90ade102c2bd83b3056202b4211907509de0fb41f981a9074a11fc2cd85931e4d0ef603a842307da41d427783f3035202b422e85a706060f441ec83a5090216921d2c4630ef60ef20d4c0ad08ba01d42118655060606a42bd83a100d61aca135c26b1cc50e862c28eac84d7165471c42219d6207f62c88eac835302b422e80750846169c1e881fd20ea0fb4293840a815b108c056907482bf0a841a7829c8167164c2b540ad88460fb429380ad0166057c2b7840b0af616ea0b9c5931eb1057e21183ed00ea149c0598510820b141413540ad815a02ce21183ed0846169c05983d120ea14140af40b380ea108c2d384b5096612a483a865f08a602ca056c65509a501d62398655015e0e8403a8ec100d6371203ac3a10b4e108c21590750a0614240138473015e0fb403a804f02e613bc32a82210352007401483a508be12bc24084ad015a32fc6bd8d971b9a04f42518105088102b624080ad027a01ac66644af87421954257445f874219546b583a100d637821d2c42b004e0e8432a8d730856009c1d0806b1c5d0e862d3842320ea14241f683a5093a0e821d2c42308560fb483a85030a12009c23980af00ea013c25684c30b4e05cc2778655044206a400e83a5099e117c6ba806b1c65117e22f8ccf00d6330222fc13d09da35fc22f81051155117e2408db0820b117c3c5871d020913b609e806b09da02b645580ad119113b62408eb2899f3b0c0358dc6895b169c36d84ad0cfd0e962c983a50856009c716806b0d850e962d383b32102164c2618423085641d423980af09de195400e8029099e0e94269ceab090701ac6d543a585a611943c68721042633b46658cbd09060e92267cf431d26337c79e811508c9114616984510d81130e21190750a120fb42d385930742108c21590750a0614240138473015e0fb403a804f09de00a432a849d095a37d46eb8e131ace377c70b846503120b4c35b44518e66194203ac5a70afa114c228807509860f42257cdad093301ac75644918b2616442ca8efe88f7166c6a143a182be0f420d4c5a708461dd41d980af03520e84248447987c2013a11dc6090576124c279829f03321a1411d446f866a01320d8c7d900c210a429381b1033a1442235c0f5076d10266a6846f08d6345407c8d431a9a13ec68380f51a1e001c4f2807f0812127425084a31a9234fc1f48d4a88df345407c8d4301ea343c003846b13ca01fc2508d3f085601bc6a0446b9a8a11ac6a0806f1a2911ae23583b30b220ac46a4446b8e8e03d468780030b2235242ca8d1d0d3a1c9c2cf81f10932352a203c0f9015d100e30a83ff8762163a1fdcee91d0a3c4c0878e3c847f08fc124802b089e08621e3c5b9080d0d6e037806d19e9039e02681c5002e039c1ae4331876a1c0a0dfc0f9037e0d6c1984389893e0e22139c00f04e507b60f6829c86d70ddc31441b1803e032a0d7c3b12135055e1af86e282330c6c0ab40d186260c640d840c989b6130202dc0610fb210a4234824d07f6085c29880c8807b00f42c4805b01a2046477a836b0b3a167c77e8f01093e0e242699033078e06bc1f8c0671a390f1e24f8007081a105c83a8d8309de14e42328e3913ca03d43108ee4835f127c82c83c71e061e0c82887910f02188477280f51c72379c1f882d30d82360c0d78213045e14a4669416982d211921e6c49f0cf10e960c484408233016c08c83a501f23b921d2c05b1df10e66213804e8233016c08c836b8b463b4a0d5c0671a35046602d803d02323bd209dc0671a3d046609d81ab01a2016c1fa859d1dfa178c08c8d828357167c02d8f00830f019c693413b80b604ec2cf8f008277034402d83f50e8a405c52982cf0e8e1214252836a81a3016c7404089859e07740688a5280b700f405280891d0e02942cf85a307fe042c07c8e831cfe39f423c8399014a0ffc2ce8e8b0b3e3a3c2d18e7d07e235dc252800700064144242823101760994201840d07b2331c09d907500be016c237846b09fe14142d980e909da013a044c03d0b3a167c2d180890b3e17b2044c08902c702941a44089811203e408f408981ee022406cc5931c8102261d282d10b12022476a84a500d6360406c875d0f9e0a140208651064a058c77140d9894a414424280670176099408b8d1b07b20aac668408985a2001c001818b094a036408c843f054a41442428067046202ec132840319ee10341ec8cbb02760fb4044805a82c71b242674119894a0b44003843f20a212141188119081a061c0b181ab01950e9607b8f0b074a3b740358d8b087e41442428067017609942018d2507b23364155c13b0289041e1c08087081a0c9419f403d807a1684120800b0b1e181c316810684830d2477c416d8bda3c0201ec03d014a3a02083ceff0b223bea021c4310f9e1f1c24285b7022d00f605283e7001600f477f83cd0b4212bc78184fb020e10342128d8300863c041588ee5065611ec117823902aa3b4a021c5a1095e001c2158042820f1684003853e807b00f42d0810702da02941f383cd0c4e090478181f905563b92120c4fb07ba41942e8416d820e00f42d080a51e02090478184fb02da189c039416d8656196477241078c5600f62d086010c32029422e81071dca05dc78182411e0217fc71c81ad1bce) (ReplayFast.packedGroup 6 0x100a088c56d02210c9e2a383268407168c10141ed8b5a07b2068c0f901a113b61da876486b701a41ad44d3876a4312267c0f91bb9131e295864488e706ec23943c189520f02261cf350b263cda0dbc5a1036d12f62ca8fa2895f01b417044ad8b4e163a255c5931b2d115e2cd84378b2a3cfa0b0c1610b7d10b60358d9084b318d478140b5896e1684225843501ee18fc12c84368093169c1d880b5085a158c12680230be6031c10b84570092020426343e983120fa224bcee501ea38e224acd570b26350201bc13d006d0aae1ec82aa891b07cc7da44898b2a166c70a43c18b4212cc1e042df80de0d1a13bc2df04ed11ce1a3806f08e511fe2ca859b1f3911ee0338d4088e700bc1ebc59507ad11ae0c2861d0911119e0328d408513166c144442b8b3210aa231cd9f0b26368a22fcd6f0b2635ca213cfab02ce39ba203c59319cd10062cc8e64811340cc28d808887d3129416984f087331684161438f83120e3a184c3090d410e2616582e305e60a941b7c22500990b862cd86b0851316546a242418b323e7a0bcc5991f1d00d6037806b08cd00be017803502ea02bc01741758c2200e20b4c5931e4900be0178241006b00d42d441658b420b820abc7031d1900be0ab802f1d0200bc28f8157805e16a209dcea700ea3aba02dc05b003e101a06cc0651a2900be0ba813b02f215b40ab803502d200bc1c4816501b238e2017c45d06de109401187e50682020c130802f1e020a2471c41698766055c01a839902d20fa43c48400880f10a432787d88803164c78043e9876615921b8c3711fc602821ccc175003e00d40ba813b02ae0e641b783d583163bd21ccc3990b260c2c77a439987663c247948efb0fca0b3c05284fd054904ee09d8157006a14040b4818687133bd40878e3a827705d401a830b02750dbe2d58108863b1b4c6c44175806a16fc01a816180d618da0abc03502ae3b9401a811e80972794828849f0095055e01a861300720eda067cef10e06176201cc03d0c6500d60ab816102f215d401c850b0c2202bc20380610c6600d428590750ada15f42ba83b30b3e033c17b8174807300e40fcc59b068505e60fc83ed20ea14240bc41f9884e0e640bc85e082c3055c1b7831d03f2142c0f08401006a41d420680af01ee0ecc3c48161064a01ac2cd8d6f067e36c21a1c5951f290c760fc84e30b3612320fcc0390b36120a0eec59b0b2a398a08ac40d057d03ee2cd83e880730dbc231836f02ae0d0c2cd845d076600e422f83d5094207747028f6f01f61c0c03b8f6d19c6045436341dd83f2167c23940398b360e2424f83e903f20ce4838822f063a40cc235833920e21224117859903ba3994165803886870dbc1a18463876605a4231434386de0d0c2cd847b08fe12360358d9e88ff07e42cf806b1b6111ee1c482d300d640cc0ee90771b3d0d0e2cd806b0685117e23583e98b2a3da21eace571cce167c0fc43439b3e11ac6b742bf87660d0c03b415786de019c1ea8157057e1884828847b0a1602bc07b9075081a08c42cd8d0e87ab019c1b7815702d20afe1d982be82d30e2424f82cf0c42146c14289e502d10afe3c4845e82af019c1f483d50c2607e41db846b07060afc0ab44798b3611ce2ca8fa088c7166c2ca87891f41117e2ca8d6087d3165469c41d383a6085a1b7c29506160dbc14a43e38b3601ac35843d58b3601ac0338cfa86df166c1d985a1210201ac1b743bd8b360dbe2cc8dae86bf0ecc1b742bf8b120ce41ab83bd05ae0d7c417829b8cc60a6a14ac59b0b2a3e1a073c0e7038a0cdc10d415786720d5c83881570529033e2c4848d0d060f5431c863d019e1af415f83a3063212ac2e342738b363e2200ec01d04e50dbe1b7858e8797093410b431d85a61b043a285890f221a1a015c02b04350bbe11c862485cb01a468a42df85aa1b9418e829c834f0b940d3424f8286093c33a824505be0bbc0d342958cc21a842a582f68407080c2a883e302260f2c2e141b7840606da119c6130c660a520dfc5931d8103f60df8195046603f21e0c04f07be0f0203dc4b50c1a01ec00383e883df183c0f782a085db0d3417681ee80f712d403d8078852b0a5428e42af85960aba042c41101090f4e3e383d288a71b2c521417b896e05ea14ac295001640ba21dc5971d9d0a56309829487a71db4157429586720a5414f43c180460f041e943a18a3e3a021a3c347074104de01384b7026e03dc25e42eb8a421e0a109c213008107b630782eb03d90abe7f98fdd078a0abc0ed43f388763aa20bdc60701ee009c25e817a87830fcc1e0444181f2185425b8027097a04da21dc5931d7d0c36186821109290fae25b80f707d510ae2cd8f6c8847151c31d441d8b36369a0a9c57d02a50fce254841c84ff155413f41a1834204c21f2c4b701ee009c11b4355873a094a06ec35501b90a0e19582828733106c1cc4237846e04e21a5c61501f20a1a12cc3ad07d6181c12c428b8b561834145843a84df0f7c082834b02f20e52068c615050e0344197833504de1502109c7cf090a084a1e8c6a5092e1a7a1dec6e304350e561a080f30ee20e543a942b19ee21b2c7b541b38fca149c10f41a9826e12dc2c490aa815b16841f2847907a501d60d98075015a108c83a81a907da149c22e8510835302b41de842320ea0fb42938515035215bc205857b0562)))) (q (q (q (ReplayFast.packedGroup 6 0x80c79d406380de00047c5806f0002166c07f8f12801b149c29580948003003420c800d0b4206b421a80630732003403c8000815b165c2cd8f1680f303041f2406382ce003607180010046003407c83b1015a208c30a804900c6075403c84a9096604f42d083c10aee04ec089413d8806003209dc0f9091e08ea089c27707920e52080c06f05c902d669580691e7502b60068063068e065c0068063068e01ec048c06f1ded01ee03783d680f3000401180f9076e05040808525064e144a031c001004613b421283ed20ea0d2c28283c70682032c041845500f61dc202bc2d30425003600681eb0002018c0ae82fd00f2008c00680490af6130c07f85a1015a0b0c0a8805701223dec72c8ce51c123df416980b4812303fc0008023015a05442d082c300f219bc000804905a60244202840702260fe445d8a43027a38343658e0e822734ec69e80b51a0902467028ce30562024203dc001004610943f2821f0366141420580e90681018e00686b50b2616d2006c00d00f6074417e8063022639e42c98e66822701e40008023015a03fc0a880ff059a11d420281131f86387c6ac8f9119e204f41fe88ba82270b3423a80691ac2164c6a5407b801a00040ae807b1ec501e60008023084a1f9410f81b30225018e0b6800d8002012401185a100c604ec0e882fd001a0b0c02b8079000201242d082c3059e11d4202845f059e06040378e2c8303164c1568e7508a639ea09dc06300020574329400d80f2018c2d0834700de0032031c07900c60ef41688475027605ee24a806707e5059639c8d4482770b4423a813780de01a42eb8d1480c70b44000804900f2008c05685a1077a03fc0ae82c302a20bf402b80630b26143c0378e9a80c7018c6fa809119bd046600984d0822714141a0857b09b10416065819b0185037e2c98f34816b1b2c048c13d117901ee2c98f4480f3000401180ad0b42109404886ff022612cc13740639e821b2c7a34057889209fc853400d8a0638f2000c00101be018c0068075077e015c201811905fe04ea02bc0df00ae046421c8137077a018c03a8057001a0e1c03d80790696131c05a80df02320594082828b087608720b2c0651a3104de6be85971af1046603c807b001a096c1de41058ab63a4a06fc001001a01e403583bd00f6015c248407980c601e400640b58452074c207405788060032000c063004e03dc25b83bd0b4203fc0d6800108960c7c147810503420fac2d880570399003600683bb095900a63658366801b018c03a83bd076201ec01484b701ee009c006402980d600a41dd8568805300a403181b500ea0ef405a8f411ed63e94217847500ca351a05ac063036a0ef405a857b00ca352a05ac06b1c5a02d4014806b1d46018c0da85531d261b2c2f180890e8a1f4480b864d0502188c28a40b580f60ef42bd80651a9900360d486c5001a0a3c27f8001034216242d782c509ca0fbc05a811901be126a05ac21704320ddc1aa85fa80530ef401481e481471e8c0cf837f0ce100a626683bd0052160a03dc16500c7028c2318063014601ec23385a10146397c0bd851a80f70ffc303851e80c70e641de80630b42028c233807b0882038c72f825b0ac101ee23380a3077e02d403d84270c0e165c7e3407b816a119c1cc818108a201ec09b44518b42028c738817b0b2e3f220c0c50d0472148405a84670b42028c2c984510bc61d0c0c08625081a10d47364521816a119c1cc85a1014639cc0bd8570816b119c05180b51cbd119e1cc83bd00c6028c085846701c6096c28d851f8b2e164c7e044678a1a0ef4051846708a2028c1de850d08ce0b3423a859300ca355a233cf67059a11d4233451b9f1a16447c7450d877a018c05184b58a1e3cea228c5931ef110860358e7c88331684220428b85a608e43658b5108a21d0c24e87e7028213bc34c8325069501e60b285a101f212d403c810109fe0a2c29d87750a350f7e20c83df0a1908760da806b1d6500060018001096e112c18f8435084206a410e81048a3b166c79d44bd8b3612f228dc3df020912662cd8595093114561dd8eb08a23047c77243ab8b260eaa284c59300d63a22281c59b1cbe05ec0bc44e98b9e3bda271cd9508e6361a231cda90b2636f222fc5731cbd0f9e2c88f3e82cf12dc0c840a389d20f9c0b3806d08be118c27180e3014601b40e883bd08c6042c248c4ad04b703e430a84f3057603841ba825a88c701b423180a300da0ef403482cd08ea1242274c06d095b12b46d685911b5d12b62c9857e892333ec2c98cfe887338c42cb8e2c85ff165c766425b85fe0e6c12d828c826f16ac09b41678c0e059a09bc60d026e15820b6c47902d910062f48de687ff0ec425643bd8b42090430383fe85f70bec2cd840085f739142cb8e3885ab0ef418e40ad8aea15b425480ac8483124411a82411df508d62cb859b1e4d087627481a083d73dfc2c98f6e81470f9c16f84fd00c703fc2d083b103f600a40518583099a018c11a81e480c700a42d081eb043a018a071c60d07621ae2031c0e3086a05ec1f282d500c6179c2e041e58052028c2d081fb03d60df40f282fb062e091c21c44fd85be01a4036857b19f103fe07f854889e301ac1a344458b263d8a1cec5931e850a2e03a828a80f7167c03d42ed8c1e0bb2133c39d04cd070e30781c2835311140d444038b5e) (ReplayFast.packedGroup 6 0x1160188ee71bd23c447838e831dea121c78684fb06561204050817700e61e3c15186a90fce19dc2c38f0e807b08042e34015802a116c0f78d8280631a4400fc01f004a03e41db82df09d2009432c8031003e00941c384ef06960c9403e8045007a021404786410d9619dc3f185930f8e027203ec01f004a00c401e807d04b20e1c277834b064a021c047cf011b063b4c1d38150806313a40128659003e009401e803102da0d2c192838709de096436586770fc61f1c0478593013b3b6c3918e40811f38e43918ed280630e840338031011e3472018c34b065e0cd407c8241006203fa042ce291d1e39f474884a505a619dc2758040807b13a400f80250c2a168c8124025807a00940b4403d9dfa009616f803d004a007c042809d02ea3ba204ec6110c6603dc04e8175068e38f476b806b1b0e172c1668089094a10fc0f58787090a09941e281170556335204ec6110b4618ca042c03d004a007c05785ce807b0b7c00f8085004a173c01e80a8807311c401c4085813a02ac04f8085004a007c1da8593046a362476d8703017205b2055c0250b46007c054c3b50b26431411a409f8c6a0092042c085004a164c0378e88810b021404ec11f0049026e2528430811f164c11b4085810a18bc0124085803e0094198860702ba164c0b68f151e563b6c365902501123a2417a87eb065613bc34c4083876a03dc7fc4025803e00947728e8101223a041da845d0a1602bc017907501ee0fd4769840d03523c04083838f1b05009616f8ef7003e0094040c60d0cad009601285bf1d0101162168e90804b007c0128ef71dca01147818f011d0238e4025c32b005101161da80f71ff23c0c7808e810d960b3c044832b00ce0a943f586991a3a023c27a402582ba3b4a00fc01f02d2009200fc02502c6007c022403187460b74081401f80960edc018801f00960094042834705b6165c04085670251020620881b31c7a3c5c16484a11dae11942cf867d03361e32018c01f009600941db80a9076e021200fc0250a12012c012801f076600c40418d8e80630edc6c885971b1a182414383251aee13ec356401f809619640258025003e10341db83b300623ccc74784fb00ce065c0c04031893e060c018401f809602041db802520ea13bc00f809d0c12165c04d409d876e0ecc1438325013a3fd41ed80ab00ee04ec04f8112815733743568cda813b39243568e46813739147978f3101b63b7a00fd075076e007c0ce83648103110c04d802102e209141c082170dce0d7420d8271010203cc0ff804c8097012c01280878a1218da041c59703a5012e02580458692009200fc3b31ff2007c1f68303018a11540988083008a056a025c2df0096173c01240858c6a164c0b680851e29012e01283b3010e0274067804b015600bc1b18ed081571f3c0ae823a813b021c1d98025015602740ac859702cd02760128087021e042c0c781071d1d021e012811f076600940ae8087035a1c0c17d4087830e021c00f8157017a027427d832b016e127409c82cb050a1d5c3ae87590a6e3fcc4f287e720220f7434c83b90bb60f0a05bc4fb02fa40e4165840d060604e204ec01f013a02dc0da84e105960a940338d2904560e220dac01f0766019c69486fd19ba37cc1ed84810cf1055e04383b30b2e055a0b3c7031dbd021e04385f8817b0674060836520e9021e1c68536804b3bf405e80251df23b9424b80f51d0201bc77b85bf1dca059c7818339005e021c769416782ce06d2012c213017a3b9477c83b71e06009471c81b502ce360c20b821d0acd06d67728ed301b6196478040db85a6012c3e780da82cf05641c08f01081a41647404025817a3b941db8f0303ce360c20b80251da608e432c8166804b0edc01281ed0369079e05e8ee5076e007c32c81b59e063be474083b31e0241641f8840d0dfa06d204dc44308c209141748589042e079c04d829c8463129416982eb046108ee7798ed105a6036a021c2d1008502de7248ee3016e364211bce8900ce348a10ec4fb1d0102f605e821385be3bda101c06d063907ae6908067068d02f60f580bc83df019468e41eb87660796381824083a71c0c6c641b5a0ea0c0c1b2856d0a9a08da0d9c411082e361a0aec5a3049d02f60ae8ef91e0206cc77b8411017a3a020d9ce810b7e00bc1b18ed282bb3be40ae8f011e06177474041ad9c7e391c1c68e34835300bc3f08ed28053129401440b98bc602e40a841a184ba0eb20cdc2af03dd065e69380771b1d040e15c8102831f38a41d28e7e830f00bc29b4183890210020c0ccdb06e237c20b3c15d03063c020aecef9093e3c0202bc4a500ad036e24f80408153167c17680a9069a1a0433e80da82a3105c177411382263a420a0c481079904f615c804d05ba040a09dc1871d1d044e0338d2881ff035c02680e3844a085a03ec0f90c2a12e403e83ac812b166c79e4079838a086a031c06301fe0d1a031c06f00c63d9c2cd80ff1dd1018e04a80630b3604ea031c09500f201bc031859b01c6064407f8113093a3c6c167817c81c701bc04a80ff015b0f3c056409580f2018c03780e3076216ac8418f93012a063c72f4095859a0252071c06f00c601e47c880e3059e11cc7c980958b8a05f203cc079012904ee07f806f0002063c1fd411381fe3c62071c0ff1ded0256037820301fe3b5a03cc59b00de)) (q (ReplayFast.packedGroup 6 0xc2c6b540278b26020a008c011006602cc041830b0b2601940338d7a802300cc04c83cf002200cc00080d1016601d4041830b0b26358c6b08d5b1aba33fc0448043047216840a187b90c4a009c0834083816600cc18580ce806700cc078809a806702cc00880d9016e0384041838d0065020e07080b30106017407780671d81038605b80d90166020c02e80e1002103be2c980d98166020c02e801101de190c1c680fd01b103be059808300ba004405b80ef01b102de0598501010702dc04180f1827e019c17840b78106026e69f80671d4d020e06880b3002202dc041809b00660e3403381be8067164c019409b810602dc0688011016603bc1c680fc810702dc04c801101a2181c07881010b2600cc1678089054a019403387d11d963b146bd809b0d96020c7174101821a0262078c0990c0e02dc00880d1021a03bc1678089054a019c3e880cf1d6a3abc04d86cb1c5a020e32680830ce6071c26540ef80ce3aca05bc0b30022034405b80d901c3164c6ad838d1ac103666a1838d1a9502de04c80b300220344269859d01b2164c6ae8d631ac2345c044832b0fd600a433b80b71a21036605980991a9a351c68a8d4b0656022401487eb1a1e19dc05bc0f7016d034605983b30e060262055c3db0281004600880ab01a2019c31840d18022019c75140b38af604dc0bd40ab815634e204ec22307ee072a03cc09d044e01e204ec117039d02662bd80d880bb053c308850b20920784108830d021e0f440dc403380ce3b22008c01106720d8401982bb0496048c838800306fa04e409387268067004430983610672047c04c805d00660bdc3d4854a80670044019823280bb01741194099870a41c202ec3390c260d8408f85eb20e100ce19c861306c20d5c838811f025214f414d40058576161c0cc859f04be001400581c2802300443048033204a00fe15d8609007e000c39381cf0b66132a019c011057609f40688119006600fc00183610e4e0384026833502460dfc1be8105006900fe06882bb0c1213cc1258335065e0134146868501ba124a008c011013a01741028101007e03c41b0804d03b20cd42f78151043202cc05282a1053207040b5405d802201742b4806b0959017601f8011013a01cc05985930a8a165c08e83970cb20f6c1e68fd4807f04c4008c09900220814080815501e20ecc01f83610af601340e281d9066a054410c827d041a05ac143800700ba1ffc0a980ee82ab146c03781548133026406cc0d900ce0552078c361042e086c111846e81330d84114801302321d2c3d7809704ea013419a84d7049202640788577213d05562b4822081b3059406c815c827b0ecc82341018566082207ec0671d550386159820b0399036630c859702c903461118207075d027606c80e1013a18541a580d106c20cd409e856881c3027475a81570c2a0ed48238eaf03fa3ac415d815b01c21d0c19287e702020fcc1c3865909de19dc759409d813a03f40338157000204fa07ec1570002019c69f409d813a03660ca82bb01f902760ac809d01b2019c0ab815481b3055c0338d06813b055c06c8615013a0d2c068806706c20cd40ae813d857604f20aec5931abd056e07c861509e60aec16580e106c2076c19a81f1027b0ebc11186af099502761da8615208e055c07c809d0696034432c806706c20cd46a58d49197235346a38057075e343c111813c813b055c04e415981f2185413e8205056e0acc0268335050d03662cb80d881fb0ed430a90470f1203f206cc15700ce03620abc01303a204641a58229042e0b5c1598335038a076413382528087128c02141558b2634320a8c6d50dae0fb20a7c3b50c1a1ae20a1cd1100ca35ca09dc2cd206904e611181cb04d2085201ac03506b60fca098c51f00de15a206cc5911a89033e06780d919f501e630f80788253182c19b86dd023f0c24353411d83ee165c2c88f86823707642fb4117847e085a039c00100e5044e23f869080fb005c03e400d801e0032088c08f1db1036e0ae80da811f023c06d410f8a5a102a086c6072099028e28380a2820f103429f40ff8b3a08ca079c3b50239036e04384f105c103660338d78816f13bc05b40cf80d6036205ecd71021e36a205dc24704ae053c2998605043502de30381a1067902be24c82e0815b00546f740ab8b2634d2012c0251e0902a600a8f1e8143005477e409f852a3bd204ec06f08f5023e0ae85a3048a008433a81430dc2069a03fc09306b2025a03ec0e5001e0162031c2a70505007e25281df0175005600a80010ba6007c1ea40158ba6005401e852f0ba6018c01e83b1002a01f4035830505a901f62e9803d076200547408597060a3a32031c07d0079010616984a3008201fa022c60906d101062238040802b00540008031011d005601e801500c6011401785df00c606dc0c8839f021a08b201ec03107a90056288809d002a028402283cf04050056050809d008a0054054809f005e108200ac09f07be055408d8243047a0054180818507c20444026826d007902a6271802f1b010286022809d05be0c2c04fc0ad1ded027604f8031013a361204fc031008a0d8c76a802f1e0a01bc741404580620114000808f811e3bd204ec06b1d05023e000818a808b0114043c161074102160378ee8808b011403ec073068e01bc27440738046109410f832706c9) (ReplayFast.packedGroup 6 0xec401283cb08d2050c05180b109960382004c00d00360ec4015816f07620ed400d800d0056010c1d9843d017e0d1c0078071005a002411586e7007608641b5808706a60d3c41c80931012205c075852300aa0144413880509aa0c1c0984009809a00242c581d90436054c02f837b101a046c2f8844d0116006c00583b1076604bc21981890a9e1fa4329404788ae03ba021c00d003604dc00680470282028c02180b1009e083c03e404f876a006c1d8814d09920382021c0470292010a023c07501c611aa021c00d0032006c1d8807d00b20fdc23582e3018a00ae22b80311da9003600c83b10056011c006802508e63b9c018846902de03a40298149018a0162012c043049a01d4027814900b10036023802b003202f40068025009f03942c6858b008601d417181490d02025c0fa86688087039480980c1011900ee1cd80750dcd0096006804701ca00ac00c83cb08d208ac027400d88e600641d883b3068e00340378024801b02f4023802b001a00ec273812c801b00ac05e80c305e6011c0c980e509760494095807d011a010c134800d00a605fa061c473017a011c072802b0762003c06180c70962031425d814902420234021825104ce003402686bf04a9031603e81450b1a162c36d85bd0cd1030e099803c817b011c072802b00320ed400d83b1076601640a4814b017a030c30d82df018a11cc0838f051e32127c167881e818b03141da83b30b9203141d983470192387c7e685811e3103261d983b5017e0ec4167881f1042127c14840c5876a0ec41d98ef71f063e2c7c88473093e02fc236883481870ed4004800b076203143f4854f097d0166072801b0012002c03e8145012e1fb409a8059017b04fc17c4097801206742ab80c480bf1b9c10d837900990166004800b02920c4c09a4047810e0ecc25783d68057006400d858d0b16003c015839307460e6c04b80b10d02030c18980470cce017c02c826280bf043c49840598bca094a023c0090056003c00c80970162030c18a831300be0f6402c80ed0d020c4416583b1021e0e6c1da858b093a0ca42af84db008e02f42e040c387621a041da80090b1a162c3368459065206bc0a682a8817b145c11786950d99011e1d883b5058e0ca421183b507620cb429a81e3008e206c40b881d0ab21a2c7dd40b1876a16341d8858b0146053c33684590982032426f40a386420c8c03e409780320ed400d83b1098a0bf404b80b1012e0ed400d801905fa196c1da83b1098a030a04bc5fd076a006c00c82fd0762131404b80d71eee3c3c16680a3103d025e1da867a805700641da801b076200ac26282fd012e02f42fe867b00320ed41d883b301ce3ddc7de8fad059a13dc05f882081cf006406bc4a1103e0b3434940bd80320ed4015801b05fa0ec426280b1017a030e061865d1c75030e24f881f059e19aa05ec3b50cb502c61da83b105a6207c25284a30d1d028e1da81a50cca0ec42508272812f043c04b80750c91025e087839101cd00ae01580a3010e043c04b40a3876a00242c683b10b16039432480c3027e068c1604097803200ac04b83470b1a162c05183b107660ed405f864302a6086c373833b06f619a433884dd0982153c23b8813101a208441d882b059a02c204bc58b0b1a054c10d86e706760dec334867d085500ae00c802b00eb003c0e2822b00ea0862015c347076a0ecc035806f0b9a02f46d04019801204e400c802b012e047c072813f06ba002c2c6823f01ae0a7a08fc347010e047c2f783b1076a043c1d98291017e067c4068155031210720aac3b107660b6208fc0870b36047a0a9c21b0dce085c1ba836e823f0ecc1a3811f1ade01b472f411f876a043c1d9846d017e16342c5811f1b563e2c209818907d220340518f98823f0ed408783b308da02fc25088350a0e20340c4811e812f00ac2c6800b0542057c0078335012d00ae01582b5048100ae1d1813907660d1c1da800b0b1a0a7414f8313062e014c043810f017e00ac23b80eb902e203c0de88108057043c2c684cb04810066005858d0056006416e8141053900ae005858d01d60a8414f82e700560862075c00f066a0cbc04bc04d01d6089404b405380a6053e18a831300f9014e1ba800f00a601341a8838a82870394004834f0282113c27c804c82830c6c18c807c827f002409f4139868e01bc1d9801b02723b5a09fc37d06fe030a09cc01b0766147209bc457010d006e2c5801a82630d14386412f8956364a094c57b010d049e026828d0205047e0378da8823b07ec0f485c10dea15e208bc2930391043e0088473010d016e043805b01dd041e7a8801108e63c4a027c04f067500661c9801901ea0b740a481350e6e04ba082c08f0a66091c0f4821a8203085c06b821881fb002c234859d052e163a02ec57b00b903c6008802e81df005476e40e986661872070c18d098a0db430b88308037006c04740db81e6380206cc01105bd031e23980110079005e1268469018e016c21480610362005c1b940c780b610a4030824d06be005c34d85f504f2031a068c0671a6101a60348d30819f34c40338e9a816f06ec059c0db08ad026e69580651b25026600a8168811311cc25e408380220d1a03ac3530715013e12883790119010e00b804f01d2107a019c241002315ec008402788520afa008c0110066009c0598d0d00ca))) (q (q (ReplayFast.packedGroup 6 0x4008808703ca05b40f980fa8013000c0028001002200240008011010e166c2ca83b303ca05b467582e101f60a5400c800c8013044c0048014801b00040088087054e1654167830f20ba178a004c30b0529000e00080f1076600140088031000616542cd8113097a16a407d81e51f4202e403381f305c20a240048cea800700040088031015e00040088241001e00040788609001a0cd4197801307460ad400d8317000603740534013865e0cd4016400f8002004401885950b3616a40338d44801700cc000400781b20002002c001002212240564001800a023c002800104520142000c005000200d401082450e35001600084b500de010c2bd83468003001c0028001001600ac002800b021a0902005c007001e0ecc005812f00d60132007c00f000e15ec22b805a801f001c06780070b26004a002c005000e003a001c003024d006e00181028033000c00e400d80060a1a005c00303a900260018008800b0014003c053011d001600581bb000a002c003857b1a5a019c74a4007801a001c00c801a800f002c2bd80030766002c0ea80068037006c3d2803a8037002c2bd812f088a019400f40198006002c2bd83b303aa003400c87030036007c0338cc90156376a00fcd03015632da00dce9f00ce34ca00cc01b0b2e0032009cd2b00ce3a4a006c00b00b23a4a005c00b0b3610dc005c45d010e005c0774005800a002c006804901dd003618584b50006008c1d888230b2601a2005c129000f04bc0328056800b0014003857b0d75001e2d081090135001600184b5016a01b409782610026115c02f4003800611740234003800600440238001000a002c01e4005800e0014023800d005e042c1c18019099e01ac6b2401980060044006802f02160e0c0208086801b001c0018011000a0d1c0058084800f000c00880470002002c01e8087000e00e403040078006004402383470016021c000803d005e0014003846907960934192835101e60034344833b06f2032c206806f1e0a0cfc78c400d8016000c0088047000200f4079808708d20c9401782cd087e0a1409d90510eae07c43e3800b000600440238001007a00bc16690490b3a3c4400f8f3280170104244400380e2012c023804f001a00bc00580271bb6378c0018e03065600646fe802501b60cfc206907508e2411a00cc0250006380c017832b0052020470040039bea165c00d806b025e000c00c4027808e013c000803700aa00f466880871cfa00bc085806f096a009c0d54055809a01542bd8067196d0156026805d041a1ebc02a405d809a08342c987af01a101362ae8e92806f011c0278037009a157403380578b2634c2026c57b010e39f4000803d005e042c1c184a6806f012c0178047009e000c7698e9300ce34ac11481cf054601340e580cd03e200dc3889017050601bc7a3805d09690136001807e809701c40028f37000a037a006c001001a012c79c400d80020034025c001000e000c05d85830079011e0028647005d01060fc804d037600140598001052a0a9c0dd8041008e18340dd800b20e6044a023c02f059a0a04089816d0eae167425283d2808311cc01781bb008216a425e804b02d901060dd8056805f011c0088041005e03dc031834307e9018e02380110082166c1d54047805e03dc0208071001d01060528041008e004402f85a9014a01040238063061600441f1805e80c700441a380a5002201ec02fc08700920282027c005016d01060208047808e0294038805e808300440278087008200c401780f7002e029406c8ef6809f011c037804d0082004402380a5005e03dc027838d02da015e3518240809f11cc7088f9308da05e4153832b00c62bbc0bb87591f2211f4355404d800a03ea023c08300e202947494041814a01c479c80a5007f004404f402f800e000c0178011007e160c725403f805e001c0018583005e00442a1402f84d6164c2cd8e40800b03d400281dd007e0044002807101ea00bc0528e4a807f001407a8015010e03f4721402f800a01c407a80f904f6393c00883a8800b03e40028041008e004401780a9002e021a017c0410cb20134185800501f21a3402080fd0b36011c008802f007e001407a80f904f63e6420a8f9b1f2e015c1188ce900ce01da026c59b007e001407c8482808f001403880f9008e02540884047807e001403880f90af6013a020c03f000a01c407c80410022011c245804e808f01c4020801109fa12d2020c00501f2010405480d500de00fa020c03f000a03e407e85cc807f03e40028ec100e23a6400885951d0d0016026860900820224038804700820134304807105760464002803f204a010c25a400580061c9c005902f20e20ce4091800501a50106008834700fa029403c804d0c120224008807508f2010423f40898016411a03ac075014101f600880a50112028407f8f0280f3002c381804c80ef0454204404d806601c4026407581fa021a038c697011d017e79f85951da601662bd805580ce34aa029c14703f604140a880530dee045c10c40538b460472028c0130ba9013e0338d2e809b006c2cb83e6808701bc28c403b8b2e006a016c04d044a0402012c06f0969006e1ce8f608033027415e8078801301dc2bd8008801f05cc79e400d8b263d2a004c00d0036011c006801b026e00241d18043001a00641da801b0b1a) (ReplayFast.packedGroup 2 0x40088f14800f00240038000801300fc00040078022075a001c005002e000a002c007000a002c303813d000500161eb8001002213a2001c0050006011400540038006000400882950079001600183b3000a0004004800d001e16642ca830b1f663dcc381848c801f0004008830b0079003600483b3000a)) (q (ReplayFast.packedGroup 1 0xe0048007000616540378f8c8007000c057400981060002003c59b000200240038011010e012404c40098b3600142c98001002200c4043801701b2) (ReplayFast.packedGroup 0 0x8011000e00240018091000a00040088003010e03c400b80730079))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29171 : (runProg 6 (evenMask 217) (s29171,get4 s29171 0) p29171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s29171 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1024 116),Z5558,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1959,Z6366,Z1959,Z1959⟩,⟨(R Z2890 u118 118),(R Z7225 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z285,Z4849,Z285,Z285⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5738,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2145,(R Z6610 u118 118),Z2145,Z2145⟩,⟨(R u116 Z3087 116),(R (R Z7401 u77 77) u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z475,Z5105,Z475,Z475⟩,⟨Z1412,Z5958,Z1412,Z1412⟩,⟨Z2327,Z6899,Z2327,Z2327⟩,⟨Z3328,(R Z7529 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5263,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1605 96),Z6158,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),Z7082,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3645,(R Z7726 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,Z5606,Z1121,Z1121⟩,⟨Z2014,Z6416,Z2014,Z2014⟩,⟨(R u50 Z2960 50),(R (R Z7283 u74 74) u118 118),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u5 Z303 5),Z4911,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R Z1306 u81 81),Z5801,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2204,(R Z6682 u118 118),Z2204,Z2204⟩,⟨(R Z3153 u117 117),(R Z7422 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z545,Z5144,Z545,Z545⟩,⟨(R u96 Z1457 96),Z6030,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),Z6951,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,Z7550,Z3424,Z3424⟩⟩,⟨⟨(R Z772 u77 77),Z5298,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1651 96),(R Z6202 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7120,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3756,(R (R Z7761 u98 98) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z176,Z4741,Z176,Z176⟩,⟨(R u85 Z1178 85),Z5678,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2044 48),Z6508,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),(R Z7315 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z346,Z5014,Z346,Z346⟩,⟨Z1355,Z5830,Z1355,Z1355⟩,⟨Z2237,Z6746,Z2237,Z2237⟩,⟨(R Z3206 u118 118),(R (R Z7469 u77 77) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z573,Z5186,Z573,Z573⟩,⟨(R u32 Z1522 32),Z6068,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),(R Z6993 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3500,(R Z7593 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z920,Z5368,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z6260,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7149,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3830,(R Z7809 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z192,Z4781,Z192,Z192⟩,⟨(R u32 Z1218 32),Z5699,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6560 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3042,(R Z7355 u98 98),Z3042,Z3042⟩⟩,⟨⟨Z378,Z5061,Z378,Z378⟩,⟨Z1395,Z5860,Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R Z6813 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,Z7499,Z3260,Z3260⟩⟩,⟨⟨Z628,Z5232,Z628,Z628⟩,⟨(R u32 Z1573 32),(R Z6112 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),(R Z7029 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,(R Z7624 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z968,Z5502,Z968,Z968⟩,⟨(R u116 Z1852 116),(R (R Z6310 u77 77) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2818,(R (R (R Z7197 u74 74) u77 77) u118 118),Z2818,Z2818⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,Z5563,Z1029,Z1029⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6382 u118 118),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2928 113),(R Z7240 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z289,Z4861,Z289,Z289⟩,⟨Z1283,Z5744,Z1283,Z1283⟩,⟨Z2159,Z6624,Z2159,Z2159⟩,⟨Z3105,(R (R Z7406 u77 77) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5122,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5968,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2335,(R Z6908 u74 74),Z2335,Z2335⟩,⟨Z3337,(R Z7534 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z735,Z5267,Z735,Z735⟩,⟨(R u32 Z1628 32),Z6168,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R Z7090 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3658,(R Z7739 u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1127 85),Z5636,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2019,(R Z6432 u118 118),Z2019,Z2019⟩,⟨Z2965,(R Z7293 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z310,Z4927,Z310,Z310⟩,⟨Z1316,Z5812,Z1316,Z1316⟩,⟨Z2217,Z6692,Z2217,Z2217⟩,⟨Z3158,(R (R Z7445 u77 77) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z551,Z5148,Z551,Z551⟩,⟨Z1482,Z6038,Z1482,Z1482⟩,⟨(R u112 Z2377 112),Z6958,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R Z7559 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z777,Z5304,Z777,Z777⟩,⟨(R u96 Z1655 96),(R Z6220 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2614 113),(R Z7129 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3761,(R Z7771 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z180,Z4758,Z180,Z180⟩,⟨(R u85 Z1188 85),Z5683,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2058 112),Z6524,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,Z7319,Z3009,Z3009⟩⟩,⟨⟨(R Z350 u69 69),Z5029,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z5836,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2241,(R Z6780 u77 77),Z2241,Z2241⟩,⟨Z3211,(R (R Z7481 u77 77) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z599,Z5197,Z599,Z599⟩,⟨(R u32 Z1533 32),(R Z6084 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),(R Z6998 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5407,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,(R Z6276 u118 118),Z1796,Z1796⟩,⟨(R u50 Z2745 50),(R Z7163 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3853,Z7815,Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4792,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1232 96),Z5705,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,Z6572,Z2113,Z2113⟩,⟨Z3047,Z7362,Z3047,Z3047⟩⟩,⟨⟨Z386,Z5066,Z386,Z386⟩,⟨Z1400,Z5865,Z1400,Z1400⟩,⟨(R u112 Z2286 112),(R Z6841 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7514,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u5 Z638 5),Z5237,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1577 32),Z6120,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7045 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,(R (R Z7692 u98 98) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z984 u81 81),Z5511,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1899,(R Z6320 u77 77),Z1899,Z1899⟩,⟨Z2830,(R Z7206 u74 74),Z2830,Z2830⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5574,Z1036,Z1036⟩,⟨Z1989,Z6390,Z1989,Z1989⟩,⟨(R u113 Z2936 113),(R (R Z7249 u74 74) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z293,Z4877,Z293,Z293⟩,⟨Z1292,Z5751,Z1292,Z1292⟩,⟨(R Z2183 u98 98),Z6640,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3121,(R Z7410 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z522,Z5129,Z522,Z522⟩,⟨(R u96 Z1440 96),(R Z5992 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2344 u77 77),(R Z6927 u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3355,Z7538,Z3355,Z3355⟩⟩,⟨⟨Z739,Z5283,Z739,Z739⟩,⟨(R u96 Z1643 96),(R Z6178 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7094,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3703,(R Z7746 u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,Z4652,Z159,Z159⟩,⟨Z1154,Z5652,Z1154,Z1154⟩,⟨Z2024,Z6444,Z2024,Z2024⟩,⟨Z2979,(R Z7304 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z320,Z4945,Z320,Z320⟩,⟨Z1333,Z5816,Z1333,Z1333⟩,⟨Z2225,Z6708,Z2225,Z2225⟩,⟨Z3167,(R (R Z7450 u77 77) u98 98),Z3167,Z3167⟩⟩,⟨⟨Z560,Z5164,Z560,Z560⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨(R u112 Z2388 112),(R Z6966 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,Z7565,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5312,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6236 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2660 116),(R Z7135 u98 98),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3821,Z7781,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z184,Z4771,Z184,Z184⟩,⟨Z1194,Z5687,Z1194,Z1194⟩,⟨(R u112 Z2067 112),(R Z6536 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7327 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z356,Z5046,Z356,Z356⟩,⟨Z1376,Z5845,Z1376,Z1376⟩,⟨(R u48 Z2255 48),Z6793,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3228,Z7490,Z3228,Z3228⟩⟩,⟨⟨(R Z613 u74 74),Z5211,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1547 96),Z6092,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2433 112),(R Z7004 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3514,Z7605,Z3514,Z3514⟩⟩,⟨⟨Z936,Z5459,Z936,Z936⟩,⟨Z1812,Z6286,Z1812,Z1812⟩,⟨Z2754,Z7170,Z2754,Z2754⟩,⟨Z3857,(R Z7825 u118 118),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z247,Z4822,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5720,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2128,Z6588,Z2128,Z2128⟩,⟨Z3051,Z7375,Z3051,Z3051⟩⟩,⟨⟨Z404,Z5070,Z404,Z404⟩,⟨Z1404,Z5870,Z1404,Z1404⟩,⟨Z2303,Z6861,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7520,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z678,Z5253,Z678,Z678⟩,⟨(R u32 Z1581 32),Z6134,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),Z7060,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,(R Z7696 u98 98),Z3616,Z3616⟩⟩,⟨⟨Z989,Z5529,Z989,Z989⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6332 u77 77) u118 118),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2835 u117 117),(R Z7213 u74 74),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5585,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2004,Z6408,Z2004,Z2004⟩,⟨Z2946,(R (R Z7260 u74 74) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z298 u69 69),Z4901,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1301 u81 81),Z5788,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6674 u118 118),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7416 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5137,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6016,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),(R Z6945 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,Z7544,Z3397,Z3397⟩⟩,⟨⟨Z749,Z5289,Z749,Z749⟩,⟨(R u96 Z1647 96),(R (R Z6194 u74 74) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7104,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3710,(R Z7752 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4704,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1167,Z5661,Z1167,Z1167⟩,⟨Z2028,(R Z6496 u98 98),Z2028,Z2028⟩,⟨(R Z2993 u114 114),(R Z7310 u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z334,Z4992,Z334,Z334⟩,⟨Z1340,Z5826,Z1340,Z1340⟩,⟨Z2231,(R Z6721 u98 98),Z2231,Z2231⟩,⟨Z3184,(R Z7454 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z564,Z5178,Z564,Z564⟩,⟨(R u85 Z1510 85),Z6058,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2404 48),(R Z6987 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,(R Z7588 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5353,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 Z1726 50),Z6244,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 Z2672 116),Z7144,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3825,Z7794,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z188,Z4776,Z188,Z188⟩,⟨(R u32 Z1209 32),Z5694,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R (R Z6552 u98 98) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,Z7345,Z3032,Z3032⟩⟩,⟨⟨Z372,Z5057,Z372,Z372⟩,⟨Z1385,Z5855,Z1385,Z1385⟩,⟨(R u112 Z2269 112),Z6802,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3236,Z7494,Z3236,Z3236⟩⟩,⟨⟨(R u5 Z620 5),Z5227,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1557 96),Z6100,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2437 112),Z7014,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3557,(R Z7613 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5487,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z6294 u77 77),Z1818,Z1818⟩,⟨Z2797,(R (R Z7183 u74 74) u118 118),Z2797,Z2797⟩,⟨Z3861,(R Z7848 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z261,Z4828,Z261,Z261⟩,⟨(R u96 Z1247 96),Z5731,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2134,Z6596,Z2134,Z2134⟩,⟨(R Z3077 u52 52),(R Z7390 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z5083,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,Z5938,Z1408,Z1408⟩,⟨Z2313,Z6888,Z2313,Z2313⟩,⟨Z3320,(R Z7524 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z694,Z5259,Z694,Z694⟩,⟨(R u96 Z1601 96),Z6144,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),(R (R Z7072 u77 77) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3620,(R Z7707 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z1018,Z5541,Z1018,Z1018⟩,⟨Z1931,(R Z6344 u77 77),Z1931,Z1931⟩,⟨Z2843,(R Z7220 u74 74),Z2843,Z2843⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1025 116),Z5559,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6368,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),(R Z7226 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z286,Z4854,Z286,Z286⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5741,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R Z6612 u118 118),Z2146,Z2146⟩,⟨(R u116 Z3092 116),(R Z7402 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z478,Z5110,Z478,Z478⟩,⟨(R u32 Z1419 32),Z5960,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,(R Z6904 u74 74),Z2329,Z2329⟩,⟨Z3331,(R Z7530 u98 98),Z3331,Z3331⟩⟩,⟨⟨(R Z721 u77 77),Z5264,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1606 96),Z6162,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2484 112),(R Z7085 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3647,(R Z7733 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1122 85),Z5610,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2015,Z6420,Z2015,Z2015⟩,⟨(R u50 Z2961 50),(R (R Z7284 u74 74) u118 118),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u5 Z304 5),Z4915,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1307,Z5805,Z1307,Z1307⟩,⟨Z2205,(R Z6684 u118 118),Z2205,Z2205⟩,⟨(R Z3155 u117 117),(R (R Z7434 u77 77) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z547,Z5145,Z547,Z547⟩,⟨(R u96 Z1458 96),Z6032,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2364 48),(R Z6954 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,Z7551,Z3428,Z3428⟩⟩,⟨⟨(R Z773 u77 77),Z5299,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1652 96),(R Z6208 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7123 u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3758,(R (R Z7762 u98 98) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z177,Z4745,Z177,Z177⟩,⟨(R u85 Z1185 85),Z5679,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2047 48),(R Z6514 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z7316,Z2999,Z2999⟩⟩,⟨⟨(R Z347 u69 69),Z5015,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1356 u74 74),Z5831,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2238,(R (R Z6759 u74 74) u118 118),Z2238,Z2238⟩,⟨Z3207,(R Z7472 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z588,Z5189,Z588,Z588⟩,⟨(R u32 Z1523 32),Z6070,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),(R Z6994 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3501,(R Z7594 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z921,Z5375,Z921,Z921⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6264,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7150,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3831,(R Z7810 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z193,Z4782,Z193,Z193⟩,⟨(R u32 Z1219 32),Z5700,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6562 u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3043,(R (R Z7357 u98 98) u118 118),Z3043,Z3043⟩⟩,⟨⟨Z379,Z5062,Z379,Z379⟩,⟨Z1396,Z5861,Z1396,Z1396⟩,⟨(R u112 Z2280 112),(R Z6829 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3261,Z7500,Z3261,Z3261⟩⟩,⟨⟨(R u5 Z632 5),Z5233,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1574 32),Z6114,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2465 48),(R Z7030 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3566,(R Z7625 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z979,Z5505,Z979,Z979⟩,⟨(R u116 Z1854 116),(R Z6314 u77 77),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2821,(R Z7202 u74 74),Z2821,Z2821⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1030 116),Z5564,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6384 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2930 113),(R (R Z7243 u74 74) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z290,Z4862,Z290,Z290⟩,⟨Z1284,Z5745,Z1284,Z1284⟩,⟨Z2162,Z6628,Z2162,Z2162⟩,⟨Z3108,(R Z7407 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z512,Z5126,Z512,Z512⟩,⟨(R u32 Z1430 32),Z5974,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2338,(R Z6909 u74 74),Z2338,Z2338⟩,⟨Z3339,Z7535,Z3339,Z3339⟩⟩,⟨⟨Z736,Z5271,Z736,Z736⟩,⟨(R u32 Z1629 32),(R Z6172 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2513 113),Z7091,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3697,(R Z7741 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z4632,Z139,Z139⟩,⟨(R u85 Z1129 85),Z5642,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2021,Z6436,Z2021,Z2021⟩,⟨(R u50 Z2966 50),(R Z7294 u77 77),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u5 Z314 5),Z4930,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1317,Z5813,Z1317,Z1317⟩,⟨Z2218,Z6696,Z2218,Z2218⟩,⟨Z3163,(R (R Z7446 u77 77) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z557,Z5150,Z557,Z557⟩,⟨Z1485,Z6040,Z1485,Z1485⟩,⟨(R u112 Z2378 112),(R Z6961 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R Z7560 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5305,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6224 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R Z7130 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3762,Z7772,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z181,Z4763,Z181,Z181⟩,⟨(R u85 Z1189 85),Z5684,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2061 112),Z6528,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R Z7322 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z352 u69 69),Z5036,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1360,Z5837,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R (R Z6783 u77 77) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,(R (R Z7482 u77 77) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z600,Z5198,Z600,Z600⟩,⟨(R u32 Z1534 32),Z6086,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),(R Z6999 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3509,(R Z7600 u118 118),Z3509,Z3509⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5414,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1798,Z6280,Z1798,Z1798⟩,⟨Z2748,(R Z7164 u118 118),Z2748,Z2748⟩,⟨Z3854,Z7816,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4812,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1235 96),Z5706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,Z6576,Z2116,Z2116⟩,⟨Z3048,(R Z7365 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z391,Z5067,Z391,Z391⟩,⟨Z1401,Z5867,Z1401,Z1401⟩,⟨(R u112 Z2287 112),(R (R Z6843 u98 98) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7515,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z5242,Z671,Z671⟩,⟨(R u32 Z1578 32),Z6128,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3613,(R Z7693 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z985 u81 81),Z5513,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1919 u69 69),(R Z6322 u77 77),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2831,(R Z7207 u74 74),Z2831,Z2831⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5576,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1990,Z6392,Z1990,Z1990⟩,⟨(R u113 Z2937 113),(R (R Z7250 u74 74) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z294 u69 69),Z4880,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1293,Z5752,Z1293,Z1293⟩,⟨(R (R Z2184 u74 74) u98 98),Z6644,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7413 u77 77) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z531,Z5132,Z531,Z531⟩,⟨(R u96 Z1444 96),Z5994,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2345 u77 77),(R Z6933 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3393,Z7539,Z3393,Z3393⟩⟩,⟨⟨Z740,Z5286,Z740,Z740⟩,⟨(R u96 Z1644 96),(R Z6180 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7097 u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3704,(R Z7747 u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z160,Z4664,Z160,Z160⟩,⟨Z1155,Z5657,Z1155,Z1155⟩,⟨Z2025,Z6446,Z2025,Z2025⟩,⟨Z2984,(R Z7305 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z331,Z4971,Z331,Z331⟩,⟨Z1335,Z5823,Z1335,Z1335⟩,⟨Z2226,Z6710,Z2226,Z2226⟩,⟨Z3175,(R (R Z7451 u77 77) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z561,Z5167,Z561,Z561⟩,⟨(R u85 Z1501 85),Z6048,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2389 112),Z6969,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3454,Z7566,Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5332,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6238,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2663 116),(R Z7140 u118 118),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3822,(R Z7788 u118 118),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z185,Z4772,Z185,Z185⟩,⟨Z1199,Z5690,Z1199,Z1199⟩,⟨(R u112 Z2070 112),(R Z6540 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3026,Z7328,Z3026,Z3026⟩⟩,⟨⟨Z359,Z5049,Z359,Z359⟩,⟨Z1380,Z5849,Z1380,Z1380⟩,⟨(R u48 Z2259 48),(R Z6796 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3233,(R Z7491 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R Z614 u74 74),Z5217,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1548 96),Z6094,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2434 112),Z7006,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,(R Z7607 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z941,Z5473,Z941,Z941⟩,⟨Z1814,Z6288,Z1814,Z1814⟩,⟨Z2787,Z7172,Z2787,Z2787⟩,⟨Z3858,(R Z7826 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4823,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1242 96),Z5723,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2130,Z6590,Z2130,Z2130⟩,⟨Z3052,Z7376,Z3052,Z3052⟩⟩,⟨⟨Z405,Z5071,Z405,Z405⟩,⟨Z1405,Z5871,Z1405,Z1405⟩,⟨Z2305,(R Z6875 u118 118),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7521,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z679,Z5256,Z679,Z679⟩,⟨(R u32 Z1582 32),Z6136,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),(R Z7063 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3617,(R Z7700 u118 118),Z3617,Z3617⟩⟩,⟨⟨Z992,Z5534,Z992,Z992⟩,⟨Z1924,(R Z6336 u77 77),Z1924,Z1924⟩,⟨(R Z2836 u117 117),(R Z7214 u74 74),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5586,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2007,(R Z6410 u98 98),Z2007,Z2007⟩,⟨(R u50 Z2957 50),(R Z7262 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z299,Z4903,Z299,Z299⟩,⟨(R Z1302 u81 81),Z5792,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6676 u118 118),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3147,(R (R Z7418 u77 77) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z539,Z5140,Z539,Z539⟩,⟨(R u96 Z1451 96),Z6020,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),Z6946,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,Z7545,Z3399,Z3399⟩⟩,⟨⟨Z767,Z5291,Z767,Z767⟩,⟨(R u96 Z1648 96),(R (R Z6196 u74 74) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7105,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3716,(R Z7753 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z173,Z4708,Z173,Z173⟩,⟨Z1168,Z5666,Z1168,Z1168⟩,⟨Z2029,Z6498,Z2029,Z2029⟩,⟨(R Z2994 u114 114),Z7311,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z336,Z4993,Z336,Z336⟩,⟨Z1342,Z5827,Z1342,Z1342⟩,⟨Z2234,Z6734,Z2234,Z2234⟩,⟨Z3190,(R (R Z7456 u77 77) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z565,Z5183,Z565,Z565⟩,⟨(R Z1515 u77 77),(R Z6062 u98 98),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2405 48),Z6988,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,(R Z7589 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z883,Z5357,Z883,Z883⟩,⟨(R u50 Z1729 50),Z6252,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u116 Z2673 116),Z7145,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3827,Z7795,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z189,Z4778,Z189,Z189⟩,⟨(R u32 Z1210 32),Z5695,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R Z6554 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,(R Z7348 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z374,Z5058,Z374,Z374⟩,⟨Z1388,Z5856,Z1388,Z1388⟩,⟨(R u112 Z2273 112),Z6804,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3248,(R Z7496 u118 118),Z3248,Z3248⟩⟩,⟨⟨Z621,Z5228,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z6104 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),(R Z7017 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3559,Z7615,Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5489,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,(R Z6298 u77 77),Z1822,Z1822⟩,⟨Z2807,(R (R Z7189 u74 74) u77 77),Z2807,Z2807⟩,Z3862⟩⟩,⟨⟨⟨Z262,Z4839,Z262,Z262⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨Z2135,Z6598,Z2135,Z2135⟩,⟨(R Z3078 u52 52),(R Z7391 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5097,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1409,Z5951,Z1409,Z1409⟩,⟨Z2314,(R Z6891 u98 98),Z2314,Z2314⟩,⟨Z3322,(R (R Z7526 u98 98) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z695,Z5260,Z695,Z695⟩,⟨(R u96 Z1602 96),(R Z6150 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),(R (R Z7077 u77 77) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3632,Z7708,Z3632,Z3632⟩⟩,⟨⟨(R u116 Z1019 116),Z5551,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1934,(R Z6348 u77 77),Z1934,Z1934⟩,⟨(R Z2862 u52 52),(R (R Z7222 u74 74) u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z5560,Z1027,Z1027⟩,⟨(R (R Z1973 u98 98) u118 118),Z6370,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2924 113),(R (R Z7238 u74 74) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z287,Z4858,Z287,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5742,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2155,Z6616,Z2155,Z2155⟩,⟨(R u116 Z3093 116),(R Z7403 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5117,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),(R Z5964 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2332,(R Z6906 u74 74),Z2332,Z2332⟩,⟨Z3333,Z7531,Z3333,Z3333⟩⟩,⟨⟨(R Z723 u74 74),Z5265,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1607 96),Z6164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),Z7086,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3649,(R Z7734 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1124 85),Z5624,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2016,Z6424,Z2016,Z2016⟩,⟨Z2962,(R (R Z7285 u74 74) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z308,Z4916,Z308,Z308⟩,⟨Z1313,Z5807,Z1313,Z1313⟩,⟨Z2209,(R Z6686 u118 118),Z2209,Z2209⟩,⟨(R Z3156 u117 117),(R (R Z7439 u77 77) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z548,Z5146,Z548,Z548⟩,⟨Z1466,(R Z6034 u74 74),Z1466,Z1466⟩,⟨(R u112 Z2375 112),Z6955,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3430,(R Z7557 u118 118),Z3430,Z3430⟩⟩,⟨⟨(R Z774 u77 77),Z5302,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1653 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2612 113),Z7125,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,(R Z7764 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z178,Z4751,Z178,Z178⟩,⟨(R u85 Z1186 85),Z5681,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2048 48),(R Z6516 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,Z7317,Z3005,Z3005⟩⟩,⟨⟨(R Z348 u69 69),Z5016,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1357 u74 74),Z5834,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2239,(R Z6774 u118 118),Z2239,Z2239⟩,⟨(R Z3208 u118 118),(R (R Z7479 u77 77) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z590,Z5192,Z590,Z590⟩,⟨(R u32 Z1531 32),Z6074,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2411 48),(R (R Z6996 u98 98) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3503,(R Z7595 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z923,Z5389,Z923,Z923⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6268,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7153 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3832,(R Z7811 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4783,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1221 32),Z5702,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6564 u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R Z7359 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z380,Z5063,Z380,Z380⟩,⟨Z1397,Z5862,Z1397,Z1397⟩,⟨(R u112 Z2281 112),Z6831,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3262,(R Z7512 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u5 Z633 5),Z5234,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1575 32),Z6116,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),(R Z7042 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3572,(R Z7626 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z980,Z5506,Z980,Z980⟩,⟨(R Z1866 u98 98),(R Z6316 u77 77),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2822,(R Z7204 u74 74),Z2822,Z2822⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4236,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u116 Z1031 116),Z5565,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1977,Z6386,Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z7244 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z291,Z4863,Z291,Z291⟩,⟨Z1286,Z5746,Z1286,Z1286⟩,⟨Z2165,(R Z6634 u118 118),Z2165,Z2165⟩,⟨Z3109,(R Z7408 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z518,Z5127,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5978,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2342,(R (R Z6912 u74 74) u118 118),Z2342,Z2342⟩,⟨Z3341,Z7536,Z3341,Z3341⟩⟩,⟨⟨Z737,Z5272,Z737,Z737⟩,⟨(R u32 Z1636 32),(R (R Z6174 u74 74) u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2518 113),Z7092,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3699,(R (R Z7743 u98 98) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R Z1147 u118 118),Z5645,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2022,Z6440,Z2022,Z2022⟩,⟨Z2976,(R (R Z7297 u77 77) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u5 Z315 5),Z4932,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1327,Z5814,Z1327,Z1327⟩,⟨Z2223,Z6700,Z2223,Z2223⟩,⟨Z3164,(R (R (R Z7448 u77 77) u98 98) u118 118),Z3164,Z3164⟩⟩,⟨⟨Z558,Z5152,Z558,Z558⟩,⟨(R Z1488 u21 21),(R Z6042 u77 77),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2385 112),Z6962,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,Z7562,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5306,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6228 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),(R (R Z7132 u98 98) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,Z7774,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z182,Z4767,Z182,Z182⟩,⟨(R u85 Z1190 85),Z5685,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2064 112),Z6532,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7323,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z5042,Z353,Z353⟩,⟨Z1374,Z5842,Z1374,Z1374⟩,⟨(R u48 Z2249 48),(R (R Z6788 u77 77) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3225,(R Z7483 u77 77),Z3225,Z3225⟩⟩,⟨⟨Z611,Z5201,Z611,Z611⟩,⟨(R u32 Z1535 32),Z6088,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),(R Z7000 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,Z7602,Z3510,Z3510⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5417,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1800,Z6282,Z1800,Z1800⟩,⟨Z2749,(R Z7165 u118 118),Z2749,Z2749⟩,⟨Z3855,Z7817,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4819,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1236 96),Z5707,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,(R Z6582 u118 118),Z2121,Z2121⟩,⟨Z3049,(R Z7372 u118 118),Z3049,Z3049⟩⟩,⟨⟨Z392,Z5068,Z392,Z392⟩,⟨Z1402,Z5868,Z1402,Z1402⟩,⟨Z2292,(R Z6845 u98 98),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7517 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z676,Z5247,Z676,Z676⟩,⟨(R u32 Z1579 32),(R Z6130 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R Z7051 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3614,(R Z7694 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R Z986 u81 81),Z5524,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6324 u77 77),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2833,(R (R Z7210 u74 74) u118 118),Z2833,Z2833⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4444,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5583,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1993,Z6398,Z1993,Z1993⟩,⟨(R u113 Z2939 113),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z295 u69 69),Z4882,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1296,Z5760,Z1296,Z1296⟩,⟨(R Z2185 u74 74),Z6648,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3128 u57 57),(R Z7414 u77 77),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5133,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5996,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2346 u77 77),(R (R Z6936 u77 77) u98 98),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3394,(R Z7541 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z742,Z5287,Z742,Z742⟩,⟨(R u96 Z1645 96),(R Z6182 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7099,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3706,(R (R Z7749 u98 98) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z161,Z4676,Z161,Z161⟩,⟨Z1165,Z5658,Z1165,Z1165⟩,⟨Z2026,Z6448,Z2026,Z2026⟩,⟨Z2985,Z7307,Z2985,Z2985⟩⟩,⟨⟨Z332,Z4972,Z332,Z332⟩,⟨Z1337,Z5824,Z1337,Z1337⟩,⟨Z2229,Z6712,Z2229,Z2229⟩,⟨Z3181,(R (R Z7452 u77 77) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z562,Z5171,Z562,Z562⟩,⟨(R u85 Z1503 85),Z6050,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2402 48),(R Z6982 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7578 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5333,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6240,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2664 116),Z7142,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3823,(R Z7789 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z186,Z4773,Z186,Z186⟩,⟨(R u32 Z1203 32),Z5692,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z6544 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3028,Z7330,Z3028,Z3028⟩⟩,⟨⟨Z365,Z5053,Z365,Z365⟩,⟨Z1381,Z5852,Z1381,Z1381⟩,⟨(R u48 Z2260 48),Z6798,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,Z7492,Z3234,Z3234⟩⟩,⟨⟨Z616,Z5224,Z616,Z616⟩,⟨(R u96 Z1549 96),Z6096,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2435 112),Z7007,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3528,Z7610,Z3528,Z3528⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5476,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z6290,Z1815,Z1815⟩,⟨Z2795,(R Z7174 u74 74),Z2795,Z2795⟩,⟨Z3859,(R Z7846 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4824,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1244 96),Z5727,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2131,Z6592,Z2131,Z2131⟩,⟨(R Z3074 u52 52),(R Z7388 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z5072,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z5872,Z1406,Z1406⟩,⟨Z2311,(R Z6886 u77 77),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7522 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z680,Z5257,Z680,Z680⟩,⟨(R u96 Z1599 96),Z6140,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2477 112),Z7066,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3618,Z7702,Z3618,Z3618⟩⟩,⟨⟨(R Z1014 u52 52),Z5537,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1925,(R Z6340 u77 77),Z1925,Z1925⟩,⟨(R Z2837 u117 117),(R (R Z7217 u74 74) u98 98),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4468,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5597,Z1095,Z1095⟩,⟨Z2010,(R Z6412 u98 98),Z2010,Z2010⟩,⟨Z2958,(R (R Z7267 u74 74) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z300,Z4904,Z300,Z300⟩,⟨(R Z1304 u81 81),Z5794,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,(R Z6678 u118 118),Z2189,Z2189⟩,⟨Z3150,(R Z7420 u77 77),Z3150,Z3150⟩⟩,⟨⟨Z541,Z5142,Z541,Z541⟩,⟨(R u96 Z1452 96),Z6022,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),(R Z6949 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R Z7547 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z768,Z5292,Z768,Z768⟩,⟨(R u96 Z1649 96),(R Z6198 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7106,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3719,(R (R Z7759 u98 98) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z174,Z4720,Z174,Z174⟩,⟨(R u85 Z1175 85),Z5671,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2038 48),Z6500,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),Z7312,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z344,Z5001,Z344,Z344⟩,⟨Z1348,Z5828,Z1348,Z1348⟩,⟨Z2235,(R Z6738 u98 98),Z2235,Z2235⟩,⟨Z3191,(R Z7460 u77 77),Z3191,Z3191⟩⟩,⟨⟨Z567,Z5184,Z567,Z567⟩,⟨(R u32 Z1520 32),(R Z6064 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),Z6991,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3489,(R Z7590 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z894,Z5362,Z894,Z894⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6254 u98 98),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 Z2674 116),(R Z7147 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3828,Z7796,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z190,Z4779,Z190,Z190⟩,⟨(R u32 Z1215 32),Z5696,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R Z6556 u98 98),Z2083,Z2083⟩,⟨Z3037,(R Z7353 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z375,Z5059,Z375,Z375⟩,⟨Z1389,Z5857,Z1389,Z1389⟩,⟨(R u112 Z2274 112),Z6805,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3250,Z7497,Z3250,Z3250⟩⟩,⟨⟨Z622,Z5230,Z622,Z622⟩,⟨(R u96 Z1559 96),Z6108,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),(R Z7027 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3560,Z7616,Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5499,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),(R Z6300 u77 77),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7191 u74 74) u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3863⟩⟩,⟨⟨⟨Z263,Z4843,Z263,Z263⟩,⟨Z1255,Z5733,Z1255,Z1255⟩,⟨Z2136,Z6600,Z2136,Z2136⟩,⟨(R u116 Z3080 116),(R Z7398 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z471,Z5101,Z471,Z471⟩,⟨Z1410,Z5954,Z1410,Z1410⟩,⟨Z2315,Z6893,Z2315,Z2315⟩,⟨Z3324,(R Z7527 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z697,Z5261,Z697,Z697⟩,⟨(R u96 Z1603 96),(R Z6152 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),(R Z7079 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3641,Z7711,Z3641,Z3641⟩⟩,⟨⟨(R u116 Z1022 116),Z5554,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1943,(R Z6362 u98 98),Z1943,Z1943⟩,⟨(R Z2865 u52 52),(R Z7223 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1028 116),Z5561,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1974 u118 118),Z6376,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2927 113),(R Z7239 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z288,Z4859,Z288,Z288⟩,⟨Z1281,Z5743,Z1281,Z1281⟩,⟨Z2156,Z6620,Z2156,Z2156⟩,⟨Z3101,(R Z7404 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5120,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5966,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2333,(R (R Z6907 u74 74) u98 98),Z2333,Z2333⟩,⟨Z3335,Z7532,Z3335,Z3335⟩⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,⟨(R u96 Z1608 96),Z6166,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2487 112),Z7087,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3651,(R (R Z7736 u98 98) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1126 85),Z5627,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2018,(R Z6430 u118 118),Z2018,Z2018⟩,⟨(R u50 Z2964 50),(R (R Z7286 u74 74) u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z309,Z4926,Z309,Z309⟩,⟨Z1315,Z5809,Z1315,Z1315⟩,⟨Z2212,(R Z6688 u118 118),Z2212,Z2212⟩,⟨(R Z3157 u117 117),(R (R Z7444 u77 77) u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z550,Z5147,Z550,Z550⟩,⟨Z1476,(R Z6036 u74 74),Z1476,Z1476⟩,⟨(R u112 Z2376 112),Z6957,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,(R Z7558 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z775,Z5303,Z775,Z775⟩,⟨(R u96 Z1654 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2613 113),(R Z7128 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,Z7769,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z179,Z4757,Z179,Z179⟩,⟨(R u85 Z1187 85),Z5682,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2050 48),Z6520,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,Z7318,Z3006,Z3006⟩⟩,⟨⟨(R Z349 u69 69),Z5028,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1358 u74 74),Z5835,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2240,(R Z6779 u77 77),Z2240,Z2240⟩,⟨(R Z3210 u118 118),(R (R Z7480 u77 77) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z591,Z5194,Z591,Z591⟩,⟨(R u32 Z1532 32),Z6076,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),(R Z6997 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3505,(R Z7596 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z926,Z5391,Z926,Z926⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6274 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7156,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3852,Z7812,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4785,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1229 96),Z5704,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z6568 u98 98),Z2110,Z2110⟩,⟨Z3046,(R Z7360 u98 98),Z3046,Z3046⟩⟩,⟨⟨Z385,Z5065,Z385,Z385⟩,⟨Z1398,Z5864,Z1398,Z1398⟩,⟨(R u112 Z2285 112),(R Z6834 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,Z7513,Z3264,Z3264⟩⟩,⟨⟨Z634,Z5236,Z634,Z634⟩,⟨(R u32 Z1576 32),Z6118,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),(R (R Z7043 u74 74) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3579,(R Z7689 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R Z983 u81 81),Z5508,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1871,(R Z6318 u77 77),Z1871,Z1871⟩,⟨Z2823,(R (R Z7205 u74 74) u98 98),Z2823,Z2823⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4296,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1035 116),Z5571,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1984,Z6388,Z1984,Z1984⟩,⟨(R u113 Z2934 113),(R Z7247 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z292,Z4875,Z292,Z292⟩,⟨Z1290,Z5749,Z1290,Z1290⟩,⟨Z2168,(R Z6636 u118 118),Z2168,Z2168⟩,⟨Z3115,(R Z7409 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z519,Z5128,Z519,Z519⟩,⟨(R u32 Z1432 32),(R Z5990 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2343 u77 77),(R Z6922 u98 98),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3351,Z7537,Z3351,Z3351⟩⟩,⟨⟨Z738,Z5280,Z738,Z738⟩,⟨(R u32 Z1642 32),(R (R Z6176 u74 74) u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z7093,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3701,(R Z7745 u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4648,Z158,Z158⟩,⟨Z1148,Z5649,Z1148,Z1148⟩,⟨Z2023,Z6442,Z2023,Z2023⟩,⟨Z2978,(R (R Z7302 u77 77) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u5 Z316 5),Z4942,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1329,Z5815,Z1329,Z1329⟩,⟨Z2224,Z6704,Z2224,Z2224⟩,⟨Z3166,(R (R Z7449 u77 77) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z559,Z5160,Z559,Z559⟩,⟨(R u85 Z1497 85),(R Z6044 u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2386 112),Z6964,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,Z7564,Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5309,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6234 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),(R Z7134 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3764,Z7775,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z183,Z4770,Z183,Z183⟩,⟨Z1191,Z5686,Z1191,Z1191⟩,⟨(R u112 Z2065 112),(R Z6534 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7325,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z5043,Z354,Z354⟩,⟨Z1375,Z5843,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R Z6791 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3226,(R Z7486 u77 77),Z3226,Z3226⟩⟩,⟨⟨(R Z612 u74 74),Z5203,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1546 96),Z6090,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2432 112),Z7001,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,Z7603,Z3512,Z3512⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5453,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1809,Z6284,Z1809,Z1809⟩,⟨Z2750,(R Z7166 u118 118),Z2750,Z2750⟩,⟨Z3856,(R Z7824 u118 118),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4820,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1238 96),Z5712,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2122,(R Z6584 u118 118),Z2122,Z2122⟩,⟨Z3050,Z7373,Z3050,Z3050⟩⟩,⟨⟨Z403,Z5069,Z403,Z403⟩,⟨Z1403,Z5869,Z1403,Z1403⟩,⟨Z2295,Z6859,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7519,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z677,Z5252,Z677,Z677⟩,⟨(R u32 Z1580 32),(R Z6132 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),(R Z7058 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,(R Z7695 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z988 u81 81),Z5526,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6330 u77 77) u118 118),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2834 u117 117),(R Z7211 u74 74),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5584,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1996,Z6400,Z1996,Z1996⟩,⟨Z2942,(R (R Z7255 u74 74) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R Z296 u69 69),Z4900,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1299,Z5785,Z1299,Z1299⟩,⟨(R (R Z2186 u74 74) u98 98),Z6652,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7415 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5134,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),(R Z6012 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2347 u77 77),(R (R Z6941 u77 77) u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3395,Z7543,Z3395,Z3395⟩⟩,⟨⟨Z748,Z5288,Z748,Z748⟩,⟨(R u96 Z1646 96),(R Z6184 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7102 u118 118),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3708,(R Z7750 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4696,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1166,Z5660,Z1166,Z1166⟩,⟨Z2027,(R Z6494 u98 98),Z2027,Z2027⟩,⟨Z2988,Z7309,Z2988,Z2988⟩⟩,⟨⟨Z333,Z4981,Z333,Z333⟩,⟨Z1338,Z5825,Z1338,Z1338⟩,⟨Z2230,Z6718,Z2230,Z2230⟩,⟨Z3182,(R Z7453 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z563,Z5172,Z563,Z563⟩,⟨(R u85 Z1507 85),Z6052,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2403 48),Z6983,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,(R Z7583 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5342,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z6242,Z1723,Z1723⟩,⟨(R u116 Z2671 116),Z7143,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3824,(R Z7790 u118 118),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z187,Z4774,Z187,Z187⟩,⟨(R u32 Z1206 32),Z5693,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),(R (R Z6550 u98 98) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,(R Z7343 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z366,Z5056,Z366,Z366⟩,⟨Z1383,Z5854,Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R Z6801 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3235,Z7493,Z3235,Z3235⟩⟩,⟨⟨(R Z617 u74 74),Z5225,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z6098,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2436 112),(R Z7011 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3555,Z7611,Z3555,Z3555⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5480,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1817,Z6292,Z1817,Z1817⟩,⟨Z2796,(R (R Z7178 u74 74) u98 98),Z2796,Z2796⟩,⟨Z3860,(R Z7847 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4825,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1245 96),Z5730,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2133,Z6594,Z2133,Z2133⟩,⟨Z3075,(R Z7389 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),Z5078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5883,Z1407,Z1407⟩,⟨Z2312,Z6887,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7523 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z689,Z5258,Z689,Z689⟩,⟨(R u96 Z1600 96),Z6142,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2478 112),(R Z7068 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3619,Z7703,Z3619,Z3619⟩⟩,⟨⟨(R Z1015 u52 52),Z5540,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1930,(R Z6342 u77 77),Z1930,Z1930⟩,⟨(R Z2839 u117 117),(R Z7219 u74 74),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4492,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u21 21),Z5603,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2013,Z6414,Z2013,Z2013⟩,⟨Z2959,(R Z7270 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u5 Z302 5),Z4910,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1305 u81 81),Z5797,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2203,(R Z6680 u118 118),Z2203,Z2203⟩,⟨(R Z3152 u117 117),(R Z7421 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z542,Z5143,Z542,Z542⟩,⟨(R u96 Z1456 96),Z6026,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),Z6950,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,Z7548,Z3418,Z3418⟩⟩,⟨⟨(R Z771 u77 77),Z5293,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1650 96),(R Z6200 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7118 u98 98),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3724,(R (R Z7760 u98 98) u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z175,Z4732,Z175,Z175⟩,⟨(R u85 Z1177 85),Z5674,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),Z6504,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u114 114),Z7313,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z345,Z5007,Z345,Z345⟩,⟨(R Z1354 u74 74),Z5829,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2236,(R Z6743 u118 118),Z2236,Z2236⟩,⟨Z3194,(R (R Z7463 u77 77) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z568,Z5185,Z568,Z568⟩,⟨(R u32 Z1521 32),Z6066,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),(R Z6992 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3498,(R (R Z7592 u98 98) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5363,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7148,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3829,(R Z7798 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z191,Z4780,Z191,Z191⟩,⟨(R u32 Z1216 32),Z5697,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6558 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3041,(R Z7354 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z377,Z5060,Z377,Z377⟩,⟨Z1394,Z5859,Z1394,Z1394⟩,⟨(R u112 Z2275 112),(R Z6808 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3258,Z7498,Z3258,Z3258⟩⟩,⟨⟨(R u5 Z626 5),Z5231,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1560 96),(R Z6110 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2461 48),(R Z7028 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3561,Z7617,Z3561,Z3561⟩⟩,⟨⟨Z967,Z5501,Z967,Z967⟩,⟨(R u116 Z1850 116),(R Z6308 u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7192 u74 74) u77 77) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3864⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨(R (R Z1275 u9 9) u17 17),Z5737,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2144,Z6604,Z2144,Z2144⟩,⟨(R u116 Z3086 116),(R Z7400 u77 77),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z472,Z5103,Z472,Z472⟩,⟨Z1411,Z5956,Z1411,Z1411⟩,⟨Z2326,(R Z6896 u118 118),Z2326,Z2326⟩,⟨Z3326,(R Z7528 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5262,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1604 96),Z6156,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2482 112),(R Z7080 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3644,(R Z7725 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z1023,Z5557,Z1023,Z1023⟩,⟨Z1954,(R Z6364 u98 98),Z1954,Z1954⟩,⟨(R Z2866 u52 52),(R Z7224 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29171 ok29171)
