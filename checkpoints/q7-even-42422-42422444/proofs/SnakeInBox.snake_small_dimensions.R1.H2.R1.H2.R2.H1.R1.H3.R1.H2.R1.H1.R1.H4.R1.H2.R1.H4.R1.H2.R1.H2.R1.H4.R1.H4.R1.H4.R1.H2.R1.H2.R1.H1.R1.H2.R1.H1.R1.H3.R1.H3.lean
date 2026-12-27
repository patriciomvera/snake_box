import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35065 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3506473) (lf 1138823) (lf 1138823)) (node (lf 15906349229) (lf 9372026945722454507560) (lf 15906349229) (lf 15906349229)) (node (lf 121509793849485) (lf 141301338390566) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915945) (lf 891820488291565636) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 4228309031) (lf 9371873829932193398836) (lf 4228309031) (lf 4228309031)) (node (lf 1531287650886656068) (lf 1125981279830884360) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 1153054011597586608) (lf 127556503011396) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 120407060603019) (lf 7822122127965194256400) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 9371927887421373104206) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844770185290) (lf 1107966881589805068) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 136905775456473) (lf 135254024339574) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100617059377319) (lf 8855419025868775440412) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 1157533965415399438) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 778329) (lf 891797398144729102) (lf 778329) (lf 778329)) (node (lf 1056895) (lf 1044950575425060932) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728896521) (lf 3547567) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11745419407) (lf 9371765739143089799212) (lf 11745419407) (lf 11745419407)) (node (lf 52232104534087) (lf 1157552660871446598) (lf 52232104534087) (lf 52232104534087)) (node (lf 1007723) (lf 1044946174157324362) (lf 1007723) (lf 1007723))) (node (node (lf 113810124955783) (lf 3178869) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639513) (lf 9150666024534118629430) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 891797397742075912) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 135253487173706) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86322065875085) (lf 8043564121643404345360) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 9150666044325327929434) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675210) (lf 891797398010511372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243630651) (lf 7453376408669798318116) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 57727112241189) (lf 7600977379558972555294) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 141303619944564) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 9002893891570336563214) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 1098993771087822918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3195211) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686313) (lf 9372026947921477763116) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 1157554862176436328) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13429788193594314408012) (lf 1126034057194324084) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889723) (lf 9371864833728054919240) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164807) (lf 7453367386077380771848) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511223) (lf 882795697253416996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122608365592731) (lf 9372080975723843518480) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 141297177395208) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 1044950571666964492) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084845) (lf 8707745999584586399782) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101716168319113) (lf 8855220874082240544808) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 2105554) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1126015365093998606) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 9076897073632771997770) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1207006484530167821) (lf 3318163) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4094074917) (lf 8043708253324154880046) (lf 4094074917) (lf 4094074917)) (node (lf 14027448465) (lf 693632417067548680) (lf 14027448465) (lf 14027448465)) (node (lf 8523751531) (lf 111061680865316) (lf 8523751531) (lf 8523751531))) (node (node (lf 1253401) (lf 927848738104918074) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 8855401037858544992332) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 1126015364691345416) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371723990) (lf 891820488694218820) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 160531650773029) (lf 9372026936926361485336) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924366530) (lf 882782501436162060) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523604055) (lf 1107966881724022798) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 1108000968195096614) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15772016779) (lf 8043681228427855724584) (lf 15772016779) (lf 15772016779)) (node (lf 1679437) (lf 141300801421386) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 15570468968) (lf 15503777959) (lf 15503777959)) (lf 3440927)))) (node (node (node (node (lf 9597689991) (lf 3195187) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 7600842279266732589100) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 1157560355305472038) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 1062957274131955780) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863667727) (lf 3195245) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465954168998) (lf 9372080995515052818484) (lf 104465954168998) (lf 104465954168998)) (node (lf 134704738771155) (lf 107761266884616) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986913395) (lf 137452107808836) (lf 7986913395) (lf 7986913395))) (node (node (lf 120409073868939) (lf 8855148803294062952464) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292335) (lf 9372081009808703979598) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139083) (lf 91268860657676) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 1126027460527210600) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127004935774343) (lf 9372080982320913285148) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 1157559254183215118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1056861) (lf 1107970180258906126) (lf 1056861) (lf 1056861)) (node (lf 2105599) (lf 1126015368717877316) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110510650499207) (lf 3260741) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450033) (lf 8855337969871575646252) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 1157562556476244038) (lf 5302181903) (lf 5302181903)) (node (lf 15906726091) (lf 1126010967450140746) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842263877932630150) (lf 3277175) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622839) (lf 8855337977568157040698) (lf 16711622839) (lf 16711622839)) (node (lf 8117540287063797563540) (lf 1107970179856252936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781667380) (lf 16376283252) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 121506572181645) (lf 9371846788543219826704) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564833) (lf 9372063002007264231514) (lf 1564833) (lf 1564833)) (node (lf 9224362949183415074970) (lf 1107970180124688396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114248139087094465260372026) (lf 8707773020082839044132) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 89464347826477860678565896) (lf 9371873817837565493278) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 17248321572) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 8707754993589701623822) (lf 1777825) (lf 1777825)) (node (lf 3293449) (lf 9224416980828165046342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624254603) (lf 3342667) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 7600869301964008489006) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 1157559260491448428) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091627) (lf 13154598980) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 9371900862525073948744) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068102) (lf 9224254817156718952456) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69826975031351) (lf 1062939682348564516) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999903581619609742) (lf 6641602569237720039448) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1728707) (lf 1157532865501102088) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1126015364959780876) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 8560181054193896308774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128105521160329) (lf 7527082322370501181480) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246156383649867) (lf 17248911468) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7047274535) (lf 9076861011850404134926) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1099005866521034856) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 9371873826633658515502) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 8559928836122088685576) (lf 16174948553) (lf 16174948553)) (node (lf 8523751471) (lf 107763280150566) (lf 8523751471) (lf 8523751471))) (node (node (lf 101715094446217) (lf 1144024269602144328) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 9150666036628746534988) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 666610819571761164) (lf 16711885015) (lf 16711885015)) (node (lf 1144050110474928310) (lf 1098986071553638468) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517413531813) (lf 9371702679952213475356) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854519879) (lf 115459526590476) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 8523603999) (lf 91268994875406) (lf 8523603999) (lf 8523603999)) (node (lf 8523833463) (lf 9076897053841562697766) (lf 8523833463) (lf 8523833463))) (node (node (lf 128655344107658) (lf 9371864816135868874792) (lf 128655344107658) (lf 128655344107658)) (node (lf 42336231399437) (lf 141302814687336) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 16778428538) (lf 62129454243913) (lf 62129454243913)) (lf 3227941)))) (node (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 7527082324569524437036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 141301338636356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110232232) (lf 909835986312708166) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 9371864823832450269238) (lf 1515577) (lf 1515577)) (node (lf 121510330785941) (lf 127552476479496) (lf 121510330785941) (lf 121510330785941)) (node (lf 974963) (lf 129755660517446) (lf 974963) (lf 974963))) (node (node (lf 981886983818403978) (lf 6641602564839673528336) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325167) (lf 9372026969911710318676) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 14094008332) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056315) (lf 1126034057596977268) (lf 2056315) (lf 2056315))) (node (node (lf 819750800968704134) (lf 6641602572536254922782) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259986953) (lf 2105492) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 9002749776382260445198) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 9224480030123436720196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703085) (lf 8043699245025388494892) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 1157559258209747018) (lf 122609439695047) (lf 122609439695047)) (node (lf 1925323) (lf 135254024290422) (lf 1925323) (lf 1925323))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 8043708259921224646714) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907527) (lf 8560027915313891016712) (lf 65427317907527) (lf 65427317907527)) (node (lf 138555110105300) (lf 137454523727976) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 8117414157133615890572) (lf 8855364976076177129488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548449) (lf 9372081028500401651824) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 7305793435686459179020) (lf 8389369947) (lf 8389369947)) (node (lf 139105067032763) (lf 9076843009546522525732) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104447402149) (lf 9372026940224896368670) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 13288874054) (lf 128107132035209) (lf 128107132035209)) (node (lf 876647) (lf 8707773007988211138574) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 1062964974337228874) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1269899) (lf 3424597) (lf 1269899) (lf 1269899)) (node (lf 7717969973) (lf 9371765740242601426990) (lf 7717969973) (lf 7717969973)) (node (lf 7583965261) (lf 1157560360539963508) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091565) (lf 15570518120) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107765) (lf 8855419050058031251528) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 9224263824355973709832) (lf 5973401685) (lf 5973401685)) (node (lf 113039213249465437307715638) (lf 882796796765044774) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 270353) (lf 9371846792941266337816) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 1157554855733985288) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 84672328613902) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245789) (lf 945866983562887206) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8560118009301034107016) (lf 8855256902879259574312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129206509478091) (lf 17248993398) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986798663) (lf 9224480000436622770190) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 1108019662845558900) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460757) (lf 9150666020136072118318) (lf 134702859460757) (lf 134702859460757)) (node (lf 120410953392339) (lf 882786899952435208) (lf 120410953392339) (lf 120410953392339)) (node (lf 13503521123394619293742) (lf 127554489745446) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 828750302635262088) (lf 963886881576763476) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 9933258764) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077753) (lf 1044943975536721990) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12081004709) (lf 7896107269240841109532) (lf 12081004709) (lf 12081004709)) (node (lf 118211393167559) (lf 1157559254048997388) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 14094024718) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889919) (lf 945864786552864836) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 90673421238059478307602444) (lf 9371873823335123632168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 141304022646906) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 108861987127366) (lf 66528037642281) (lf 66528037642281)) (lf 3162407)))) (node (node (node (node (lf 22541666230281) (lf 3440961) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243471) (lf 8043591158634331406380) (lf 4228243471) (lf 4228243471)) (node (lf 8707854107422429315212) (lf 1157560357318737988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1098987170662613062) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639449) (lf 9371873831031705026614) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 137448081276936) (lf 134704738771141) (lf 134704738771141)) (node (lf 64329148440629) (lf 14094516298) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1279072873855819788) (lf 8043555114444149587984) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 499745) (lf 9150666042126304673878) (lf 499745) (lf 499745)) (node (lf 138003407855819) (lf 137448349712396) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732068443) (lf 7453232293481722200100) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1035927981531652230) (lf 8043564129339985739806) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485861384) (lf 14094180500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105567) (lf 7305793436785970806798) (lf 2105567) (lf 2105567)) (node (lf 3416479) (lf 9076707920249398837318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756688309946753158) (lf 3424585) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702701) (lf 7896161321232462676012) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728646) (lf 141303083581548) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727060930637) (lf 1126027460124557416) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107355) (lf 8855401027962940342330) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415315) (lf 7305658325498614562824) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908508340) (lf 135256305746036) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10551960982613844549646) (lf 9298122862643030704144) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 141302814277665) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 8707754992490189996044) (lf 6241820701) (lf 6241820701)) (node (lf 1144052860663447738) (lf 9224480012531250675748) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 128105521160359) (lf 8855211866882985787432) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 17248632906) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925351) (lf 1044950571801182222) (lf 1925351) (lf 1925351)) (node (lf 3293455) (lf 9003056054142271029322) (lf 3293455) (lf 3293455)))) (node (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 942139) (lf 9371846805035894243374) (lf 942139) (lf 942139)) (node (lf 7583965201) (lf 945832896688652296) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399415980) (lf 16778477690) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 116558702772373) (lf 927848737165393964) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107381) (lf 9372081006510169096264) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 1044950571398529032) (lf 5973385289) (lf 5973385289)) (node (lf 136905775440087) (lf 1062940781860192294) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1319057) (lf 7896161310237346398232) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 141297177427980) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 115458654191630) (lf 6376087631) (lf 6376087631)) (node (lf 139104664527037) (lf 9224281855247157641254) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15772115117) (lf 8855274917277769089064) (lf 15772115117) (lf 15772115117)) (node (lf 8043708269824413548682) (lf 141300398768196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257863) (lf 13154549828) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 9224471044914414518380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918820095555379338) (lf 3309923) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098981675520925844) (lf 9371765743541136310324) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119861130453186) (lf 1044916486538067976) (lf 119861130453186) (lf 119861130453186)) (node (lf 111225898279994892218925104) (lf 137450094542886) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87421711769739) (lf 1144046259834699888) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228243487) (lf 9150548944137946316878) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 909808497985142796) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113643749955257345633878072) (lf 1126008768829538374) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1324087980348211239) (lf 7896161312436369653788) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118210990497927) (lf 17248141326) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587343) (lf 135249460641806) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099733975230) (lf 945866985576153156) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684992677) (lf 9298122875837170237480) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849541) (lf 1157559255659610148) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282196222757367775272) (lf 134150754566260) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3326247))))) (node (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 9372062974519473537064) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871693) (lf 1157552658723962918) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 909834886801080388) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 7986405415) (lf 8855419039062914973748) (lf 7986405415) (lf 7986405415)) (node (lf 1531287651155091524) (lf 10335879176) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1153054011597390000) (lf 129755526299716) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120409073885339) (lf 6198817656675055681552) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 9150666037728258162766) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 1125981280099319820) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 137453047595130) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 96218610196615) (lf 9150666010240467468316) (lf 96218610196615) (lf 96218610196615)) (node (lf 7896134315035445444742) (lf 1157536164438687758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1056863) (lf 909811796654243854) (lf 1056863) (lf 1056863)) (node (lf 1056893) (lf 1062964973934575684) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1188989886728962057) (lf 3178821) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819226767) (lf 7379535393577343860780) (lf 12819226767) (lf 12819226767)) (node (lf 5302214727) (lf 1157554859894734918) (lf 5302214727) (lf 5302214727)) (node (lf 876619) (lf 1062960572666839114) (lf 876619) (lf 876619))) (node (node (lf 113811198828687) (lf 3277173) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 9372026953419035902006) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206549) (lf 115459056795656) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250681428) (lf 137452510462026) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 121506572230805) (lf 8855220860888101011472) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564861) (lf 9298239996915272777818) (lf 1564861) (lf 1564861)) (node (lf 8191345281055680184474) (lf 909811796520026124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243499579) (lf 8560181053094384680996) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112241161) (lf 8043708244528061857822) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1319066) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 9224254820455253835790) (lf 1810593) (lf 1810593)) (node (lf 3383707) (lf 1108000970342580294) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 3244363) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 9298276000423524368428) (lf 11879686289) (lf 11879686289)) (node (lf 999912930287337614) (lf 1157559260223012968) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788193594314407980) (lf 1126035156705951862) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114908697043081) (lf 3441021) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001528610971) (lf 8855365006862502707272) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068487) (lf 945863683014688776) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440279095) (lf 891802896508174372) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 122608365592719) (lf 6715317487938654404632) (lf 122608365592719) (lf 122608365592719)) (node (lf 1614019) (lf 10805641224) (lf 1614019) (lf 1614019)) (node (lf 14832853197) (lf 1062964970176479244) (lf 14832853197) (lf 14832853197)) (node (lf 68727732019293) (lf 9224254833649393369126) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 128105521160357) (lf 9150368779262130241576) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 15570575464) (lf 50033081294923) (lf 50033081294923)) (node (lf 860263) (lf 9003056021156922195982) (lf 860263) (lf 860263)) (node (lf 3490065) (lf 9224471026222716846154) (lf 3490065) (lf 3490065)))) (node (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852171301) (lf 8855364992568851546158) (lf 7852171301) (lf 7852171301)) (node (lf 14027432137) (lf 6051171642093026263048) (lf 14027432137) (lf 14027432137)) (node (lf 7584178255) (lf 14094204964) (lf 7584178255) (lf 7584178255))) (node (node (lf 1261056277933719577) (lf 954873085252239432) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058205) (lf 8855419052257054507084) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 9003056017858387312648) (lf 8120901657) (lf 8120901657)) (node (lf 1144050661371723958) (lf 115461875515460) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 160532187643941) (lf 9372062965723380514840) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 1157532865769537548) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1125981280233537550) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513899808129212) (lf 1126015366704611366) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102266259734666) (lf 9371846801737359360040) (lf 102266259734666) (lf 102266259734666)) (node (lf 44535388921925) (lf 14094123041) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108013067185733798) (lf 15838904428) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3522847)))) (node (node (node (node (lf 11208302727) (lf 3277107) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 6715425585324827770924) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1157562554328760358) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835670185) (lf 1098986071150985284) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430656015) (lf 3244397) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1107989974287311014) (lf 8855337975369133785142) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307530389) (lf 108860778528776) (lf 119311307530389) (lf 119311307530389)) (node (lf 8255348851) (lf 111063962566726) (lf 8255348851) (lf 8255348851))) (node (node (lf 837756402579759242) (lf 7895963147455695224848) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819292319) (lf 9298122900026426048596) (lf 12819292319) (lf 12819292319)) (node (lf 121510733373595) (lf 107761535320076) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812229816) (lf 1108015261040951404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100617059360903) (lf 7527028273677414498334) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 1157560353694859278) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 1125984578768420878) (lf 729169) (lf 729169)) (node (lf 2105597) (lf 9224416979728653418564) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703087) (lf 9150485875051465343020) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 141301338685514) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941739) (lf 127557442895976) (lf 1941739) (lf 1941739))) (node (node (lf 7600842271574581174410) (lf 3408249) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416622761) (lf 9150485882748046737466) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406036) (lf 1125984578365767688) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 16510500982) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117288054694580748428) (lf 7600977371862391160848) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105535) (lf 9372081016405773746266) (lf 2105535) (lf 2105535)) (node (lf 9224371956382669815962) (lf 1125984578634203148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204713140459) (lf 9076707901557701165092) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 97318121824421) (lf 7896161313535881281566) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 11141390374) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 9076689875064563744782) (lf 2105553) (lf 2105553)) (node (lf 3326217) (lf 9224434995226674561094) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403045515) (lf 3457357) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 7600878309163263246382) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 1157560360003092588) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639757) (lf 13288816710) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252850312) (lf 3383707) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 8855401035659521736776) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101254) (lf 945864782526332936) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 113039213253971786519593046) (lf 1098968479367594020) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 270367) (lf 7895981166252251250712) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1157533965012746248) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 9003056020057410568204) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 8707755006783841157158) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6789194545579406164104) (lf 7379517376979811090472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188956235) (lf 16375881844) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 974951) (lf 9224434964440348983310) (lf 974951) (lf 974951)) (node (lf 3473689) (lf 1126027464285306984) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 7896161322331974303790) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 9002650693891923230728) (lf 14027399313) (lf 14027399313)) (node (lf 7583948847) (lf 108862791794726) (lf 7583948847) (lf 7583948847))) (node (node (lf 119307280490633) (lf 1144026468625399884) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091037) (lf 9298239989218691383372) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 78074720927756) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 1107993270808395844) (lf 2039929) (lf 2039929))) (node (node (lf 98967590600869) (lf 6641602571436743295004) (lf 98967590600869) (lf 98967590600869)) (node (lf 1468229558850879559) (lf 141301338177548) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 14967070935) (lf 107761669537806) (lf 14967070935) (lf 14967070935)) (node (lf 8523833439) (lf 9224471006431507546150) (lf 8523833439) (lf 8523833439))) (node (node (lf 128655344124042) (lf 7896134297435675148328) (lf 128655344124042) (lf 128655344124042)) (node (lf 59928551710733) (lf 141303083122796) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500755017) (lf 90170289455140) (lf 66527500755017) (lf 66527500755017)) (lf 3260709)))) (node (node (node (node (lf 13356032135) (lf 3211583) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7600869300864496861228) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1157552660737228868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129196200) (lf 115462009684038) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96216999387271) (lf 3309935) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655849) (lf 7896134305132256542774) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 129751499767816) (lf 134704470319301) (lf 134704470319301)) (node (lf 1007731) (lf 134153707094086) (lf 1007731) (lf 1007731))) (node (node (lf 981886983952621706) (lf 6862963493724590800912) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325151) (lf 9298276022413756923988) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 127552744914956) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979507) (lf 1126035157108605046) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1035927981531660455) (lf 7600833264370896437278) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 10335977601) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 9076536752677232869390) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 945866985710370886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 9150503889449974857772) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 1157560357721391178) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 137453047545978) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 9298086856935755857978) (lf 16711622825) (lf 16711622825)) (node (lf 1540295950055702615) (lf 8707601867903835865096) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 138555110105268) (lf 134156257230956) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1302559) (lf 9150512881256066826256) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9372081032898448162936) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 945863683283124236) (lf 6241869853) (lf 6241869853)) (node (lf 140204578791643) (lf 9224416962136467374116) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 97318121824393) (lf 9372062969021915398174) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 17248600134) (lf 128107668906121) (lf 128107668906121)) (node (lf 942183) (lf 9002920913168100835342) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 1098993771356258378) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624369291) (lf 3490133) (lf 13624369291) (lf 13624369291)) (node (lf 483381) (lf 7600959373956556062766) (lf 483381) (lf 483381)) (node (lf 5436448785) (lf 1157562559563251828) (lf 5436448785) (lf 5436448785)) (node (lf 132507057627309) (lf 15838953580) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136316053) (lf 918841537642201128) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 9298239987019668127816) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 945866981549621256) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672231) (lf 891803996019802150) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1319071) (lf 9371864807339775852568) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 1157559253780561928) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353181) (lf 882786900355088398) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 8560199068592405823526) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550791341) (lf 9150404808059149271080) (lf 12550791341) (lf 12550791341)) (node (lf 113813212455051) (lf 16778535034) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986798631) (lf 1261716) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 1126034061355073652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 9372026949020989390894) (lf 134702322458773) (lf 134702322458773)) (node (lf 981902380739748034) (lf 891794099207192584) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13503584173789402480686) (lf 129753513033766) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 972878685320454292) (lf 1135024766928781398) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 84672328597516) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943320) (lf 1062958374046236742) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1368103) (lf 9371846795140289593372) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1157560353560641548) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 127552879132686) (lf 14967038159) (lf 14967038159)) (node (lf 140204578693311) (lf 8707755023276515573828) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11879686309) (lf 7896161319033439420456) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082885) (lf 1157533966891794468) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 14094123156) (lf 62129453998121) (lf 62129453998121)) (lf 3211559)))) (node (node (node (node (lf 40133852274697) (lf 3473729) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 8855247897879028072492) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 1157562556342026308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893035) (lf 1107994369917370438) (lf 893035) (lf 893035))) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 738675010411200520) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 127556905664586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279072875734892573) (lf 8855211853688846254096) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 466993) (lf 9372026971011221946454) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 738675010679635980) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727731871803) (lf 8560036937906308562980) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1384489) (lf 8855220868584682405918) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 17248698516) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 7453367389375915655182) (lf 1826977) (lf 1826977)) (node (lf 3449251) (lf 9224281872839343685702) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803498022609030) (lf 3457353) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702697) (lf 9298122878036193493036) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 141303620452468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 1099008061383540844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724190736521) (lf 3277179) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415303) (lf 7453232278088559411208) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982617780) (lf 137455329034356) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10551960982613844549646) (lf 9298239956233342550032) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 141303082745889) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 9076689873965052117004) (lf 8389369933) (lf 8389369933)) (node (lf 1135045110511911098) (lf 7453367402570055188518) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 128104447402121) (lf 7379481348182792060968) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1720353) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 1062964970310696974) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 9224416983027188301898) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42333143965709) (lf 3359067) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378164162030911540) (lf 7600977388355065577518) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 14027448525) (lf 9002641686692668473352) (lf 14027448525) (lf 14027448525)) (node (lf 1080994218401956012) (lf 91270471270436) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 954862087519273109) (lf 963877534184423468) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 8043708269816829296716) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1062964969908043784) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 1098969578879221798) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 954875284611965122) (lf 10805673996) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604059) (lf 1044916486940721166) (lf 8523604059) (lf 8523604059)) (node (lf 139104127525053) (lf 1044950573411794982) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15772000395) (lf 9150422822457658785832) (lf 15772000395) (lf 15772000395)) (node (lf 8634004080183119200394) (lf 108861986971718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 13288767558) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 9224480056511715786868) (lf 3522845) (lf 3522845)))) (node (node (node (lf 918828891648401546) (lf 3342691) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424645268) (lf 9371846808334429126708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1062930885047582728) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 108864805060676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102815008792731) (lf 1144050657881211000) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 9298122896727891165262) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 115458654175244) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 1126010967852793930) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1324114368627277863) (lf 9371900838335818137628) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 127008023109831) (lf 141297580097550) (lf 127008023109831) (lf 127008023109831)) (node (lf 14966972575) (lf 137448483930126) (lf 14966972575) (lf 14966972575)) (node (lf 1153061709118423230) (lf 8707773037675025088580) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11611185293) (lf 8855419032465845207080) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 1157532867514368038) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 135250266194038) (lf 136905372803303) (lf 136905372803303)) (lf 3408169))))) (node (node (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 9372080988917983051816) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1157554857747251238) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 115461875466308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 9372026952319524274228) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230532) (lf 90169080578056) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153054011328954544) (lf 134153572876356) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120407194820747) (lf 7379409277394614468624) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325087) (lf 9372026966613175435342) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 10335911948) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775325369) (lf 1099005862762938472) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 127005338443943) (lf 9372026939125384740892) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 1157552657113350158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 761945) (lf 115459056844814) (lf 761945) (lf 761945)) (node (lf 1056889) (lf 1098993770953605188) (lf 1056889) (lf 1056889)))) (node (node (node (lf 84122371432583) (lf 3195205) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105872015) (lf 7896107278036934131756) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 1157559257941311558) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 1098989369685868618) (lf 8255266891) (lf 8255266891))) (node (node (lf 6420178585566483398790) (lf 3211639) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639145) (lf 9372062982216054931510) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 1044919785072951304) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250681396) (lf 15570976872) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 103914386186381) (lf 9371765723749927010320) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 9372026973210245202010) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 115459056828428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114248139091603013227069530) (lf 9224263839749136498724) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 57727112224777) (lf 8855364983772758523934) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 2105498) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 945864782928986126) (lf 1777873) (lf 1777873)) (node (lf 3178761) (lf 1126015368852095046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403029131) (lf 3260747) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 9372062976718496792620) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 1157560359734657128) (lf 1712209) (lf 1712209)) (node (lf 13429734148749316948012) (lf 11007115300) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 6493974569610265067656) (lf 3473789) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845856923) (lf 9150512912042392404040) (lf 16845856923) (lf 16845856923)) (node (lf 999917878962176198) (lf 8560172030501967134728) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528440148023) (lf 115459728031780) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 999903581619609754) (lf 7895918115857467949080) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630403) (lf 17248092168) (lf 1630403) (lf 1630403)) (node (lf 16980353243) (lf 1098993767195508748) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 7453376409769309945894) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 128104447385737) (lf 9297942731852075089960) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328519692063703115) (lf 17248878696) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7986815079) (lf 9224416950041839468558) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 9224480033421971603530) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950966136868) (lf 9150512897748741242926) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 7231763262812585050120) (lf 16174948557) (lf 16174948557)) (node (lf 8523751527) (lf 135250937036836) (lf 8523751527) (lf 8523751527))) (node (node (lf 10330573028833030774792) (lf 963880284506996808) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 9150566957436944203852) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 9076861008551869251592) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371592886) (lf 1044942876025094212) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 160532187676709) (lf 9372080980121890029592) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 1157533965281181708) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 10335928334) (lf 8523604047) (lf 8523604047)) (node (lf 9445872510601273245884) (lf 8707908129171172032550) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128655344124076) (lf 7896125290236420390952) (lf 128655344124076) (lf 128655344124076)) (node (lf 51132458688581) (lf 14094123137) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 16375775348) (lf 1908841) (lf 1908841)) (lf 3178789)))) (node (node (node (node (lf 13355786375) (lf 3326259) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 6862999537914772619308) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1157533969039278148) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465800) (lf 1107993270405742660) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1216014783430770703) (lf 3211631) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135252682408119) (lf 9150485880549023481910) (lf 135252682408119) (lf 135252682408119)) (node (lf 121510330785989) (lf 111059801817096) (lf 121510330785989) (lf 121510330785989)) (node (lf 958579) (lf 14094483526) (lf 958579) (lf 958579))) (node (node (lf 981871590655615114) (lf 8855193839290336739344) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325175) (lf 9371909876321398472788) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139035) (lf 108861046964236) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 1126029659550466156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 127005875364007) (lf 7895963155152276619294) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1157562552718147598) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 7453223274187839537166) (lf 1056857) (lf 1056857)) (node (lf 2105593) (lf 9224434994127162933316) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 9371846803936382615596) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 1157552661139882058) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 129756466151532) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842271574581174406) (lf 3424633) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622745) (lf 8043699252721969889338) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 7231862342004387381256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641074869) (lf 16778936442) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939732) (lf 9371864802941729341456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548473) (lf 9298276037806919712880) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 7305658327697637818380) (lf 1810525) (lf 1810525)) (node (lf 140204713140443) (lf 9224281854147646013476) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 101716168335525) (lf 9298122870339612098590) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 17248337958) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 9224263827654508593166) (lf 1712289) (lf 1712289)) (node (lf 3178765) (lf 9224471024023693590598) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1171595) (lf 3375445) (lf 1171595) (lf 1171595)) (node (lf 3959873589) (lf 7896026214343152943150) (lf 3959873589) (lf 3959873589)) (node (lf 5436465169) (lf 1126029660020228204) (lf 5436465169) (lf 5436465169)) (node (lf 130307900154029) (lf 13557252170) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 9150548940839411433544) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568553951430) (lf 8560181037701221892104) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113039213253971786519593014) (lf 1107975678622351396) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 270365) (lf 7600842268271616311320) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 1157536164036034568) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 9076861010750892507148) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792886373586534460) (lf 9076689888258703278118) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8560118009301034123428) (lf 7527091329569755938856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486246157188972619) (lf 17248977012) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 843847) (lf 9076897040647423164430) (lf 843847) (lf 843847)) (node (lf 3490073) (lf 1108015264799047788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 9150548926545760272430) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948497) (lf 9933225992) (lf 16174948497) (lf 16174948497)) (node (lf 8523472943) (lf 111061815083046) (lf 8523472943) (lf 8523472943))) (node (node (lf 119309428007061) (lf 954876383787122766) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 9372026965513663807564) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 693632417335984140) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393833) (lf 1126007669317910596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11544101029) (lf 7600842270470639566876) (lf 11544101029) (lf 11544101029)) (node (lf 1468229559387750471) (lf 1157552656979132428) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 14967070927) (lf 108861181181966) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634616894) (lf 9224480013630762303526) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1417261) (lf 8855364989270316662824) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 141303619993716) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500754985) (lf 91269801082918) (lf 66527500754985) (lf 66527500754985)) (lf 3309861)))) (node (node (node (node (lf 891803995215036551) (lf 3350935) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3288719399) (lf 7822230229749414133804) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 1157554859760517188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579047833768) (lf 1044943975134068806) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655833) (lf 8855364996966898057270) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 134149546344456) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 135253218738246) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 7379472327789397770256) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 9372062998708729348180) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245001371) (lf 129751768203276) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979483) (lf 7231871364596804927524) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1035923583082487942) (lf 8043555122140730982430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485877828) (lf 141298251235364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827033) (lf 9224110705267177717774) (lf 1827033) (lf 1827033)) (node (lf 3318163) (lf 8560199086184591867974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 9371864818334892130348) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 1157562556744679498) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727060930667) (lf 1062977065341255784) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 9371873833230728282170) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822150) (lf 9224110701968642834440) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1135043461982617780) (lf 135255768875116) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1288081172622204942) (lf 9371873810140984098832) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 1515697) (lf 141300398063649) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 945864782794768396) (lf 6241820749) (lf 6241820749)) (node (lf 140204578660539) (lf 9224434976534976888868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104984289447) (lf 9372080983420424912926) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 13557309514) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 942187) (lf 9076707889463073259534) (lf 942187) (lf 942187)) (node (lf 3211535) (lf 1108000970611015754) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1663115) (lf 3359063) (lf 1663115) (lf 1663115)) (node (lf 942133) (lf 8855337970971087274030) (lf 942133) (lf 942133)) (node (lf 7583965257) (lf 1157562559697469558) (lf 7583965257) (lf 7583965257)) (node (lf 139104127393965) (lf 16375824500) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 878300894926897196) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 9372026963314640552008) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 8560199052099731406856) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672215) (lf 115459862249510) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319069) (lf 7896134288639582126104) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 1157562552315494408) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826911) (lf 891794099609845774) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 8707773021182350671910) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745468555) (lf 9371765736944066543656) (lf 11745468555) (lf 11745468555)) (node (lf 120410282221707) (lf 17249026170) (lf 120410282221707) (lf 120410282221707)) (node (lf 6912794663) (lf 11007066148) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 1126035160866701430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552966797) (lf 3228003) (lf 112711552966797) (lf 112711552966797)) (node (lf 846777897163456660) (lf 9372062977818008420398) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117661972979906) (lf 909808497716707336) (lf 117661972979906) (lf 117661972979906)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454280) (lf 1117024662070427760) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 7896161339924160348238) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 882786900220870668) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 1098987171065266246) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 7600977378459460927516) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 141297177444366) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587351) (lf 129751902421006) (lf 17114587351) (lf 17114587351)) (node (lf 140204310257855) (lf 9076689904751377694788) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879686285) (lf 8855401018067335692328) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323595) (lf 1157536165915082788) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 127553684799592) (lf 66527500509225) (lf 66527500509225)) (lf 3227943)))) (node (node (node (node (lf 40134926016521) (lf 3506497) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702671) (lf 9150395803058917769260) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 1157536168196784198) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 1126008768426885190) (lf 8255283307) (lf 8255283307))) (node (node (lf 113810124955787) (lf 3506545) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825541145) (lf 9371909859828724056118) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 747682209665957896) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867061) (lf 129755928952906) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958028) (lf 9150359758868735950864) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056825) (lf 9372062999808240975958) (lf 1056825) (lf 1056825)) (node (lf 138003407855771) (lf 747682209934393356) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243696219) (lf 7305793448880598712356) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 26940786663461) (lf 9150485867354883948574) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 141302814638184) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 945863683417341966) (lf 1810649) (lf 1810649)) (node (lf 3482023) (lf 1044950575559278662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294115631238) (lf 3539273) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702673) (lf 8855419034664868462636) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 141303754670198) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722466349) (lf 1126029659147812972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015053) (lf 3375485) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001394393243) (lf 9150666026733141884986) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631495) (lf 8707610875103090622472) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 137455463252086) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031887) (lf 9372026932528314974224) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 141303619682337) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 9224263826554996965388) (lf 6241755165) (lf 6241755165)) (node (lf 1144052309766652090) (lf 945863685027954726) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 97318121808009) (lf 7600842277067709333544) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 1720481) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925315) (lf 1098993767329726478) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 9076861044835752968266) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42334217707533) (lf 3391835) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 8043699246124900122670) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 666610819303325704) (lf 14027448521) (lf 14027448521)) (node (lf 1135037413930401964) (lf 107763145932836) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 116560313385109) (lf 927848737702264884) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107357) (lf 8855365009061525962828) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1098993766927073288) (lf 5973385241) (lf 5973385241)) (node (lf 140204310323415) (lf 1107976778133979174) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078370853) (lf 9298122867041077215256) (lf 29140078370853) (lf 29140078370853)) (node (lf 112163609419970) (lf 141297580081164) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087583) (lf 1062930885450235918) (lf 6376087583) (lf 6376087583)) (node (lf 9445872513900345131228) (lf 1062964971921309734) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550791307) (lf 7600959370658021179432) (lf 12550791307) (lf 12550791307)) (node (lf 8634058123378647646346) (lf 141300532985926) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781959) (lf 13557203018) (lf 16577781959) (lf 16577781959)) (lf 3359007))) (node (node (node (lf 918828892453707914) (lf 3178857) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 1531274456747122756) (lf 1098959682066612232) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 132507057856689) (lf 111063828348996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407194837147) (lf 1144052856904466556) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 9371909873022863589454) (lf 8523341855) (lf 8523341855)) (node (lf 1558297154291458122) (lf 1044916486806503436) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 136905775554777) (lf 127557442945128) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1324114369164148775) (lf 8855401011470265925660) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 118211393151111) (lf 1157515273717448718) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587295) (lf 738675010813853710) (lf 17114587295) (lf 17114587295)) (node (lf 1153061708849987774) (lf 9076707919149887209540) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15906218149) (lf 9150566937645734903848) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 1157533967026012198) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 137449289449594) (lf 132506789404841) (lf 132506789404841)) (lf 3424553))))) (node (node (node (node (node (lf 13020250246) (lf 3457325) (lf 13020250246) (lf 13020250246)) (node (lf 130304007577765) (lf 6641611587432091074604) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1157559255793827878) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803241) (lf 1044942875622441028) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863553039) (lf 3178861) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322663) (lf 9372062981116543303732) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 91268592222216) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818463007429755056) (lf 135253084520516) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073901723) (lf 8043492064049366286352) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 9372062995410194464846) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 90169349013516) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238745) (lf 1108013062017695848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100616656707719) (lf 9372062967922403770396) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 1157554856136638478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 761937) (lf 1044919785475604494) (lf 761937) (lf 761937)) (node (lf 1056881) (lf 1108000970208362564) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92918464454791) (lf 3227973) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780697969049742) (lf 8043681230626878980140) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214671) (lf 1157560357452955718) (lf 5302214671) (lf 5302214671)) (node (lf 16846266603) (lf 1107996568940625994) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639129) (lf 9372080996614564446262) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 1098962980601495560) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724918087124272185396) (lf 15839412332) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 103914386137229) (lf 9150485859658302554128) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564849) (lf 9298276025712291807322) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029609626) (lf 1044919785341386764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114248065300118170422165562) (lf 8560199067492894195748) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 89464347826477860678582280) (lf 9150512888952648220702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 11007172644) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105561) (lf 8560181040999756775438) (lf 2105561) (lf 2105561)) (node (lf 3211529) (lf 9076843028238220197958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155211) (lf 3293515) (lf 1155211) (lf 1155211)) (node (lf 11879653521) (lf 9372080991117006307372) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157562558757945448) (lf 5436465229) (lf 5436465229)) (node (lf 13429788191944845393964) (lf 11141333030) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004373065261210) (lf 9371873840927309676616) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101266) (lf 9002893888271801679880) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 65428660084791) (lf 1044925283839049764) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8191210140627843104910) (lf 9371702677753190219800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 141297580048392) (lf 1663171) (lf 1663171)) (node (lf 14832853149) (lf 1108000966450266124) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 945864784539598886) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128104984289417) (lf 9371729708147047514152) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486237360290627659) (lf 15839010924) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7047274567) (lf 9003074035555431710734) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 1062977069502005352) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973625493) (lf 9298086850338686091310) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 7453124191697502322696) (lf 14027432081) (lf 14027432081)) (node (lf 8523751503) (lf 137449960325156) (lf 8523751503) (lf 8523751503))) (node (node (lf 10330573028833030774792) (lf 1135017070347386952) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 9298140910026889052236) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 9224470989938833129480) (lf 14564384969) (lf 14564384969)) (node (lf 1117028512710705334) (lf 1062957274534608964) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1315079681447624741) (lf 7527028272577902870556) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 56630687899719) (lf 1157536164304470028) (lf 56630687899719) (lf 56630687899719)) (node (lf 6375989279) (lf 90169483231246) (lf 6375989279) (lf 6375989279)) (node (lf 2089087) (lf 9076843010646034153510) (lf 2089087) (lf 2089087))) (node (node (lf 128654538801290) (lf 9298077839840896450600) (lf 128654538801290) (lf 128654538801290)) (node (lf 59928551710789) (lf 17248698522) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642343) (lf 16509993078) (lf 66528037642343) (lf 66528037642343)) (lf 3195173)))) (node (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7379508371979579588652) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 1157536168062566468) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621465768) (lf 1126007668915257412) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 113809185431691) (lf 3244399) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974287311014) (lf 9371846809433940754486) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 14093975560) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255365235) (lf 127556637229126) (lf 8255365235) (lf 8255365235))) (node (node (lf 981886983952629915) (lf 9371702673355143708688) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 9371927890719907987540) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 111060070252556) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854496202495295672) (lf 1108019659087462516) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005338427527) (lf 6420241643651337650206) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 1319060) (lf 40136939708425) (lf 40136939708425)) (node (lf 663585) (lf 8707601871202370748430) (lf 663585) (lf 663585)) (node (lf 2105585) (lf 9224471022924181962820) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261111943) (lf 3162439) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288702993) (lf 7600977387255553949740) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1157554860163170378) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056427) (lf 134154512662644) (lf 2056427) (lf 2056427))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622837) (lf 9298077849736501100602) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 7453223270889304653832) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 135255500439656) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615939724) (lf 8043708236831480463376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 9372063014101892137072) (lf 1548465) (lf 1548465)) (node (lf 6241869901) (lf 8560036924712169029644) (lf 6241869901) (lf 6241869901)) (node (lf 139105067163867) (lf 1126015366570393636) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 92919941079177) (lf 9150666011339979096094) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 13154656324) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445732885817342951584) (lf 8560199055398266290190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195149) (lf 1044950575827714122) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 450613) (lf 9150404811357684154414) (lf 450613) (lf 450613)) (node (lf 5436448841) (lf 1157562559026380908) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091597) (lf 1720474) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 9298122893429356281928) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 8707754990291166740488) (lf 1777753) (lf 1777753)) (node (lf 113038991888536552793096246) (lf 1125990077131866148) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 270361) (lf 9371765728147973521432) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 1157552656710696968) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 9933275150) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 9224263840848648126502) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8560118009301034123400) (lf 7600878305864728363048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 16510099574) (lf 120410416455883) (lf 120410416455883)) (node (lf 843815) (lf 9224470993237368012814) (lf 843815) (lf 843815)) (node (lf 3522841) (lf 1126029663308562540) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702859460773) (lf 9371909855430677545006) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855378520966094717072) (lf 84672328564744) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503584177088205996110) (lf 14094221350) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 119309428007049) (lf 1135020368882270286) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341815) (lf 9298276018015710412876) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 7305550241306580729868) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077785) (lf 115462009733190) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12080971941) (lf 9371765730346996776988) (lf 12080971941) (lf 12080971941)) (node (lf 1468229559387799623) (lf 1157554856002420748) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 17114587355) (lf 111060204470286) (lf 17114587355) (lf 17114587355)) (node (lf 140204578889951) (lf 7453376426261984362564) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 59926403915789) (lf 9150512894450206359592) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 141303754211446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 107762475499588) (lf 66528037642313) (lf 66528037642313)) (lf 3326245)))) (node (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 7896017206044386557996) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898132620) (lf 1157559257807093828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621220008) (lf 1062958373643583558) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 9150512902146787754038) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 135249057988616) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 137452242026566) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1279055281669775372) (lf 7895981161854204739600) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 516157) (lf 8855419057754612645974) (lf 516157) (lf 516157)) (node (lf 138003676356763) (lf 134149814779916) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827377979451) (lf 7305658340891777351716) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1035927981128999046) (lf 7600842271570151194654) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 141300398719044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827025) (lf 945847190742679566) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 8707773038774536716358) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 8043708252224643252268) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 141302815146088) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722712109) (lf 1099005862360285288) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 8855392020763685584954) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 7231871349203642138632) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885252788) (lf 137454792163436) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1288081174635479071) (lf 9371900831738748370960) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1515681) (lf 141300800765985) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 8560181039900245147660) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663447770) (lf 9224471005331995918372) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 101716168335497) (lf 6641602578033813061672) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 13557047370) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 194621209395302) (lf 9224281842053018107918) (lf 194621209395302) (lf 194621209395302)) (node (lf 3244303) (lf 1126015369120530506) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 942135) (lf 9150485876150976970798) (lf 942135) (lf 942135)) (node (lf 5436416017) (lf 666609719791681544) (lf 5436416017) (lf 5436416017)) (node (lf 1135039063399416012) (lf 16510042230) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 98966516727957) (lf 900827139401121836) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107741) (lf 9372062992111659581512) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 8707773004689676255240) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672183) (lf 1044926383350677542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319065) (lf 9371873814539030609944) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 1157503178955145228) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087639) (lf 909808498119360526) (lf 6376087639) (lf 6376087639)) (node (lf 139105067049149) (lf 9076707902657212792870) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550774923) (lf 7379535391378320605224) (lf 12550774923) (lf 12550774923)) (node (lf 8634058124478226456770) (lf 141298385502246) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577798375) (lf 11141283878) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 9224480049914646020200) (lf 3473693) (lf 3473693)))) (node (node (node (lf 774704907479523466) (lf 3260771) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1098981675520925860) (lf 9372080992216517935150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119860996235458) (lf 115458654142472) (lf 119860996235458) (lf 119860996235458)) (node (lf 7584194665) (lf 135251071254566) (lf 7584194665) (lf 7584194665))) (node (node (lf 7969822190145161560200) (lf 1135039060579942512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 8043744299713359953998) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 891794099475628044) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 1107994370320023622) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 56628540153895) (lf 9371864809538799108124) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 10805690382) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038111) (lf 134149948997646) (lf 14967038111) (lf 14967038111)) (node (lf 1153061709118619870) (lf 9224263857341322543172) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 15906250925) (lf 9150548923247225389096) (lf 15906250925) (lf 15906250925)) (node (lf 114912724082829) (lf 1157552658589745188) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960348811304) (lf 129752708055148) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309863)))) (node (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 9371756731943835041836) (lf 12819226791) (lf 12819226791)) (node (lf 44535523139655) (lf 141301338652742) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 115462278119498) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911367) (lf 3539313) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639529) (lf 8855419040162426601526) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 882790198487318536) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 134153975529546) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958028) (lf 7600842263873569800208) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056817) (lf 9372081014206750490710) (lf 1056817) (lf 1056817)) (node (lf 138003407790235) (lf 882790198755753996) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243696187) (lf 8560172045895129923620) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 22542605918217) (lf 9371846796239801221150) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 141303083073644) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810641) (lf 8560172033800502018062) (lf 1810641) (lf 1810641)) (node (lf 3514795) (lf 1062964974068793414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502150) (lf 3162443) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16174686383) (lf 9150666019036560490540) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 141304023105658) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68726792233005) (lf 1108019658684809332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325083) (lf 9372062984415078187066) (lf 12819325083) (lf 12819325083)) (node (lf 135804653068499) (lf 7305793433487435923464) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827109511255) (lf 747687708432056356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218076303) (lf 9372062961325334003728) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 1157503178686709768) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 945866981818056716) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8560172046994641551398) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289445) (lf 8043564134837543878696) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 1720449) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15705358530) (lf 1108000966584483854) (lf 15705358530) (lf 15705358530)) (node (lf 3440913) (lf 9224434997425697816650) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1207006484530069517) (lf 3539291) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825639461) (lf 9371864819434403758126) (lf 3825639461) (lf 3825639461)) (node (lf 16174948559) (lf 78074452492296) (lf 16174948559) (lf 16174948559)) (node (lf 1135039063399170220) (lf 108862657576996) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 116560313417877) (lf 1144021519950659638) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091067) (lf 9371900864724097204300) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1108000966181830664) (lf 8120901705) (lf 8120901705)) (node (lf 140204310192311) (lf 1125991176643493926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1315079681447624741) (lf 8855419023669752184856) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561655931074) (lf 882794047046451212) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376054863) (lf 1098959682469265422) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345131196) (lf 1098993768940339238) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15772115119) (lf 7896107275837910876200) (lf 15772115119) (lf 15772115119)) (node (lf 8634058124478159274122) (lf 111061010227274) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 1720468) (lf 16577781927) (lf 16577781927)) (lf 3408159))) (node (node (node (lf 918828892453732493) (lf 3211625) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655847) (lf 9298086853637220974644) (lf 3825655847) (lf 3825655847)) (node (lf 1531287651155116117) (lf 1107966881321369608) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1153054011597586640) (lf 14094467140) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 102814874558603) (lf 7895891089861657165840) (lf 102814874558603) (lf 102814874558603)) (node (lf 96114251522628260181950494) (lf 9298140911126400680014) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558312547588472923) (lf 1062930885316018188) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 136905775554745) (lf 129756466200684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1324114369164197927) (lf 9298122869240100470812) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127008023044231) (lf 1157516373229092878) (lf 127008023044231) (lf 127008023044231)) (node (lf 778333) (lf 882790198889971726) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 9224281871739832057924) (lf 2105473) (lf 2105473))) (node (node (lf 12684992653) (lf 9298239969427482083368) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629963) (lf 1157536166049300518) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835915977) (lf 115459727982628) (lf 136904835915977) (lf 136904835915977)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p35065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c55182350f1a2a9414f878b0c56195c32c91070c661dfc2d5833f067a22b4458879b0f3a225c3ff86790352116400b8925221301cc06650f38d36136c29b86f908fe426c45549db842a1e3c3c5862b0cae0f8432c81ed220e1e243c68aa5154e2a6c4ed8b9d092e12546218c130d3a2e5e884835693b71e2454d878d154a0f843c58aa70f1e183c2eb86170b820e2c1ac89db04ba1a7435990dd18a6188487949dba2222e5c80c90dd182e306c31089db10e21e443f28164a2230d3c884c82d2086059210ac78f0f1618ac32c878d06720ccc10a86b3203243ae0b48274905741540be47ef8fda1e5e430882a842b1e24884878f0f1618ac32c8339042a44420afcbf71826057c3f7879706ad08563c4878d154a2a3c26f878f154611543c591070c662a9c3bf833d06561a7414d8c430df218342ed88ad180e1e6c44b8679042a08dc5288925044e024c87551098c561e2446f91090c07180c2df51098f12237c315878f0f16196432b9109220e1e345528aa70672310c34e9111a11a29e2884c78d0f1616ac2d386b10b7e0d643019108a20f18ac3c4878d154a1e3c55188df0f1616ac2d385e50be217bc4ea8a8f2222196432b86b1220e0d641da51118f121e3c551878d154a17bc54785f113aa179431588df0b56169c19e83392222073c1de91138bc216fa888c7890f1a2a943c5878f154617c44ea83390c56196484685ef151e00bc3c4878d154a1e2c5538a790d3a43aa887c8af118544363c58789154e1e345528a9b0d361e3c55185ef151e17c44ea802f21d5442e3d087cea2130ed4883c78d0f160cf419c85bf0d661784882c1690399440e1ac86b0a20309d435950ff805e001a87ec78d0f1643ee13986b2a1f3129435850f78a7e047a87ac6f9023e418c45550f398a2305c629868f0b960d4c878c5b7104643be45a8870a1db169c19f833901e543ae3c488df21ce2fb2874c04d000d439e0288006a1cb108c61450e38f1e1e345728639164143860258112a1bf0114003500f87d2403a3d2c8b50f4943763c587890e6e14745d2504b8ff2412c1b650db8096001a86cc78f0f1618ac32b50d78f1215e42d741018a8e040409750d58c0e1c3a869c5330aae4292868c24102d2072a867c78509aa155c2c842f589aa1e1414b82f50d8a433619086f7214e2062865c345071142fe23190bea14b429408f50c98b321102863c32b0b32051a862c0ff000d42c60aa90b0a1870d2426250b18a8e42c2860c80f04c942fe1ac83b6a16315b42d74b63868611742b690bb216216bc1e784ed06c12d7e5af8b63068142f61ac854908251a1e3c78686a17715042a18360a1730f3c21d4817902e0c8285bc6770b8619c2858c45d216216ba85ac34306bd42ce0b481d0a0e341c437150b1873a10ea857c34506ea001a856d0710dc142ae0228076a1531e8443750a78f3622b2852c5910fa6230443250a3a106045a850c1550aa201d4097509f8b22427623e886521372304427486b8f3e21ac2c848c99196232284cc1cf00260ef284bc4f30e19419e313865c900f419c40350958c4e196a849c15720e6169c1a05091823e09943ea88af1021423e31785bea11b05a4845c2e104ed42262ed85bea10f0b84120834081e3055c07850858c4e16fa841c7d906421e7c40e50818a9e1d9283fc013000d41f6133907b835a05ba83bc0d720ee037a830c34320c141e6158907789e241ca83ac15709ea03d2839c15701e91ed63da88b7108141c62dd85df0bba41be00a8006a07716dc81d817aa0db3f7c420506585ae4192835c08d0f6f1fd445387b6a0d30d1c31883de87030d141c0506791361f5a832c7830a7e0c8408f881720c723043e9481b8642226444d881aa0c3125423b505f9182225245cc8a7117141761a1839f0701416e02381fb00ed221e45a888694e709cc0b84a5f8f1e1e2c3c48a7714e618e452f49db8d1616da4ecc5ab067e0cf403980c893af1e3c3c689db13ae17bc4ec5059a0920daa41ac8611069415e0bd816320ab409c3f84b198f1e1e3458c47978f2e20b2829c3cd20a340141b5504f8f2e1fe2826c7f906de412e3cb8836a08f10948235049906a21843fb4aa18f1e1e342f985f515412c662f985f51631411e30f9011a02216da421c8a71085411630d85b6a0871e5c3f750398f1e1e2c81c503f8f1e1e2c81f50418cda19a454a503f83fa196281ec5b720771fcc45b8872a0730fec32b50378342058a81ac21702fd40ce1418bd0a0630e341b5502f8f1a1e2419c832b05121b8a816c3eb203d40ae3c7878d0b56169c2ec83b70c2d20267ef8808a053124c3585027916a1f92812c78d0f160ce419986b3203209d2811c8b50f59408624a80dea03f187c80ec7950795406e7f08842a0331e343c584970d61202e448880aa02f02ec0048043015140563648a74a0271b14583501190f2211c1e6500f879640367ff8352908f21844234795908e16dc3ca8878a017010c804c011000d401e1b790059fd22102801c3e720030f2c1ab8fff907e3ff645a88229ff71e343c484c10dc13fe62de8ff780863fd600480069fe7010c0034ff187ce0d5a7f7c6890b6d3fb62db836f1fd721cc7f4c8b710613f9e43a85b694931e343c58a4914ca1a745334fe5984a108c6184fe3898a1b827f0c8a710e93f7e45b87f29fbb0cf419c81810399) (ReplayFast.packedGroup 6 0x1fc631c834d182905e67f980ca823b1e243c78aa30f162a9c08e8a910c7208545e4411d823a005c10a878911be16ac2d385a1067e0cf419c8333065605e44ea87f106b242fc208841b0092001c00880cb2126249400c894e8fe31e243c78aa302f2275408e80170f162a9c2d383390fe218ec5109109124a006489347f18f161e24553878d154a2a6c34d821506a2312235dc273173d05e635d8215153a31242d585a106a20d640bc841a86a31e343c586b082f3085435d819b07c2047400b838b0b56169c2d0847b06b242fc60a841106a2012441188250f221e4c3f887a702f21e2446f800682f304741c582150f120044009837500422e1c6028a99010e05e254ec11d002e08543c4878d154a1e2c55388df0b56169c2d0833f067a0ce434a869b0d3a2a6c53c8359217e12b406a84110836012400380110026032c86880768d77047400b82150f121e34552878f15461e2c55388df0b56169c2d083390c7644a45109109124a1aec208841b077e0edc024805700ea17944b78a9d21ea1a7453c907f21a12a763c4878d154a237c26a8a9d06f2001a87ac78b0f122a9c16b853f02a21e34552877f21e944363c58789154e0b5c29f81510f1a2a943bf869b09b643d235dc7890f162a9c894878d154a1dfc1a5835915361a6c26d85370d76179437c88ab0f32213c24246bb8f161e24553835915361e34552869b0f1e2a8c08e80170c76288419e833903a205a435d86771885047610a87890f1a2a943c78aa30f162a9c2d585a7067a0ce408e85e50be227548868b51077e074431d863914422a440b4835914f21aec34e8b52a21b1e243c78aa30f1a2a9408e85f113aa445488e8037005e00d44a78925029e138c22c910d152244b43c4878f15461e2c5538639042a237c2d0833f06662dbc02d896f225f439c097510d8f121e3c551878d154a04742f889d5006a249401b894f005e447488a821511be16ac2d0833f066644bc20d841706b244c48868a2100b225bc89ac12f2267014c003510d8f121e3c551878d154a17c44ea82150f160cf41998211221a05a435d51318f161e24553878d154a2a6c34d82150f1e2a8c19e833316de2dc431d86bb144205a4108512f8f121e3c55184590f1a2a94271814f225b015c895c0b922331efc888c79b0f92039259dc06b000d047610a87890f1e2a8c3c58aa70b56168459d863b0c72288454891292232444420d805700e601d4492896f02a208dc29f82d706361ef43cc87d3023944a63c4878d154a169c19c82a1223a449e839894ea24b01b400351198f121e345528a9b0f162a9c34d91190d622d4a88cc7890f1a2a9454d84db0f162a9c34d877f0df222c43ce87ff115a1e6c3df878f15462cec31c8a910c76288410a85ab0b420cf419991150636106c10883af02b6310c0d486bb02d2275218dc05700e624940a8831a967708543c4878d154a1e3c551878b154e1dfc5a88c41074a0ebc88a9119112e1e6c456911d16762a6c34d84db0df12cee3c4878d154a08545a8911d18820e941d7878f1546445488c88970f361ff460a8c23071611ec59d84d509c6253c01b89d5034e1754891c36d22430d5488fcffd105d447614f82a113aa00dc4a74b3b842a2d4462083a5075e1e243c78aa3222a446444b879b115a1f2459d878d154a1e2c553877f0b4e168437c86950d3a12b453c80e501a6253a88cc2150f121e3c551877f0b5616842cc867908a2112c22c8a911532249420d80bb0881445611a823713aa00d44925111842a1e243c78aa30f162a9c1ac8a910c722d441d78c408637116405c42158c561e243c68aa50f1e1e2c2d385a10cae085418d84db09be138c54d8a8f129e0d6425384a901a61aca18dc78b0f121e345528aa722220c6c34d869d153629e406980d5129e25bc0a7853f05ae44543cc87d3023544563c4878d154a0a840a791078f8e038a18dd1070c661e243c68aa50f1e2a8c3c58aa70efe16ac19f833d222a25bc0a6853f05ae276c3a6831b053e0a8445f88c713aa253c3cc879f112a1f6433c811f08aa116402b8a8f124a00dc0665115a2221e3c3c5862b0cae196488386330f121e345528aa30efe445437c88ab115a22cc3cc879b0f3e22fc44b87cd2232253c0a780e7002e4424492911b846e116433c51198f161e24553877f01a2033c54d8a790a6e0b443a6511585420a6c4a780cf14f1444610a878f0f1618ac32b86590f12168419f8333222244544b780750261445688386330f121e34552878f15461e2c553877f0b4e0cfc19c853f05ae1d344ed88bf06360a7c150879913aa253c44a80f70cf200dc22a8a8ea2231e243c68aa50f162a9c2d385a10d2a1a6c2558a9a93b70b5c29f86f90e9a22ac2c7c8c1117d08563c4878d154a08544ea829f0f1e1e2c31586570cb2441c553877f0b4e0cfc19c90f31536276c88891150df21a7453c858f223244244928019129e034c07b51098b560cfc19e9108a2331e3c3c68b41169e125488bd02b0c1d163e3c4878f154608d43c68aa5053e441c319877f002e06a43fe87ff0f361e7444b87cb0cf2163c22a845901ce2a3c4928033129d44563bf878b0f122a9c3c68aa5220e08544ea829f21e6276c54d878f154608d431586570c66237c2d585a70b16135426f8679153a2a3c44b83590f3616fc3fe83770352005c1db51118f12)) (q (ReplayFast.packedGroup 6 0x29f445f8677173d22fe3c6878915e20a6c3c58af305a21e3c57685f113d217bc56090d911d6099440787990f8e22fc00b803712a6297e27180e6917f17942d585a7077e0d8425286771891208e2d585a7067a0ce401790988ff7004c0e746978c6a1e243c68af10f1e2bb410c85ef158217c44f482f5125a43643c58af30b420cfc1998a350c762dbc624805912ee29cc09846358f121e34578878f15da08642f78ac10be227a417a892d21b21e2c57985a1067e0ccc34e869b14fa2b7c0b48a35107625dc06a813085eb16ac19f833d006a033210cd0d90f1a1e24578878b15e61e3c57685a1067e0ccc17a8a7d043218d40b4901b146a25dc31d81311892035434d8ade8c6b086454d8aa50f1243643c68af10f162bcc3c78aed0b56169c2d0833f067a0ce44f486170c1e0e2c2dc85c10bae1fec34d8adf0c6a12ac25683af019a03dc496895300322d4486e874116a918d619c832b0516047431a8c050506312a31ac6970d3618d43a085b710e21e44411834f117e2fec24a8c00917f1e2c3c4828318aa1ff639c82c517491fee54d878f0f1a183c5a4821995362a943c482f514fa056c3c68af10f1e168419f83330d2a09cc0988977203627a430b829f0f121e2c57983330b420cfc098897705ae14fc0a685a7067243044968219002e006407b895284331e3c3c48aed08b208d43c58af30efe0cf419581a90ff61ff43cc879b117e1efc40c874d016e0c840408219044e297a860c78f0f122bb411a878d15e21dfc2d5833f067a033400b80330352254c3ff84e30f3a22c437c501b8f120bd453e8a9b21b21e2c579878f15da16ac19f833d02d2071451a80cd107624b2552c78f0f1a176c0d8860e85eb43643c6878915e21e2c579825d0d3a0bd43598c4895472a9460242f58f1a1e2c12e86b315361e343c48af10f162bcc34e878f15da2a8c31a8b490c1e0bd40d885b70d2240bc6284b4986720cac2ed85d7180e3144552c28b0f270a0c08e42f590e61e4c41887f310e21e44411878d0f122bc43c58af30d3a2cf41688a9b0f1e2bb42d5833f067a183c306819b038a06c41c580cd180e24b40bd817d046e0d4c17a8c1706da0e7c6124aa38f1e1e342e0860f0362173c6034a9d8d3a29f254dd0d90f121e2c5798c411536310c3a08c470c5e1e2c3c48739058a2fa254dc78b0f1a1acc1398b9c952316dc80d83c8951f0d4c53cc7ef02c129463c6878b0d6528863e988c10f8d275604a800692df003c065494f89c6276a492c5ab067e0cf400388df02d200f4032804d0191237e19e8333008e084241dc11503da18ec02c807f16dd1fc63c7878d0f161e245998b2f148a18e40398af087332d2c5a4838d169d0c6e458889b10750856007800682bf0cf419c8ff5039d04763c4878f1546047454784550f1a2a942f7878b154e057c510863b0efe08c433c88970f361f244b7894f0542053c26f80e282bf1e244b7894f02be1fc43c78aa30f1a2a9408e8a8f0bde08543c58aa711be16ac19f833d06720ccc54e869d14f20c6c54886391882249413d821101aa011c1cc800700f2005c00f80cb13aa003c86849258f1e1e340b48616873308543c4878f15461e2c553863916a21e34552811d151e17bc620896f129e0a8426f84550efe0cf419583990cf208ac11a823714a2275449281bb0176089a1ccc14f2222225a18dc7890f1a2a944b7894f0542053c08e8a8f09be1e3c5518a9b073201cc492823722320c6a1ccca9b0f121e34552878b154e2a7434e8a7912de253c150878f1546047454785ef09be115410a85ab0b420cf4199841b04220d2c0ad81690732275441e823503521e844014a9d8f121e34552896f129e0a840af878f1546047454785ef09be115410a878b154e1dfc2d585a118921be431c88b115221e7441d8a9b07322a741a5841a95371e244b7894f023a2a3c00b801b221224924b7c7f10f121e3c551878d154a047454785ef09be08543c58aa70efe0cf4199911521ea43b406980d114f225bc168829b0df22a6c45582110f32056c86050f58fe21e243c68aa50f162a9c34e90f514f144560af87f10f121e3c551878d154a047454785ef042a1e2c55385a7067e0ce41998a210c763104624869d14f2034c13d80f7221b07140b6415f8fe21e243c78aa30f1a2a9408e8a8f0bde137c22a878b154e1dfc2d3833f06721a54359815f144208c431d82d50cf2225444b87990f3622fc456874d0df214fc150896f129e0354079415f82be1e343c5878f023a183435985db0c2e1a543f882150f120cf419c833321a205a400b8211153a253c87ac0d321d92a7602b87890f1e2a8c3c68aa5023a2a3c2f784df08aa1dfc15086f9115a1e6c54d814f0f7e25bc0378925046e02e254dc0570f121e3c551878d154a047454785ef09be1e2c553877f13b643d431c892500e62a420afc6950fe211ec3c4878f15461e34552811d151e17bc26f82150f162a9c2d585a1188218ec31c8a2115222a6c20d805700e601d4492896f21ea0a7c14d89d514f205a40af4a9b8fe212943c4878f15461e34552811d151e2a662f78b9c8fe31e2408e88df06be1e2c3c48aa70f1a2a9454d869b0f1e2a8c08e8a8f0bde085446f85ab0b4e168419c87f11522104420d804900ae0d44624863b144201cc03a892512de443414f82a113aa253c003802b20e5) (q (ReplayFast.packedGroup 6 0x1e2424b86970b7a23e447e86570c7230e234bd0d90d2e0864496828121fa237a5fbc78d0f1217743714bed86720cac1444b9f80ca001a5cec5f1186d254e1cc839312a52d562d385ab076e1e3c3c6878b0c2e43ec53e494f81620082140c78f0f161e24140894f16612d2602480068fdf1fbc1aa4aa398960ce41958aa291bf237c0034b258bea2802578d0fd03a12bb660c83e718652b7e2f889e292d31e343c580d1019e1ad24a8c5ab0b4e0efc3c7878d0f1225844b1896912a12b0600e8b4e953b1e2c3c4878d16661e3c59885ab0b4e0efc56c85ef00362d3a51acbd10996276a34bca9b0d2d27a63628b1a93b71e343c5878916661b1458f494f8c7a291a34bc94f00120034005878b0f121a5c3c78b310b56166419e832b12df089c220896e929f1a5c19c894f04e641da4a7c0010432276c03c90d9129d276e3c587890f1e2cc42d5833f067a032c4bbc093012a25be53b866b1611253e3c587890f1e2cc42d5833f067a0ccc06682111282291c02e863d16dd1a5e19e833906660cac34b80d901be09cc849800104320cf4199802500f243644a746978d2e29424a7c21117920a063c7878905011fc619e833906660cac00590928d2f125c53c80010d2a08643c687890b4e166419e8339065609cc06986970fe2004c00784c5215a0a3408e894f14fa07424a7c5a70b560edc3c7878d0f121dfc30b88eb0c72251c14b896913c625cc4a7895092d317bc1cc8c1312a70e3c61049478f1e1e342d385ab076e185c3c48ad712c6280c00f83988fe31e3c3c685ab0b4e0cf419c81cb0fe2445c1df47f186720cf40e5878f0f1a1e2430b88eb0c72251c56b8963140617cc3f8494786720cf40e588eb0f1e1e3430b87890efe251c4f1897312a20a7c4a7c5f1129d251e19c833d03961e243bf84df0bde2fdc6018b4f033e25a44a382a113b523ae3c7878d0c2e1e24597896114022b542fa87f1803e2d3a34bca79000208643c7878d0f161e2419e83390666002c47587f1039a25bc34b860c8fe3002c19c832b051204743c68789001a169c2cc84c50dca2f44004833f0292000410c878f0f161dfc2d585a1067a0104064805700fa07b43f88bc90cae189c3148227088214844a9845112ee1b1456b8963130e2ca4270814f05ae434a4bbc78914de19ac57e49538f1e1e343c4877f165e2c6c4d8898515aa2c9426a814b05ae113c86947f18f1e1e3430b87890c721fc45008ad50bea2f12475c00d000208643c7878d0f161e242d585a7067a0ccc0178029076a183c03c86978b72195c5e48211050318e431f8a4084331e3c3c6878b0f122bb457988eb21b20864140869712a618ec51a88df12ee27a453c800712de185c307902b0d661ac401480d500f125be4b7807915371e343c5835101aa1aca53ec78f0f1a16ac2d3833d0672072c1db85db0c1929e6252835093d30ccc19c821912ee1e343c5910092df16ac19f833d0672009c4b781ca92ef1e3c3c48aed0f162bcc4a9863b0502179410c878d15e21dfc19c833304ee29f434e829b17f22e844bb819b13d243cc56f8495182e29e41ab49e98f1a1e24578878b15e6086419c833304ee29f434e8c3a92ef1e343c48af10f162bcc10c8339066609dc53e869d05022d243c7860e92a7086486c878d0f122bc43c58af306720ccc4a98277153a31224a9c21921b2409461c492d892e30e245fc3af06b920ee1ab88118fde058a402c78f0f1a176c0dd860e8d2f086486c87890f162bcc3c78aed067a0ccc1088a350c762f22168c04d1fe90a06168821921b21a5c46f878911d60ccc19e8211000e1e34578878f15da20144f485f1167208d414f80570f162bcc3bf85ab067e2e94090897700f20b5c8518281001625ba140c3390656300c14082890239203e00c8b4e85a31e343c48af10f1e2bb416888058432436434b88df067a1e24475833903a2073435dc00b000d1a5e10c90d90f1223ac3c68af10f162bcc3c78aed0b420cfc19e8339066628d431d8c410bde17c456089e91046074401a892d107625dc8978265808e01ea10cc26502da07ec10c46359fd616da168c9e90be22e72132c21900ae056c3c4878d15e21e2c579878f15da1dfc1328ac108aa17bc1688a3502d229f434e8a5118862d2430642d1846218ec16a81f10cf2417c40242658432015c0ad87890f162bcc3c78aed04ca005c01a892d02a208dc22c80b90f7a1e6440282d114fa05a451a863b05aa07c2168c78904ca00dc4a98035125a1e34578878b15e61a7431a4265843243643c4878d15e21e2c579878f15da099434e869b14fa2b7c0b48a350c760b4406a8b9e85a316ac19f833d00fe01f402180ca84cb086402b815b0f1a1e24578878b15e616ac19f833d04ca24b4065804305a225dc03e853f05ae05a453e829b029a4242168c21921b21e243c58af30f1e2bb40378a350c76312435d817084cb086486c87890f162bcc3c78aed0b420cfc19980b104ca05a451a807f00f618ec0228c4904e604b2132c78902a2086402b815b0f1a2bc43c58af30b4e0cfc19c8a7d05a20a6c31a895301ee0994408879b0faa1a5c87b89768d2f1e343c5812101a21ad45f646358f1a1e2457884e305361e2c57982d102a2056c132880f0f32441a10cc15b21b21e343c48af10f1e2bb410c85ef0be22b044f482f5125a18d40a8869702d2) (ReplayFast.packedGroup 6 0x18a421c8ac703e229ec34e8fe483e3056c3c4878f15aa1e2c2d585a101aa05a44b9865f145a053429f82d7082608c402b81f1100e14c2427c78d0f122b5c3d1878f0f162d4c34e8a7b02d21e6e315865886c31e343c485ab0b4e0d0c1b083bd06ba0d7c1fd84950f362b5c61b889516961e343c485ab0b32226442748958722307a3cec5f315811e6e1a185ab0b4e0d841de835d07f6166421c885f06c216ac2d383bd06860d7c19e833f06ba1034066879d07f61e3c3c6878906721e6c0e7889511f62b543358a59030a060449b8423184a1bb43718c26926f1e343c48c310dda1b8c61948fb8f1e1e242f7893d11321e3c3c48c2516961a7400d8a8501a6258244cc39108462d3244acc21084630b23cec78f0f122b1c58289350bde2d3c621801b0d3a255c0698a808f3716ac2d383bd0f121e8c6108b4f185a108c56389f1003a24d21b0c78f0f1a0cf419c83610c1a185c2dc85db207e072a1b0c09d0f1e1e343c587890b56169c2d0859906c22c5485f84950432195c3138629087214845838b29078630aa1b0c5e5013a1e3c3c4877f0b56169c19f833d06720d8486c840d217e03345888b0d126e116411b8679112e1e6c456889511320a843ce48998efe169c2cc8bfa912b1e242d3833909c61e76839895a8a630b5c08f4361813a17942d38361217e43621b0c4af06861e3c3c587890efe16ac2d08599067e0cf4588836107f61034066893702a2116411b8679112a22643cc879d0fa621a42988b0f08ea148429186270e72040c4bd853f05ae046a298c531219d217e3c6878b21f21e343c485ab0b4e0edc5aa839910be2b5a1ccc953073230341c88c1290bf2d5404e833d06722bc43c485a70b560edc564849716aa1e8c61b409d813a1a6c23d83511799203e5e287a38f1e1e243d185ef16491e8e3c7878915be2b5220fc33d067242ca084c5f1101d04163c7878b0cb104063c7878d0f1618342dc8658813b027486c853708f61e3c3c687890b56169c59788fb020204144b184dd0212000406c80dd083e217c02b840300ea01c40908a45127e08c44c38009001e1e8c1db894702be16e430649878f1a1e243bf85ab0b320cfc863843b13662c1c2b380850b2202d43c8886890bf107c000878d0f1223ec3bf85ab0b420cfc19e8333082604bc31487a310be03241ef8b07127e03f408189b3157e159c04282f10b2204e407d886290bf16ac86447a38f1e1e2c19c8009001e251c8688658883f1e243c6878f165e16ac19f833d0896116420f8b07127e100c04a80c88213436408487890f1a23ec23d85ab0b42104c3a6c5a1067e0ccc89a80d8859b1f24457886682131e343c488fb21b22cec23d80d8820b04043c6878911f6027486c85370b56168419f8105130e0b5c08480070e9a26cc3d182cd082601b403390ab0086431a3d1c5ab0b42166419f832b002e1e8c0a2805308251d363c687890b56168419f833d0e9a005c3d1841300a60f4c0278b7b160e0324042893e8f471e243c6878f165e015c0368067023e291449f87d70462116405c87918f3a1f023a6c7890f1a1e3c597877f0b56169c2d08599076e2b5c26c8455059a104c02b8043214a10ec2b38b06859b1e343c485a70b560edc56b805317b22f741c78b4682130cf419c83330656424c3c4878d063226cc00089870b56166400482cd160e10ec1e78403021a042218cc5a70b320cfc19c832b20e600240a441098b56168420983c10f1a1e2408489b306322c1c1e78b290aba046c27ec7db09fa1e8442f4319867a0ce4199832b21260b363c4878d0f1e2cbc0128009005a00ac49f8ad71406185c04285f3170904262cc833f06560512082c78d0f1223ec2d585a1067e0ccc4b480cf150e1a84082800700d6104c029812e820b309460b85ab0b4e041401683b6820b1e3c3c6878915ae0e3c1c68b53188600ac30b41018f1a1e240a6814f130e258c4b480cf167a1a84543409da1b211ec3c687890b560cfc19e8343081a0d7c18c809d029e05444b1893f0066033204ec78d0f120c641a1847b06be436420683fb0a6e16ac2d38599067e0ce4199809d0b02134426e8b1d12c62e942629073005a00cc23b8007127e04140808109009626cc4c38abf08760bc416b811b160e1f4404287a30fba04e207dc8cb0fb902763c6878906321e3c59790d907f60d2c1a185370efe16ac2cc82cd013a1d342c8409da1b20d0c1a583fb063203ec23d835f0f221e343c485ab0b32027459481051366159c427c439160d04162d38339020a03f400380d90f5b00b4839409d8f1a1e242d585990ab2157458389b30876028404e80068f2314dc3c687890efe16842cc87911652149c388847d0e96443c42847918f1a1e242cc833f065615740a289b28e9b112c22c841f160e24fc21d808f000d0b3629b909c81f71e343c485370efe0ccc16b82cd05aa261c55f8a452142040c07d90c5165226cc2ae909f083f1e243c6878f165e16ac2cc844b08b22c1c49f809508750c6623d90d9081a0fec1a583e10a6e1e343c5877f0d36136c242884f10a21e643cd886511861d343a3831905ae0b54358877f184a30c45b88625083e0f2441f87910f5a018220fc41f0842164280dc34306c130ee02a800697f71bdc35e84ca97f3230c3cd885108fd24b60738a21023d229645b88a48d2f0d4410c878f0f16)))) (q (q (ReplayFast.packedGroup 6 0x16841a884a51876104a036c6970f161e2447e806d022e001a08cc5d70b7d045e34b813907fa02743c4878b00e6250422c823700ea262402b878d166623f43ce83c102a21e2c3c48319136a045c58483cf165614cc2ae84fd0231045e04e8459046e045a3cec9650542138c44a80170032006c3188a9d140a180c56c4139813a1e243c5869700e6250422c823700ea2624036805711fa0cfc2cc832b0fa6001c3ce8139062e2c2408b814913690c5e2d58599087d04e619f85a70672002400880f516aa129406c411782a202142b380b50f761f04465889b0fba1f5c09c8317022d1e763c587890f1a2ccc04e833f0b56166419e83390656217c3ce800b0012073421d8149140a2c244da85f1010a2e123e9c78d0f1616ac2d0820f04e6104425286b48f7b2cac04e8459046e05443c587890b561664299811917c21f4c46087bd016a109c040843f1611226604289b48f3b02743c587890b56169c19e833903a20ef4502879d15b1217e3c587890f1a2ccc04e833f0b4e0cf419c8013001a073407a8a05021225923ecc78b0f121e3459985a70b320ce419584c7051a2c7c3ec811c90371e3c3c5895b04311f8e1a283a106b904162d585a10826106c31481048fb31b145e841f1829e0a8427180e303e21be23d0c86d0fb10e261a285ab0b4e0e241c185d9077d1e663c7878d0f310a06140879b868a001a3ccc5d90c1d1a764ed8bd08d370d6420d4281809a0a021e9c7a10fc50a0602883d300aa16ac2d0869b082e08641408bea8d371e3c3c5879a883f206c33c43d380a20cfc2d5833d019216842cc833900aa10fc34d869d07a6104c20f8929039a217c61b8799013a1e343c4893f0be2243a42fc3a100791e665ae8b7b01662d1a34ec5ab0b4207f45f684170432255c5fb8aa2883f0d143c7878d0bb2183c1c2839f083d1a6e0ed853b868a444a20fc5ab0b42104c1e9816914a10f4e19e833321b208421b0cc030506311204ec78f0f1216ac2d0833f067a0ccc47c841f0f322614098812f013a217c4b4869706c20034003804b07a603241d0803a86c30ccc20f85a1067e1e243c78799130a04bc47c90e70f121e343c78b2f0666107c2d0833f0f322614098869b10be25a44b0814f013a005c3bf84e306c21af42d3859906720cac005828f099624da04ec85f0d3a107c3c4878f0f32261419985a1067e04c43c58b3111f21e342d5896911321ad4252841b07a6027429d800691331e243c78799130a0ccc20f85a1067e04c406a83508a771e243c789610b560cf419f841f019a24f444c8a0111d6006429d485f8d362f3234ec9630d370ccc20f85a1067e1e243c78799130a04c43c58b310f1a2cbc34d869d10bd258e2d0841f06660cfc3c4878f0f32261409886971799256e32f828116dd255e5f083eb16b925460a6895092a7136c0a682a112a3039c510811a813b18cc04e494786720cac14485df05191fc602780068f331fc43cc87d30f121e3c3c58b3105ae14fc407c14d02351fc63c4878f029a1e3459787c70fe2258427182a101c51fc63c4878f0fe22a143c6878b0b4e0cfc19c80f3101e034c3588bcc8fe31f1c3c587890f1e2cc43c68b2f0d3a251c4b087f109b6137c5888ad5083e1e3c3c488f90b4e0cfc19e833906660cac0799093179a1a5c252802d07a6001a3f8c7890f1a1e3c597829b0f162cc434e877f11561bd435e87c7128e25843f890ec926f2c6c362811c8fe31e2c3c4878f16621e34597869d04ba107c47c833906562f3435a8697094a125c1e98937000e04743f88288928f0a6c0a684e301c51f2e3e587ff91361ffa496c14f125924de3c4878d0f1e2cbc2d3859917a2131c4f449298f1a1e2c81448fb915e1f2240cc8190641107e20f878f0f1223e40038045174923a619e832b0307060c113489980021e3c3c4878d0b320cfc19e8339065600440098149039e26c42ec860d215e2c14429c08516f114ee000878f0f12166419f832b215e00445828b3f029202144d8441f97221e243c6878f165e107c4b082a109c6015c3c58b310efe214c2c3853f0a6e14ec4c28b110432035403a8071150a290449e869d045e1e7c37c85e5112a006c00c8ad51046280244ac14f22551e7e0a788b30f3e1f34071485f9622035454248538f121e343c78b2f083e258415084e3029e015c3c58b3101c61f1c3cc87d30a6226140908ba4909f1e7c429480f8f161e243c78b310f1a2cbc34d869d1622034c542441f867a0ce4199832b21261e3c3c488f90f1a2cbc0238007005600b430b880e87a71e3c3c485ab0b420cfc19e8413009e014c1e980c9218e2c1449e89b1010a2dea1b0c2a10dea0be607381f19166040643687cc813b1e3c3c685ab0b4e0d841db809d0c2e04040fe8a7c813b169c2d58361076e217c04e878f0f1a1e2419f833d073223a456a8ad71592213c59c8c430d3a29ec06a80d312e6254415081f113c608d40848929019a032c02b804320ca001c0488093133e0be452c41f186c20e642d385ab076e1e243c68ad710be213c621869d14f61e3c3c5833d0672074420f81f10cb1213e2d0836110be169c3c485ab076e0e643c68ad711d21e3c3c5833d06721e8c0e881cf109e07c432b86592212107c107892914f6104c34e8b7101662e24403c04f042907c63c4809d0b4e16ac1b083b715921e3456b885f0b32) (ReplayFast.packedGroup 6 0xd44a043998f161e242d5859908520e6209cc5ab0b320cf4195813880631e243c58031020a23f401d80070b560cf419f8047019100c63c587890b320cac19f8149136a052c04e8ad908aa005c08288fd0f1e1e343bf8bc50c2e07140188941046e001c27e80b70f8621b444e86970c66446a34bcb7d020a1e2c3c488fd000e237c5238b8703de011c5ab44fd8f161e242d58599010a2c2402a843a8733110458441058b320cac082800b001a16ac19e81398882089c17a41058f161e240828ad9067e16ac2d38599067a0ce419580cb128204e400980f5029225944da801b167e020c0c1c22714ed04e604e878b0f121e34599810515b217bc2d5859903062e146108139185a10ec2128b08830716ac19e81050f1e1e342cc832b0c2e11040c182f58f161e2458487bd013904e63c4878b0b560cf419f80cb128202743c68b33020a2b642f788fd170a2d3c1cc80b306ba0ff45b6410589fa041208bcb4b01662d92082c78b0f122c24000878b0f1202743c685a70b320cf4195866b14ee089c0c5800b00262a9c8388a3480db1e2c3c4878d166602743bf869500da04142f2811721da25940a782a109c61be445688af0f7e04e402b82f506fe250411b84590172006c00c8ad9140a13f458488e90f7913f62d5859906ea11021bfc78f0f1a0cfc2d5833d019600a4013861685eb04e402b878b0f121e34599869500da045c8768965054204142f2877f09c61be445688af0f7e053c04e808102f225dc4a04179846e116405a41398f161e243c68b330d2a01b408b90ed12ca0a8408285e50efe138c37c88ad115e1efc0a7809d067e169c2d08339066604c44c48139128208dc22c817905ea0204008800f016a02dc02c805b003600645238af315b2281486890bf0d690bd63c4878b022e04e44a0806d05ea2d640598b7485eb1e243c58117027225040bc806d168105e604e82370efe1e2c3c4878d16661a54036811721da259415081050bca138c37c88ad115e11643df814f067e16ac2cc833d0656005c006800b001202dc0a48441044e26d4584808914ed04e619f85ab067a033400480c8822f04142f2806d0d2a1e2c3c4878d16661e3c3bf833f0b4e16842cc833906660cac08b880506fe0e9427e813113121a5c4b282a109c61be445688af0f7e225c0bc82f50c1e175c09c4179829a005c2f2809d0f161e243bf833d0666250401c823708b2446c0e2817901711a5e3c58789066601b42d0833f09fa04c44c4814d020a045c1bf83af002e17943c68b3311fa16ac019803712822814358829f000e1a5c02d8af300aa42f234bc09d08b208dc3bf85ab0b420cf419980b90f8621b4400889d0352446c0ad86330422106c40d44fd8f161e2447e8389808e001a1bfc105022e2014036878b0f121e3404e878f0b56166419e832b0c1a17641bf90ed007602ec4b7437f80da1e2c3c48799022e1e2c3c488fd067e16ac19e80e1007643a4064417980b218cc1088a46822f05e43c587890f1a2ccc34a833f067201b42d380f712ca0a8408285e50efe138c37c88ad115e219c0a788fd013a1684199811705020e7c1bf83711612112c35884a908e22cac0038559008a1644096853313110dfe082811702f20e7c14087890f1623f42d585990712001c0248043087d045e0bc85a70b560edc494811685f31e343c485d70dc1045e2d38599098a1e343c4837f0dc2045a0bcc78b0f121e3419c85a7020a1e3c2cc832b0c1a175c2ec85db02730a2c51a8aa68213019c003410582120ccc03685a1067e0414098812d008a1e2c3c488fd000d04263c587890f1a2ccc04e8319021200343c587890f1a2ccc04e85ab0b4e0ed40178929027104263c4878b00da43b44b2878d1666027419f85ab0b4e0cf43ce8ad910460ef450280110212032c4a0410580da1e2c3c4878d1666027419f85ab067a05e48768965020a1e7417c8ad9019a208c4a08109140904163c587890f1a2ccc0368179013a003408285ab0b4e13f41da42f98f121e2c036817921da2594000833f0b56169c19e82f90f3a2b641de86970022032c03c479d8f121e2c036878d16662a6404e42f98f161e2419f85ab0b4e0cf41df8a9d15b225041cc8011019505e63c4878b00da23f419f85ab0b4e0cf419c84fd05f203dc1df896515b22a741cc894102f20a0217cc4fd0f121e2c4c4814d0f1a2ccc04e85ab0b4e005c3ce82a109c60be42f785f115b228141da80350502250402b823708b244aa3dec66b14ed0be63c587890f1a2ccc3ce84e30542005c4c4814d0d2a1dfc17c86f88f770fb420d8af28f3b1e2c3c4806d0f330cfc2d3833901e6259234bc78d0f16440a326c29f0542281401b896489fb24a40368b9a82732e74502410595322b62036c06d14e640943c5878911fa04e4036869714f2041486f80570b4216640038a9b0092019c4c485230f7a250209cc06d0f161e2419f85ab067a0ce453981390026004400681cb019625043cc885e86332b642f78bc482731e243c685a70b3240643ec84c50dca251c37041178f161e2419c832b022d01b63c6878b00da1ac208bc28d027101b608b806d0d2e1e2c3c488fd0b56168424b84a5083619342df831906ff1e343c587890b4e1664262894706a32a9c372869c86331e2c3c480130bba2fb41bf81398d3a2a9a08bc06d0d2e1e2c3c488fd0b56)) (q (ReplayFast.packedGroup 6 0x22321b0c33906560a2c1b0811c900741340bf47dd8bde27da3ecc5a70b32132c23c47d398a230f44948c188f9f40f40bf47cd90f616da3e5c8730b6d1f2659689ff0bea2b4a0e8c74b0b7616ac2d381d08e371c8c38d80308f871f04580871715fd1f063c5878915622ad438a8ab28f7f1e2c10c8aaf0e2a2ab23dec3e717b11eee3338923010a266a3cec38d06a51e66336866b01391d364948c528e9701445d246f98df2241c04489208df3021404389988de31e3c3c489a9134a19a44cb46ef95ce2b8c31d8a308d5f16dc7f5836a8d3b294c56386691585039e0a6829d01cd03e6073839701f21f3a34bc243019119e631186710792211c449464d8ade1df2228ca4f202a29b21ddc0e901b903d601580f487730ee42d283ba87e30bac3b1439988b642e21a8c4630a8616ba18cc15702910bd623580c885af1abc2a587608263055409842d385ae1d2a166c5930b2e105a165c4e70ae611742d7429f869a113c1f8411b829a0b2c08d427b89ae038a11ac15100b614f408f41e1829a0b4c02c811e83070d2424b8476816f0a842718591059a038a018c031009a1e2c3c488fd016e001a0a3c5d5209605f205bc7890f160cfc19c80310b4e002407a8965001e02dc2f2878d16660cac1448aa709c60a840a7877f01c62eb43e6828310da22cc37b40b78f161e243c68b3311fa02742d585a7030602dc0a380b703061e2c3c488fd000e00c43c58789067e16ac2d3833d067200240078b4f077a073c07a8ad9140a007c4b241d1800e00241de41478bde17c456c8a0521fe0ef205bc183006202043c587890f1a2ccc04e833f0b56169c2d083330086012c0978989029a051c2f785f115b228141de8035002e08d401b894112ca116415084e3223202da0d4c22103d5060e01880110f161e2447e90e8828f00c40258be882733fcc06641058f1e1e34036c5d900cb0e7c30640318f161e2408288fd000e00c40288b7a806300c419f85a70672051c03283a501ea1e2c3c489650f121e2c2d5833d067e00c40a38065074a032c4a0859906720cac0a489b50106021453b8b0906e20be434e8b45154e00641478181140901960a3806500621e2c3c4878d1666027419f8599067a0ce41958bc50be228140e88035128205244da8083010a29dc5848fdd06e20d42032c0650f121e2c2d5833d067e060c065894102a200c41b185a70b320ce419580f5029225944da801b15b201b41b88853161101b63c587890f1a2ccc27182a100da0ce41958b1f0ac62f3407187c51196215425a86bd0dda276c5e28aa7154a0a3a032c1830f161e243c68b33067e169c19c80f512ca138c150809d0f121e2c2d5833d067e060c065894108b208dc0a880e7112a1f34436889d00ca19dc5a8862b207d019604e87890f1616ac19e833f0306032c4a08459046e00c4082877f169e19e409c839f00c9060e0ad878b0f121e34599809d002e051c11a8183006a00cc50289650be20a7c0d4814f09c61f2c073418380da1e2c3c4878d1666027419e832b03c217c450281af04f6301c0c18b8884f71e243c581470f1a2ccc04e81e10be2281401b8965035e25040a880310742114411a8017020a16ac2cc833d06561bc437780e7112a1f2445787bf016e01941138a7705ea085c21f8c050c6240fa032c0570f161e2447e85ab0b4218cc032841b1312016c57941a9853e06a20f0c031028e0e945e24183842e060a0a3c031027202743c587890f1a0c6459941398f1e1e342ec860c80c717747fd403180c60cf419587890f1616ac19f8031019625042cc844105ea2c2408288fd0f1e001c0ea805103c2051c32c89b5010a1a5a031c5ab0062169c03181390779018e03187890f1616ac19e833f0062032c4a0878d1666027456c85ef02722e145a780b316d904e6552813880c704143c5878911fa0cfc2cc832b04f6018c4da427b820a1e2c3c488fd16921e2c3c485ab067a0cfc01880cb1282166421d8b09010a2e0c2118b8082130ff4024807881f3208441e4063a1be051a018c78b0f121e34599809d002e00c42f785f115b2281411a8037006a25944a082a109c6116444a87890f1602743c68b33006217c45028063035e04e2032c33f0b420ccc897406380ae02743c4878b0f1a2ccc01885ef15b217c450280351282116401b896509c60a840a785ab0b4e17941da8235002e041447e833f0b42166419980e70f9222bc3df80b700c6019400380d90e9a04bc21d80f911322c22032c0570f161e2447e833f0b420ccc1ac8af300b644bc4c4406380da1e2c3c4833906662e8413d8b9504c62a22018c78b0f121e3459980310c9a00c411a8bc5075e11443c4878b00c625040a8801700ca21b43e180b701720e6444f882110061f343c68b330212281401b8a5f12c90e6602b809d0f161e243bf85ab0b4219e41cc86330f763032084c1a702e604e2032c7890f1600c45e28235002e1e345998801027205cc0dd8a05053e069a031c031002e04143c587890f1a2ccc19f85ab067a032401a8033140a259414f87890f160424579878d1666138c02b88fd000e018c0328989148e14f427e41098f161e2447e810888a3005c3c587890f1a2ccc04e833f0b560cf42c5858708b211444a08af3019200d4019807300e2015c5028965148e262414f84fd85a624b211ac09d0f161e2411a8237140a) (q (ReplayFast.packedGroup 6 0x175c145815f01020cf411389730f1e1e343c4837f11be225c360904086ff057c040874b0b760dfc00346f18e9616e40af808106560cf411381e70b3216ac2208089178216ec3c7878d0f161e2419f8339039a073c482903f03f605a406486b30de22e944bd8007005e085c5348a6714c620f43ee46f181020cac19e82270f1e300c6028c070de219dc5248083126124160af8081067e166419581489207085c60448df9352020c49a4897934e020c49948558f1a1e2442a90130239215635f86c9152d1fce3cc83728fbb1fcc6014167858a1ce2044c1670bb62f140b385e10b3216ac0af80810882177c0448c27085221541b9418d8cee308a044c16710aa17842cc85df0b4e1e8c044818d11261b2426587dc81130cfc0af80810b7216ec3a58bc102ce17842cc85ab08820dcc4a3897b218e0f6c3c781e702ea27640438089121224142f9890290ab17842ed874b0b7616ac2d388de82cf057c040833d0656089c0b347bb92ae200a1bdc99d010a249a1b9c78f10aa0dcc2fa85f115850dce3c7878d160617cc56241679782057c040874b0b7616e43c7878d0f120cfc0f3837b02ce17642ee8c09188a085c0ba837312c6109c61983db12f6276486387bb12c1059e1bd815f010216ac2cc8167128230242eb8441112e258c601494182ce0dec3a585b91782057c04085c10b761e3c3c6878b0f1216ac2cc90dd174a11044bd894714d2258c5338a630fe6175c30b8c2718aa30cc1c586610e2a414a3f9c15f128e2f042dc90dd0b821e343c485e31842311c61686610e2a0f3442088b710621fcc1b79035095e09f4372416786f61d2c2dc81eb1782057c2e085ab0b4e25dc5fe8c090bae225c0b3838b076a0dac4948831180e22dc420887312b61a344b4487b834605f21bdcbc10b720dec43d896521ba25024b2c6bd12c925062ec845106ee05d44a08c4692f7146c1ef497394961e343c48a690d82299243dc37b0d7a21ea1bdc74b0b7207ac0af85c10f1e1e341bd85d90c2e0e2c4bb8bfd112e0dac3488831116e2104439895b12d30b1460586210b6d256e2dc878b0f120ccc19582c70e6e25cc27d8bff0c460f324abc6bf152d0dee35e874b0b7207ac0af896912ee0dec4ad82c517ad0dee1b9895706f525de10b815e92e72f042dc878b0f1225be28c873692d31af42f148a9912222a245dc8911175259619c832b051d258e3c7878d137a29942f88a6292c3027453a85f1138d256e3c687890f32085c6018c0918161da404e8b070be227c24abc3390656300c60487a30d920a2c4494907839e217e006800686f7057c04085e106560cf411385dd0bb20ce41b9837b0fba300c622821710bd237e35d83bc8d3b241c57e41758f1a05d20b3c08106560cf411385990b5611043c7878d1806225c34e87a310aa19a40b348558f1e1e3442a41d18f1a074244bc42917f905d60ba88df138617bc4dd41d183a227f42f789e08fbb1e343ee8896928f109c2148c1c90a70f9c80f47dd8f1a214c58c87dc82bf16e43c58789128e1ce41628b7b12ae057a4a3c15f128e255e3a585bb0429251e0af85df0bb617042dc878f0f1a1e2c5c68b8517161a4c3108769013a19dc5c38659207e07b45be87fd04ba098c3598b88912f214c56685f113bd1ff60b287e58b6e43bc3f2415f8b721e2c3c487fd02be17743a585bb2012225a4a0c769023a1e8c1418c02912f225c5c649378f1e1e2c04e8b230e2e2aea0afc5b90f161e243fe815e925b186c43b4921913e20ca43ac68b0c421d048228727117221d247cc6770ce11a763c787890d3923ae3c5878915f62bf438a8af6915b41640bf489f914e223a44ed0f106ad059e2fa8b0282bf2de4496815f02cd22663108fec83a31e3c3c68ad1164217d44fd41678f1a1e242d385991131057e5d985d70e9616ec3c68789174a057c0e889470dca2f544908167175905d63c7878d113d059e25781d10b761d2c0af85b90f1e1e2c5e287a302ea059c44e81d30cb22f2433b87c90e822f340b69024913b1e3c3c688eb0a36227445648eb8b56166421c8bb9084620f20b3c5bb0e96057c0e88bc50f4617042dc81e9126e23e40f6824d0cce19dc1b78bc9105e40fc45a8ba90fca06840b341758f1e16ac2cc879911d605d4334851b087227b249ec6930b6d24de3a585bb0f1a057c0e889d711f217cc2f88aaa925b0cac19c828b11fa04745e8876917a9248e195833905162fbc47e892302391e4e1958339051630a4613879317f9248e3b48bf09243224c5e2490f960e29943348b029133251c44c490795261b0457c48538f1e214a47ed033175923e63d1878f0f1a1f2438b89d7157a17d455447c98f1e1e343c587c891d71e3c3c581750cd227fc38a89fa90a727d458c8aca8f471e343c4809d0f46214c2f98ad6913b237c44e8a7091bf17c42f98a56915b1e2c3c489c7138a1c544df489f94e2270444ec5f514a9226626286e4912f0cac19c828b16fe2e2c3c9c7690f2522564398fee90ef21dc2db48938f1e1e344498aa1151617c454648938f1e1e344e889d30bde272a446d03d02f921ee2d3859906720cac265885f851e114242ac9ed13de17bc4ee48538f1a1e243d18a0288a31e343c48450907b1e3c3c68a6514c617bc529445188a220f436086bf149920f63c4878d08a204743628a6e90472104339881b916e) (ReplayFast.packedGroup 6 0x205440647b3902a1eca3d5c8150f551ec643087b08f5321843d4484b9136212a42bc8af10ad21464578850907322bc41c485d9182217242dc8cb10b521e644888a290e7229c44542ff916e0bfa437c8b710fd1e9e45b87a690d322d44504867916a21f22dbc8790b6d1646437859090cb21a42c8486390ce164240ec8650b21204e43185908643207419042ff90260bfa42ac7690c42172c339414b86863fca09ac14b026904de0a581368277052c09d43198aee0c621ccc56d073120c62ea817e8c9b1e2432642d78f160b5a40fc78d212d0fc63c583f08d2f056434b42f582b20bd20bcc15102f1046e299811a900b0d0c85d47b989da42fa3c9c2ab21a11df63c590808ef70aac84640cd82b20332063c159018d03160ac80c481970564065412d82aa04b21aec34306b903260ac80c882570554095412f82aa04ba1edc34707b505260a98148828b054c0a246858f1e1a12341c78f0d051a063c786808cff1e3c33f4475869211d2239c34908e50d6e1a1835a870f0d141c34383868a0e0a1c2c345070911de1a4847687af0d1c1eb43df868e0f7a07bc15701ed03ce0ab80f287b30d1c1ec43dd868e0f723b2c78b0ec91c3e3c6870e8ef31e243be470d8f1a1c32385c78d0e151dde2e790348ec71e243bd47618f121de23afc7890eed1d763c587628e971e2c3b046158f161d7a221c78b0eb910f6023894086c30d0c45f433f85ce428217cc05520d1062e19085912152207a0c0c6910d263f520b3c5b71fc2223a08ec4430b2e10f208bcbc1023a2f041a48089022e04e631885be822f062c6148bc1022e059c3c680890f121b8c3c7878b0b56166419c8333087218545528bf3112e18ac3078805204a308c0c08187184a09dc09c82630e822e044a38a7e842b0f9c1a9418b8f1a045c044878917821b8c1a485ab0b320ccc19582f900aa18c430a8215088225ec16381eb0316001a10ac0550692085217cc78d022e02243c48bc10dc6059c17c84af0f1e16ac2cc84390c2a2a9444b862b0c1e20148128181030e04e42e6893306de20c445b8873067e314c627868d20890cfe1a490e70b421664199832b0a4e0b1c1b0413986920cfc2d5833d009a04e405446158f72045e5e08117023b18bc86e41179782059c3c7878b0f120cfc2d58599067a04743c984410c2a2e046148c270ed200c440288eb019624a46128741184618ac32b9039081a251c08b89348c2b185431888548c2b0ce4195828d02ce047442a805517820d242cc85ab0f2611041ed833d154a1d2c199832b12f60b1c0f4821107fa07ac30a88e9000d18560b380890f1e1e342d585a70c2a065c00583b691d72a94044878f0f1a183c4028a7c90ab0ce4195828d10a921c631183c890ab16642d5879308822f042d384cb0b9a24cc34e8c5518661a4c310883d90aa11e23ecc05102151e4e483811d8f2604745e087d90a36248a228c69d0f32114208ec5990b5610e42d3811c8fb32f041a487d8823b132c195833905162f4447e869d023a108c3b48c348e9b0dac7f487e68e9702243c7878d0b56169c1fd860d100a0eda0b3c1671765063643885b682cf02243c6878902ce063437084af107a1864317862b0c6240bc2e6874b12660dbc41888b7108221cc49e8c4f186a0f242db83e70d1a1d3460d483d907a06323a5c34912ad06a602681a8831b1d2c0b3c78b0f12059c318890512de24140b388eb031a302c4938bf0920b059c02a8631068e24141ef88eb187e147c5f349058b3216ac22089071209059e475818d011224c40b38349120e24cc84785cd18aa30d431186910f2b1e541e684fb121211e61a4847882cf23ac3c58789187e18bc0b3895a92c3188c808495b91d6166461f862f0f161e242d085230e6d255e026821492631e2c3c48c0917fe302c2e68623084618bc348873710ab13ec808469d90aa1e343c4869c91d72f044758631107923ae0c68bc10b56166421c8931120e24cc47584af0d2622662e6889891d706345e085ab0b3210e44988907126623ac34985cd0c420d2419c832b051a21546198795079a13ec23c48eb8b9a18843c48afd0ed223ac61949418c56080c0f44933928e108c5c149318f1a1e242d585a7180630245ff87690846027458386ed0bde301c56389290769249e3188055069216ac2cc897b120e1102484c4af1fd923ae475836f09f6240a483c08906720cac14687c2920b06346004903a00a0f323e1c221001e06623e0c38d0f7744841b5471ba23e0d4a0c6c1730f7206321b0c7c10e361e2c3c487c2831b05cc3c7878d0b56166419c832b0b9e225c317862b0c62063421c828b120630d462a90e506c20a0c82087ba9207225c315817306c21da45e84361813a0d8433b8aa2912f2f0441ec3490ff106366138c2118520634401c76901391fe604485be8f730224817474b81121e343c485a70b323f8a378d06b02fd0dfe43087b882bf17544014089867a0ce42dd874b0112057c2ec85e1120d057e0af808903121d2c2dd800682bf2f040af80810e9616ec2dc85ab0b3211041bf894712f62e921bfc74b0b72057c040832b067a089c0f585990b5611045e085bb067e1bc45d2897b058a1fe40a4837e8ff3175c0af808106560cf41138089033617043c58789120630246198c5514d2299c0bd86210e2a1f763fc83cd102a21221bfc32b0672))))) (q (q (q (ReplayFast.packedGroup 6 0xd7408f83ed07d6303a07fc6a30f321d0c26f877f089e21ac2fa863f07c21d042f4809d0e2a1c441c5878f0b4e16842cc81d101fe14841ae8aed0d7e131c58b40ff8f321a8c1f085e9013a1c541c5878f0b4e166419c832b06920a6c07f810306ba2bb436086bf153e2c5c147907f09950a6e1f086a30f321d042f4809d0e2a1c5c388838b0f1e1e343c5893706ba2bb435f8ab916361ac455b834d182d074645987110b42166435e86f505420a6c0e889250a4107463c783390666074451e895f1506033c87547998bd217941c587c9022e1e2c3c788f7011216ac2cc833d06721e640e78013070a43a421f405d80ba24ea3ccc1170f161e3c47b80890b561664006838505a210fa351cadf0bd21a8c04e463b8ed228ca2f4c63b071617a42f78677022e189456f80890b5616643cc843f00220e1c2578a430f96229451986cb8ed21b2a521cadf0d1e28ce61c806318951e660448b250f311a8e35189250ed2312a492c063022d1a8e56f8c388c7b21a40c6463b8bde17cc2f487110716179456f80890f1a1e2c2d585a1185e18743518abb181e10441a28393169a00341c3863b15de18f41a683ed14862c4c5b38b1b164e1c643e6904302c207ec5fa463b95be30bc388878d0f1618ec3a08639146630c410c871521c62c6c49286b48d472b7c6178b2b165a2b7c617861d0bde17a41c5887710f242d423d86a316092cb63458b0496571d045824b29834205ea592caf907092c8e0d7816c963b080c2094b1b8b4216642388520963341540bd4885a09e221258ac6910b6d2c46311901c961f0b1421e4b098b8a3f9a583c62b0b7d2c16618892918551abe1c686ae960718842db4b0188662aca57fc5c30b96311257ec83506d52bee146819695f30cf419580110026089a57bc76916e51fe61a387f895e7085c0bd4af1801a0e1a56fc117068a18ac3fc4ad980261e6a56bc62b0406011c0f34ad5809a00443cd458f8b1e2072487d0f106a91e663cc878f0f1a1e244874ad38d16170c376876915a31b34566c8a910ed2b2e02882c503d519961e785208cc3198433285b6959320ac0b04ac78f9621bc2fc4ac580960512561c4230c461734560d05107912afe3d5883694eb06bc3f94a718e261c5480847998f321e3c3c6878914e2199c53a4abb985a30741c68c0e8e3b1c4c7f347198e321c740184ab5871a2a3a559c6290092100c1ed47f3801606520bac7f302e92ac61c6871a955f447c1b5471b8e360daa556c5c70d5d2aae004803c955318a41ed412b825604bc17180dc954f15042934aa5847e1a0a551c01303312a8627684e507012a7633b8645153721cc7f34a9987161842549c23d01992a2e21183c895132f145e1834090931ecc42448178b1e205a543c60b0d6d2a162578a8188f611d253fd01b08f61aa253ec4af14f711ec2394a798a3a11e24b4c1ed12d127d61f389f494ef0d2486f4a6f8692436a536c2e104720d02534c73d0e7215145014a6596d62da41a04a6388ca1a1a52fc2450d0529667f385b7108620d445a4a538bb6294a52bc425079129561c78ca494a706c40ca4a5187260852527c2ab039d02a612580a8949b070c525c26902dd29262338696948f07141d28610948b0f2431e8670948317641c24a3585061dda518c0130022365a516c47b1fe1249e1f38926944315d43bc4a058e7a1cdc16f876494070b943b24a0185521c2a4ffc3cd09f611da4fec48f08ed22d621288b506d527be2db879713dd27ee1f389f79fce16dc421879713eb0f2c4f8c4fb13df11dc4f6c47b06ad27a624990b4924f261c2db841d0f2e249a4f1c51d08ed2786248847693bf124c80d48b7871622da4eec3cd13b712bc4e249d985661c2a4ebc5d10b8a3d224e9c39f06b9274639d876506461de24e5c48d08ed271e2498474938b13ec23c40bd817a01da4e1c423152127062328682937f117c34149bb8cee17da4dac70b0c2d26ce1d790b49363004c4cb49a9874242d20c5c2a10315269e2ec839f070926960cf8160933f18d44cd499d88b60d724cbc5d9132d266e211836e86d3108c1b449998022359a4cbc39f070d262631a836c930f0f9c5484985a1e208524bdd0b506ba13942a485ae92ef098c0b249739ffe0f224b7c19f207525a60cd816c92cb09f40cd819692c70e4c650495b884a401c1e442c3854a0a3215ec2bd0585254e134907a928f119c06542c385860d024a0c4f701b924f613681708817102c80d493587d624ce059805e916f22dc1c24931834a058240cc22b1031249e1c2838b06a5248e17487648ea31d4439d490987ce241e80683c8920b209c439864691fb0114475c343000d232e1a185be91831bb43e588a50d9d22fe39f86750c8122de20e83c8916b0f24457c38b115b0f841ae48a7808a048408848a387d60f22450c42506dd226e09080de912f129480d40f989c203e2448c14d2149223e0a690a29117053486940b7829e02da43fc53912a521f60a6906490db014c4bd48618baa22b2073c4dd01cd03d615880f483e31e140f8427b829e09ea14fc535053d0b4e3c182d28a63053429848598f1a4352410c2ab210d1bde3c286f68de71e14379411f829a047a3b6c7810ed91bd63c286f48173054405c40b582a202d2071c14f01c503960a780e48e931e0c3a447478f061d1a3edc8210fb520564368858901b) (ReplayFast.packedGroup 6 0x36415690728b5706e41428196806300c453645a1806225ea15ec03105790d460188350859700c4165459980622d8a228c03121610dee018882086eb00c42d7434180620d021b9c6850cfe08fc1a7c1f703cd0cf6364867286730f8420e83da866718f4352432b8b862a720b3c5cb02cd0c5e4088354850319dc140428f883a0daa140c5f712d2191210cc3fd06c1085621983de806300c431887f8806300c42f48bd482f3170c3de87ca82eb14740864117817600ea082c62f058a07a207fc11f013b05e4044c7910fad018e2e2886f114a17e44b286ce8063045c56f85ab0b4200c4082841100c6022431d821881132ee408b8031020a2ab456f8063068a05d414740638b56168456f81170062041420880890ed2018a044c09d0431018e04480310b56168456f8117020a10445dc80ff042a2bb40318316842b1e3c10c86ef0f7e2b8c0e9866914b902262d585a115be045c018810508221e3c044878d0c1a0e2c5dc878b0e320cac031831718220854140821886571c642d585a115be045c018810508221e3c044878d0c1a0e2c3c58aed183208641a982818e2a1e5c3308aea81ff168408b8711068a05d42cc90e70a4d00c608b832b00c62b7c0188c4b14860ce42e180ff177218940ba80890f1a1e242d585a1067a1da4199841705022dbc10c8c49155a1bb456987e304fa03345a887cb127e21bc05985f9170e068c3e18c048063045c19580630672170c56f80ff177218943c7878d0f1616ac2d0803106e61f4c628834b07ce1ac4208821908f60d3c3cb867715d61c4c2db4373867219dc401414b834605ea018c74100621a2c08b832b00c60ce42e18bb90c4a05d42d5833d0cee1da431c8fe703da21cc32083e107d62bb43f18af70296032c1324339822e0cac0318adf1882311419c8c430e821da40184339822e0cac0318c4515be31045dc85ab0b4224a42088c1307ce1da410c432b86560cce0ba80470f36045a195c5a10e2216642908bb915be16ac20b83750c4a2b7c3c7878d0f160cf419c8333065630dc61c8a6507d60dca1bacadf0b56168420b8bb90f1e1e2c19e833906660cac61b8c3914ca0fac10c87150cee2baa18bcadf062d0dce1e5821915ca2b8c57388430bce1c7218bcc3907ce304214dc69320390a3e86f8bea82eb045c1ba80890f1e1e34009828f15720df41bc860d02ea300a147c375002600445bf85ab067a0034065859906560524044878f0f1a0ce41478c09062e0df41bc860d0536300c07f83730f46224c360837a862f0dd40098c0906720cac147801116fe2ee418b84270d390dd65dc8adf01121e3c3c685ab0b4217c4307860d022e0044082837506f223a42088ab908a22e2c6258aed042e109c52d445186720cac0b98ab9051e11422f8c11702e62ee42d58599067a0ce4195800d0022052406581cf15960e2c1ba8379159a2de455c85f10d8a068c5a246c5931a27ac042890a8be3172419c832b02e60a3c56f85f117922d145e8861f03461b1c3628ac68be31e3c3c68427152a273c2f88a9695970cf419c833306562a240b98acb15720df40bac33d067200340e7817495970cf419c8173001a073c2d5801101962ee4195828f15960df456680ff06e61e8c4498ae1084e2e2a570c599065605243c686c106f62de2566c33d06720ccc1958a88959700442cc80890b5610fc1c04ac18baa05ea55ec68f0b6d2aee3178aca957302243c687890dc11efe3c5821915ce1c5c3df46ef8f1e1e2c3774ab7910e20fa556c33d06720ccc1958aad07d62d7c1f38aad95be30541f48b6e953f0fa45484a83809a079a538c04715b129be853886282eb02241c28af902e9059e42a868f02cd28ce00981968d971a3c56686ca935f0114090807c930717cc0b049818b8e0daa4bec38d1559257e2e78fe68c73186c57f8c450cee2a6c321409d813a18e4018493ba07a1dda49bc00914dd051e0cf8146924b014c28d83dc91ef01540f448f580aa07aa3fdc04907fa0f6a3e4c41b07b91ef643789ba8f33109c548477f884a2b023a2c3e11581169e24a847481ff045c07f85a717a91d0e00983868d4707ec0b643738bca0a6c1b9463f842e40ea2f5c00b0bd517d6406825a8bd706bc01f44c788e2131a14dc089067a0ce414d45e9822e169e1a28089211d0a6e1c2800d0ff503fe3c6878b0e2217a404e86a30c3a1e6438b87150e261d0c3a2874101fe0a6c2f585a70bea40743588c308beb1e3c2d585a115be10440c68ffd15c60274044878d0f1211ec58d86e115c21afc1ab8c188b4f169c494901d1855169e80e8c308537027456f878f0f1a16ac2d0859916422af457485270206041c20b8983135e015c17e8569023e07463e880fb026d03fe35187990bd2027438b878f0f1a18fc07f8abd147e1e343c788f5011207642df40ff871617a41f087990d460d742f5861d013a03fc2b281d1013a29c460741d18d4617941c583e106ba0a6c1c983e707da2aec5b38b4d068a011442f40ff8d460e2c1f0879906ba0a6c2d384df089e1d0c3bf881d01fe418c0e845a7966a0f9c59b429b8f7a2f820e8c711071617a4351809d0f321c543a1874503a21d042f280890f1a1e2c14d839307ce2aec6188b4d0d62003458d838685370274044878f0f1a1e2c3c48c0f182e0fac358811f16361b844be86bf15d907461f0878f1302)) (q (ReplayFast.packedGroup 6 0x174c4eb4a478bb2291a436c34910d903d60ab80f485a714fc16945318a7e14c25f4c63118712e1e1738be89597013c5c345798bc22b2a266c57909992dd62ec8b7496d70c4c5b547438bc21d0a5acc7bf16b12cee1a18b3a8d8b13a4362410580a2041259fc307167d19a62a7866891eb18c447a43f18aa60fc209cc347027130f61c98354969f065c0cc81ad03562d3a61cc05507b930de174854b0eb930d6137816a92d318bc4b44c3382c630c61318d5e985f11741ae415f8852085c0af46d1864e0cd4144452b8d1e1b42294c52b0b2614a2616c89f0fe930ae26f85ef0ded30a62a2874a90b313bc42c4c27855a034c13c4c25841e05b2611cda7084636ba610c00d0731307e2dc83f306ba11741ed4c1d8ade1d8a60dc2a10ded30662ee83b48f8f426c3e34c178e46305a20fc23708b2107a60bc2f30ed907960fe81e494c3063443486a8934701241ee40638dda018a497c15902a6268c497808314c13056260847898271f7c608d063101d062e271818a8da3172c3b486d0981f18a4024840307b9303624984769817054c0aa810f17452c263488b088113022405c4a238036288a604c6fb0c19301e37d860e956b068455a4b818c3a2e02602c2a109c64332601c7650e751b5e36b8778980318bc39d4bff90c6215c2594a6f8f0a0a842718a6f0ded2ff6827883097f708341ba4bf78baa05f25fac23904211d462a1875097e715ac2624989871a26225f8c2ad01a613c407b4bef8442065207ec0fd17db151c0974beb89a6157c2c844198c6210625f4c07515ed2f9e12180cc97c3126424f837497bb0fec1ee408d884e085c0464bd9870e11748654bd787ba116c1ef4bd587ea24925e8c6270e9e1cea5e6c3490b7d2f2624a901a95e30e845784bc588f6037a5e0c51b08f12ee6111821d06812ece15b81e8975b18ac57f4ba98c5a281236fc45b0be211e436f8476974b121c85a4ba18c3606325cec6730ada0f725cdc5d711952e56317874f0e761ce4188864c972318c41608b3d0e7923e62e18fe7113e23e25c6c5d9073e18425c5c1ef02c12e26310903a970f05640a980110866029a58cc19f163226925c2d05502c12a3e1c7819f151d2e0e37d86b297031d043458a9b9536191a0e8c1d1101d2dfe37d861296fb0aac1518196815b0e4c376835516d217e2055c0ab000202b25bdc10b16f3151c0984b75874a00341c24b73807200fc235869696e300fc01c84e708d60dd25b7c5c3085240c2545c623151513361a2834708be10e2264c4cd0b2a13225b6c4530a6a218a37ac2a10de92dae2be8148841b13b427283868417151c2924207841a081c1a04205840a082c1a042d785ca0b5a5b4c79711052d9e027843307b50d7e1a28371165a0d742a4835e96cb177c2df4b6388c22d7e2b6844096bb100c107807a96b306bc00585db14a605bc59185eb832e0c24151803085eb002c17a82ad02dd0bd601c82f50bd52d5e2a7875c96ab15143ae4b5383a62b325a8c1e903d607e40f98b4f843e0d025a6c1b1055e05ba5a2c1fb16892d2e0fe865a968f175c8474b4583ce07a431c8af89683175c1b94b358a9e2cd259fc56f0e6a1d8259ec63106220c1c47a4b3b89e613bc1af4b398c620c2418088f4952f0c4454b4b3780aa18c4576817102da07a416c8b04966b19a43ae8b3385be07a2598c0550c622cae5958418965f15ac1ba84e709ca0d7a596c2cb0ae60d7c27283749657406c1ee835d09da15b42a0845d06e92c9e318841905f20e1486589cf8ad6273a592c6770c892c860fe865c95f307ec3518ae515f205c258dc21303cd2bfe00081e903ce05b40b88aed05b22bfa57cc2d915f125ce1f4897306ad2c5e162811096270b1439d4b058c6220440f38aff86062be611d834095ef15440984aef8a9a04c2576c171055605b2575c1c102d92ba60e0816e95cf0e4c1a94ae583f61a8c15581708e3b004c38e4ae381660082570c4690d092b7e0d78ad382da0b840b74acd836205b2565c01321951c5631581f9065e0c8c0f281e9009a05c40b6822705ca06c438a441980aa0f6a20ac4190b3e105255cc1f920b60b8c0b84aad8dc61ba4274870e955315e43b14aa38f5620b254ec38f06a52a5e2bc8778952b227c42a4a6d801606dc0c84a658bc22a8a52ec56d0ae611e2521c51908f128060f582db03cd27ae408811c8fe706ec3f949cf89ce0d424c6c427079924a62f08013125125ee1008969857607a2494c195125207aa4b2c3f9073a0dd249fc0550c62178400988f5032a24a60f38301054a200a485c1eb1006079a47bc30b11d315dc0a448938af60522046c3cd0f6a0232410c3050291204631888f69007090416d83408ff306c42ed86128fa706540c885b9060207aa3d1c00f0f451efe0ac8157001606bc01c47bd82b2054c3d1c22101491e6e1f083568f1f196432d82e50a9e1d2a3c6c5c7071a17dc3c5c36b0f1320d4441471d8bc20e1238cc5b90e2b1974389c6590ddf119434246df89ca1b6e2b9837480bf017c01087a70f5d1b3e28c83dc8d930c142b8810702891b1e027862d07b91b1636d8a008d3b13a438644c789ca131a33fc575061a1b7c3b0467387f62aa2334c2e90caa1d72330c12701ad18f628c84768c7710341ae4639808e079c18181e88be3150c2a484768bd301f403c82430195179e24885af81be) (q (ReplayFast.packedGroup 6 0x413c7f14a97952e2aea100c62b04020ae40f4517583362dfa8b9c247019545c63a78bd10e721c64326c3270c992a660cd8a98a2df0c4c3bc452b8b9614aa8b6c7590d6914ae310852aa2d719d433851418e9e45045e851698e9e1ae28b3cf1b20fa0d027dfc5cb1d5d34ae31186211f7d348e69186251a5541ee83d82789df7188c3108efaa1e7097487986b69a2b0fa468a51658c42458e3118ea2a2c31e3c0b8515f8d2239da849d09302c12ca60f68213165145762ba8762a2b7456c08c4acb870a2b2c865515b8b72456c37d83712227444c37050f984ba43e28adc6fb1812184c12489be8503186c140452b90ee22a429551598c5a0f7a78dc1f91279205640a86f694a71efc5294c458b863c6a5b3c6fb0d6d2b2e5658433188a2d9a8abc1fb14e5191e1f68646a2ab07ec0b851538df61b828a8c62f03d5453e20e8418a29b1bec0b8914b8d6e30de61b86b2a2930e8c341514786822ee48a2c2bf03c5294e56f8a75035e2c8c0cb816f04720c245be83408bd7294c0d8816f0bd605b28a1cb7d0061450639b913f860e1de289ec54f08352d165a281fb214544ee1108928a2731ae43589137855e1a7289ad02508e50e0e1c58382a26318b42df512f8d221a4c721512d910617da801c61f2005260e1f681ef130544ae3b186e8a2530b6413c51278c423f3a1cbc61b042e42da18dc6f706360e5a207c61b216d101e203840ea177170c85d443787ce187c45b442f886e10bc1ba48b78f2e211c45b8352a243147c607511d8c46170c2db50ef8a3e0f727f1c1a121dd2a5e54b851f1fc5059e3108166a237173c2e18f52a23319dc6d351178b9e3c5a33cc4270cf142a61ef90a907b944562198acb164d420e8418234879f0f7c1e783daa2271b9c1868aa8879f0f3c38e89cf0af14446154870ea21f109448188a0a20316540a44b858b8e4402147c28f202d2ca60d08b85165144261f68060a20344040c6510785ce07a2881c3ed0f3944067fe879ca1ff084c0bd50fd8d1a1a4c7e950fb8a3e0f7a40ac81511652abe1c78aaea1f31cfc84b50f78d263f2a87ac36b06721e72879c6eb0bf143be0b08b1b165143b605d8038a1d702ec03b50e98382099c0b550e5850a0662871c1a117ed43760d089ba955f2abc54e4f398d221a4c79c50db8c36188479a469f834a1a7a86cc38f06d5260e2db8fe7031a1e5c439902713060d4a849d0930c8943563498dc0a1a7126c1d6835aa1a3164c2cf8438a19b433401c498393061912867c5c31c29433607880f309ea00f2864c4e50951431e2c9859d098943160fa81e8881f103c1ba50c18ada2a9a85fc4af0af142f61c5841d0e3942ee31187cca173048406c50b38092311c1ba842b07b542c683d8276a15b167c2a485e8a15310c4623494780ee251c03e499f8c46267a852c2ad09d641ca18bc393034a0c5a851c15502b201da634c38d18d141ee17182e120f60cbc17182e1019601da256c4e5095942862e6818c836b06d41a047c18b8e1f0284fc59f0881427617082d91021426e2338410a1331d04393501f87ce173480f509782ca191c849c8730fd14246813862303194236203807b818601ea843c12703fe01da57dc327066a06d457d5081882217a2835c10320d541fe18886e2a0f701f42338076a0e30c041a04c4787ee311a835c2dd025941963989064a0d312dc1068474a0cb0b7c3a549858c3e0e3c4c249c38c360f9c4e146db87be2f5c36d505f808a044282cc00b032d360e6c184231b01414e1878148a0a3186c2db504b82ae055406b50458a92150c2395041847a032a4b4c04712d140fe2a28442a073165c2934c69871e31a281ac86d0a36249422d903388f215cc220503185661c3a817cad70c72089c11e826493bb27744cd483d895e20f2815c38f06a940a625384f101ad40962a0854907b940761f383c4a03303a401f50158a1e132a36fc6df07b9404e8048476a01b084c56b4b1b83da2c6a804c56b0995401e28c86cf0dbf1b7c1ef500589de11d27ffc5c91ff706847f7c7cd20863fb68278163049e05f27f5c00d074a0e1a5d9cbb304b53f9626084749fc70b1439e469f82c61a7c2fc4fe183423f76131816293eb187c4fa4db18e82191a4fdc61f13f5365e1b2901098ab187c1f3889c98a7171c1c6890e98a33144312861d1b6131466db861f1b95313e1f38d7498970cfc0f48639058d31261c7819f062d25a60ff8968988f10041ba4c45939e0f7a621caa1094d3016839907509d60e02522c61f1489018e34480628317053c0c548f98c3623e2365c6210d95107e0a8841e97d7053c60249898b8e2622046c62301190cae30d832a82f3186c0bc49878c3e261a07cc14f01f129be0a78a6e96db11245f542f5835e0bd2597c15116d92c1602a8b04965b0d0c5974af986062be2532c343165925961cd8964925324a453249bb8b8626ea05bc785016d310622d8c2e973b0fec5ce4b418b722d023e9c21f0fa524fe49f8a649653172459443698b9a0da24cdc5cd1335079631581e490b30acc42c4c1b89c6306a604c5d71811301e2eb8c0697df003c5f74bdd8c522f7261fc4a521692e961d58ba4975b07f45d64bd58c522f5237ac4e30de92d760248b5c898f15ac26345ab8bae16aa4bdc62f12f51b3e31686ce8f7b01343de47a3809a1e8a579c5cf15e530e62ea836c93af) (ReplayFast.packedGroup 6 0x620efcbd316ee0f042cd85ad065210fc3b181df084e103c5e741df868a166c2d185dd0b7e432c26085211816077c37c440f82b2054c3b488df10a90f162d48bc70c462e3c5e5815902a64874026871917a62e9c3948011014e029420e8213078a210440d8855081e2f3c8ad8bc28e5348745e98ba702b2054c3d18bab0c462ec42ea829a8e3301341a2920a8b53188c48f8ba70796211445d8ba317a60f044a6869300a22e9c5c78bcb0c560f040a981550b5a0cec0859211056e1c9c3948b070e7e1da45e781191682177438c86570b52124c58e4ba789f648645d1491f8c4648745bb891f084e0f2248fd223174e247c5d78b8f17961d3c41f90271ffa0d5c23d86b904ba05940f68bbc923f488c5d3921d16ee2e3c5e5874f0c56188c1a188cb084e0f24420883f1fbe409c825904702322eac48f8776a0970cec38c81ed02ca0974825522383fa2ef60828ba2973312945cc4b8f866e05640aa83310d2a412c5c78b5b20b609da5c7d04b0d2a0cdc19882791746055c23d815302aa486402884fb02160b145e98bbd092a488c5d78bb507d21894800415782aa055c06c8b8ea44f488c5de522580a2217a911c15302aa488a825d04b171d4876026921ca447146c029810c9243186c49052218bba2c1a90fc1fd02d9228e30f88a2a4170d1c001920aa43b054c0aa8bbd02ea2e8a905c59b02b2054c2d6920aa437174c0be49a1833e058a041c083010e268290cc15302aa0144086521787f60d72823c5db1195313621290472022189462647b781161edc0bd5215834605e2909c7af126526f61cf90b491831714460494d8b36054c0aa85a3000a0d24290810c925f06c42ed8192923f2f3c1418baa803305640ab894d123e00644de46f982b2054c37c892e80c7018c3e552118b36054c0aa85a3021a042c1628520a41f01541a38007241b05cc00a4b1d8b5a168c58e84108e370e3c2ea871a8b5316a42cd86b108ea1b6426547f1868e1fc2905c439014d482624d84a106e9481e15992058482073a3f8c0090fe12cee59d870c928313bc4a05203871a448a900c3e92001401602780ae8d3b1c3434e9004a3ff002c00983b8a3fb18545aa89fd0eb947ee27584f108e9477e27891dea3f3091c06651db832606442dc91daa3ef05a435c51f589ca152c1ba513385ca1d2a42ec347226514be1e1852f103a217428051f38b72195a8f8c465082547be1a486ba80df0b9c03791ef0b3e04ba8f7c06f0d2d473603891cc8aa7154c3b251ed85120a342ef8194a3d708f40f351cb88da472a8f4c04703f6078a0dec1f3037a05b28f3c5e114a53fb60d085c9071a0dac4178837204e3fb2838c2a320e1479606b80dd0a9a04ba5d0c5cb1741478e2ec85bea3c315042b78374a0ab415456051df81a603ca8eec62f0e79476e00081ea97f72fec220502580aa18c45a846dba04a1b6a590c62b1641476602a863103cd47568ea8528a3af194c52f510780a2441c08551d58a4a150c20c51d3848601bc10851c9835647228e8c00f0321473e2be814487e30fc42a98ad7025d47362a8812e825b033c09651cb849603228e4c1f302d9273e4e78474a38f0c2411f8340a38b06c40b751c38d721ac427982af0e19470603c8461012a17a28dfc2e90a961d2a36fc5b90dbd1b6e27286daa37b1504272856b06e9273e4e790b4a377250435b51b987d20f2a8dbcbd721ae0f7a8dac2a305521aca8d9c5c706d9273e80d89cf08ed42a611c90a89637067c4d28b1b02f546c62bd8440952f2a5c87d51af8bba16fa8d6c27302dd46ae5eb8551083546a609089469b630fb46d851a78bba3cc28a3c04b228d02b62e280ac8d97172c365500b808a402a3dfc00b0f7d2a5e3178a9695f7176c57d4ab18b8e2ac220fc787083d46460239190a34b0f0477d5131868e44c2529c00b14a5401e3169006a19f173486742f5866a0bd243dc5c910f5468e1a4908ea10f011c84350c5808e43125cec6291739045e0048116a1df014c87750fb80a643ea100c05104013fae2ec8fea955702ec55551a1a0e6037289dc34700221fc2854c113061e089a805d00b0a2a42a2872c121021542ce1568276a01742a428590b298770d1c61d42c3801e013400385bb0b7a0b0a3e1c34520150b0e3e18bef0352439418082c28f7b004c3de804d227546563a7873695c70e4c0d28ae2a1cb177c00782210f7a43948ca422583fa29ca0dcc46914bd06d62ed8bef001e1ef411281b90369467e12e80e101b941662ed81bb20b12d160238b4490bf0d1442f519da0e61674097519b838a05ba8ccc04d03d1465e00185eaa32b2fbc1108225121545ae30d8f969597013c21980111595201e1a38806a22b004488a4a99a2d62a6285bc2e504f1419e3a79066924342dc490836aa32718bc3a782030cb946463178b44a30f07f487ac74f0cb12a662ea8fe91fbe0dac54c8ac09fc70e347f188350f2e43d23dfcadf0f7e06bc59181f3230d43be31690eea1f718b487d4f218c463c828c7c47b0d7146362ef908ea317139437351898c5618c47944f6582de05c40d68204844b0a1c11281989a5f3d941f68d2ea30711948c151878fa60d028c2c6132307092434151818c4636da2f5c5db0bd545fe37d86b0a133187484c517d8b96173c7a6517b8c521a0a7f1c7ed0fee3f8a74ac5cb1d2945e62e78f44a2ef)))) (q (q (ReplayFast.packedGroup 6 0x28545088a190ada0dd427884ed1292283c15081370fc223ec07280170036244406680cb00ce27523efc2e905ca0bac4b583230b2e1f7c29e853314222864232845b1436284c3338a1f10af1cb43b147df85d20b7c17282eb12d60b246098c0a8d371e140a682c9142a136c224cc111039111e17482df05ca283417882eb12d61e140a682c9065e111c50b87df0d361f4483180fb10b604ec04080851222032c00b8857142a136c43f881d129211240198a0e90af0ba416f82e5141a2d0c5bb8a190aea287c280c723084e14023efc2e505d2111c50b82eb12d614e462684e514291a6e17282e905d625ac164880e896b199c226ca1b0897193c341444785d20b7c1728a0d05e20bac4b58785029a0b2419784d5026e1f7c07d83d320c612d408f8b6d1026015c507844d0896111c4888a1b14220334531864f0a9e1a6a25ac2e505d20bac4b582df141a0bc409b87e110ae135419185390a66285450c8c4d0b2a13b45078365096a1af435f8a1f0e5a1d82626c2e905ca0bac4b58533143214b41ba82e905ca15ac2b78a17143e135417482df05ca0bac4b58785029a0cbc3338a1b0d06193c508853d088e204c07d8c0a988f1aac3854a638a9e193c53189b30835302e5068b9385e204da589c44f103a418c08f805700b603244884a3f856a13dc8394a3d805a41d251bc54908c60dd22cdc4670b35206627b82b50e15158e3c3881883a3158c0e84a2b8daa2882514c4bf08f1289e16c8303068128961f48ab09447188c0f783eb0cee424a440c6770c3626ec32288731101282600985e1032a28cc0b7816d061200624dcd0a501b126563398bdd0b32485a4c9c48706e9263e318851f1625254624989ce923b0cbc191822703c51ede2ea8429042e1eda48dc45d06e9246619a8684922f068465b838d197124561b28eee92270a0c6f3488b833e31b23f7cb8f21691d2625e837489631fbc0b2445984c638ea18ec24b0d05053e5fc874881f31564223852e81c3038404c809b131d03864c98097141102de26785a5016e03e400b80e1147a24543c380cb019a015c44885630abe265404c8a3681c3005c26785a5029e155c070888b0b22015c3ed80cd0236288c48940e1802e16940708787147e28a4277801f0036036c4dc891b1726417c8fc40f9899e053c07c855708b2164418e895088b31f6c885811b01ca0a6450640f9899e286414c8950816f133c0a78785054202dc072810111f622cc4318557144e28f42f78c2b096203e205bc7850dd612bc26785a5002e02dc02b88911116158c2af8995122a28dc04c80ca816f005c066891708b224542998557016e28ac00d891c922b289c00d891888b3289451484591229289600d84551235245e512801b122d2fee15680f097c312544e7499d8bc215e45ec856d06e910be2b68541090e10bc1ba859913392f4e2e39202979f15f41898bcb8c5e1d8a5e3c2b9220d202631085cf127506de141817f1012096a0d9c1b3036e0d025e1cce304c632c25dec57509952ee622d8bb5874e0d725d8c57306ba116c2d04baf88ea430423c4bad869242125cfc00d068a44340e28b9f00790e961ae84050b4100f61d2800d00792eae19682ab23c92e9e2ea904d15812e8e2e6905097330b641a040198032450a5c7c01924112dde00c91f496e300648e346db80321b6a5adc019236d273e00c89ce8dbf006436f4b51803240925a7c01923c12d0e00c91bc966f00648384b3180322fea596c01920152cae00c9196964f00647b24b1d8032459a203c019080d17ae00c85ea960b00648a343cf80320f3a217c019085d2bfe00c900695f300646234adb80322f82544c019169d081600c820494cb00645a842078032081a52dc019175928be00c8b7092eb00645dc435f80320d7a485c019121525ce00c8b0490070064401496580322cb24a6c01915fd24fe00c8af892530064532491f80322cda46fc0191661211600c89648fb3006459347a3803224fa394c01912511c6600c8b2a8063006401845a18032168215ec01905790d4600c83508597006416545998032166237cc01921ad0dee00c837a86eb00641ba434180320d021efc0190b5a269c194800107bd16b61cd83f306b90f7e8de83de8b530fec0008673215e0d722d1c3fb2035166e0398be6881f05b40b7835d216a194c30886170bae13bc35682af0e150f162da8972872f032434b91ea8677187c548433786862d92198c62716c90ca62ec905c8537130453c41df8c3a16da0eec3fb0c52195a0acc68b2131055e4238a8a82ab189414d41538ef60102041c38d130101de23d9000803300645c78bcb02ae124c5cc401980ee2ed400c83e102b205545d783e907ce2d6c5e3820300fd006600c8bb500ef489c5d140198782166c0ac815302aa16b42d185a9078a2ddc00c8bb1087610940ef8ba703ba149c028810b00ee2d6c20b892b12ea020c02c8a5b03a628ba03bcbd30782166c2d185270d26054c0aa8051021625345d3815900ee07642df85c1189907762d685a318161be456d81dd03a6428c20b41df82a605540ef87d9174500665d3801883bf0b145d14019868a0f145bb85a9178e188c19b833106760ca41e588411fbe206c00c862f211e14ec21385d917560e5c544401996ee0f042cd85ad06760ca40ef8013001a2eac5a1843f044e109c57982170336) (ReplayFast.packedGroup 6 0x16242bf852d05920cbc1918137132215c41ba84ed09e225242268a0f142e1afc50682f30bde2fac11b822b1222281c04b8667044e284c3a189ea81330ba417282eb12d600d42998a19064615bc42b403585d20b9419180c90132287c07b82e905ca133c04c8a1f006a283c1788a1b08aa032413d82eb12d6053419180cd1026216c3b182e905ca1c4439684ff1431033617482e50132287c06482eb05be0c8c3b187790e5a28642ab85590aba285c5098991097610e42208145009e044205bc8571431026617482e505e2286c0648035141e039c1ba809909de28742f78394813303240738375016e0ba41728035141e0bc450d845504f60bac4b582c9019a28742f780990eaa1a6c2b08a1709d6036c3b58e38816f0ba41728035141e0bc450d8455019209ec175896b029a0b7c19682c9065e0c8c05b86330eaa1d6c3b18375143e133c0668a0d05e617945078a1b08aa287430685d70bb60a2c50586c1052e1bdc20f88b3214e244443585630aca15a450380e1044d0336267814d01f102de17482e5006a283c1788a1b08aa032413d82eb12d6053416480b7143a033450f80e706ea133c07cc4e9142e158422440e7819209ec17482e5006a283c175896b05be2834164832f0a9e152c2a28a11142a286426c80e6819b0c8c3b187790eae1c041ba40b78bca0ba41728035141e0bc450d8455019209ec175896b029a0b2419184df0132287c1b387630ef228643ab872b0d7a175c1ba88cb016e033420d8057023e1f5483190a7103a306c2ab894909d6285a066ca1906461d8c388877909be053450880f914261a6c50c85570aba285c4c884bb02921b1c21c409985d20b9401a8a0f09be032413d82eb12d60b7c50682c9065e02641ba854f0a8a28440738a1881330ba41728395142a0b7c50682f3006a283c26f82f114361154064827b05d625ac0a682c9065e16741e18a1709d6252406685650ad2284c4c8809914161b0460d8c1111550336150814d10c6062c44888fb046e015c0728911002e03321e1c5610d7e21ac46788b30eda1bcc388869508850e5617482e5006a283c1788a1b08aa03242a58b7706ea285c27885610d7e29bc4a440b785d20b9401a8a0f05e2286c22a80c905d625ac16f82c9065e2ddc50b84f1016e25221b3c5450e5a1d84604844285e3032417482e505e2287c19783230ec61d5434142f185d20b9419782f108962842178c0c907860dd417882e905ca111c50e8035141e0bac4b582c907c20d9c2b485650ac226445098a1716ee13ac50a894901b60d3404c8a0b0d820d6c706409991ee0264488801b10fd0d9e1e982e905ca03242238a1d07860dd419786830d0a18cc2f282e905be0b94506871f0e421c44175896b029a032413d8035141e137c22788651096218c41c832f0592039c1f0876914de114c4a48a1709e228541a6839507de0d9c6cb43d385d60ba4172896b029a032413d8035141e111c50e84df089e204c46483e107860dd416f8a0d05e60cbc3b686bf142e1a0c5bb84eb0eaa285406d835b069a383a073c44f029a1c8c07c855b1626284c2c880810fb60f4c073811f1322016c04c891087870cbc3ad868285e30bc42eb82e905ca235419783c288a70ba41728035141e284422780c905d62ddc2758a1506b6252406d834d14de1dac7074447865e1a1419782e905ca23542fd83c38b7e1924341427b85ca0ba446a83230f0e1e043c28a1b143e287413d82f10bf61c043b0872b0b7d0bc6197868484f70c8c07bc3750eae1d8a064c2e905ca00d450782eb12d60b7c50682c9065e164c2ca80c9142209ec07b87870f02286c50f857d0df215bc5098a19021e0f0c5ef917b07ad09ee2ca859305d20b9419684d909be134c2708a15143a285c4a486ab188e1c3c25f907306c2129a07bc44f0aaa0534589859101020f4c07389910ae215f42bd8a19143e284c391852e81930b9417482df141a0bac4b58555006a283c0a682c9065e03dc488827b13220bc406488d1088e114c2c884550899114e17282e905be0bac2ca8593141e0cbc3c387810f0a286c50f8a1d0c9e1be42b785750d0e284c0878a170bf60d941c08bda888f16542aa82e905be0b94506832d09b2137c2698a15143a285c623856b0aea1af450c8a1f0e461db2064c2c9065e1f6c1e9811f01ce015c04080c884f705342be857b0aee287c5098a170f022db43ed880e81ef0b9417482df05d625ac01a8a0f0592203c22b8a0d12d616542aa8593029a1f443ed827b10b6111c4c8808514261be42b98a1f142e1e042698590806b0bac17482e512d60b7c164803501ee203c50683750aaa1f4407d885b04f6111c5c98990888f15542b8857d0af6286450f8501142509ee3e8885b01f628342aa80e7132215c42be8a19143e1c8c27f40f785ca0ba427a894909e6287415084e7142e0bac4b582c901ee203a09dc60915c103de3ea88fb04f5039e178813a806b0bac17482e512d60b7c19682c9065e0c8c2c9859d0a9e1d5c2a58545101e1f543eb88fb0f22111c01a803301be03da01ac96b142a252401a80cd0196010c03e4035802e00d407389b6888f25ac5088a0d143201fc488805b08a6111c06d8d030e461f863b18a1e888f41d400b8037017208cc4db413785d20b943ef844714260b7c50682f105d625ac46a832f0a5a161429c853d0a66)) (q (ReplayFast.packedGroup 6 0x241a26dc35d216a116c5c7435f8e3a1d0c22d835e80d70cfc2a88343000e05c403582e3025d1356316853a898f2afc01144b58d221a347874485890a0e3452a448592c63bc223ec3ed1139115e02a8afe88ab00fc01c846b0769114e4158162889b0fb40f7909688970fa431189f688931a443468eb8888f11e423a84fb08f6400a222c3e71a29110e086882102210db61b685b688771a4c3468fc2883f10943ca43ef8d261a347ed436d906a1e5c1b68355895e2a041aa407788ea13ec03b43d38c3e0f9c5c243c387ce1dfa1d5c423223a20d44c043998c36449a1cad0fb21de10741f08ab0867320d43cb836b06720d4a1b3c0530a3e2c5a1a6c38d0726332a18fc98f1d590c663108eac86271a4c3468f8e85e702fc03c42f18b8e109419d42ef8a0e2782165cfe913350b2624a8fe4853f1a4c3468e851d763aa424a89e2852f1a4c3488f9085273a842608e8a851709ec6f34235871a08d43ce427b892e278a095c12b01b108de1c88835236508d688f91b2846713ac06c4087810e0082115c121238107862b6839906b6117421d84750a060b2a0e5c4790db611da0c5c3eb1701051618991ce8277092409bc2a50681047e16c8301058d02260f080590111046e12486070d0900a62358029019503fe15881ca81f30b1c18181e681ef18541748b3281cf139c1ba40e185be0d02066c349068640a406f40c986920d1c2b7852081732fd455d40b785b602c61608340813b0b1c1818ad68133125c23a407f829a14fc2c782d280b7092409d40358c0a207a00ec3ab2169006e17482e5006a016c488801b142a11b450d878706460b24175896b003a14e4222814d08920ba4172803500b624442308a130b2e0c8c04c405b803600d417282e905d625ac16f8a0d05920c8c03f8583013a283c231845d08d228445098a1b00b615942af8559046e287c50b8a190e5a28ac33f8a1d14160a5c177888e813b0c8c16482eb05ca0ba401a801b00fe25ac00e8a150a72027440787d5214e21440588a1b016e284c22d8a11069a11f205bc0350b2e0b9417483230aca157c2ac8567143e285c50c89910e5a28ac47b8761143a282c35e8297185502c616482eb05d20b944b5801b142a14e401a8323101e1f5c42587d510a201fc00e845f08ca284c50885650ab2016c1a68a1f14320a7c242872d0c661a5481f409d86460b2417582e505d200d400d807f0b2e25ac040809d0132284a04ec45b08be284450d805b013a08d203fc96b003a285429c8445029a01fc50d8787089101fe058896b142a14e4222846908ca283c508807f069a016c448835b16c1007650a84d909b613445078a1d142e11742348a2b1426038450d401b806a0bac17482e512d6053416f8a0d0592006c50d846908da11945078911142200742c684df09a6287450b86ab0d8a216450589b705de08cc1499082803b0bac17482e512d600d400d8a1b08ca284429e845f142611b44888597088a05341648323046a1f5c3ed8791003a164404cc5650ab202dc50f401d85d60ba4172896b006a006c50d8465142211b4488805b08d2283c2228785063e287405c86ab10b200744db401b806a0bac17482e512d6053416f8a0d0f0e026450c85330036118c22d8a0f1426032450b8b6d0fb6046a064c2e905ca026450c82df141a0bac4b5811b05d20b9404c8a19006a006c22d8a130ab2118c50782eb12d614cc3c385a5088a053416f8a0d065a0c8c3e890631192207426f8a1d188e28ac35e8c17143d006e17482e505d625ac04c8a190a6600d422282c90646284406485570ab2157450b8a131322118422e8911141e016c11b811f01fe1f5c0408791063202e400d894881930ba417282df141a0bac4b5809914321e1c01a85a50b2e11141968323019228743ef89910a66053446a811b20c6207426f84d509c6283c50b89490f5a0c64562800681930ba41728a110192287c16f8a0d05d625ac04c8a190a661e1c01a85a5088a167c0a6832d06461aac515870f142e046c831881d09a6283c1d38479094d032617482df05ca2834175896b0132286401a85a5065a0bcc391855b0192287462386bd0eda2334831811a81930ba416f82e5141a0bac4b58787006a0cb416483230ab61c8c17980f70eda1af4360828d141502663c380350b4a167c17582e905ca25ac04c8a1d01921c443aa87530e5a287c0738a110a7a033450b8471094e03e42b28c2f142503e617482df05ca2834179803505d625ac16480f70eda1af426340f78a7a11140a688cd119e418c435823509be24442358a0e81cf116c07b40c985d20b9401a80c908b6284c2cb83230ec603863338a1e81930ba41728099006a165c2cf82eb12d6284429e80c901c211c4073852081ef199c50940e785d20b7c40840e18eb20ba41728a1d006a165c1918a170fc2033626a8787006a11142cf82eb05d20b944b5814d05be283417983c30bde199c507845d142503261748675006a167c0668442813319d401a85a50b3e0b9417488d5065a1aac623870f0bae026422180c9019b18ac32d40c98c9616fa04cc32d006a169462386ab0e1e0ba417288d50e5e046201ac2e505d20bac4b5832f006a14b429c853d0a6628545088a190132287c0648a1d09de0dd42b684b51425032617482df05ca026450f82eb12d600d42998a190a7228545a1853d1422) (q (ReplayFast.packedGroup 6 0x224473691910d4639e4017835d1cde0f844a882f10d1639d2455c36113660ebc886919b038a01cc02082ad23bd22463f18e6907fa237a3f1c89110fe011c0fd888f000e4434739800d1ce239ac1e98e6d00cf18c45a2403b90fe26a43f183a1001a001c892806702e22bb48ef803a9123375c448887f0d1a39bc73a84970d8205bc8dd80dd01ea001a448c2730d1a39d2447c43d127e2b5a43fc3491cdd21ae13980de90cb17141c88afd0f39218e277801c90b718ac90f805b169503c615880f090b3004c2f08194881f07141d7840e90af0484855484b8a36014c1ec8431085611dc23c844309ca15341ba48398506486a415c5d9073e183427789bc8ce310a457982170fea227c33844db886210ac5c784db108a406a2c1c39f0b0519961a48051058a2aec0038113013e1992030d0231ffa01841ab811517891f1e0f789348ccb0c3c474447f853211fc3e380e282a316542ce8664829b05440a6890090471dbc48c870c903f069448b481d995a3c7c0d18f1490270924342480f89ee0ad438643338d1a098c19947e1885228923b6cdff04c638ba236c73116a90bf617e876c863b11b418e47df8b2e169426247db8e5e1ac23ebc62d07ad1f5616588408eb71d6c23c47d187e60dd23e2c5c90342114a3d7c62723291eb6029850f0b2e164c43683d90c52106a3cec5d115791e261398a73235a481c35b47878dce1b8c183915c81af048406b4785809e2bfa3c0c47908ee1dae25e8761891a0dd23adc4af1335022611780888eaf42d423184168dbb1cdc18386dd14411d562d991228e9b04642df85dd07791cb6211890313351cae21683da8e47173c4964583870e0e145dc85828e4315ec05190528b4311942d0471f8a36072a380c577104108ae11583da8de715241ba409b88c2026a36dc5d722e91b1e2eb86e68d8b1e244c046c194e609cc24b806901bd1afe3118cae83bf1a2c0ef46ab8ad6149a34dc3010616042a343ca27061e042a1e1c61f078502f602180bc8d0706fc0b6467f9fa61a3c7e846678c46208c327c6231319085602782148c971774260847908ea19268658bd90ada150410683748c8b172c3478b028c7f42d42094295852a038a1a7c62b069d185616c8b368c1315b422d83748bdf07cc1a08307062207aa2c8c4f30e15163e2ec86132292183a2c6c23b066a0c9c317890a8b0715cc2d0457f9fd626cc3f18b7509ca15242b98bb906e910be1cf85d909820e044de842f08f115a659590888acf0d148f1456580922bfa2b1c4ef231515762eb91528ab710941b54559932e269c1cf85578ae6136a29ec47708ea140c25c83748a5f146c1fe83f307f2014c24a848706ea14bc299c577178114be089810d05ba2bda1bcc0530a361b7c42e852f06b20de4239452f87e60fe485a848706ea12f421883808a5b0fb454e409b8136410227fc5c50d121bb45634395884e188c1f483c886770a8c47a8811167200c2190cf1b02de05c41208340810f021c0bd42ff82de00fc8ef90b485031784519426180a204d631581fd243e07a40f3817115da08ec51340fb850621ea041c6910d1a3f4202fc5c31c9e17946ef805f1d1a020c7318135191e0e4407d8e7f04c20bfc74c832107c20fec75382811d5a43ec20e836b106a2e8a140c61d031a219c443828086430bfc74c80fb11be39fa18fc2b1039d0bfe2f28e4f1bbe017c0418e63026a03ec73f82611d1a323c14fc3910755098614f8273094a30fc80d91bb08c60ef207dc05f1d1a03ec558826108463a62130c0fb0106398c02f8e8d1c9e21741ca8ead0d262e1430e8a5b1d4d03ee6ef80831cc6017c7468e4f07c203ec5398171135e34441f483ed1d323a9c1ca86290cba44cc2a2805307b903ee0418e6300be3a342e18e4f04c23a641ca8ead0d2607b431080fb031909861f483e71a22083c753425f841e26ba09ac0831cc604d46b887f11d32017c7468e4f0096002400385bd068639fc5a28d1107d208c62118ab0826b017c74684291bbe020c731805f1d1a170c727813513020e2c1c68e7f06ba30fc14f8ea907c20d0c0288f1b000e296c753877d06763a6448f81ed17020c7a09ac0831cc620dc827823103da04d2118c0831cc6017c7468837209e20bc07d813582da2c8c0cd8af31cdd03ee4438ffd03fa07ec7538d112206186c33b8e7f0a5a1912041c05f1d1a170c72784ff1cde014407d8ead058a041431781a903da35c42148135191e002c35d808310ba20d474c811d223a0964470413587221d3449840fb9c9e13fc737805f1d1a2efc5dd85c30d2618843e5818d1fd21e9c43790270106323c0d283911262058c2fb802323660dac1188253049e097c13084d70abe038c3e2810101f60c84214866b0cce04d417f408380a2002c35d82c310ba0d0c6b88e991cfe109404144ff9c9e13fc2838eac89ff170c297405f8b86393c27f8e6f00be398c2838ead0a5f1a4c3108ffa8a0f04145948aba80bf377c27f8e6f1c9e014442f8c8f03460d142e1800714b600447538d710a0e3aa4346805f129a186431f405f834607b40fd8d110166017c73f852d12662e043d78ead1fbe43fc55d452d87c20fac46f8e988a0f39bc64781a30bca455c1398a7302de34440f681f30166073c15880dd094a39fc02fc39307da017a280c25704aa114a27fc0131c9e0d1487344e187d2) (ReplayFast.packedGroup 6 0x45fc32b870700e20214019414d8e7615bc39c408588b6182437c87ae80671d3c358812d0e0e45fc31380330ace2ef480487ae806704b408d874f0d62189c01985ff0b7d01c6313807080671d3c313801f0d6245a415780330e72075c042403388ea45a43a786b1055e007c019814d0c4e195c170814f06820c1c3b9873b0ea22aec291414f8e9e04b48bf801f029a189c32b832704121de42c985970c7d0536096874f0d621c1c313865707ea0ffc1ba81458a260be2096c74f0c4e195c8b486b1055e04b4386880f238616540a2814d167a1de20a6d169003e0b843a786b1055e42d405a820f00ea036413a4145a2d21d3c35882af0c4e195c09691370e1a16742ca87af238605340a290b5016a290c727414d8f5e1d3c313873922d2007c35882af0a3e0af485a82090169051620184750a4504b63a7862722d2007c17086b1055e04b41a0813b8ee20b0439c412d83ee007a08dd169003e1d3c35882af000a021205ac59d0b4a104a054c2450d0902262748bf2810b0b8431381f706820b0439c803322a101c62c98543228100d61a1834508c60eda019c3110061007e01a86270e9e007c39c86c90f5d007e01a801f00060014313874f0cb21ac48b482af099a05145b58033057a08fc05440338e9e419c313875100661cea01ac74f0d62189c32c801f000645a4157803500e21cec39c856f061a1b5a038c2d906022dc409d91ec80b3150c2b58374806b45a43a786b1055e419c3138659003e01c402c803480e30d141a384650c4e1d3c04280710e7202242b684388113000c00280af014e08f4513407188ca0d1c1a1854308260d240018005099a15bc39a80a70a4601c40854085800600143d78bd1099a0b6418380af014e08f41a0405986920d1426484e917e61b543d74035a0ce189c3a7865908ca1ac401a805922fe1c1c8a0854306e901fe32c84651025016600f800520ce189c3a7865908ca0dca01ac01f0b76419c313874f0cb211943589169055e00d433e80590a2e01fa01ac595006a1ba4386407f803e0d241a283470c4e1d3c32c86b10d2a1c44302811d029d01663d78bd10ee62e6200fc627003e16fa01ac595104500ce31390670e9e196423286b10ade0dd438386fd0c9a1a1200fc6270e9e196435885fb003e1cec39c86d311c5007e3a786b10c4e19642fd85c1003e12bc833846507c200cc23a803509ee203c36986850bba1ebc11f824b0a8618241ba85710a2602ac56b8413187e0e2c74c8e8d1ae2188c3bf403580661d3c35886270cb217ec8338465006a0c9c3424035a2d20b643a786b10c4e19642fd9067055e0d0411f8059006a1eba02cc54311ca2b5c0954033a2d21d3c35882d9055e09d4833874f0d62189c32c8465023605b200fd0670c4e1d3c32c84650d6245a4157803300fe150c00f83750ade1ce416c811b02da09d200fd1690e9e1ac43138659006601fc842874f0d621bf427484f309ee1c1c26790670a86189c32c84650c661a5438888e30e7241ac3428229049208fc12580850a6e02245678a3b12ba27e449c897f053a007c02c84fc81132fe43a34085961605345868a3913e629ac4ac89790f060b5414e82fb102e0b4a03fc2af0c4e1ebc5e8830705b20d0433e85bf006b1b4c3868595228100ce313874f0cb21ac48b482af04e201fc26780330f5e2f4418383410cfa2364386403380fe16142c084cf22d209c483386270e9e196423286b1055e18cc34a87110a860dd42b785710ad600cc58589ab161a1d1c2df88bd0bf6232438686bd05f900ce23284cf0a860dd4289856b0ae2145c304858b0b0a0abc34a871109b2137401987471186231446388510f221e84241834b0826015c2988035025a47344a5894512aa23fc042822f016900d64b885bf006a181460c4033855e2b3c51d895d006a1d340968033002e25fc044893880ff45a413890670c4e1d3c32c84650d620abc31986950e220f542aa88d7069630fc20680350c0a1af43b787af0a2e15c42b5856d17da1a1411f807f0a721204426884f1192231c3a389ad05fa2c7a29cca6b15ea19b4586407f8b12161c29b8b0b00fe25e21ead0670c4e1d3c32c84650d62236c2a183750e0e13dc27486fd08ea16fc471873911ca148c1ea83728a6f14e429b897e91cb040c06c48e38c4e2cfc8b848db8c4e1d3c35887af17a20c1c3bc88d98da616fa46bd0670c4e1d3c32c84650d6245a4157859511ae1ebc3b988230cfa0d0246bc59320ce189c3a7865908ca1ac428984130b7e17ec342823f15ad053e46b88e511b623cc47882d50a6e13640a748d791ae134c48a88ef11da242c46c48d791c6239c46b84d112170b5429b814e920f207466281a1196d14262b6850908560dd244cc429113122fe8bf88bf1811240e2ee84c107012406288837491d3186c59248d5875e26cc8cd81c501a60102468c8df07e60fe44b2892905f1233e2b584cb0b3a149a466c38f18710a161438285068122ce4dc8474915718b428c83d685e30fec3398b9d05e1224630d86211c791f8e2ee80550c621304521911309de140c89a44ef886210ac1ba84ef0a7916a623291d68b470fac19542f1a0360d7422e8b8e8077445402a85a90b5a2f745ce86730b461504598402f808e1f8c734887f000e00ec739863b005e309201dc87f000e1f8c734803b1cd622ac7388ff71ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5441f84af1ffa28b423a49fda346393a4fcc3450b7d27ce13189a093d7067c42cc283111916ae0cf888c86bf0d7c1ae44138026177c0d886050b562164143841290b3216460386fb047e163a4eac7cd031a243c821886708f643cc0b149d190b20a04109827d02ce12ec20e90be806f09cc61f80370ea1272e5c0874107c229fa33ec273094a2d9c3c4463f8852085c5d3408f8fca0b5201ec1c516ea2e7c523803d011e472a209c4130c7e0d0433e8c069373254413c431784c60c5a399c34910260464399855c8bf7177c52981b112a217ea48bc4c1097a12dc2498921122e0dd24dbc26715d126b60ca8aa5180d26ae28289fc8787171c1c683c29353109c4c349a7842e2e224cec61f132f0f9c03b49938c3e21da1d4c3ad075126461ee8bd722791bce20d84170926121c3168b5b1751116e22d86f28037006c5ab498d88e243224bfcc230852109c7ca497985063a8247bc56f0dd11b8647b8b6b0dc1039e2b580e692e3175470d496b88462a7a4b2c19f192d22be19588af02f1238e0fe9198909707f402d47818dc24444374474d85d22d545f4465b8c52197204dc09b0831195e19782268a7b14f4287847688d311a490b43778c5207745ee83770cb510b6216874c873b196c32b837785d230a21b8c4950b4e0d6c1d0839d092a12f41ad839b06e20ddc3c083750a8e238a1ecc0530a36212c1ec49638a06272a4aec4190b322fa21cec487073a0d6a4a5c76b08ea0d741cd894b08f125662a48992928b1adc4a286b092ab119c82048858cee22124a5c4870ce10b96334875d05ca05c24a4cdbb0cee36e24a2c2e50eb924fe249847289df1774277911290c7218c48a446382e22bb489443b588c60ed249cce2303de33e23b0c4e50ec124d633b8d368ed712f425b87d10ed60e6c1ae476b897a12dc3e8876b2035212e219884a9007200c4b949318a8a1ac2494ce9f1d3a1d047514921a2721514606491b86ea102e246840a8957167c2d284aa910b052c44288e4895712ac48b49198c5e01c660080710e6d245e1cd90b48987281403889d084eb130c13a49158bb20e7c14e43a987520dd2455c7d1091a22ac48d835c92232fd48a847d187f21f42284c4190a122fa2485c5d91759241e260807087af15ac2b983d68e57013c395490583fa05c23eac7d5151501de2608077182923fe2e68ba308522bf2479cb6b05f508362f08475041a11e2478c5df182a1304106847491df014c28d86de91cf049c07c481d920e207447381a51e7d23b67348c8903463a02471c0df11c60362338c50f0ce10ffe1ff83f506e9239e0cf881c91cb068c2e485f691c70ab460241ab835606b41a048db835606b459388d984de0d0246bc5e111930d1458348c783362fba3dbc0b30f6d23165b390f922fd230e3a986b291830b9c03a80b9067d036e15582b101b522fe30d8d2a917b1a2433f4031843a088c0188a27233122ce0d0888c8d3f40f4418420d80260832056c867204e17141c981a50d3e02b242dc68f0c4a1f32426c42b109921462878503132611d22abc7690aad213e06a8aee909b0fd41ed482380aa072a40bc61f1fe20f9c482481388f2203e2eb86648fe712bc25d47af895e13ec887479f80a6147c089479b8fda1fdc58d44eb8baa436202cc4eb00b1038618180e08f230d1486140f1856241dc078478383fe011c48e407380e6292232ac2e90caa2fd2273c4e709891dfe35c865d0ef311ec3cd459b8b3602aa3b9c04521c91d8e1a38b488aaf1bb43448ad0870f004c2f083850aae0e1a3a8c4a501b91d3621a83748e8f122425c84728e6b0e7425b8386822f13ac08b455385d6154a396c1ed0b451c4610b88f88df3410c8bb46f58506174c32646e3843e0d0236bc28515111b5659e87628da72fc45fd826720ea42d2306c61323061832343c0f903d119e645980de8ce3140c1ba466d87ce3fc41a9847b071622fa333c8390506066c36686eb0c2d199637d855d0dce0c3460e458b84c6162a32fc2170cf119360cf84528c7f104c0e181bf068118262768b4e8a47010c8a8896912e908362a0820d0a4518160d88a328bf71bec2eb8c070c2611a41db45ef892a42d22c5c1a502c50bde1938686836f1a440db41d185ee07422c4c49d2375161e34488c08b0b147433245838c461cb223fc4dd08fd16060fc85ee8afb109c33345558002470229cc627230d016e02d81708a6f0904882452b8c3e4072291c013133913f62e78c4482a3054427943ef8d220fba27bca5b187511b616f846c89e7150c30444e389da28da26cc54520c9135e2ed87f2899b15f48b744c98b9a248225dc68f0a55120e8e48b1c89031bec35882e516cd10e637385750dc5104e13787591705086e10d834e85af296c003405b82da406c1ae82d700b6197a1eac85b06b90dce2ec858285fb1f7c5a142fb8dd21b8c86387df0aee13a41ba42e18c621fea0a5c5c902950b560f789a485a708f415ec639044d0a860048c20853b4614306423389ca08ca14ac765006509d625d8374849705341ba424589c60a843cf86f4845f173c3384229999e19dc66641f79cde053e1418eaa8277391c096c2831cad046e26b8294810b145c1ba403386220c0c39c401f803e00cc8b482e10e9e1ac415782450682046c31385bf0bf61a142d2813b0e1901c62ba913e80671d3c31386b1025a) (ReplayFast.packedGroup 6 0x3b4250dcee113d32f846f8492192423b92498ca1b0bc224c22c5c5c1031a409c2c58393034a27564ea8ef493bb17040c690270b160e4c0d289d51db524c63488ef6870710741c1890e92432f846fa4369871a17042db8c53106a11ec23a84af06d10e861d08ec08f83007c23d87c08bff393c2e885db1c8e39142e88e4d13d246942ec85d70b8216ec4988be10bfe12d42db8835108e392c6fd91a5124222d616888b51aa124c672691a50bae176c2e085b913ba24c47898eeb08461a4c54f8a370b6e34a47858835087a080c56b90d9013a18e4654832f1466089a498d1a50b8224c24eed1a50bb2175c2e08ef71df23b84523828310122772511c42710ab085c42a4a1f8cd21a1a4f4c5d10bae27a451d85d90bae3bdc7268eeb143e12d46fd84230306026424b84fb095e007c4cd8f0b1066210c2954a1f8bb2175c77b84230c4617042db8835108e266c86c84af195211e451984fb0c9e36222c1c9c70b0630324f4c69113d1282e0c18583013127a672685d10bb2392c3cac5c10c461e524eec5ab0b8216ec5054931962a108c3118835108e27722ffc49313d230344e383a70bfe24c40734a1b8d223b72505ca0d1415283e1c787ba93ff011c35d41b3843e06ca4f0c0130ab1174624785d08e8b129461f901b07161d124cec4e90d6123262e589a88ba3393c2e88e488f771eec4ce836a8ba323244f085d0938717344e149e1940a27fc4788e4d142a287c72583491cb216fc41e89e0940b1a4c72c49fd8d263b3a41ec4250b9a20f444c49e18b9a108c3e58a0f1fd24362464c5d113fe0d248c645058a0a27822e8ce4f1c9223244fe8e571c9a2854502868f144a11ec50d85d118aa394a50dc68f1de6172c62a4a05940a3c3250cc42521b1232672b8e4913fe27f44648e4d0d22287c2e585b7002610dc7294a118b9a1e5621187948eb720d43ad49ff8596391a4ecc495147241824cec83308f6210c4ff488988460daa3f2cadb0d611f6e77a8ca1148e1e2e3f2858a8e8f1d1c37e87da8f0315bc3c046c588461b144dd42cb8596123e727845397c2374a1f2c68d1bf10b2e1658e4887c706842e486770846288c1178d1f1afe3fdc64f83910f164372165c9fd1c9a0f8c50f82cb08a63bf477f85c9143616dc1e987971dde29441f24453859639344fe83e3143e114c2478e53077e2844332899d13d622224cec3e7069216dc50683d30f2e211c6938a9d14ae2924652466594220d243328ef091131a4c784466583420f9c33b8a230cbe282c1c98a5116d22392247ce4d1d920f9c76383bf13b10b2e1658e4e87cb281c50c42cb87c627f42298e4d1112267452383e50d5e1bec33682cb095e157433286e7061a11cc144848f065a1d748da499d9112393450f8e531c96175451548899112394a357c6930d1a3c421f2c6931e190f8e4fe84530d7a39341f28a1517c62f947818efd0c4a10847778a1b0b920f8a210c34524410f961f28a151dde286c4ce43e58c56159a1f1cb8518a6262435783e307ca13442108bfe94933fdc6c34a478d263be250dc6931e051926260866518290efe260847908ea2ebc553864912062a842cb800d077d284e1c683aa942317542e48ef093d7108c7f649d984623b0a4cec5d50c46108c3e58a9f0be2403469248cf88462aba462c68d1de922264ce8e4c8cdb187c41288890cd9205e1f3861f118a11ec40b8b970e7e09745c1485b8692046424b81830e5e45fa2f8c5d510362a62229c4531daa114c508885b0be237b242dc343211d20ae5f08dec88a7114c72b45f18be2233a229ca4713fa2844415885b08a522ce3128ffe88a739344ec91a508a6284c2e987cb1fbe0a0c50d88b30b6e211c3e58fe906863bc445a82d11b0d114e141845293b339341418453070a320a229ca130ba6114c31285aa919f125446790608be30dc424a90610be211d425e852690b728444fe8a471056174c726869110b63c0c77e86251439216e4fe8a11148e1aac415ce4d13b220ac7278e4d13d6216c1d78c8290b727ac52485d310b6413c2f7892106c22e941418a550336184c40c870b007e0104192832d0002002403982c702fe084c0f14a5597ee37c2524ccab075e17bc6fe49eb8ba6005c0cf89210bde12541c5845310b61eac8218023233e058a229c19f0ba63c44141826308a520ae3488e4d14923c0c31289eb19460ebc4154a4989262f8446589b30c3231bc34889ea93b315fc1cf89210bde393a490c6911bfa31bc31289ea905730fc6f94065971a019441589d88d57124c4e38c0d12421aaa523cec514220e865f08dea870b003457883a117620e124f5c5d313d528ee5f08dfa947311d42c1c4fb095e160a48bc917138d28465088e488eb713ec3ad48b787d222da508ca111cad28de1f38edd0baa3c04312818d0b6e3ff44238a9d14ae32a46c48a33869228347fb8d289423284472347178e2e096a515c18d0b6e3ff442389f51c9928165028ef8944b11dc467c8cf08e928861f38a56943f189430f8f0c943b068442c4a1b994a438c6504a1193fa28447274a1990be328a508ce4d0d2246942e98e4d031a16dc7fe8847142a284250bc9f51d9128561a48b06941f35945078c8294271a243478f10942327d47294a0f8c3228347fc8d048feb2a543fa4a0d87d227da505cd8119423fdc6904a07800210da502c3e71516)) (q (ReplayFast.packedGroup 6 0x2a062c28e1e874718bc1628abb1502012c456810503da084c2c283a30de3387c70985d51c0a38b440b8e3105061a44378883094d71754311842314d52a563488fa2951325ec0dc8c068c13186c7de43a3858a18bc3a7801f17a20e8c39c83b10c110e8e55d822300960d3c50681c912f5039e1d180e69503012c5ba87c301462f1c0858b7921c129fe2808fee94df1dcc0488856947705cc2ea91788a2f012c28b813f021912a62a484a8946f3f7c8138b1a94670d247fa4a1b8aca0692456c3431fe9218630d8cd68eef00442ac46db87161b6a291c9690162148a378d04f0eed15fe2c28cca806700cc51d450797c2353a1e3cc5d0afe3552019c565034a141c50d8033068615940d283c7168e05cc5198eaa878f28dc10b84250506175441888610de21fdc1c58133108e0144162811309f622b41e34a6b8be21f2a531c05f1d4929265f08ddc943715940d28507006615940d283431436292252ac9771d5129262c28e8c946f28dc5f08e98948f1d3c5c14033806628ee2b281a50b0a35c251cc345143717648474175824201140ba45078a0e1c062c28ea4806700cc2b281a5058a2aec2c28700922310944c38ea68e03286c6ef41758a3a29e40ba8701114d00ce2b281a50066161468840338aca069451c8565034a05cc5198e7f02e615940d28a330aca06940198a3b1d5100ce55d810504720b14028862f006624445e382e9029a414a51dc68d106528e60b98a331d3128de0b98e1f1467147450b4a2b8d2238c2019c1730066089a510cb7b022528761628abb1437229c3b9851720a516162c28a78942f01441628abb21520412506c2c5172a2aea019c6270e9e00ca4fec5dd211d21c6213887093e30e3c3ddc4230c461eea4f5c2631aed22566b98d790b0e35da19ec6230baa0cf444a44478c3e111a4f4caf30c7e1fdc257884708f213ec32749dd89f630524adcffd13d9111e1f3895b095e111a4eac1a11143085c3b2c6232075151639c85450ec91dde30f87cc867b085c21285d51fd23f7c40d88a1067a1dda4c1c61f144125ee2eb8b7e926310a410b85f0924f09f43bb4921842e188c4b7490787160082472c61f124d22d61ca906d15e520ce1ca86231086257a3fdcae315462b9a3edc393242915962b287db0aca1e1472747db8a3e43bc87d87fb0ca9159641985650fb50eae0cf83ab1592094481d47db9066393c0b987da90671954415c4571c9d1fee1628abb020a028c03a810e8fb7147c31682c515762e4486282268f8b0d4c1ab838b08f613e21b3d0ef06ce01d408241458836164c220403b8076051232ad0ef1576041432a898e8f830e44472434f92f60d044ba834e8a1317745654145828a14223cac5dd22611cee8d38f228e6f0e3c19c45098fa214221efc3df13791cc60cf905513491aae21487108aeb15d45d445d1871e0ce43cd45998baa3f8a2c5c2d303cd00ee2ec85a50076218a1efc4db07bd152e30d87cc898718b46078403087a080c398865c896f0ff43fd89a30b320d721f1c61b1305051621881448743290c1d084bd096e0ffa1ebc51908f211dc272862d07f60f5c45543a18c7a290c28c862d182a12f41d043ab833e415a1d0c4c30a961cec483873686d3108c4b041a59c9e02b62e883ab015a177c0d283690d263b7a1b4c3ab034a1abc2e880ad0bba291c72689fd07ca27ac4a886931dd906961d58e4d0ba202b48d285dd0bbe0f940d28ed306d220aa0d2ce4d07ca1f0472240ad87ca0eac2e88e4d0742162c8d28665034a02b477b8369146502b672685d10bfe0eac1f283a10b1602b40d291a50b8219943e58fe91fce210c2dd8e4917c21aac1f189e9116a31ba1f1c017053e1f6a056c1a5234a199405641a58cca46942f083e3145502b62e0818d06d23b4c3ca8393034a02b44ea47958b82283469085bb0f89199634886931e25162e72b86911cae0e841f283ab1c9a17448d285c114390e861f283ab0bfe17447268ecf1d9a189434789f11d860e84211897c87cb17fc72843ab9c9a17442ff83ab0f2a04b41f28a391c9a174409685ff07561e541f28a371c9a17442ff83ab0f2a04b41f2858b053e447442388350c4619946f78c6f0b8216ec45a466597c239222c5ca2b1c950f961f285df0bba3b4c1c68623084608c427083e107ce347476c80470406464c84a8edb1682423434689dd19390f961f285b5126212d41c68423046213841f083e70d2234a48c98f0a87cb0f942f186650b8216ec3118a0d0b1634843e2c9ff19411996311836887cb0d8c2f0862312620f8e4ee8c9d001a17042dd8a0d07123472096ce4d0ba217fc1d58795025a177433287c10b6a1a3450d83e31bde25441f243e38b762f841f187c48ccb1f044f588c51be209543328ef2825b1e5472685d10bfe04b41d547c597c23b9c7748255892e007a096c7c1025a09543e247c18c463ffa3cac5ff1c9a17443e087951de21a347828a0b1be91e563e087951de11f061d585c10b7617742f08ed712423c1c34886230f963f7c1418a350b56361c6528ff7141a349a1d5c3a11d8e27c4761838d07563b0c1c68423130220cc421882f1ffa1a3476587c1142d27c62e085dd0bc23b3475f83a10c460a0c3488ec7161206343e588431ffa3f7c3bb8d7d0f86346c1f489f1237128e62ef882a946f1a44519ca3b1dd528ae2f0882b9056) (q (ReplayFast.packedGroup 6 0xe6e21382170fea28d2104c3c1077e02b2014c20900510b2e165839b00d610bc1c3806b1ae642ec6b381a1208627ac0b1442f8b8a27e430c85ee85970e6c03583ef085e0fbc1e09165059510be6b38d7b116635ca1dfc42f1ffe29fc0cf922519210e6e1cd898d077d0e6e1e0916507de01ac34e8d791aee359c6bd828304c612ec37a84af07351a7603582cb8b9e05cc1e082cb12760a0c7328921244a325a1f2c62523010efe1f283bf00d6173c1e088bf0b8a063481385ef1ae635dc7f08d66877f0f9403585cf07de0f0445f83bf1ae635e46bb8d751ace35ec3768741066510be2e985c91d5d0f961f283c100d610bc45f85c50bde35d44cb8d6a8bdf173c2c3c4270b0d1716349868d1d75161e4ee901087cb0f04035838507de22fc1f283c1117e35e42e78d751ace35ec6b58645050616ac503885f18bd0f961df806a870b29040328863070a0ca21dfc5cf0b6e3f9c0c68847113e409c49d8283049e399475a8165084e085c522439b9fd6317a1c3c6930d1a373a1c2c45f12290e0e74385871d090dc675a85871d650d7e3478e40862f0e0c808425f84be3da43478f6a84bf1a2c3448f6c80d7097c03585e123450b2624b895304e61a7435b406b84be23c400985e10bde0f0427f82c9077e245c1c28735062e02b46e9907d092a0dc4839806b01b10c5e2f0838511e213fc00988fd062e0e1c6f38d4f18da33c46f285c501661e2c6ea818d14120d7c3d28710870f004c2f08735070a0e1c24a839b0bce0f9227fc6910d263af21dfc8f1002617841e0858f1cb202b46e98e571c9218945298ad90b8a320c47283bf0726394c1f48d050d82309427f8e548b1f014456c43bf831a3ff454890bd06a50c5e1e091648593097c00985ef068a439c728425f84be1614723425f8bde0f0418b858f0bba130460a847509f6375c23d82c9077e375c73c8e690c4a480480090031a120f8412f8e728b1f0c5c3998dd70b1e2f8438443e58e9211d218bc3e50eda13043258475001a375c23d8495013239a472d8c87062e39d23b6c76d1ad11c2631987088edb1db45f08dd6920f1a443468dcc8e23066c48346058d221a4c7eb44ff833613fa2f7c711055217642f7834b14361c4415485ef0c0a1c441a586330552457c3844a9984e6293424b8589234117be6eb8e69073e17ba302c7110552163e73982611c8d0aa600985ea832b004c30285d9036206541848afb051a0a8c154816b03fa163a455c70b0c191cce34886931ed900f61a2800d007a001a388c5e50e2217648d144df890e22aa18dc4df0635179e2ce85e687c7170c1f143698b9a0da2324c5d70c9117ee39984788827104c2fd474d8cd21d324aec95d06b9218e2d2886286ef0fec1bb4747808a46a217bc32505ed06de2e981b68cfb0ac45d5465f89121d1a032c5d900c9153e01b867c85cb153c17243f18b9e197a175c2eb07e126362eb8a1491c718ac47148bd8a82263201bc0372359196e1fd865a90471af445e46278c62208a29bc62721e90aae155853685fb11c417e46058bb618121bcc37907b1230617391d2909f0b8c427403382b600ca1f2c3c111822a640098a8107c92a663888e709503014447548c18e2239c475888f1002618941e083490d260f946b98e811f7e437c2138a9f1a251d963158e348e231d9438888c0948310bc2ec895100ca12f42d0c39f0b42274a48ac5d900ca24544df83350e1523063b285d91182286e260847908ea13ec23d8a15119339a48018e72918335a43b6ce790d2639a43128e770e12109c2e58167153e084c56b8d088ecb0f041f280130692439a3a7c1ef03151cc63228e768e230e7c85a84951bad1c266b48e691cee232473945e78246179a380c597210113261c684c88de300cc73146c784262aec727457f884e1c42266c26b14790d3e37f86b680670d3c019870114350eae0269150874712bc04c434f80be1594174c585034902e67fb8c72814733f47fb8c78810b215c866404b809622b2019c0a305d20d3c0198a1b0746021408281ed1576084c2c285d50e62337434682630c461ff2051c2e9069e00cc50d83a3010a2aec10985850e120d142ec8b07020a1f0c05180b8869f00cc50d83a3010a04140f68abb04260b142c286f10e9e0ba41a785d50e62330c3118cdb102e337c14186910d3d0d3e3178567020a07b455d82130c46173c1d5857e85d300cc50d83a31576041404281ed042616142b282e90e62334a174c62f0ace3e4a042cabb04460b14082862f009602143b2834f12ea1b1c5e382e901cf133439c40a38bb200440828abb058a18bc0258bc705ce028c0888a41219614340734765820a2aec162862f00963fd4042897500620ba41738c010a1a0332042c00900960724074876500720ecc1d880970216438409180848ecb072480c474f9576088c025874f069e28341358b828de3012c47584a5112e027c00f88c102151b1e11186fb151207241bd88c312e90e8e50d83a30d8e18bc1a1810503da2aec109858523c6384c3988c768d8f286c08281ed006616142b286c70eda1bc2384cccb1f42067c34685cf0ec91bc62c285651c3d1b1e08281ed1576084c2c2862f0ace1bc431785671576088c162804b0e9e007c5e8834f141a46d417e87090d8d0e8e50d810503da00cc2c2856507462a043b6ce2f0eda059434685cf2121) (ReplayFast.packedGroup 6 0x3472743a18d263e221c0c97507550de60068e6e81cf0b1455d81050c5e28345fa8bc70ea6039a1acc00d1cfd0c5e1f6832a8597188c54842c9801a22dc6a142a98d223f32149c6911f0d09562e185cb1ecd08361658e3e832b1eac3e6412d8c463d52035c2d71cb5018e1f68ae6801b2b54031800d00d60de46b2406b80c604b46b2406380d6003403183590ed6252c52189c707de11341bc813b17c220246f6406b801a018c3b58a4306f23962031c00d025a0e0472b800d025a01ac03183810cca391c1be8e58825b003402a8631025a146c1ec88ef10da2f5c5a284310886154420d837514b641a2031c00d070201ac02a8631025a1e8c1e7819500c6084c20e866511ae083402a8631079e10743d18213002617841d08f0711f23c2a106cf0911f23c3207cc0550c62476440883030cae03e2035c4570019018e18b800d801a01ac6b7400d801a01ac524400d8552018c106800d00d60d8c2e78255052612f4324898d182a11d44948e9f1d3a13ec23d86930e46202443a8879049a1aa212ac063041a0952154c3cd041b28e40064063801a04b4154806b1cd90036035834506c6018c1068453052613042ee8b07059239f474d8ea30c9611d42e4800d08f6323461e87970b0d130610684bd80d63a82229c06b041a0d8c1498a791c990b26751861d1d390a6e30e8f7a841b018c1068255825a01ac34885d3146a3f7c3e588bf04c23932106c06b02f31614726406380c601ac10681791e763d4c88d8f591eae188426086930b6e1e5c3258475001a11ec61e8cba841b018c03581791eae0a6c726417980d60d8c149820c80c7018c0358e6d025a01ac1a285e123ce39f47518e9b191a1a3c1c989d1033605e45838e9c80c709540358e6d00d61a442e5812d068a1784009820d23ce42142578e7d1d363a7c6468e9d0726186c031425580d604b435e8e6d05923772096c12d04aa16b43b5885108f10d663b5894b14860fe42d684ef12060d6429e444d8e8615e421888448893146c02981ca87ab23bc09c43d184c61d0422643cd80d63a8a1d0c7a30fb2084c20e8166870b23bc583431787b2146c106853b08ee12f41e884e30e3904b61c28255025a0c5c1e6899907410f367338e5b0d26391428d8c151cca0df61418808862f0e1412a812d062e35ec34986211ad635a42e78d650a360f641f089ee862f0e1412a83cd062e0f5428d83d910ba30541f0800d08921cc43cb82f906ae0df453d44498c421a4c10b85cf101240ec141896487ab18843498c3b001a391c10b85cf2076067c64143818bba130460a87e308ea143c20c838115420d4218bc3cd0c421a4c1c282551c9221740068e69062e32221e6c38504aa04b472c851b10ba30540068ebd1cf2326437a82631bd2060c75d43bf8b22183a1d0c85d1af90e1612a828b802630ea12ac06b1cc20954096806b1ade01ac145864b001a39b47519165191a1a4c18bc2170b9e25ba145c06b1d461a4c7368979101109560098345000e0144056412d85d2135428c85650c5a18f45218c15097a01c45bb842b0fae0e8424b8dd681f740f451a4077892e1e22035c28b01f61774311834507aa35ac035908500ed01ae07d85dd068a2c1c145862300d6173c6bd86930b6e1e5c4af884313ea35d207dc12d00d60a2c2e78d790d220e146ba80fb04aa353a07dc28b00d6173c6bc82830d220e146ba890b1ae6188c44a84af0f9a413c6a780fb08f211d45f08c5f09f611ec6b5800d062d0e1614586230b6e1e5c4238d4f13ea2f846b5412d825a0a2c280412d870a0a2c1e6812c870b0a2c1f2806b0b9e0efc1c28d791af635dc2ab8d72877f0a2c1f2806b0b9e35d46bc8d7b1ad60a0c1df43d58516141a1e6c2611ac90efe3478853031a12ec27d8ffd095e28b4239428b8c460a2c2ee84c100d6173c2138217182a13ec2be83cc8517188c1ea806b0c9e0a2c09683bf04aa379a1dfc449077d0f56035828b025a1a441df428b8c46193c30283d50516395a1eac64f08a601ac30283d51d0d1816327806b0d12254434886051bb209ec72444538b0a114a344c68900d51a760b7920502e11a262e98283089224ea1eac4490c0901fe31581fd07aa01fc90f435f8d120d7a327c69d0bba130403585cf042e305427d864f0afb15f442087671fbe249c374469d8d3a01ac27f83c122ca173c7f387cb113e3f7c3768be11d0e288c744469d825a01ac360869c8ddb28d46f346c189fe0f048b283bf8b9e1f2c7ef8a35077d1a7627f83c122ca18162e7818d1fce1f2c7fe88431fbe27d451a8eb48b0f1a4c2db44fd8c3e18947c643bf84c2395a104c26702dd04b60358209078216140964077989e01da165c68b1c85082610483bf0596130404c8d4e87cb0f041f243bf84121774165806b068a16fc30c8649098202640b983bf09fa161c2f7c6931ccd0efe1df8de084130824165850180d6353c6bd8d7901320a0c3f9442f8d221a4c6e8420980d608242e483bf0c463ce42f743bf8b92068428083c122ca3ffa104c06b06c610bc2ec8209077e1cea104c6230c0a0822217c4ff068a1a7430c85be85970b2c2ee83ef0bb21704035842f1ae642ec3608d931b22365431185578506155a360d04f208601ac0d0816304c620e46e6442f8bba170421789d50c4617be49d82831cc910be2ec85dd0c46082479883bf9e66)))) (q (q (ReplayFast.packedGroup 6 0x18c40248722865f18c41fe82e1134615b4197438587da24ca0cac1950bb604e20cac1311a1a01543c5834702621aec6ed87a3032a015431883850e463bc21c2c693068e1eb431085c307c606343d28ae319420e1466747ad80aa18c43918ee0832b1a4c7ce8ccb1ee2170c31081948f472f84746478b868e04c42f08fa51a7a3ea431880550f163ddc3d186bb19a11e8e3fd83e1124a3be23c5cbe11c3913d627a83bc832b0654571413182620a2c218477987d23dca0c7c62d0a3e43bc02991ab0221039e31788cb066e2aec073818f11f919862138da484e309c433045e18e623a341a285e1211d1db674a8623084e2a7a3b5c5cd119d01861f480608ecf37642c38c6c8ec3380c2d08c748e8711e43a184768eb70a7c67e47538c4628423a4c38f14f2278c3a1c4af08f61d5239dc6910d263f1239ac61b1f3d1c7e311861b1f611c76715832b1c59182631186088e23188c8b546f58c462182365c8e9156e2a2a0abc3eb02ad19fe7e689c31f0d196e21188a2893f144c24f40a98cb602a40ee46738c4618847db40df8b9a25aa066c0df0a820332324c13f0a410d5686883548b1f17342c74639904619fc3458fd4877f0efc30845cb917a203a2c7c5cb0b863e9a1d8c1bb12f60ec44d64573871a0e3c66a45018d263ab226bc3430d11121e028800d0e3d0d562b6852080db01440368112865f0b84620844085d7151c29042d3871a0d548d941e1892a140481041679cc61cc40b382eb03c2398c24384d70c562b5c101843d0c7215cc1698227065e027442b8dd48ae7121c31184230b9a0d244ff858f1b2a1a4c36544d78c46163c6ca8d8f0d26407c3ad8ba2890f1bd47334167890e0bac0f08e6302ce399c31086930ae619246c68f1912fa164426b8f268ae70bac0f08e450d26188431585cd1cc60d8c436851b124a2f541f084410ae606344ad847289af26347954167890e0bac0f085cd1cc6399c31086930ce619244be8f27131a3cac3e581671fd2084c86c84d7195d19ce0f08e630692015435d80550d26188431585cd0ce61b2c0c685b711323ff439a84af0a3624943bc84728d9715446314673883a10a44368d7c890f0bac2438673008e398473183630c621c8c72246739cc60d8c73080550c621c8c2abc64f0d95121e24380550ce5121e0f082eb090e436c349855723de398a2abc5cd0e221cec2ab80550e85155e2e6871d0aae3ca23a1ce6306c61f2c7f490d9195e1c8c64d473b8b9a18c48c4871d0aaf155c657471f8c621c8a388c5cd1cc60d8c21486491b1e015431887230e6a2e8a243c2eb1cc60d8c79680550c621c8c76742eb85d60f040f08e63090e399c37a834915ae080c6ea80ad0712024c42b46f58d26188c21185cd153e341a2f7c38f0a570fa4561448785d6188c211804d03c2173473183491fea121c34987cb0b6e3fa442390d9133632cc25789c50a55121e79a871119690bae0f08e631baa121c7308349009a3fd431585cd05d617bc39485b70c42399a2f7c5cd0e3e1cd2175c62b0306026424b85030a1e146c1ac84e90d6e1ac4135803105d608ca243ce63069201347fa81e10b9a436c2f784870b4232ba2f7c5ef0c62173437a85b68e6b0ce41c78c9a8e63161422b80ac8e531a343498f36890f1a4c79643a5939e121c1d284790a22246c29dc40517690e9625f853b074907863948e62825712544b1906103c2143c170812a8e5339745f08dd48e47146c4368bd7206511361c7844c8e3b36344c38d8e880718c41018403205d05165f482f917ae0512388c3e7155d1c260fa81e68deb1cdc64246ed89f6285a365c0f90d832fd410888f5064e0b1a344c0510d7519ce02881a48caf16742ca852086ef19cc5ce837708d21102327c63100aa0c8c1978227140114962b6909f0a49192e37e87e48c93108c2148d8c8c8b0d9c32a460588320be428a87d08b430e3c1b64591946a30b4235458f9cce1a4c41e45878b9a27c2272c51b08ee11e427284cb0ae61eb22bec0530d750a761db829c8af310741f08aae8aaf0e3c47f45518c6a436229dc3a70ec1141e17e84cb0aee0432280d0b9055a42c224fc04f085a456224cc499093e2b6c216851322b113be28d8c0c89b31bec3c3446b88522152084c05307fa048408485e908d60d7226ac48b0ce1130626c865c810f0e440d18087130104ae20c812b23f61f42255c48b0a7910de1c684371311114e1c6844d867216da21fc391242910de542890e86b318a4027842d07fe0f6a0dac263198d04c600680131cc501b615c81310219004e0098623079a06d4226401380260f3c006806d14620dca036c00d1cde02041e78013073e17641e0800d068a27844d8871d095e15cc2d0843f00da12ac37586fb211e38c43658e3280270f3c2ec800d068a004c34984370782163c0d24013801a39bc1e083cd034a0d6446b8012886f423c7b142c98d2633820dac19f0b9e29fa009c45314e206d400985e1001a10dc3f68d111ae2231c5c541b5801a188c00985e100a236ec3de8bef044218bc0cd82c91f9e1fb488e864502c23f1c7e681ed036a12f615c81e288a711340098345097a114c86f83e7001a21c441f90230f8e344225ec051001a18ac394821314e2109c68880b3072a1ed40454453801a3a9a226c00d191d10c60068e9887b328d48368870879f003453143cda44a) (ReplayFast.packedGroup 6 0x182c46f891f07c207b407d8b811f4216447e840fb8c66136c2e786391faa0e6407d460b8c721d147db424f8c66136c31c861f073e173c1278eac84eb020414685ad0c66136c2eb90fd1d5a187430582750c961d1446f891f07c207b43798fa119ba351449892128e8b1bcc7d9464b810216b4325470180aa145415f81128c9702045a281fb0c62192c72646f38b9e24b4322887909df066c0b7816d04ba07b4277443192621f2a13ac60b04ea10c2333c1f30cbb0afc1a0460b9d5a18cc26d90fd0b9e1874305824f94b23e8430e87cb1036264c43c81df108e020433082171012291412784ee8c17274c1f0861d0f3116b61b0910d00e6235226dc4a5187e46b444b82730c160b9435a4275937a12842d684db04e9192e0b681bf0e8d0e7e10485d9073e26f44e98c3f093622aa014c3430051037e31180de8933013c24c46458b9e269a1afc00d188508361af820c8c77165432545e182ce445a2d3c00921d9004e0ad80128b170d2400342558b9e09522bec2730ea10bd617a80188413070c1044575858600622a6c5cd0f7513be34589ca89bf1a4433344d78a921bca266c5cf11411236023858a881b10744be43298b261c02014d0df0c761034090804500f200a44d7427584ea0ca2204c4090942406a1e1c62b078512064e989bd00ca0b342328b8e88fb187423e446985721e0a1f2c61d08990f0e023840d087a080c80d807d0cba153416e874a803b0fcc1fc8b8f003a0dd21bbca2908850ba6827813085a7189420f428d82ce0966731800d1cbd086e2cb841a83bb003473d41bb8182215a0d9c4cd11f905261918148832f15c40a440a983ba11a40544131905a20dc1694019826200640b340ad8d26352200cc019032e0f0c0564197832e35c20ccc3e506ed065e1e181a5003217841e181a504b200640cc80510402123410d85df032d0666098801904b20f0c0d28e99084a066400580510402086c53185db037641640cb87d31bbe1734311828d153e03a45be80d71a2106661748e7e832f0a14005819703660662200c68d1f090f0e1a3840100310e8e1f68b8084b3096400c83a301590ec621288a28747096400c805523dd09661d882e900321204349800b02620d8c12c81a5023a39fc74c8425091a135c87e8fcf07860e8c7e544d78c5e2d9416288e0891b1a447554481868e100602a86ba87630ec417481310b9a39fc4888e9887c7186c71143b180320d1c2be8e4e8747176c1d84319891a1464521857509bd0ba600c84d70032002c61d81a485531a4c7db412b803a1f4200cc31900320ba40958131055235c41d18c5f0b0e368c3498752874709ec62e8d530e92169a154c31905d204c42c182a886330ba4154812b003204c418c8c67066e366c1c783a304f6355a1d1cdb70d260ddc2e6836c86ef18846db433797c2355a18cc34900a62bfc47784ef0a3616fc0c1847708f211ec2578c5d063217343de8d5286331a4c6d1838f0ea90aa66b8801985d204c400c831905510cbe04c87af03050c662c18a0b0ecd0aa61748019025604c42c285cd05520f5475186930c4222641d18760855313bc52440e78df61ac424091fc80330ba409883190c4600640738c8f0b9a39fc3d68fe90a021f2a073c4250b9a1d146ef401985d20c643118131084a0f040958363020a2aec162821f023a323c07385df231a000c470801904a62372073c5cd01ce283473f87d70f5a0aa431a431982560ba40988319065e0cdc64783770bbe04e47db8f790d2610021bbc1810b9a16dc41a87ad1cfd0cde74c8631066e06042e685b7106a10a41b5838b187e377a18cc319065f191474c42e985d20ddc19781311aee1a343a98d6e85d304c4174837707c61f6634687528f6b276c27045a794f212bc270c5cd133d0f8e09882e906ee1cc46f28be1084a3a1464a8ebb071e18943eb84e11d660f8c68b42e982620cbc1bb8e9f191a0ba434685cd0b4e3a8c31085b7106a1eb473e45a78d1a3a8c44c84af0b4e37721bbcd71025604c41bb87b51d521a341318e7f084a173431180df152206342db83e1204e20d40b287ad03da31644d78c768f6b0cbc74c44018b9a18d43d643779d5204c4197812b06ee3a64098868d0ce6173452c43779d321a3413181050c4607b43da432f82560f541bb832f025604c473f90fd191e18c402987a51d590dde0958655224243bc200851f0c5a25a41628c02865f04ac243813106c604ac02987d906ee3a9c098812b0fb23aa487e826306c60cbc68881ef02ca410c2a5c5cd0a951f6687783fd0ca91f5e212838f12111f1e1fd8bc88f7b18642d047b582ca409c85047ad8b9a10a486c47a58b9a1cdc581412b9ba604c40d283631c9e04ac22b80550c6217346418e590d2618842268e488f170d241c4476d8d2236fa098c76d0262397a3b6c00d0262398a0cad0b92166226a098c131032a35b2266c4a5187e226c26690b883c30d0c1c441958f1607840ca80ad815a17861a4868883c306543c580ad00a204c42f08e971d16376c3b683e3024207847488e7b07ce21c441f8ffd13da19e23b6cc8b0d262f843d28d0d06923a4473d876d0c562d923d2c4271a1a228c42487c68f47125c33c41e1824225440f0478b82623a321f1c0470c56086c101843d0e8e239c4a3422b809208aa0cac19502623a341f18e4a8a670434299844287c7)) (q (ReplayFast.packedGroup 6 0x3c6c097862f06920134168858b026a1e8c4a682e103e609d40b7438582f200da1c0c00d1c950cfe0068e8a81970d2424b818314e646b413991f70d6e1cbc30085be807b00f46128ab316ba06fc21580ca806f173c1d5803682ff0cfc7534037806e05fc30d8ea682ff05cc3e6904f03ee1b1c0bf433f8b6e1ec44a68d711a22323c0f68384806f00dc19ec34513f90c860b988ed20750a767578c970fb63ad214ac20502d900de01b8a62831f0b140c740b7816e0e0213ac67d039d07c678d81bd136e0d020bdc62f05821dc4066414d95662d745b18c0e81b713345b740cd8a8a1cf201bc01d04123c6c01b826109ee07f490f835d02ae44340cd83410582079410985cf02f61fdc7268d851dde20d47718a19194500de78d862f168a082400e803714e646b402981f3016e066c1c080cd01b62a5c77740db8b9e036c38888591b5634ec45a8f98819b082478d862f168a00dc53981f3016e0e041398321235a07140cd801d00a61a542f28275068e2ce447a8a970272180c1098601019a2b043fb904f0f5205341418ca3071e008c0f88a8c829b152c0a642758baa09d4141871f111909d633f8fb4829b372467287b71a9903366ce8d330f6e330a01bcf1b04120d740ab83410582033401b814d11ea084c2e78fa305061cd43e740db9b323dbc7b98f751a620fac1ec403786ba007406d80371c9d036e1048f1b02ae0d04066835d003a036c13a871f050617547f387cd1086413c0bf821315763bfc72689831b0909d63178b4501b617543048fe7108636fc7da83951a8d036e7c38f851b3a0cf47bc40cd858218bc5a387710e7a29a439c85530199014e8d681bf038a09cc10485d716ce1bec24e88c306821dc42ae87df053900ee00e8e7e806f18b428f90ef00a643ec5eb84410af6164c0868121083500765f0801d0de200740b9803700760d0c041839713fa01963468fa0807700ec378801c80770f7c00e8173006e036c531862f168a01944e9855900761204329894c829b05cc2e7862f168a3e4c69a8f9f1dde1bb481640db82e6007401b8343052a18b43ca8119029a09d419f80da87bf0e5c7464295852a464400e4295852a0eae1308e4e852b00741a1908f0bba2d1c78d862f02e600dc1cb83ab052a01344758e8f1d223434396894c852b0d0c84785dd02e60f7c55d810504720a521efcd811de615fc77843ab872e3e4a13ac04d0c5e1c641fc83f3123e0f7c0f98275171e42d427a80dd04ce00c405b83aa87bf165424f42f3808610141794397803a00cc7318397003a0d7453143a78c5a0464531435d9e3608240ab897506820b041d5433f80a60bc419f403786ba00da14acabb0c5e285c113880505290e5e1cb8a62867f43bc1f9833f088243ea1cbce4f003a00cc146836302e616b42ff4037894a00dc3c4435d894a30fc8d68273150d0cfe2c985130ede2ea20a6c9b70c5a3c6c0de88df09ee247c3be8275016e053206dc54f11be13dc48f88d100aa0fcc19f82e102de1a7415982a501b61b943b78b8e85c3099c170816d0b1a073a170c62f03e6160405b8a6885af160428980b70e79090685c86d3113508be26d861f0c4a3eaa00ecbe10039082e3498e9681f7186c729408f8996411200ec173003a023c1128240811f00741a190fd011e013416b83a6811f00740ad80fb011e3a9c78d84090e9601fa047c08f003a082c90f862b04c2241452d81fd1096066c2ac878f07c219d4339822f1f260fc46d2422f845e3612105c3a70039055e0f98682811f00740ad80fb02e613dc047820b1f9e36ec66d81571f8d082e46f891f03e6015446886311e3626dc1e682750b020d042ca8b39072d023e00e891f03e613dc78d815b01f608241ae83411dfe012e0a08700803b14040258631003a082c025805505e20d0c00e839922760a3417080551a6a3e7c2e7808f1fea332a170c04b00aa0bc400e8399051a18c42ea87cd0afa1fc4647401d94c6012c31883df241e012c02a8631096e0bc40b9864f003a155a105c3fd05c2268c3f881e10aaa08ac21a820a872f1c3c372831e86b715b48698b8f08a20d6c01680d8803b015431883af06c226cc00e83f3093614541cb86050af61c04089810d01a201040e48802803b00744ae404b80963a6231ac635187113368248af28097140402543c98062079a025c28d009619cc2e78013187e0e2c3e58fe911123a32025ce9921fa0a34339863906860b44339828d0c720f344af88430c960f240258ea5034213346b846398b9e06348138ea913e6323a1e4c6610c720f240d083e106c23e72325cdc10b9e109c2668a9103420f841b08fca8c7319146d2460b857e035c07483408bff0054540457da086413c58d404b8c4a093c2ff804b1ae1136e7cb861d1f350e9e0ad80fb1d4d0d7600e835d20360e9c5c741578346191207dc0fb1cc6055c53142ff805647920abc1730c6609040ab820911be247c78d801d03e60d0426d8975086a050c17f859a89b7173c0b986330482055c48f81ed11be0f846e08b811b79090601b84db0481055e5318d711d5a3a643bb839f04123c6c3bb8e8d1c9e3aa41d481df02ae344217fc1c5075e002417f43a98d4607ec0df8b04873f1754746431f8bc604e2120ca73235a15f4120831e84eb0fe41f983a90fdd093e2ea8a5881f7298c146863309b609d4127839f0b9e) (q (ReplayFast.packedGroup 6 0x12c0fb803d0182007412b817f0d3a091c030801d00960034770801d006e05cc025803d0626021a123c62b04e905fe01b804b03ee095c060800d003a091c30c81150c4605fc7b74247803a012c0068ee1009600dc0b9803d003a00dc189804b083e39f201ec03d00ed021e3e687cb0f56413c7f48ee5010e327a0bfcf7f0b223df2060c1f7045e05fc060803702e6012c03b838703ee1a7412b82470c3209d4628424783ee012c0068d8103ee0b9a060c1f7018208be57283de818307dc0b9804b02fe01dc00680370d3a091c30c8b4504ae09d416080c1045d09d65a281fd243e1e3c1248274848f07dc0b9804b02fe01dc78d800d006e0a4c13d80db0536073c90f824685370c9c0f982c702da08ec0f2824684f7003413d429382fe05cc0fb804b00ee003401b82570d5e1f2c7f4848505250666340811d08dd05fe0258037153205fc1c381f70536095c0cc429b809600346c085b705360b9e630804b001a360c2a8429b8c62015439b8c6082ff00dc025817f046a0a6c025800d006e188477c429b806e012c11a8619168a095c14d82c19c9a1894655429b806e03067268d23084a030212bc04b001a483a11ac619001a0144391823482ff00dc0258a9902fe0fbc12b81f7006e0fbc025800d0f9a413c51a8ef684f713dc3188055168a1a1c0f68ef51de63be41d18d2084af07dc3e687cb0b6e3fa4827827b04ae0e3c149c55b1c9909ee827863100aa1cdc12bca35195107de025800d069209ea0bfc03700962a6400681730bae05fc0fb80db0096263401b8a99001a175c09c817302fe07dc123ce4d13523bca0fbc6af086105fe006834904ad00f624b8a73235a060c04c839723ee0b9c2b58bed0a8e2d5401e8526822b0d2408c40cb801a0d2406540db8d1a1a4c7d640cb802a437a060c3e90e3501a6346869319cd019608c83ee8097173c025406189fa0182025c01d009639fa030c29b1efd012e727817300c201941d58069009607ec42b90e901820d041ca915480d301941e68261006e060487e90d504e646b48a6819b21ee036c034406585a216f478d89b706a9012e0bf8c3b00c2014431881730756098401b81f1136e253415f804b05c207b48298399021604543e687b31a224424753406180c20f64123406184c2018456a8051068a001c0b9803700ca032c0bfcd711a2220cc74c40cb806e18c41cc817e80c305cc01b826100c201960c0806521f9018613080370732098401b8061058210040b985b70f2e032c0b7869d0562037423d890f06ae0d347d783e71f8d032e01b8f1b02e6099c1748355052605b40cd81f711190186200826100a200dc0b98015000e16ec2de8e9901961894202817103da06340308d10880b014474c8f1b04ce0cf41098a6314d63a32200cf1b04c2014401b8173187618c400a83550582099c1cc816f1d5a100415880dd08f6243c23e834d1f8d100662c844d1a69091e0fd88570e8e091c0b643f183e605b411d81e280a7014c8f243df84ce19f40b743d983f6048405e8f1b15ca2c12160cf1b04120b021d5c05103f20ae448e42ff85fe05ba1cac2bf00a2048417b91e8823f047c1ca82c687531e3c1d3c6850dde167c8998b20872b0c1c556438591e60bae18a811302161dd4175435d8b2a15ac3c04355809a25d419e42e984ce09b44ba804d067a16e4174433d83d6199c0f342e9809a04d4032826704da0b044ba8293160a05b40f183270da21e1c55690310b2a2f2a149c97505c201340f981fb03b20d0409e829285c3476433388f4858325d4026815707520d0458282bf027a23d4149d0e102160d542a380ab0a42165c5f3427b82e6095e028906e846b098445f40698d263e92032c273235a29cc8a68068807b00f403240cb99c23f3c4c28fa480d31a743c482b3186d014e8ce9076806f014c22b80530b0a05cc01b8069001a231401b80530b0a05cc03484b51e364644029858502e600dc03483490b6a2d1c7268423046a032c0f882c102f61dc490f81e523ba066c10984fb0fba2b02065c68d0b6a032c6a5825718b5032e065858719c508d6029858502e600dc3468069003a3ba2065c3e9071a08d44ed900e80d3141424b827b14e646b413980cb072e1e2406e82e7025e01a4015858a84af095c174414d8e92393204ac42307ce1c6a029c053006e1a4404a8a971e0102560298347074d01960a68763156602545ae4053806e0a4c34882e100ca46b40cd805323220cf454a8d4715aa22d43b6433d80a60cf4746429380a600dc00e8f71067a0a4a170c053006e1a447da833d1f250196029803701060cf40324053a322014a02fc38d0d89014e0298037003a017c1128a7303da0b848d6819b14e607b41ae8423070a35046a1838d07ce22021c2c3e915623a921aecfb11f5e34fc1f6838d11010b867c08d331ef23e0c1f586ca80bf1a3402f8fc880a70d8c01b801d04120b8478d835d070a08948d68053038a16d43488fcd1f6a1db43eb8cde870b020c0ab8b470682001409a817a85c30a4c200805384e6291c0294037806e115c17042e985d221ea170c395006e1614006817307560e141708d81006e16148c88e4d001a0f621c2c395006e1614006835d1b0200dc1d583950b0a4644006838507b320cc69043ab872a00dc2c2800d003a3b821cbc49710d50e5601b875307090b8628285852322) (ReplayFast.packedGroup 6 0xdc0bf8063006e05cc5a2915515ca16f413c8ab905b247a43c180931fe5018e031811e80e318c402a86cf0a32468c5eb89911802135c36e847280c70e54038803700c613dc6f1406380e201fc03181f703da077c038803708ae377a0efc037048e0f8420c8be9083a13ec0ef8e0f07da340a123c5d5006e2e046f441f7837a47644088aeb144e05c2032ce0f1c6638e4558841d10da37f2031c07100fe18c402a80370d1a018c1f0841917d2107427d81df00ca1b3c67d83ed1c09077e34685d503be18743a08875106a3f9c0c687cb056e0dac1b78873117221a47ef88f51022134c392821303da1584418903b0c860a0c13f824d0be612cc40a86a480c700dc03885d500fe1a34319863100aa07dc0318457048e381463b8e2b01521cdc1c781a30c6e44b2031c037075a381463b80631be5091e3468457065638aa0fbc0370baa01fc346863100aa0d1c0328b8103da253400340658c6617547078e331902113403282e680ff00dc03f8e2f11be23441d58df883170fcc4ac824680ff237c02a81f711a200dc03f8e2d075637da03fc05503ee237c1fc891f124607b41f088d10baa00dc5c0807f1c66263c6f9407f806e08241d58dfc80e300dc6f280371bb601c401b807f1bba00dc346818b049e0d241eb82d107c609846f788331aa10f8e70488331ab9093e01b8e2d04c237ca0c5c68d0baa00dc30f818a80ff00dc6ee8071006e093c1ec81fd120a103c03f8aed216d0f6601b8de287af33fc1308cf2849f1a3401b861f049e0d0c1688d4e85d338146f785851c1d01c603880370b9e376c01b846302e22bb413c87151bc600dc6ee80370c3e1a340c5cfe719e2210c32d4071806e07b40fe80710316388c7048c7b19fe0ba470b418b806e173c1eb8e111c2633dc0c58e1d0b0a37c21ebc68d07ae380c67c8c7507c6012a1ebc61f1fce210c1ec89850cb633d2038c1fd006e378c1eb85cf03da00dc6ee868d068600dc30f8cf103160fac8168de9153613ec6ef862f02321cfc038847887af00dc0fe81ed07ae388c63d8e171c6a1a3414f43d7806e173c34683d707e233dc2d18e1487af00dc1eb8c7487e31a3401b861f1fce210c1ec865b0eb50f6632d8c5687af00dc71081a3115d0ec63498452875b18c408a80550a3208243678bd71322135c48c84728757146c297847287474554572907a873311243574043808643aa013ca77004e42aa1cac0371bc90d7634686931c810d361f58778863308ec11342e987d2108c38d4137967204da173cdfd0c3a37da160cdfd18de1e946f842b18b4a03ca054c5b708a61cdc63c405b87f602a480d91bf00b50a762e485d51c290a6e2e9897085272bbc57b901a84f70d7451442758d161d0430e8a6084af1a2c1694247a03642d41d687d0838b0714544910c846b00dc6ee422f816a419a104c95107ae0c6431e41f78c520fec38c41dd806e37620e7c00d007902d605a84a882ff00346ef411f806e376a043c6290891018e87d806321dd012e878852c807b377c01bc5cf006e012c04a801d010e0c4c043803d003a0774025403d82fe007401b804b023e00f20bfc03d010e05fc0e7803700960d24168801d046a39220e7c04b06920b4400e85b7108e35ac00e8e7d1a160ec474182611c9105fe01e8087009600740abc7f1090e392203dc04907ee01ea094c9bf13821062043c03d009600dc00e8087023f07ec87483490712223c0f88f1b0d4645544b98027072a416c132812901aa104481c847681b73a5c3128e8a810f047c043803d006e012c006809501b60d241688d0d1d1620cc6b6411f80960034043803d06920b442438e4a810f00f40258037012a171401b804b06920b440438235023e00dc77d411f806e13dc03b4087806e012c04380959e3608948fe8060810f06f401b808703fa18ac482878f221a0e9a043cfe710e616dc4238797010e07c4025834905a200dc04a81ed02da44340cd903b042603047298d0522063942060c0512289025604a844514ae33ac6bb8d7b031635d204acd0f1d3a24a4323408780963c6c61d834905a2121c318894d03da00dc27b91fd00c23f9c43984f7006e39647298d051b623952030c49704e61ae201ec5cf007a00dc030804d026a01de30d86211d6d019630c886d124a018e20e83e10e3501860b9804b00c22a6403b4061806e1714032803d009a04d4025800d003a05cc3e5886f00c239ec6448e831d0223b41c889ba80c31f3482780651e3600f40268135006e05cc03086a315ca45545a283d90336073c2dc883907e2047c14e40618b6e1e5c032803d009a04d4025800d00c23a447478c8b00c63432030c04b0b6e1e5c026813500c2099c1ef816f0562037423d83d506ae243c222857280cb00f40268135009600341a48037003a021c189868d0d26019406d8ce71fb218c404a843a810f3c6c01e820902ae013409a8037003a021c7448e851d0603041ec8e488183342c7248975160a0b840f6818b1cf9021e78d803d041225d4025800d010e07ec1ec91d91c96320c2c38e4c810f055c1048f1b007a013409a804b001a00dc0308e971d263a4468683ed170207b45828e4a80c316dc3cb804d026a01840438c83071e0d4c2228e4c810f18c439b8c8280c33c6c4ba804b06aa0b843de8753191900f62e781f7045e00f40fb80c1003a35fa01ec173006e))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0048135025907de0fb86230aea1cc47a841f7806607dc1e686be83ef059c790412d8c3604b20efd0cd16e60ac434b41dd84f21fc417a41ab8356081c49e41cf94a615d20e2c1a10f19070e6b1801d1b4506fe664801d1901068e6f4801d1d11063e76d8ed917023b7a0a5d0fb058a2aec390879e82870de4735412b892e216c07340f38a7a12ac24880f306e9047e1ee8b5f07b5043e1fb84ab15f203ce3388a288173170c2e68f48813b18ac21e8203091a421c42b809c816b173412740af8b9a45f2054c61b1eb901c62d889250af221b2032cb010805018e05c8d5480bf1a2c70c4049833e0e3c4d28a8f0fce0f843d3894f00f1010e02481210a3614ca01fc121126e1e8a01ec091017e240408640378012059a018c2dd0085007e2ea87cb111a3fa47ef819b10622aac109838b051d002600f8067003e13dc004800d003e0d1c31891af007a00dc004800d003e0d1c31891af227628ac7188e3306fa3562004c0371bc600dc0188e130062393c01b8009006228ac01f801f00c607dc0fc81c105c2244c1098bfd0a9500c6018803700120d2c00f84e51ba500fe01b801f0c6200fc7168bcd11de37da01fc03100120d2c00f803f003e00dc318805f1c2611246f8405f806e44bc00f829b0c62015402f8e3307ca31da02fc037225e007c3188055179a23bc160403f952e01c4727400980620d2c00f8063006e173c02f81c500aa18c40048e171c6a00fc71e889107610026018801f0696002401fc0710151002630d8031006e007c031805f038a07dc0f6800902fe378419583e107da10642068cf68013186c0188037003e018c02f81c50b9e07dc0f6863106960f54004803f0d2606347fe806519ee0c5c70a40659bea440c3558ce880bf00dc00f80630b9e1af401883470d2a0154318811900be385c63d8e35071e068c19c87f71106052c3e085f90cd6091426384ea80bf00c400f80370c620d1c08c834b00be0194054c18f1c9d019600f80370b9e18c402a817f0c3602a4709405f8c6201541a5807107aa00fc34982c0807f0d2c70e8d0307da0192018c03103ba007c01b806302e603cc46f891f12a206041f08b8703da07cc0fc812b006e1c72018c063006e00c470489511c5900c600f805f006e00c401f84571c0900fe00f8063006e017c01881c51c0e380470786930d56354c01f80091c9d00c600f806303ee07e40e081bd06822ce402a86310b02071401b88d111be00c414986e50dfa02d43e8405f806e007c031805f0c6204e402a8173023e02bc38c891f183e25445c3810e823f00dc00f80711c09017e00f834700c618c408c803702e6017c7048e0118e2381c7078693087d00fe00f8063007e35aa079c91f03e6237c3188055068e423c2f18a4d05ae03ca057c91f03f207cc46f83f907e618c45cd811f00be0b940e0863b068202bc3e8412b949a0d0407980b5816a393a079c3f315b604aa01fc63100aa00fc8ec88110446087415c834104d21bfc3598b55132100fe0fc839506a900260fb81c1037a00240fc874d12ea0d040a188f5060a062c0799005076a00fc21a845b23ed062e20c8be90a0610b20a1c6fd09121ac2087ce4f058a43ec28f91b1021d047e46f83f30932077c134834e816b14540a082bf021d02be02a8009085a050c4ba80ae80bf237c1f982e50c76247c0fc81f311a218c402a8205077a09a485a858106821ab459c86e4807b2a5c72740318382277c249820903160b9428786b1127e12fc59d401f846a00f4447803d00c600dc0b9801f068a00341e6805f0bb242142108249006238c4719839b1ab1017e00f817300c60f3411d803c803f00f4031803700be007c08f822f016a387470d839b1aaa384c0df8a14816b00dc01e81fd023e4434031805f045e073c0188cfb18ee17bc137403183fa070c31588e3009a079c10e89750062038461a8b210cb202d4303916c839f00f408f8063142a06fc01e8037243e09840cd89e91aa106fe0fe81c30c56238c02681e7043a25d40708c350bfa196208fc03700c600f402f801f023e33dc70e8e0107d21a4c312824d1c2505fe3498e32823f00dc01e805f0c66098409a804d07ae37bc6fa87e11aa1017e01e824700c500f611a83d9039e017c0bf81bf023e05fc02f803d05ce0a7417481fb22190ba62ea8985006e31da173c03d0baa27ec0ee41bf80c600dc5a291910b7206fc897405f879e00dc6f18037007a05fc8c886a30336017c3498ddb006e1d4c6ef405f9c1e387402f8e3882ff073c1ec803d006e05fc70982e707d6298c0318037053a1dac63b81c51456270a173c03719f50a7601b8e0482ff00f40bf811e849b00dc14e89f682ff09340bf426f85d238342c88d52849b00dc1268dd882ff00dc678403d82fe00f2126c3e708461f5412689c28493296c1b9823a838709a40e1816a837f45548c881bf064e1bec17383a323d108ee0fe921f04c205c4527824904de0c9c11d8537058e07921d1c30920fd0b9e2eb861509b108160b882e70d3906fe5268205052a05c40df88d8845f18ac2eb85bf000a04d200fc1fd003e08bc0fe8539135647c4833439584d20b9e37f914a849f1a4c3da8154849b2a141e2424784c2254472741df809a077c0f9858d02d9077e026862f03be02de0fc80b683bf0f240b841c18382292a0bfc95100c501fe02383a280c7) (ReplayFast.packedGroup 6 0x21fa018c1671e2d007e00885d50c690016008888c8007073c0018031064a0cd4196801f010a01dc04480a705460a9c15280a5007202ec113800481770d241a3852901ae377a002c077000a16f40f58ad703ce0b1c460810c814f0d140448349000616ec3738439218e1e440778a2f0392298a052c5bb0dc102260018343068a0acc15a87050e061152042c349068a16ec04281e50dce10e426284e7022d021615982b50b4d007e008808906920d0c1a283471cc63a3473f814f1d3200cc3488205003e3ab43ce82131ae2211c56b89831d4d00c600880a5069200c40428181068a3a340a7801e814b00c4042808906920d147468d710b223ab2044c3491d5502161a486f080630a3404280310692073c0018345000a16ec01980890176405c052813d05122aa417d4089810a073c00280a705121a6c0908088814f00cc042803106920d1400285bd0b7623cc05381250e120d02064c349068e16ec0644125869200141a385bb024a042c08682db00fa150c064c521019215ac37440a786920d142dd88f3006602140188005068e0afc17540898692377a042c3491c9d00c61a48e4f0062073c2348089039e000c00285bd03d21234053808481130d241a280050b7608e40e9834106120c3c1888088806300142de897503fe00c40f4408987461ba40448112840b00442ea869e83cb0a9c15285a6839f16ec0e740c78bca19dc4a480c71b9506be2d2870b0ff1016e6b8805b1aee03ec00c41438c52038202dc0190d2a07941b18d7100b6002c0d78a5300d62c8c56f8c250bbe2dcc17a8c2704f211d4075901280b7317c00881e5041208146b880c70d2a0e1c00c805b028616dc41a836b083a0854314886d1ac9016e0638695070e016c10acd6f053e35ca104cd7103ca006410485eb000226546b789d91a9d08261028c5f03ca35c46b58011018e1a541c385510f7a359420e842310da35ba103c0110b6d08162e681e59ada0f3c071801883bf07f4315916083572884088851120a5040e83e8207035605b207ec32301fa040c18a41a3835a2df40b5415b80221f2a0a6c011029a031c07d8387031a3f9c7fe884313ea35aa0a6cd6502b6068c0a68d4e83470f043198d4f02f32f2424a85e70ead056e00c8d69003a353a0a6c4950481052e6a98d5b1426355a0a1c38f0722367a07dc0c7012a353a071c1b1243d036e572915517c209e2063c00d1ada036c6b7875301b6031c07189070d22282c6b040e38d2236d2063c5b30d1a038c06380fb0b0635aa07dc0db066e366a063c0c70032177c52980db01f6053463340fb818e00642d9868d01c60d242ef85bf0cbe104c5298c690a99038e063801906920cc42ef80db1b66371c21180e31b420f9c5578c6b16b229d46e182130991038e5f08d5e81b700346b680c7041218b40ef863d08f6290c2578d6b17a635ca063c0771ad102de008843680ef0024019828c80d706bc0b740118c460042032d1c9016202da008c06500d601dc0088e6c80ef0194035808b00ed02de8e481e50e2a1b8a03bc077026a15d2035c06b02f215d4054c14b032201c683e8dd280d701541a3801100d601da032c01100ee02a430c815b0aea39b402a81431bae0bc47348e4700e239ba008c01100ca00743118ddc80cb188c0328011011701447264065802202dc01980650116036c00680c70c4a3a62063c0b7006600448b1408b802202dc019916301520e3c00880b7033e18642d88625176e1e6c41a87a90f2e43644668021004640ac1a9855f09ba2cbc47d80e302360a643264065802202dc0198e7d0c4a068a008c0a9016e00cc30c85b100aa1e6c00887370c42068a008c621016e00440198e96802301dc02a821502e601940548017002203ec06380b700660034310823b042e08140f691d90606029c113823f0116346211dc0b70066370210ac0b70c3208ea053c3030631013e82981ea802302dc03b80a9002e18640278011160210cc10a80fb014e1b2411dc1eb03d2084c0f68204816f002411d8565016e00343108f2e816f002411d8565016d08ee311823580123982117c2211505088e5a28574843b472424180b1043e0792102c0a90b622c620bcc0770c3203842ba40a7809e029c549900481f701dc30c884c816f188405b408b815218642d8879b0152067c1bf80b30116198c486407782f201dc0a580fa83ef106c08f41df8f0a15a400c41dd92a6236c14a41798e3e188c0bc88be83af06bc3df816f05ea0a8c11091d081c347240fe91d910222d4c0eb80e1035a05ac13483a883af07f43898b2083ab32fc00e8c7283832e943e88360815318840e081d501520f5472c41d581523ab20e0c0a922c902de0b38f24815302a42ba80a9016e06440d6921f015202dc0c8832d08ae07540eb81c1136e077457441d78c36336a0eac0a9016e2b940c8d1c901622d42054c0b7035206440d48457015106a60048564832302dc0c884570986195476a419189ee02de0fb80b70012188c736412d8162299205bc61903ee02dc066812d035a487c37a412d83ee186405b80cd239202c409681e50de904b68e4821f06821c5437a40b1857602c2066c12d008e0bd40d7921f001647245918adf03aa075c1a08191061a03348d681de825b1efc8c882f4816f07dc30c804d025a472411081a903ce07f405b86f514da1854574412d809a)) (q (ReplayFast.packedGroup 6 0x15a027c7c30086009c01a81f501fe07fc0f68a3f00360484022804f114e043415f813f06820ab4076889b00e60edc1ba854900f202441c485bb11a6184c40e40738742011405f80790f72119430b8057903a072482181611cb9013e012801b0242013c32b85ae809f00d40ff820316aa010c01381f501fe28fc14d80250036048406984f10a820bf429085970ae210441db8a5f0c2e20744e4896713ce27344f2898b059e14fc0e84035947e010c013829b004a006c090804510ae26bc082802f07c200f42088ad7087a0804109830312aa08f41a08093012e03fc15680ed0712043444d80350b76032423d86130302095443f81cf0529010e012812103f6223c4d7802f00ee104401ec59d0a9216ba013c121008a15d416191c903f601dc4a34025824201140128027114e043417c83051125009e0128631008a14540138107009d009e3b982bf0c622f1c285802506ce1d8c00d802723b207b40fd81f5051a00641a0803d002a08ac0848b2d02a203b485c80d7093a0d7c12e90fd0b8204f201ec773057e18c45e3802723b207d41a08291004a07ec00c828d06ce2b5c0f682b70a2a13ec3b1801b0242011400b83cd0c1603a412e837b04d642e423d803d083201e4061835b0086029c0b287e911723d740ac8f62808743f40218b9702ca12c422787eb204e21e40c685d50ba6172418d86a71f41010e87e8f710baa07248218a54807b01cc2718040804f1dcc15f82b70c622f1c28a802506ce0d1c00d8121008a015c0e98857135e08f41f083fd15f225541a08233002e1aec075860b052209ac874829b2172097415790fd051a11ec0138e7f21fa1f140e7883b105a05dc2fa4027899e029c79e87c5172e073c41d8829045a21e435486a70bda069c40087ff02021e8445880e50a621bdc3618942804b0d9c31887630036048402287f1045600940a880270ee600f404981d3215500f62cd91d8804f027c36488f4803704840228a770036146c0218025821a028417c401b81b6229c022812114ee006c248848b004a009c03c803d027e101c00683e1215607b40078497092a11ec16281fb011a009401e812114ee006c248848b004e42ac06d88a7092a125c0228079027e07ec0ec82c506ea119400689370f720f840f6847b0b9e032c1898729172e0d5c12e882d0f2e035c07886f90f3628fc30b8bc281b701140908a77003612442458025004e01e401e813f080e027c1f090ab03da003c14d8937092e125423d800d0a3a11c436481fb03d616e45e786e907de02342e780cb8392410c00681cf0196059c78e40cb934a06d40b2408d9cea00c413181e4807b01140908a77003612442458025004e01e48558773021a13cc0e980aa804f011401e40258036125c245849114ee0034090804502ea02340658027051a03d40f6810300f2009406180d706ea09742888a2907de036a081c0f5008a023400d8491092a11ec09082030822165c22184fb020623247364103803612540ba849707c211ec0068103087628ec0e78e7c8207032c00d817501ea01cc0998b6b092a1244046804502060f8414d84970242080c20885970886208427d847103d616e437483ef0b9e2c42099c497091604840228773021a0b6c288835103ea182c06981528207040c0e987728207414c2cb8203082103d6022801b091612440068121005e0dd42888a290a0e11e2013c0cb024207ec013816c8197023406540db82ca409c057818c818f173c05c40b583ea1972046c349008a006435d808d0206083c1938746811b0d2402286bb0032006c2458491092a0484194837503f600ba01fc03f084e319201fc00d07ce02dc667402f90ae119c4d7401b81b600fc00c8a7701b600fc0178121217202643d18183008a009403c82a107c247ec07a889b055a28f42b5800d099625ec03b820313c609740f6801b03ea0a34234834105da0afc17b8773026605542e7818309f602642578be100ae02340af8293016a108c0e18dc5018e07120afc15f1b362ad46d7415f842e057c214863f12da299c13f819d10f9023600682b1011a3a2a158cdad1b4e36a4349832a82ab060c27d800d1cda35a405c829302aa3d3a06dc89b024207ec82d8a7304da223c4d780db05de426a153c121008a215c03b8091128e41cc193910083cb2e5c7a08f430e820792152c59d0b2a0a8e2908442848704840228079048626ba14fc121008a229c3b985710a4216742a08543217201e401285ae807f226c85c82ad0692437c01f819521160b64537429d8e7e042a03bc04510ae009403b402f808a0654090889b06460b64017429b8242011434d8289054e0a8c06b401180220f42025c01100950a660088452852b0044190429380220cba147c011141d09e6008841e84df00441b64269802224c2126c011070509260088370848f00444874245802217c2120c01114fd08fe00885aa847700444be423980220cca113c011153d08560088864841300447ff41e58022425a0e7c0111139072600887cc832f004443b418d802206320a7c0111fcd04f600887fc824b00441e5411780221902088c0110c85042e008872681df004433740a7814e3d7a05dc0110aa1029e31884491db502963e38dd6811300442d0408580063fda03bc003000d00be08881970215000e0e78003001200ba01cc429084e3d12001c003039e) (q (ReplayFast.packedGroup 6 0x14f409c847711de13ec08586a1017304ec12d40a981522fa205ac03d006102a602a8631098207a2052c03d1bad020e2ce847708f2122c256405d8a1e297417c404b8b8204e2022c03d014a18c42248ed0807b15d401e80a9028500f62ba803d008a012a01ec5750272177c01e8181016a020a01ec5df08ae00f4403842e80970a2c318857500aa088c0eb91c914c6010c01e880708ae04a402a8631018a027407d80f71aee06344438d87009636a467791191b5a1d04088805d022d012e6ba818d10ce065c43c8ced18c2362c0258677072235fc27785f6807b18c42ba8081013a00f201ac1ad0bb600d205ac953032102ae697823b1a5a0fb47a5403993ae00e47a640a7884a0a3a021c349008500961a280248033033400c40a1873243f204fc05b06790276006903480af07cc02b4097864605ea048ca650ae9016e028805a809318ac02440398baa00e2046c5d309bd01f631885d080ef47242ef86d680af177c02b4073a39218bc096407187a6324a02dc1f90979015e0fc86d6809f05a40f1404983fa08bc02d403d9056123c04080450c622d1402a834701c201240d68a65007a00340a2846d0a0607dc2d2804f16ca2f3438681850d6605a48ec404f868e18c401e80430092123c724802f001a06b43188b4500aa075c022804f0b163c6c4a6877b00a500f602a863101c22d14247808115b200f2024c04902dd013e02a86311be20a646fa4049809218c4070848f1c9202040228b4500aa075c8e4804f0502051401e850f0a0607dc2d2805700e2299202bc28103a6064c2e085df099611d423d8665090a091a01ec0550c6200f2027c6150675012602a86310d0e42740b540458c6215a2021c5c10b7d00f60a28525083247542a1821a80730d8c4eb85c71ecd00d65a6860e805f2d941f74029931a039a013c62b0eb2287a012d2210301000e00186ba8037006c0908045004a009c0178035094200e43b9810d058a0afc29085970086009c01a84a5003600e43b982c521fa0114090810d09f611ec0178029003a00942ba828d1cda39d401e83e1024a20fc43482630d523d743a08f62807b01140908039021a009401380350942006c3b982c50a4215bc2b58597007a01f201cc02f004e23f4012801b0242287414f82bf1042165c01c8043a0b61a8c0f89172807300bc012801b004e23f450e829f104215dc2cb82b916d600d42528575053600f401c8277054e035a01cc035004e26bc1f0802f094a007400d85751ad2009447e829f057243f40908045066a251c1e6860b055e1b942ba8e6d007202bc165403d805e0a340138035094a007400d8575004a39b46b4829b11fa287414f82bf057243f40148121008a07b40fa834114be109c739803d01ae182c83c82b50bd2005437283e1171a0954165403d84ba0abc0b286e5204e2e847b04035804e23f485c889b055a28f485a402f806a009400d802711fa00bc14f82b903660484179813f01222e3c82d8194806b009c0d9801b005e43f401282c3003a39b409087c3008a043427d83691e8d00be01388fd15760b1404f8772804f009400d8121008a009c85c80d7005e287455d8969161e0b144ba88a70ee609ac2868097094e01e42d28410805f009c06b825d2172009400d8121008a00d402182c3011a0ae415f802f0b3a15242a084a3135e090c086877b21fa07b40fd8341055e00f4024402f804a009c85c8043011a0afc15c80d700360484022804f10ae26bc01780bd08220d0456b826b012e129c32b810c809f009401390b90086023415f82b905860a6c01a80d704ba006c090804503da07ec0fa82030f260d04157826b21fa129c2d284ed0cae1044086807901220e242dd86130ac60954024c1c9208605947314043806a009c85c80250036048402290ad0086080c19482a28087006c01380d7008a048401a90b9215a009415284a704e615d44d7802f013a104201ac02701ae42e4012801b02420114001808521be27fc234829f057e00d415284a704d60d040fa81ba806b164c2a08442804f009400d8027006a000c04290df00ee03a450e8469016a0a7a01ac0250036048402280350406010c50e83290886148432b90ad0b5d010e01a81ff03ea009400d8057008603b4027404380ae01243e18043004e00d40fa80ff040628fc14d80250036048402285af011a074c01e810d17e6150429085970ada15bc05586e500e6095201ec1210b5e1f0c022813f007a031a046c01b114e1dcc2a0864880af01243e18043004e00d40fa80ff147e048402282c50a2e148c3b982ad01da178444d8033007a02e2024c043004e006c02486f11cdd012601a81ff03ea009400d8121009211ec44d85af055a013e32b8341057e229a024c04f0f86010c013803503ea03fc10181ed147e0a6c012801b0242011402b86570b5e2fcc2a085210b2e15bc20886e500f2060403981c92086398c1238161103e3d6c66c80491f39015e0218027006a07d407f81ff147e006c0908045114e043415f813f06820ab4076889b14c600f63e1805700f200f43dc837508ca185a02bc7c3017e02441db83890b76184a027c7c30086009c01a81f501fe080c0ff8a3f004a0484022804f07c201e405f805700e6229c08682bf01220d041c480ed0b760edc3094073947e006c32b83b7063a185a02bc01b0742010c013803503da) (ReplayFast.packedGroup 6 0x20c531404394c62f8403783750a220504089403f8b121c348a5403d8056012c000816f0006120c10f8f1b00160064029809f0b7a001c0c385b9057e01cc56c82c3002a00f404a8384807b000c025802b0906087c78d800b00320004029809f0b7a001c2dc907702462b64161802f238a472400a803f17c247fc037804280070054001808a803300ac025806b0003012c001802b00024724136826700320d02017c04b14b6018200cc0150056006404580908033005415f8e4c800300ac02591c904da099c1a0821f058609cc00180150b7218bc3158a750032000401781db15b23a2c74d8d6f1d423a8c6468429042900be00a804b000600ac8e4826d04ce0d0401e8e4c8017000c00a801b1c99000e025802b239200540058047000607ec00d915715b22b341618947024e00bc13380d500e61a1c2dc8001144a393a017d1550095002e015804b005e47140058a62808b105c5c7901a807f00ac2ef804b00a22b6413091c9002a3c6c2418285043e0afc04b8384805f00bc005804b04e6099c01591c904da0d0410f81350032298a017c00b00a2393a00ccacd125e0a1c02240018056012c8e48341043e01dc1438aad0002064c183804e8017012c015848300320004015804b0692255c8e4800b018a296c006801506460c940398095005e47140b78053031205e42f383b900de1a04021858f00ca00fa021c27b06ea122c8fd84b9128213e201fc00d1d22003408e814d084e016a017c04b00320004015832500e6025410f8a5b00160d244ab800d23920054017803902f20afc0b491db04fa0c2c143869b022601142c783ef109e13ec103847512c22c443cb84af12fe00fc1248a51049900be0258019000200ac192821f00e6025452d834912ae003401781e7159a05b40f185b917c2061c1838aad008500be0258019000200ac1928073012a087c52d834912ae00340b4802f0b722f840c98287008a010e2c78074805f012c00c800100560c9410f8073012a296c1a4895703d600bc18081930086177c5f08066803300ac02591c90692255c00380610bd61a0400a800d023a3c6c03b858f00a200645f0809500eb0fbc033c75300cd01963a983870626029c0344061809600ac2f591c903fa0894482806115da01941d3406f882a03141dc819880cf003404a83ef00ce109c6c0405b882a016c0378229069a02cc495406f926a34e2033c00d05960d34690401980963c6c1a4800700a20f7c030801517c2105401585eb12ae00348e4862f0162141400c812f018a0ee402983970cf211bc501848b04950186025802b03fa08940ef8aed0439016e20a8add069a34e41f38d30809715d40154045806a06c42ed83bf037206bc52f4035806a2d340dc87f8807b087c060403980b603041a04031a392003c11782210b72016c0d18b04805700ac737402d88461734165402b801a39ac00a8e6d005639d45058dd6805700543ec8e6c802b02940258055002a2f8402286310056146c492808717ae106c2ce8030805700ac025800d007a18c40578115018d00ae0258055007a2bfc73c869300962f8401e8ed1040e00ac025800d007a01543188ed30e6e3272015c05500962bfc01e8a33005a03e40f6805500962bfc022803d1466193c8fe8015005a0d1c003800d0d8239ac0de82ff136e04a40b4806100962f84016803d1da200f402a804b15fe39e473a868b0c62011400a802b001a2f8451981450ce200b401c83e10832107422e80ab022a26d201cc5cd031d00c600680f3011e0dd2016c0551466121a015ca3317c200342ce85a503ed005602a804b15fe003401e8631003600545198031005600e424b807904e2036434385a503ea00b201cc02b007a012c02a8aff00621ccc033801514660a3400d86311cea01ec24580d901ba0b8c343825d007a39d403d804b001a07b4037877b00820ecc01c813c805b0154318811f00ea00b203dc03d00aa012c0068631015e0634813807b005a07b44bb402d857a079a015c04b00aa00c400a878b0c6203ac016802b00f22064049807b83ea01ec3388626812700f4025800d008a04a430b831e80f300340e59015013100c6025803d008a015457f8067002a28cc1468e79001a18c40e5810f01e602a4281850f0c9e1b5420c80c308ba117c0f681f50eba01e40188041019e034423a80930db204e2049c6b50c2e39d4063868b017d00c602a8631039604dc08a81cd05560eec15984710dc90056025878b001a00f400a804b0136015457f803d012607b4033800d0c62062c395803101e602bc05a8733039102d6245904302ca09748fd80dc813700f4025809303da015457f8be11cf20034022863107c201d408780af0f4639d412f8b811e823d2c3d28cbc8127006c3c5805515fe18c40f38093210e1a1a049c09312aa026a054c10f01e610642308264810f164c2cb85150f91011601e80451cdd012e01e8e6e808b012c022803d00aa2bfc73c86930c62081c3cb80b503da02a40f480870d0e0b7c84e877e816b003405a803d00aa2bfc73c8693032e22ec318813d017e097473a81cb179a13ec28780c907fe19c420c845f04a60a748f940c989121adc2748474816b13dc05a40bf84c604f205ec3f50cf60e745eb40a9807a39d4022805515fe39e4345804b032e22ec0e4880d0c6207b40f482b701520f841fa81cf08f6)))) (q (q (ReplayFast.packedGroup 6 0x341a48ff5006a322a01cc001006b067c120403180360692017c5cf000100b60c68a3702b500a602a8631000206a400486c10d0d005e00081a9001205cc2ab401580aa18c400081a90192062c1f08b35231e0d5a005c00100aa18c40d483a10b3243da003cddf0007001c00080091baa00cc00685cf0006003c00b8015001638e470e8e0f1c8238a4721898d0bf6108c71e84af06de3fa4336400b802a005c007800b001a0d24003800100123754019802f005a385470c8e1b1c2226340148e1708f60f9c7f88817104e07bc4218cf710e2018a016c001001237540178015002e002c2e780331bba00b463f912f05a6037c6b080851a0100b60008007001e005c0178ddd0016000c2e78031131a00b471d83e7049d00c61a4869305a6037c051814a805b000400b80091baa3774019802c805f005400b800f000600340038001001237540198e071c02382c7018e0d005b204c257869309c100560018dd9005a005c0058001001a173c1a48007005e00547088cf70736018a00ac001000e173c00b802d005e1a3c1378015003233f200ac01700160054000402f8d1e00342258e211c220064137402d800200246ea8001006637a200bc0550c62000c00b81cb0a3637ba00bc00100123754019863100aa005c0e5851b1bf9005e000863100aa005c2e78693040e0ce401680071bc100b600085cf0c62015400b8019022a379a00cc38b0d26056c7ef81971152053c44f87690506023425d867506ca03ba00bc00d0396146c6f8400f801a376c00780031bb1003e00085cf00123754007800704c602fc0f680170c6247644088213056e06dc6f383d5022a37d200bc0010b9e00246ea800f000e005c05f81ed032e202c00082630012006471089390c5626340d28e2700a20a0c5d9401981be33c200bc001001e002c00ac5cf001237540198c6d1bd2377404282d31a9d003e00080091baa00cc3458de8801700042e780091baa002c3468001033e06348138fdc801700346ed800b000200246ea819f0b9e003c0018001001237542e7800b0112382c0038e07069200cc7068119102618c425784e11c05003e00082830009002e000800300123754006800700661a4c71c8e1d1c1e39041c78743225e172c014400380062544000800d0b9e0d240048dd50016003c00b82d106c20f8400c8015075e175c1b08001006600644d98549131a105c2328611038e183438182cd001a00240b9802d00a200bc17e803106460afc57b82110356078a018c289225500be028837700da0524577402d8012069200cc05d03810056019820d029e210c44f8015078e00b46ab401590e238a4713846b1c21003e00080091baa173c001800b001e00cc4a8835c801f00044a8834b001a00cc0a7889f002a003c08a801918fe0754640846b18b9003e4a88001006618c400c800f18b900660ad8fdf031a409c0cf8af3186500560268cf102b63f7c0c69027069600040198015037e0b5458d862b1c7900560c6902712a2000400c80150c6200bc0cf82d508b2058a017cc7d18f61d3c63a401582b63f7c0c69027002a000200cc15b1fbe063481380010c56005658d8c6c8017254400085cf000e00246ea80331c7238dc67e868b031a056c8138fdf001601344568c7905aa1d9458d400b800200246ea800712a238dc00685cf006638e43458e15002a356a001c951000200342e780070012375401980030102002c71c8e151c6e1a2c00ac2791c42121c6e9400b8006254400080091baa00cc1e1800d0b9e00541b089b3043237a41f0847b0032109c005805f059500667128e230d162e0413a815d0c890056000800301020784006920c801f25441a5800d03aa320463e825718e9000e00080091baa001c2e7895100660f0c6f080031ac635dc6ae868b1862063413a902708f6058c4d9888a8007001c6f08047115a31b4023840b174a14ec1ba8951000200246ea80330b9e000c10683a51ba5000e000818d02b608fc8138fdf04fa2c6c2dc80031225002e4a8887104f2210410685d704d1001e00080091baa06842e48033000e002c0be904f001d002e00080091baa00cc00381a10016058c821800f8d260d740bf8951001a383c0988e1c80170944003c001001208246ea4003945212fc47b40018002377c0078003001a0d24000802b002a001c1618051003237d46f88e4d00163542007c003001a00040158015001e00646ed8d4f1bba3784005c5c704f1000e0018001009600ac07181b1159a2b4c0b78dd9006a26e2001c0030056176c02581b117de038c0068001002a376c6a78ddd1bc617342234003801a0d24000802b002a002c00782d11fe6000c0178df11c9a12142958cf2805f00ac02580810092003c1a482d1001a000400a8585006237a402b8ddb1bce377427f802f042a01c2005c349000200ac02591c9001607ec4ff807f15ca07746e9821f0071002e00c800d069200040158015001637d434480028017433c005803d1c22109c6aa403d869610a40a5402f9bb6108c6ee4019869200040158693003246346f440198d2244bc2c28dfa801708ec708822719ed000e7108e1519fa17bc63c40018056012c83e802b0096120c10f800102e205bc78d800300e62b6400c800b058600bc8e291c9002a41dc02982bf013e048c2de8007030e00f401f80430b4a16543af804501fa) (ReplayFast.packedGroup 5 0xbc008803f02b600b46328cc5193e23bc1344011800600140ab400f801e000c02a8349000e3fd4000801d000a18c40d48035005e1a4c18982971992026408c879b095e08dc7c5400f8006001402a8631005e00b402a8349000e3fd4000801d1911001600180550c6200040d48035005e0d2403e8599001e00147fa8069040e007c19c8ca51956006408a8ca8800b00d400080030c6201542cc802f0022007c7288001005e00d40018005001e0044318801f0482066c02a807d002a081c19c838b039220340ad88a50352045401486df004e001c00b8475017a1352014c6130c221bac40c91cb0082329c654826304720a0c38b86cc804f000c287802f006a00140088631003e015410383390716056c7f484af06de453c00081a902e609040cd80f9002e16a41ff84e90c2d007e0ad8fe910da249428d841d07c20dbc53e81ce802b00040d48e588023003c00080030c6206a4050400f8002000c0d4863100aa003c34981cb0a363962007c00300aa18c40e5851b0a1e140c0028035005e056c1038fe90f2e001c04c8497095e0dbc20e8419001e0044014909d0029004602a800103520d64013899c801f00040d4817301f2005c334899d07fd0016003800300aa18c400281cb0a36143c00081a9006a00bc04c84af001e056c7f4836f083a10641fb8af900b208cc1388c4a801f000c02a86310396146c00081a91409001600180010c6206a40508007005e07244068003000205cc00d800504c602fc0f6881101520adc05c400580363952001c001007a000c0228033000a002474f8ea31d3a004400780311a1d000e01e8001003e0014019800d0006026424b812b030615ac265859d0e0e251200fc035007a011474d8001005e02dc0989043209e40dc12890e2800b000401e8033005e012400286931f7606841204005808e001401a8001003e12bc04c8002809300143158001007a00cc01a802f0692046439d826f008e0d243158119000a2544000803d006600d47bf8f7d050616446cd804d000e02647fa84af028e3302002c38b008e01240038099092e060c2b58001007a00cc3158349008e046439d8035005e00344bc8a250996001410280510e0e066c10986b10c2e19440f34049808e254401a8e9b071a39f2023c62b000200f40198035005e002421d815b1fbe00fc02380bf03da069402881e7042620c44bc898d1d35011e01a8047005e00f40008033087600fc7e18fb9131a00647e04047805e00d401e8001006610ec1378045800239f4021c01d000d00fe1048000807b08d40004035806a0cfa016c02d000100d6000800904b218c401a809d070100d60008055005e)) (q (ReplayFast.packedGroup 4 0xc6ef801b1c9d00460018ea4800b000c0098631000a0154008800d005e00b40008033004a06042b3850921ee43543498393042e22147e74013800a0044001800d00263a62008c0010012059c2e68001033e004427580bb105e20dc813904f002d00460008011003a0e3c00c83530a6a17340ad87e713421a640cf847f00461ea43fb8014803b0e3c000801100320d4c0cf8fe90f4e3f7c61c802300422fdc268855f003a2cbc47d811a803b000c5df4019833e1734412882d0f2e3f7c8218207002f2fdc12889a080230e3c2e68001002231240cf8247205620947ef801584a22fda008c0370001003e2e7837900060e7c015400d9d1a000e0068003005e003c0088293000d00460088de5002a000c006800f084a00440008005006600bc00483c10b8a3a1411380311a2d0056000801d00223792007c015000a00040198d7b0d26003a00ac04d06923fd400b8015000d005e0028011005e00e464a4015801a282c00140118d1a003e007800d800e0044001802f001a00542258d0d00360e0200ac001000a00cc006820a802300040068ddb003a39ea007c7530005001600080090519000e0008009006a059c0078005000600040d4801100860c4a008c00300aa18c40e5851b12a20014724400f8002010c0078005000601543188001006a) (q (ReplayFast.packedGroup 2 0x3c1a580110592060487e80ad00160aa41e683e9001a08c429590f70db60902005c003000200cc0c083470c6204641e6800b001900460088003191d004600883cd001a000c68880df1d310046001800102e6003c0e4904f02b60d1c3188055079a3fd46b8800d0df228d4214821700223aac2eb82448027) (ReplayFast.packedGroup 0 0x18001000a00ec0034005800a0004004828d0026000c000803302e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35065 : (runProg 6 (evenMask 217) (s35065,get4 s35065 0) p35065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35065 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3514,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 Z1130 85),Z5414,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1959,(R Z6424 u41 41),Z1959,Z1959⟩,⟨Z2663,(R Z7248 u10 10),Z2663,Z2663⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨(R u25 Z1371 25),Z5631,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R Z2160 u10 10) u41 41),(R Z6763 u10 10),(R (R Z2160 u10 10) u41 41),(R (R Z2160 u10 10) u41 41)⟩,⟨(R Z2888 u119 119),(R (R Z7356 u11 11) u75 75),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z653,Z4761,Z653,Z653⟩,⟨(R u96 Z1599 96),Z5831,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2319 u13 13),(R Z6915 u10 10),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3086,(R (R Z7472 u13 13) u41 41),Z3086,Z3086⟩⟩,⟨⟨Z967,Z5183,Z967,Z967⟩,⟨Z1812,Z6136,Z1812,Z1812⟩,⟨(R u48 Z2457 48),(R Z7073 u13 13),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7748 u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3620,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1186 85),Z5453,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1988,Z6580,Z1988,Z1988⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7266 u10 10),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z344,Z3842,Z344,Z344⟩,⟨(R u32 Z1432 32),Z5702,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,(R Z6784 u13 13),Z2180,Z2180⟩,⟨Z2965,(R (R Z7375 u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z702,Z4821,Z702,Z702⟩,⟨(R u32 Z1642 32),Z5863,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2342,(R Z6937 u13 13),Z2342,Z2342⟩,⟨Z3120,Z7531,Z3120,Z3120⟩⟩,⟨⟨Z993,Z5277,Z993,Z993⟩,⟨Z1848,(R Z6224 u10 10),Z1848,Z1848⟩,⟨(R u112 Z2479 112),Z7134,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3339,(R Z7779 u41 41),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3663,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1238 96),Z5505,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u119 119),Z6656,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2755 u50 50),(R Z7291 u10 10),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨(R u85 Z1507 85),Z5760,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2229,Z6840,Z2229,Z2229⟩,⟨Z3006,(R Z7401 u13 13),Z3006,Z3006⟩⟩,⟨⟨Z766,Z4903,Z766,Z766⟩,⟨(R u96 Z1658 96),(R Z5964 u10 10),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R Z7016 u41 41),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3163,Z7592,Z3163,Z3163⟩⟩,⟨⟨Z1029,Z5336,Z1029,Z1029⟩,⟨Z1871,(R (R (R Z6268 u11 11) u41 41) u75 75),Z1871,Z1871⟩,⟨Z2575,(R Z7157 u41 41),Z2575,Z2575⟩,⟨Z3395,Z7815,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3756,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u25 Z1312 25),Z5561,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2065 112),(R Z6733 u13 13),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2789 55),(R (R Z7312 u11 11) u75 75),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z565,Z4524,Z565,Z565⟩,⟨(R u96 Z1556 96),Z5803,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R Z6868 u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3046 u121 121),(R Z7444 u13 13),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5053,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6063,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2407 48),(R Z7051 u10 10),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3207,(R Z7616 u41 41),Z3207,Z3207⟩⟩,⟨⟨(R u85 Z1084 85),Z5377,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z1924,(R Z6320 u13 13),Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R (R (R Z7182 u10 10) u11 11) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3555,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,Z5423,Z1137,Z1137⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨Z2673,(R Z7252 u10 10),Z2673,Z2673⟩⟩,⟨⟨Z320,Z3811,Z320,Z320⟩,⟨(R (R Z1407 u75 75) u89 89),Z5652,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2165,(R (R Z6769 u11 11) u75 75),Z2165,Z2165⟩,⟨(R u49 Z2895 49),(R (R Z7361 u11 11) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z664,Z4780,Z664,Z664⟩,⟨(R u96 Z1603 96),Z5837,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2329,(R (R Z6919 u11 11) u75 75),Z2329,Z2329⟩,⟨Z3093,(R Z7478 u13 13),Z3093,Z3093⟩⟩,⟨⟨Z972,Z5192,Z972,Z972⟩,⟨Z1817,Z6160,Z1817,Z1817⟩,⟨(R u48 Z2463 48),(R Z7080 u13 13),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7753 u41 41),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z174,Z3637,Z174,Z174⟩,⟨Z1201,Z5469,Z1201,Z1201⟩,⟨(R u55 Z1996 55),Z6600,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2713 113),(R Z7271 u10 10),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z349,Z3855,Z349,Z349⟩,⟨(R u96 Z1446 96),Z5713,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2184,(R Z6791 u13 13),Z2184,Z2184⟩,⟨(R Z2971 u50 50),(R (R (R Z7380 u11 11) u41 41) u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z715,Z4867,Z715,Z715⟩,⟨(R u96 Z1646 96),Z5867,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2346,(R Z6944 u13 13),Z2346,Z2346⟩,⟨Z3131,Z7541,Z3131,Z3131⟩⟩,⟨⟨Z1015,Z5291,Z1015,Z1015⟩,⟨Z1857,(R (R Z6240 u11 11) u75 75),Z1857,Z1857⟩,⟨(R u112 Z2483 112),Z7140,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3357,Z7786,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3670,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z5513,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z6680,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2762,(R (R (R Z7297 u11 11) u13 13) u75 75),Z2762,Z2762⟩⟩,⟨⟨Z403,Z3880,Z403,Z403⟩,⟨Z1519,Z5773,Z1519,Z1519⟩,⟨(R Z2239 u75 75),Z6847,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3018,(R Z7406 u13 13),Z3018,Z3018⟩⟩,⟨⟨(R Z775 u75 75),Z4953,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2385 112),(R Z7021 u41 41),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3181,Z7599,Z3181,Z3181⟩⟩,⟨⟨Z1035,Z5343,Z1035,Z1035⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6276 u11 11) u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2579 49),Z7165,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,(R Z7820 u41 41),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z281,Z3761,Z281,Z281⟩,⟨Z1348,Z5565,Z1348,Z1348⟩,⟨(R u112 Z2073 112),Z6742,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 Z2796 55),(R (R Z7322 u11 11) u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z605,Z4588,Z605,Z605⟩,⟨(R u96 Z1560 96),Z5811,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R Z6884 u10 10),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3051 u121 121),(R Z7450 u13 13),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z920,Z5087,Z920,Z920⟩,⟨(R Z1786 u33 33),(R Z6074 u41 41),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2411 48),(R (R Z7055 u11 11) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u55 Z3222 55),Z7630,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),Z5389,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1931,(R Z6328 u13 13),Z1931,Z1931⟩,⟨Z2634,(R (R (R Z7187 u10 10) u11 11) u75 75),Z2634,Z2634⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z5434,Z1147,Z1147⟩,⟨Z1971,(R Z6544 u41 41),Z1971,Z1971⟩,⟨(R Z2677 u114 114),(R Z7257 u10 10),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨Z1413,Z5679,Z1413,Z1413⟩,⟨Z2169,(R (R Z6773 u11 11) u75 75),Z2169,Z2169⟩,⟨(R u49 (R u25 Z2908 25) 49),(R (R Z7365 u11 11) u75 75),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨(R Z669 u73 73),Z4800,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1607 96),Z5849,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2334,(R (R (R Z6925 u11 11) u41 41) u75 75),Z2334,Z2334⟩,⟨Z3105,(R Z7487 u13 13),Z3105,Z3105⟩⟩,⟨⟨(R Z983 u81 81),Z5209,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1828,(R (R (R Z6172 u10 10) u11 11) u75 75),Z1828,Z1828⟩,⟨(R u48 Z2471 48),Z7092,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,Z7768,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z184,Z3644,Z184,Z184⟩,⟨(R u32 Z1216 32),Z5476,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6620,Z2014,Z2014⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7276 u10 10) u41 41),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5727,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2206,Z6800,Z2206,Z2206⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7387 u11 11) u75 75),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z723,Z4879,Z723,Z723⟩,⟨(R u96 Z1650 96),Z5871,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),Z6992,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3141,Z7555,Z3141,Z3141⟩⟩,⟨⟨Z1019,Z5309,Z1019,Z1019⟩,⟨Z1863,(R (R Z6258 u11 11) u75 75),Z1863,Z1863⟩,⟨(R u49 Z2495 49),Z7147,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3378,(R Z7798 u41 41),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3710,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u25 Z1258 25),Z5531,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R u48 Z2044 48),Z6704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2775,(R (R (R Z7301 u11 11) u13 13) u75 75),Z2775,Z2775⟩⟩,⟨⟨Z498,Z3886,Z498,Z498⟩,⟨(R u32 Z1532 32),Z5779,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6855,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3025,(R Z7413 u13 13),Z3025,Z3025⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5020,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6012,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2389 112),(R (R Z7038 u10 10) u13 13),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3190,(R Z7605 u41 41),Z3190,Z3190⟩⟩,⟨⟨Z1041,Z5359,Z1041,Z1041⟩,⟨Z1900,(R (R Z6288 u11 11) u75 75),Z1900,Z1900⟩,⟨(R u49 Z2589 49),Z7172,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,(R Z7830 u41 41),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z288,Z3765,Z288,Z288⟩,⟨Z1352,Z5581,Z1352,Z1352⟩,⟨Z2110,(R Z6754 u10 10),Z2110,Z2110⟩,⟨(R u55 Z2810 55),(R (R Z7326 u11 11) u75 75),(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨(R Z612 u75 75),Z4652,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z6901 u10 10) u11 11) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3067,(R Z7455 u13 13),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5151,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z6092,Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R (R (R Z7061 u11 11) u41 41) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3250,(R Z7734 u41 41),Z3250,Z3250⟩⟩,⟨⟨Z1121,Z5396,Z1121,Z1121⟩,⟨Z1950,(R Z6348 u13 13),Z1950,Z1950⟩,⟨Z2646,(R (R Z7193 u10 10) u13 13),Z2646,Z2646⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨Z158,Z3616,Z158,Z158⟩,⟨(R u55 Z1168 55),Z5438,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1975,Z6564,Z1975,Z1975⟩,⟨Z2681,(R Z7262 u10 10),Z2681,Z2681⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨(R u32 Z1425 32),Z5686,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R (R Z6778 u11 11) u75 75),Z2176,Z2176⟩,⟨Z2956,(R (R (R Z7370 u11 11) u41 41) u75 75),Z2956,Z2956⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4808,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1634 32),Z5857,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2338,(R (R Z6931 u11 11) u75 75),Z2338,Z2338⟩,⟨Z3111,Z7493,Z3111,Z3111⟩⟩,⟨⟨(R Z988 u81 81),Z5230,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1844,(R (R Z6206 u10 10) u41 41),Z1844,Z1844⟩,⟨(R u112 Z2475 112),Z7128,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3331,Z7774,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3654,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1229 96),Z5488,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u119 119),(R Z6636 u41 41),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2748,(R Z7282 u10 10),Z2748,Z2748⟩⟩,⟨⟨Z379,Z3869,Z379,Z379⟩,⟨(R u85 Z1500 85),Z5739,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2218,Z6809,Z2218,Z2218⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7395 u11 11) u75 75),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z748 u13 13),Z4892,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1654 96),Z5930,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),Z7004,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3153 u121 121),Z7566,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1024,Z5323,Z1024,Z1024⟩,⟨Z1867,(R (R Z6264 u11 11) u75 75),Z1867,Z1867⟩,⟨(R u113 Z2511 113),(R Z7152 u41 41),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3388,Z7805,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z261,Z3722,Z261,Z261⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5550,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u48 Z2050 48),(R Z6724 u41 41),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2782 u114 114),(R (R (R Z7306 u11 11) u13 13) u75 75),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4340,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z5788,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z6863 u41 41),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3033,(R Z7418 u13 13),Z3033,Z3033⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5036,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,(R Z6036 u10 10),Z1749,Z1749⟩,⟨(R u48 Z2403 48),(R (R Z7046 u10 10) u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3202,Z7611,Z3202,Z3202⟩⟩,⟨⟨(R u85 Z1077 85),Z5369,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1919,(R Z6312 u13 13),Z1919,Z1919⟩,⟨(R u113 Z2604 113),(R (R (R Z7178 u10 10) u11 11) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,Z7847,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3773,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1356 u89 89),Z5597,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6758 u10 10),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2866,(R (R Z7331 u11 11) u75 75),Z2866,Z2866⟩⟩,⟨⟨Z646,Z4720,Z646,Z646⟩,⟨(R u32 Z1580 32),Z5825,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,(R Z6909 u10 10),Z2292,Z2292⟩,⟨Z3078,(R Z7460 u13 13),Z3078,Z3078⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5172,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1800,(R (R Z6108 u11 11) u75 75),Z1800,Z1800⟩,⟨(R u112 Z2435 112),(R (R Z7066 u11 11) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3260,(R Z7741 u41 41),Z3260,Z3260⟩⟩,⟨⟨(R u85 Z1126 85),Z5406,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1955,Z6392,Z1955,Z1955⟩,⟨(R Z2652 u50 50),(R (R Z7199 u10 10) u13 13),(R Z2652 u50 50),(R Z2652 u50 50)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1131 85),Z5416,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1960,Z6428,Z1960,Z1960⟩,⟨Z2664,(R Z7249 u10 10),Z2664,Z2664⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨(R u25 Z1375 25),Z5643,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R Z2161 u10 10) u41 41),(R (R (R Z6764 u11 11) u13 13) u75 75),(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R Z2890 u119 119),(R (R Z7357 u11 11) u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z654,Z4768,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5832,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z6916 u10 10),Z2326,Z2326⟩,⟨Z3087,(R (R Z7473 u13 13) u41 41),Z3087,Z3087⟩⟩,⟨⟨Z968,Z5187,Z968,Z968⟩,⟨Z1813,Z6140,Z1813,Z1813⟩,⟨(R u48 Z2459 48),(R Z7074 u13 13),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7749 u41 41),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3632,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),Z5454,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1989 55),Z6584,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7267 u10 10),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z346,Z3847,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5704,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2181,(R (R Z6786 u13 13) u41 41),Z2181,Z2181⟩,⟨(R Z2967 u50 50),(R (R Z7376 u11 11) u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z704,Z4822,Z704,Z704⟩,⟨(R u96 Z1643 96),Z5864,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2343,(R Z6938 u13 13),Z2343,Z2343⟩,⟨Z3121,Z7533,Z3121,Z3121⟩⟩,⟨⟨Z999,Z5287,Z999,Z999⟩,⟨Z1850,(R (R (R Z6234 u11 11) u13 13) u75 75),Z1850,Z1850⟩,⟨(R u112 Z2480 112),Z7136,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3341,(R Z7780 u41 41),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3665,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z5506,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u119 119),Z6664,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2756 u50 50),(R Z7292 u10 10),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z392,Z3876,Z392,Z392⟩,⟨Z1508,Z5764,Z1508,Z1508⟩,⟨Z2232,(R Z6841 u41 41),Z2232,Z2232⟩,⟨Z3008,(R Z7402 u13 13),Z3008,Z3008⟩⟩,⟨⟨Z770,Z4909,Z770,Z770⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5966 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2376 112),(R Z7017 u41 41),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3166,Z7596,Z3166,Z3166⟩⟩,⟨⟨Z1030,Z5337,Z1030,Z1030⟩,⟨Z1873,(R (R Z6270 u11 11) u75 75),Z1873,Z1873⟩,⟨(R u55 (R u49 Z2576 49) 55),Z7160,(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3397,Z7816,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z275,Z3758,Z275,Z275⟩,⟨(R u25 Z1316 25),Z5562,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2067 112),Z6734,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2790 55),(R (R (R Z7313 u11 11) u41 41) u75 75),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4564,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1557 96),Z5807,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6871,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3047 u121 121),(R (R Z7446 u13 13) u41 41),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5055,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z6064,Z1765,Z1765⟩,⟨(R u48 Z2408 48),(R Z7052 u10 10),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3208,(R Z7617 u41 41),Z3208,Z3208⟩⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z5381,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1925,(R (R Z6321 u13 13) u41 41),Z1925,Z1925⟩,⟨(R Z2626 u119 119),(R (R (R Z7183 u10 10) u11 11) u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3559,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z5431,Z1138,Z1138⟩,⟨Z1968,Z6448,Z1968,Z1968⟩,⟨Z2674,(R Z7254 u10 10),Z2674,Z2674⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3813,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1408 u89 89),Z5668,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2166,(R (R Z6770 u11 11) u75 75),Z2166,Z2166⟩,⟨(R u49 Z2898 49),(R (R Z7362 u11 11) u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z665 u73 73),Z4793,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1604 96),Z5841,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2330,(R (R Z6922 u11 11) u75 75),Z2330,Z2330⟩,⟨Z3101,(R Z7481 u13 13),Z3101,Z3101⟩⟩,⟨⟨Z979,Z5199,Z979,Z979⟩,⟨Z1818,Z6164,Z1818,Z1818⟩,⟨(R u48 Z2465 48),(R Z7081 u13 13),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7758,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨(R u32 Z1210 32),Z5470,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,(R Z6604 u41 41),Z2004,Z2004⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z7272 u10 10) u41 41),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z350,Z3859,Z350,Z350⟩,⟨(R u96 Z1450 96),Z5714,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2185,(R Z6792 u13 13),Z2185,Z2185⟩,⟨Z2984,(R (R (R Z7381 u11 11) u41 41) u75 75),Z2984,Z2984⟩⟩,⟨⟨Z719,Z4868,Z719,Z719⟩,⟨(R u96 Z1647 96),Z5868,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2347,(R Z6945 u13 13),Z2347,Z2347⟩,⟨Z3133,Z7544,Z3133,Z3133⟩⟩,⟨⟨Z1016,Z5292,Z1016,Z1016⟩,⟨Z1858,(R (R Z6242 u11 11) u75 75),Z1858,Z1858⟩,⟨(R u112 Z2484 112),Z7143,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3359,Z7790,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3675,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1247 96),Z5524,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z6684,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2768,(R (R (R Z7298 u11 11) u13 13) u75 75),Z2768,Z2768⟩⟩,⟨⟨Z404,Z3881,Z404,Z404⟩,⟨(R u32 Z1522 32),Z5775,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2240 u75 75),(R Z6849 u41 41),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3020,(R Z7408 u13 13),Z3020,Z3020⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4960,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R u112 Z2386 112),Z7024,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3182,Z7600,Z3182,Z3182⟩⟩,⟨⟨Z1036,Z5353,Z1036,Z1036⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6282 u11 11) u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2586 49) 55),Z7166,(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3436,(R Z7822 u41 41),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1349,Z5566,Z1349,Z1349⟩,⟨(R u112 Z2074 112),Z6745,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u55 Z2797 55),(R (R Z7323 u11 11) u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z606,Z4620,Z606,Z606⟩,⟨(R u96 Z1561 96),Z5812,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),(R (R Z6885 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3052,(R Z7451 u13 13),Z3052,Z3052⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5089,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z6076 u41 41),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),(R (R Z7058 u11 11) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u55 Z3225 55),Z7631,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u85 (R Z1094 u81 81) 85),Z5391,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1934,(R Z6332 u13 13),Z1934,Z1934⟩,⟨Z2636,(R (R Z7188 u10 10) u13 13),Z2636,Z2636⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3608,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5435,Z1148,Z1148⟩,⟨Z1972,Z6548,Z1972,Z1972⟩,⟨(R Z2678 u114 114),(R (R Z7258 u10 10) u41 41),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z332,Z3824,Z332,Z332⟩,⟨(R u32 Z1418 32),Z5681,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,(R (R Z6774 u11 11) u75 75),Z2170,Z2170⟩,⟨(R u49 (R u25 Z2911 25) 49),(R (R Z7367 u11 11) u75 75),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨(R Z670 u73 73),Z4802,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1608 96),Z5850,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,(R (R Z6926 u11 11) u75 75),Z2335,Z2335⟩,⟨Z3106,(R Z7488 u13 13),Z3106,Z3106⟩⟩,⟨⟨(R Z984 u81 81),Z5214,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1834,(R (R Z6175 u10 10) u13 13),Z1834,Z1834⟩,⟨(R u112 Z2472 112),Z7093,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3320,(R Z7769 u41 41),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z185,Z3645,Z185,Z185⟩,⟨(R u32 Z1218 32),Z5478,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6624,Z2016,Z2016⟩,⟨Z2734,(R (R Z7277 u10 10) u41 41),Z2734,Z2734⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨(R u96 Z1457 96),Z5730,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6801,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7389 u11 11) u75 75),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z724,Z4880,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5872,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),(R Z6994 u41 41),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3145,Z7556,Z3145,Z3145⟩⟩,⟨⟨Z1021,Z5311,Z1021,Z1021⟩,⟨Z1864,(R (R Z6260 u11 11) u75 75),Z1864,Z1864⟩,⟨(R u49 Z2496 49),Z7149,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3380,(R Z7800 u41 41),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3713,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u25 (R u9 Z1260 9) 25),Z5543,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u48 Z2045 48),Z6708,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2776,(R (R (R Z7302 u11 11) u13 13) u75 75),Z2776,Z2776⟩⟩,⟨⟨Z501,Z4280,Z501,Z501⟩,⟨(R u32 Z1533 32),Z5784,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),(R Z6856 u41 41),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3030,(R Z7414 u13 13),Z3030,Z3030⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5028,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6020,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),(R Z7043 u10 10),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3191,Z7606,Z3191,Z3191⟩⟩,⟨⟨(R u85 Z1070 85),Z5360,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1901,(R (R Z6290 u11 11) u75 75),Z1901,Z1901⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,(R Z7831 u41 41),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z289,Z3767,Z289,Z289⟩,⟨Z1353,Z5583,Z1353,Z1353⟩,⟨(R Z2130 u121 121),(R Z6755 u10 10),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u55 Z2813 55),(R (R Z7327 u11 11) u75 75),(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R Z614 u75 75),Z4688,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),(R (R Z6902 u10 10) u13 13),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3073,(R Z7456 u13 13),Z3073,Z3073⟩⟩,⟨⟨Z936,Z5156,Z936,Z936⟩,⟨Z1797,Z6096,Z1797,Z1797⟩,⟨(R u112 Z2432 112),(R (R Z7062 u11 11) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3253,Z7736,Z3253,Z3253⟩⟩,⟨⟨(R u85 Z1122 85),Z5397,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1951,Z6368,Z1951,Z1951⟩,⟨Z2647,(R (R (R Z7195 u10 10) u13 13) u41 41),Z2647,Z2647⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨Z159,Z3617,Z159,Z159⟩,⟨(R u85 Z1175 85),Z5439,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1976,Z6568,Z1976,Z1976⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7263 u10 10),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,(R Z6779 u13 13),Z2177,Z2177⟩,⟨Z2958,(R (R Z7371 u11 11) u75 75),Z2958,Z2958⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4809,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1636 32),Z5859,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,(R Z6932 u13 13),Z2339,Z2339⟩,⟨Z3115,Z7495,Z3115,Z3115⟩⟩,⟨⟨Z989,Z5231,Z989,Z989⟩,⟨Z1845,(R (R Z6208 u10 10) u41 41),Z1845,Z1845⟩,⟨(R u112 Z2476 112),Z7129,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3333,Z7775,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3656,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1232 96),Z5497,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(R Z6644 u41 41),Z2025,Z2025⟩,⟨Z2749,(R Z7284 u10 10),Z2749,Z2749⟩⟩,⟨⟨Z380,Z3870,Z380,Z380⟩,⟨(R u85 Z1501 85),Z5743,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2223,Z6810,Z2223,Z2223⟩,⟨(R Z2998 u114 114),(R (R Z7396 u11 11) u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z749 u11 11),Z4899,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),Z5934,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),Z7007,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3156 u121 121),Z7589,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1025,Z5330,Z1025,Z1025⟩,⟨Z1868,(R (R (R Z6265 u11 11) u41 41) u75 75),Z1868,Z1868⟩,⟨(R u113 Z2513 113),(R Z7153 u41 41),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,Z7807,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z262,Z3733,Z262,Z262⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5551,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u112 Z2058 112),Z6728,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2783 u114 114),(R (R Z7307 u11 11) u75 75),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z508 u73 73),Z4348,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1547 96),Z5791,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6864 u41 41),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3035,(R Z7420 u13 13),Z3035,Z3035⟩⟩,⟨⟨Z883,Z5041,Z883,Z883⟩,⟨(R Z1759 u114 114),(R (R Z6038 u11 11) u75 75),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2404 48),(R Z7047 u10 10),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3204,(R Z7612 u41 41),Z3204,Z3204⟩⟩,⟨⟨(R u85 Z1078 85),Z5370,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1920,(R Z6315 u13 13),Z1920,Z1920⟩,⟨(R u113 Z2605 113),(R (R (R Z7179 u10 10) u11 11) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z7852,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3774,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1359,Z5616,Z1359,Z1359⟩,⟨Z2136,(R Z6759 u10 10),Z2136,Z2136⟩,⟨Z2878,(R (R Z7353 u11 11) u75 75),Z2878,Z2878⟩⟩,⟨⟨Z647,Z4728,Z647,Z647⟩,⟨(R u32 Z1581 32),Z5826,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,(R (R Z6910 u10 10) u41 41),Z2295,Z2295⟩,⟨Z3080,(R Z7467 u13 13),Z3080,Z3080⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5177,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1808,(R Z6112 u13 13),Z1808,Z1808⟩,⟨(R u112 Z2436 112),(R (R Z7067 u11 11) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R Z3261 u119 119),Z7743,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u85 Z1127 85),Z5408,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1956,Z6412,Z1956,Z1956⟩,⟨Z2659,(R (R Z7200 u10 10) u13 13),Z2659,Z2659⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,Z5417,Z1133,Z1133⟩,⟨Z1963,Z6432,Z1963,Z1963⟩,⟨Z2671,(R (R Z7250 u10 10) u41 41),Z2671,Z2671⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1395,Z5649,Z1395,Z1395⟩,⟨(R Z2162 u10 10),(R (R Z6765 u11 11) u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2891 u119 119),(R (R Z7359 u11 11) u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z659,Z4774,Z659,Z659⟩,⟨(R u96 Z1601 96),Z5834,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R (R (R Z6917 u11 11) u13 13) u75 75),Z2327,Z2327⟩,⟨Z3088,(R Z7476 u13 13),Z3088,Z3088⟩⟩,⟨⟨Z969,Z5189,Z969,Z969⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,⟨(R u48 Z2461 48),(R (R Z7075 u13 13) u41 41),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7751 u41 41),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3633,Z172,Z172⟩,⟨Z1191,Z5467,Z1191,Z1191⟩,⟨Z1990,Z6592,Z1990,Z1990⟩,⟨(R u49 Z2698 49),(R Z7269 u10 10),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z347,Z3852,Z347,Z347⟩,⟨(R u96 Z1444 96),Z5706,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2182,(R Z6787 u13 13),Z2182,Z2182⟩,⟨(R Z2968 u50 50),(R (R (R Z7377 u11 11) u41 41) u75 75),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z705,Z4848,Z705,Z705⟩,⟨(R u96 Z1644 96),Z5865,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2344,(R (R Z6939 u13 13) u41 41),Z2344,Z2344⟩,⟨Z3126,Z7538,Z3126,Z3126⟩⟩,⟨⟨Z1005,Z5288,Z1005,Z1005⟩,⟨Z1854,(R (R (R Z6236 u11 11) u13 13) u75 75),Z1854,Z1854⟩,⟨(R u112 Z2481 112),(R Z7138 u41 41),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3351,(R Z7781 u41 41),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3666,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1242 96),Z5507,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z6668,Z2030,Z2030⟩,⟨(R Z2757 u50 50),(R (R (R Z7293 u11 11) u13 13) u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z400,Z3877,Z400,Z400⟩,⟨(R u85 Z1512 85),Z5765,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2237 u75 75),Z6842,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3009,(R (R Z7404 u13 13) u41 41),Z3009,Z3009⟩⟩,⟨⟨(R Z773 u75 75),Z4931,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5968 u11 11) u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2377 112),(R Z7019 u41 41),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3167,Z7597,Z3167,Z3167⟩⟩,⟨⟨Z1031,Z5338,Z1031,Z1031⟩,⟨(R Z1892 u33 33),(R (R Z6272 u11 11) u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2577 49),Z7162,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3432,Z7817,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z276,Z3759,Z276,Z276⟩,⟨(R Z1333 u10 10),Z5563,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z6738,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2792 55),(R (R Z7318 u11 11) u75 75),(R u55 Z2792 55),(R u55 Z2792 55)⟩⟩,⟨⟨(R Z590 u11 11),Z4568,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1558 96),Z5808,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6876,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3048 u121 121),(R Z7447 u13 13),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5056,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z6068,Z1770,Z1770⟩,⟨(R u48 Z2409 48),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3210,Z7618,Z3210,Z3210⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5384,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1929,(R (R Z6323 u13 13) u41 41),Z1929,Z1929⟩,⟨Z2628,(R (R (R Z7185 u10 10) u11 11) u75 75),Z2628,Z2628⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3561,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z5432,Z1139,Z1139⟩,⟨Z1969,Z6536,Z1969,Z1969⟩,⟨(R Z2675 u114 114),(R Z7255 u10 10),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3820,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5669,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2167,(R (R Z6771 u11 11) u75 75),Z2167,Z2167⟩,⟨(R u49 (R u25 Z2902 25) 49),(R (R (R Z7363 u11 11) u41 41) u75 75),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨(R Z666 u73 73),Z4795,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1605 96),Z5842,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2331,(R (R Z6923 u11 11) u75 75),Z2331,Z2331⟩,⟨Z3103,(R Z7482 u13 13),Z3103,Z3103⟩⟩,⟨⟨Z980,Z5202,Z980,Z980⟩,⟨Z1821,Z6168,Z1821,Z1821⟩,⟨(R u48 Z2466 48),Z7087,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7762,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3641,Z176,Z176⟩,⟨(R u32 Z1212 32),Z5472,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z6608,Z2007,Z2007⟩,⟨(R u113 Z2724 113),(R (R Z7273 u10 10) u41 41),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z351,Z3860,Z351,Z351⟩,⟨(R u96 Z1451 96),Z5720,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,Z6796,Z2188,Z2188⟩,⟨Z2988,(R (R (R Z7382 u11 11) u41 41) u75 75),Z2988,Z2988⟩⟩,⟨⟨Z720,Z4875,Z720,Z720⟩,⟨(R u96 Z1648 96),Z5869,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2348,Z6962,Z2348,Z2348⟩,⟨Z3134,Z7545,Z3134,Z3134⟩⟩,⟨⟨Z1017,Z5301,Z1017,Z1017⟩,⟨Z1859,(R (R Z6244 u11 11) u75 75),Z1859,Z1859⟩,⟨(R u112 Z2485 112),Z7144,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3372,Z7795,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3707,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u25 Z1255 25),Z5526,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2039 48),Z6686,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2770,(R (R (R Z7299 u11 11) u13 13) u75 75),Z2770,Z2770⟩⟩,⟨⟨Z405,Z3882,Z405,Z405⟩,⟨(R u32 Z1523 32),Z5776,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2241 u75 75),Z6850,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3021,(R Z7409 u13 13),Z3021,Z3021⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4971,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z6000,Z1723,Z1723⟩,⟨(R u112 Z2387 112),Z7029,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3184,Z7603,Z3184,Z3184⟩⟩,⟨⟨Z1037,Z5354,Z1037,Z1037⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6284 u11 11) u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2587 49) 55),Z7170,(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3437,(R Z7825 u41 41),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1350,Z5574,Z1350,Z1350⟩,⟨(R u112 Z2076 112),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u55 Z2807 55),(R (R Z7324 u11 11) u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z607,Z4624,Z607,Z607⟩,⟨Z1572,Z5813,Z1572,Z1572⟩,⟨(R u112 Z2279 112),(R Z6886 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3054,(R Z7452 u13 13),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5107,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1789 u3 3) u33 33),Z6080,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),(R (R Z7059 u11 11) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3234,Z7632,Z3234,Z3234⟩⟩,⟨⟨Z1095,Z5393,Z1095,Z1095⟩,⟨Z1943,(R Z6340 u13 13),Z1943,Z1943⟩,⟨Z2637,(R (R Z7189 u10 10) u13 13),Z2637,Z2637⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3613,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u55 Z1155 55),Z5436,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1973,Z6552,Z1973,Z1973⟩,⟨Z2679,(R Z7259 u10 10),Z2679,Z2679⟩⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,⟨(R u32 Z1419 32),Z5683,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R (R Z6776 u11 11) u75 75),Z2171,Z2171⟩,⟨Z2946,(R (R Z7368 u11 11) u75 75),Z2946,Z2946⟩⟩,⟨⟨Z671,Z4803,Z671,Z671⟩,⟨Z1624,Z5851,Z1624,Z1624⟩,⟨Z2336,(R (R Z6927 u11 11) u75 75),Z2336,Z2336⟩,⟨Z3108,Z7491,Z3108,Z3108⟩⟩,⟨⟨(R Z985 u81 81),Z5217,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1839,(R Z6180 u10 10),Z1839,Z1839⟩,⟨(R u112 Z2473 112),Z7094,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3326,Z7770,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3649,Z186,Z186⟩,⟨(R u32 Z1219 32),Z5480,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z6628,Z2018,Z2018⟩,⟨Z2736,(R Z7278 u10 10),Z2736,Z2736⟩⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,⟨(R u96 Z1458 96),Z5731,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2214 u11 11),Z6805,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z2995 u121 121),(R (R Z7390 u11 11) u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4882,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1652 96),Z5914,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),(R Z7002 u41 41),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3147,Z7560,Z3147,Z3147⟩⟩,⟨⟨Z1022,Z5312,Z1022,Z1022⟩,⟨Z1865,(R (R Z6262 u11 11) u75 75),Z1865,Z1865⟩,⟨(R u49 Z2499 49),Z7150,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3384,(R Z7801 u41 41),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3716,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5547,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u48 Z2047 48),Z6712,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2780,(R (R (R Z7304 u11 11) u13 13) u75 75),Z2780,Z2780⟩⟩,⟨⟨Z504,Z4320,Z504,Z504⟩,⟨(R u32 Z1534 32),Z5785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6857,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3031,(R (R Z7416 u13 13) u41 41),Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5030,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6028,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2401,(R Z7044 u10 10),Z2401,Z2401⟩,⟨Z3193,Z7607,Z3193,Z3193⟩⟩,⟨⟨(R u85 Z1071 85),Z5362,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1906,(R (R Z6292 u11 11) u75 75),Z1906,Z1906⟩,⟨(R u49 Z2591 49),(R (R (R Z7174 u10 10) u11 11) u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,(R Z7832 u41 41),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z293,Z3769,Z293,Z293⟩,⟨(R Z1354 u89 89),Z5585,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6756 u10 10),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2840,(R (R Z7329 u11 11) u75 75),Z2840,Z2840⟩⟩,⟨⟨(R Z616 u75 75),Z4712,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1577 32),Z5817,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),(R Z6907 u10 10),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3075,(R Z7458 u13 13),Z3075,Z3075⟩⟩,⟨⟨Z941,Z5157,Z941,Z941⟩,⟨Z1798,(R Z6104 u10 10),Z1798,Z1798⟩,⟨(R u112 Z2433 112),(R (R Z7063 u11 11) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3256,Z7739,Z3256,Z3256⟩⟩,⟨⟨(R u85 Z1124 85),Z5404,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1953,Z6372,Z1953,Z1953⟩,⟨Z2648,(R (R Z7196 u10 10) u13 13),Z2648,Z2648⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨Z160,Z3618,Z160,Z160⟩,⟨(R u85 Z1177 85),Z5440,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,⟨(R u49 Z2686 49),(R Z7264 u10 10),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z341,Z3831,Z341,Z341⟩,⟨(R u32 Z1430 32),Z5697,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,(R Z6780 u13 13),Z2178,Z2178⟩,⟨Z2959,(R (R Z7372 u11 11) u75 75),Z2959,Z2959⟩⟩,⟨⟨(R Z695 u13 13),Z4810,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1638 32),Z5861,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2340,(R Z6933 u13 13),Z2340,Z2340⟩,⟨Z3117,Z7522,Z3117,Z3117⟩⟩,⟨⟨Z990,Z5274,Z990,Z990⟩,⟨Z1846,(R Z6212 u10 10),Z1846,Z1846⟩,⟨(R u112 Z2477 112),(R Z7130 u41 41),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3335,(R Z7776 u41 41),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3660,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1235 96),Z5499,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u119 119),(R Z6648 u41 41),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2750,(R Z7286 u10 10),Z2750,Z2750⟩⟩,⟨⟨Z382,Z3873,Z382,Z382⟩,⟨Z1502,Z5747,Z1502,Z1502⟩,⟨Z2226,Z6813,Z2226,Z2226⟩,⟨Z2999,(R (R Z7397 u11 11) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z764,Z4900,Z764,Z764⟩,⟨(R u96 Z1656 96),Z5942,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2363 48),Z7008,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3157 u121 121),(R Z7590 u41 41),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1027,Z5332,Z1027,Z1027⟩,⟨Z1869,(R (R (R Z6266 u11 11) u41 41) u75 75),Z1869,Z1869⟩,⟨(R u113 Z2516 113),(R Z7155 u41 41),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,Z7810,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z263,Z3735,Z263,Z263⟩,⟨Z1307,Z5554,Z1307,Z1307⟩,⟨(R u112 Z2061 112),(R Z6731 u10 10),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2785 u114 114),(R (R Z7310 u11 11) u75 75),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4440,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z5792,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),(R Z6866 u41 41),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3042,(R Z7421 u13 13),Z3042,Z3042⟩⟩,⟨⟨Z894,Z5045,Z894,Z894⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6044 u13 13),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R Z7048 u10 10),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3205,(R Z7613 u41 41),Z3205,Z3205⟩⟩,⟨⟨(R u85 Z1082 85),Z5374,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1922,(R Z6316 u13 13),Z1922,Z1922⟩,⟨(R u113 Z2615 113),(R (R (R Z7180 u10 10) u11 11) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3460⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3793,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6761 u10 10),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2879,(R (R Z7354 u11 11) u75 75),Z2879,Z2879⟩⟩,⟨⟨Z648,Z4732,Z648,Z648⟩,⟨(R u32 Z1582 32),Z5827,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2317 u13 13) u41 41),(R Z6911 u10 10),(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,⟨Z3081,(R (R Z7468 u13 13) u41 41),Z3081,Z3081⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5179,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1809,Z6116,Z1809,Z1809⟩,⟨(R u112 Z2437 112),(R Z7068 u13 13),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R Z3262 u119 119),Z7746,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u85 Z1128 85),Z5409,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨Z2661,(R (R Z7201 u10 10) u13 13),Z2661,Z2661⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3531,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1134,Z5418,Z1134,Z1134⟩,⟨Z1966,Z6440,Z1966,Z1966⟩,⟨Z2672,(R Z7251 u10 10),Z2672,Z2672⟩⟩,⟨⟨Z310,Z3810,Z310,Z310⟩,⟨Z1404,Z5651,Z1404,Z1404⟩,⟨Z2164,(R (R Z6766 u11 11) u75 75),Z2164,Z2164⟩,⟨Z2892,(R (R Z7360 u11 11) u75 75),Z2892,Z2892⟩⟩,⟨⟨Z660,Z4779,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5836,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,(R (R Z6918 u11 11) u75 75),Z2328,Z2328⟩,⟨Z3092,(R Z7477 u13 13),Z3092,Z3092⟩⟩,⟨⟨Z970,Z5191,Z970,Z970⟩,⟨Z1815,Z6152,Z1815,Z1815⟩,⟨(R u48 Z2462 48),(R Z7076 u13 13),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7752 u41 41),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3635,Z173,Z173⟩,⟨(R Z1199 u119 119),Z5468,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1993 55),Z6596,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2712 113),(R Z7270 u10 10),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,⟨(R u96 Z1445 96),Z5707,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R Z6790 u13 13),Z2183,Z2183⟩,⟨(R Z2970 u50 50),(R (R (R Z7378 u11 11) u41 41) u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z714,Z4865,Z714,Z714⟩,⟨(R u96 Z1645 96),Z5866,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2345,(R Z6940 u13 13),Z2345,Z2345⟩,⟨Z3130,Z7540,Z3130,Z3130⟩⟩,⟨⟨Z1014,Z5289,Z1014,Z1014⟩,⟨Z1856,(R (R Z6238 u11 11) u75 75),Z1856,Z1856⟩,⟨(R u112 Z2482 112),Z7139,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3352,Z7785,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3668,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1244 96),Z5508,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6672,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2759 u50 50),(R (R (R Z7294 u11 11) u13 13) u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z401,Z3878,Z401,Z401⟩,⟨(R Z1515 u89 89),Z5767,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2238 u75 75),Z6845,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3015,(R Z7405 u13 13),Z3015,Z3015⟩⟩,⟨⟨Z774,Z4951,Z774,Z774⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5972 u13 13),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2378 112),(R Z7020 u41 41),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3179,(R Z7598 u41 41),Z3179,Z3179⟩⟩,⟨⟨Z1034,Z5339,Z1034,Z1034⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6274 u11 11) u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2578 49),Z7164,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3433,(R Z7818 u41 41),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z277,Z3760,Z277,Z277⟩,⟨Z1347,Z5564,Z1347,Z1347⟩,⟨(R u112 Z2071 112),Z6740,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 Z2795 55),(R (R Z7319 u11 11) u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z591 u10 10),Z4584,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),Z5809,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6882,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3049 u121 121),(R Z7448 u13 13),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5079,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1773,Z6072,Z1773,Z1773⟩,⟨(R u48 Z2410 48),(R (R Z7054 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3211,Z7621,Z3211,Z3211⟩⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),Z5388,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1930,(R (R Z6324 u13 13) u41 41),Z1930,Z1930⟩,⟨Z2633,(R (R (R Z7186 u10 10) u11 11) u75 75),Z2633,Z2633⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5433,Z1140,Z1140⟩,⟨Z1970,Z6540,Z1970,Z1970⟩,⟨(R Z2676 u114 114),(R Z7256 u10 10),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z330,Z3821,Z330,Z330⟩,⟨(R Z1411 u75 75),Z5671,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2168,(R (R (R Z6772 u11 11) u41 41) u75 75),Z2168,Z2168⟩,⟨(R u49 Z2904 49),(R (R Z7364 u11 11) u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z667 u73 73),Z4798,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1606 96),Z5846,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,(R (R Z6924 u11 11) u75 75),Z2332,Z2332⟩,⟨Z3104,(R Z7486 u13 13),Z3104,Z3104⟩⟩,⟨⟨Z981,Z5208,Z981,Z981⟩,⟨Z1822,(R (R (R Z6170 u10 10) u11 11) u75 75),Z1822,Z1822⟩,⟨(R u48 Z2469 48),Z7090,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7767,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3642,Z177,Z177⟩,⟨(R u32 Z1215 32),Z5473,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z6612,Z2010,Z2010⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7275 u10 10) u41 41),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨(R u96 Z1452 96),Z5723,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,⟨Z2991,(R (R Z7386 u11 11) u75 75),Z2991,Z2991⟩⟩,⟨⟨Z721,Z4878,Z721,Z721⟩,⟨(R u96 Z1649 96),Z5870,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2350 48),Z6965,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3139,(R Z7551 u41 41),Z3139,Z3139⟩⟩,⟨⟨Z1018,Z5307,Z1018,Z1018⟩,⟨Z1860,(R (R Z6254 u11 11) u75 75),Z1860,Z1860⟩,⟨(R u112 Z2487 112),Z7146,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3373,(R Z7797 u41 41),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5529,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u48 Z2041 48),Z6688,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2774,(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),Z2774,Z2774⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨(R u32 Z1531 32),Z5777,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6851,Z2242,Z2242⟩,⟨Z3023,(R Z7410 u13 13),Z3023,Z3023⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5001,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6008,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3189,Z7604,Z3189,Z3189⟩⟩,⟨⟨Z1040,Z5355,Z1040,Z1040⟩,⟨Z1899,(R (R Z6286 u11 11) u75 75),Z1899,Z1899⟩,⟨(R u55 (R u49 Z2588 49) 55),Z7171,(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3439,(R Z7826 u41 41),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z287,Z3764,Z287,Z287⟩,⟨Z1351,Z5576,Z1351,Z1351⟩,⟨Z2079,(R (R Z6749 u10 10) u13 13),Z2079,Z2079⟩,⟨(R u55 Z2808 55),(R (R (R Z7325 u11 11) u41 41) u75 75),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨Z611,Z4644,Z611,Z611⟩,⟨(R u32 Z1573 32),Z5814,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z6892,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3066,(R (R Z7454 u13 13) u41 41),Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5137,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1791 u3 3) u33 33),Z6084,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2430 112),(R (R Z7060 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3249,Z7733,Z3249,Z3249⟩⟩,⟨⟨Z1114,Z5394,Z1114,Z1114⟩,⟨Z1945,(R Z6344 u13 13),Z1945,Z1945⟩,⟨Z2645,(R (R Z7192 u10 10) u13 13),Z2645,Z2645⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u55 Z1167 55),Z5437,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1974,Z6560,Z1974,Z1974⟩,⟨(R Z2680 u114 114),(R Z7260 u10 10),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨(R u32 Z1420 32),Z5684,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,(R (R Z6777 u11 11) u75 75),Z2172,Z2172⟩,⟨Z2947,(R (R Z7369 u11 11) u75 75),Z2947,Z2947⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4807,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1627 32),Z5853,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2337,(R (R Z6929 u11 11) u75 75),Z2337,Z2337⟩,⟨Z3109,Z7492,Z3109,Z3109⟩⟩,⟨⟨(R Z986 u81 81),Z5227,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1843,(R Z6196 u10 10),Z1843,Z1843⟩,⟨(R u112 Z2474 112),(R Z7100 u41 41),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3328,Z7771,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨(R u32 Z1221 32),Z5483,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,(R Z6632 u41 41),Z2021,Z2021⟩,⟨Z2738,(R Z7280 u10 10),Z2738,Z2738⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨Z1466,Z5734,Z1466,Z1466⟩,⟨Z2217,Z6808,Z2217,Z2217⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7391 u11 11) u75 75),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4888,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1653 96),Z5922,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),Z7003,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3152 u121 121),Z7565,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1023,Z5314,Z1023,Z1023⟩,⟨Z1866,(R (R Z6263 u11 11) u75 75),Z1866,Z1866⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z7151,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3385,(R Z7802 u41 41),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5548,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u48 Z2048 48),(R Z6714 u10 10),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2781 u114 114),(R (R (R Z7305 u11 11) u13 13) u75 75),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4332,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z5787,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6858,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3032,(R Z7417 u13 13),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5035,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6032,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R Z7045 u10 10),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3194,Z7610,Z3194,Z3194⟩⟩,⟨⟨(R u85 Z1076 85),Z5363,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1918,(R Z6300 u13 13),Z1918,Z1918⟩,⟨(R u113 Z2603 113),(R (R (R Z7175 u10 10) u11 11) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z7842,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3771,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1355 u89 89),Z5586,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6757 u10 10) u41 41),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u55 Z2841 55),(R (R Z7330 u11 11) u75 75),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z617,Z4716,Z617,Z617⟩,⟨(R u32 Z1578 32),Z5823,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R Z6908 u10 10),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,(R Z7459 u13 13),Z3077,Z3077⟩⟩,⟨⟨Z945,Z5164,Z945,Z945⟩,⟨Z1799,(R (R Z6106 u11 11) u75 75),Z1799,Z1799⟩,⟨(R u112 Z2434 112),(R (R Z7065 u11 11) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3258 u119 119),Z7740,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u85 Z1125 85),Z5405,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1954,Z6380,Z1954,Z1954⟩,⟨(R Z2651 u50 50),(R (R Z7197 u10 10) u13 13),(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨(R u85 Z1185 85),Z5442,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1978,(R Z6576 u41 41),Z1978,Z1978⟩,⟨(R u49 Z2687 49),(R (R Z7265 u10 10) u41 41),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z343,Z3832,Z343,Z343⟩,⟨(R u32 Z1431 32),Z5698,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R Z6783 u13 13),Z2179,Z2179⟩,⟨Z2962,(R (R Z7374 u11 11) u75 75),Z2962,Z2962⟩⟩,⟨⟨(R Z697 u10 10),Z4818,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1640 32),Z5862,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2341,(R Z6936 u13 13),Z2341,Z2341⟩,⟨Z3118,Z7525,Z3118,Z3118⟩⟩,⟨⟨Z992,Z5276,Z992,Z992⟩,⟨Z1847,(R Z6216 u10 10),Z1847,Z1847⟩,⟨(R u112 Z2478 112),Z7131,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3337,(R Z7777 u41 41),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3661,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1236 96),Z5503,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u119 119),(R Z6652 u41 41),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2754,(R Z7290 u10 10),Z2754,Z2754⟩⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,⟨(R u85 Z1506 85),Z5751,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2227,Z6839,Z2227,Z2227⟩,⟨Z3005,(R Z7398 u13 13),Z3005,Z3005⟩⟩,⟨⟨Z765,Z4902,Z765,Z765⟩,⟨(R u96 Z1657 96),Z5960,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),(R Z7009 u41 41),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3158,Z7591,Z3158,Z3158⟩⟩,⟨⟨Z1028,Z5335,Z1028,Z1028⟩,⟨Z1870,(R (R (R Z6267 u11 11) u41 41) u75 75),Z1870,Z1870⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z7156 u41 41),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3394,Z7811,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3741,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u25 Z1309 25),Z5558,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u112 Z2064 112),(R (R Z6732 u11 11) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2786 u114 114),(R (R Z7311 u11 11) u75 75),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4512,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),Z5801,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),(R Z6867 u41 41),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3044,(R Z7422 u13 13),Z3044,Z3044⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5047,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6062,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2406 48),(R Z7050 u10 10),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3206,(R Z7615 u41 41),Z3206,Z3206⟩⟩,⟨⟨(R u85 Z1083 85),Z5376,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1923,(R Z6319 u13 13),Z1923,Z1923⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3794,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u25 Z1362 25),Z5630,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z6762 u10 10),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z2887 u119 119),(R (R (R Z7355 u11 11) u41 41) u75 75),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z652,Z4745,Z652,Z652⟩,⟨Z1598,Z5830,Z1598,Z1598⟩,⟨(R (R Z2318 u13 13) u41 41),(R Z6912 u10 10),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3082,(R (R Z7469 u13 13) u41 41),Z3082,Z3082⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5181,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1811,Z6120,Z1811,Z1811⟩,⟨(R u48 Z2456 48),(R Z7072 u13 13),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3264,Z7747,Z3264,Z3264⟩⟩,⟨⟨(R u85 Z1129 85),Z5413,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1958,Z6420,Z1958,Z1958⟩,⟨Z2662,(R (R Z7208 u10 10) u41 41),Z2662,Z2662⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35065 ok35065)
