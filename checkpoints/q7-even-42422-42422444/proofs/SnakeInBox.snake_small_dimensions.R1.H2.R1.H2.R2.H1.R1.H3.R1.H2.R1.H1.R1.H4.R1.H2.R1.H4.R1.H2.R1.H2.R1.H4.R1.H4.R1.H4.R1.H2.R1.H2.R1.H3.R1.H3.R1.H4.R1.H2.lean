import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s26604 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7379454319987958022172) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638576050203) (lf 141303619682312) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 765696602404110362) (lf 6241869901) (lf 6241869901)) (lf 115457138711704186634616894)) (node (node (lf 14362591384) (lf 9298122870339612098590) (lf 14362591384) (lf 14362591384)) (node (lf 2105535) (lf 1157562554328760358) (lf 2105535) (lf 2105535)) (node (lf 16242229476) (lf 1107996566926999588) (lf 16242229476) (lf 16242229476)) (lf 3227941)) (node (node (lf 1324087980348211239) (lf 8043591158634331406380) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249052440094493458500) (lf 1044919782924828680) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139654084739246) (lf 108856349327410) (lf 139654084739246) (lf 139654084739246)) (lf 3424599)) (node (node (lf 3288670225) (lf 9150566947541339553850) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 127550328553484) (lf 64327672045637) (lf 64327672045637)) (lf 140204310421687) (lf 7895891089861657165840))) (node (node (node (lf 25840603766799) (lf 7600959364060951412764) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261210) (lf 1157533965415399438) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087639) (lf 1125984577425801242) (lf 6376087639) (lf 6376087639)) (lf 2105593)) (node (node (lf 50029859676187) (lf 6863008542915004121128) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 141300532297778) (lf 178126521434181) (lf 178126521434181)) (node (lf 66528037642281) (lf 8560054953404329705510) (lf 66528037642281) (lf 66528037642281)) (lf 3522861)) (node (node (lf 57727112224777) (lf 9150404811357684154414) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 111055640870920) (lf 14027448523) (lf 14027448523)) (node (lf 7852679219) (lf 1107996566926999602) (lf 7852679219) (lf 7852679219)) (lf 3228003)) (node (node (lf 3959873587) (lf 9371900862525073948744) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 1108013059601661964) (lf 16577716439) (lf 16577716439)) (lf 136905775456473) (lf 6641602564839673528336))) (node (node (node (lf 113261375897743) (lf 9371927859933582409756) (lf 113261375897743) (lf 113261375897743)) (node (lf 12684992669) (lf 84667898535962) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1107976775717404708) (lf 14967038111) (lf 14967038111)) (lf 3178765)) (node (node (lf 119859250970779) (lf 8043681228427855724584) (lf 119859250970779) (lf 119859250970779)) (node (lf 57729259987013) (lf 141303753916484) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 9224263840848648126502) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729)) (node (node (lf 102266259734699) (lf 9298239972726016966702) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436448841) (lf 1108013059601661960) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1044946171204288580) (lf 68727329169461) (lf 68727329169461)) (lf 3162487)) (node (node (lf 65424633258023) (lf 9298122896727891165262) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 78069889384462) (lf 16711885015) (lf 16711885015)) (lf 69827243630651) (lf 9298239956233342550032))) (node (node (node (lf 679987) (lf 8043564129339985739806) (lf 679987) (lf 679987)) (node (lf 17114325179) (lf 141303619682340) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 135247849472036) (lf 1826977) (lf 1826977)) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 9298140890235679752232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 58829174317131) (lf 135248588226642) (lf 58829174317131) (lf 58829174317131)) (node (lf 15369609389) (lf 1107978974740758570) (lf 15369609389) (lf 15369609389)) (lf 3162443)) (node (node (lf 97318524510375) (lf 9371873831031705026614) (lf 97318524510375) (lf 97318524510375)) (node (lf 50033618231379) (lf 137447141048332) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 1044946171204354122) (lf 69827109511255) (lf 69827109511255)) (lf 3391869)) (node (node (lf 3825639449) (lf 9372081016405773746266) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 1044913185855520782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701) (lf 7822347312344609701912)))) (node (node (node (node (lf 1188972293469110281) (lf 9297915703657241051164) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 67623924949035) (lf 10805084172) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 9224137733462011756570) (lf 6241820701) (lf 6241820701)) (lf 140204578889951)) (node (node (lf 1253401) (lf 9298140884738121613342) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 141298653233194) (lf 2105533) (lf 2105533)) (node (lf 1908967) (lf 135247849734180) (lf 1908967) (lf 1908967)) (lf 3211559)) (node (node (lf 100617059377319) (lf 7379535393577343860780) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832738507) (lf 111055640756232) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 134148203774002) (lf 1974385) (lf 1974385)) (lf 3391835)) (node (node (lf 11879702697) (lf 9298239979323086733370) (lf 11879702697) (lf 11879702697)) (node (lf 134155184308437) (lf 111055641018380) (lf 134155184308437) (lf 134155184308437)) (lf 9372063017957968232630) (lf 7379400270195359711248))) (node (node (node (lf 1215997190170869775) (lf 9298059818845317169180) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4094124061) (lf 1157560353694859278) (lf 4094124061) (lf 4094124061)) (node (lf 6376054863) (lf 9224263834251578359834) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 3959676955) (lf 9297978760649094119464) (lf 3959676955) (lf 3959676955)) (node (lf 179225630408775) (lf 17247649842) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361844068098088) (lf 909818389160411174) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3326259)) (node (node (lf 1044936280432255142) (lf 7600959373956556062766) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 113813078204559) (lf 135247849472008) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 135247849734194) (lf 8255332435) (lf 8255332435)) (lf 3178857)) (node (node (lf 1482805) (lf 9298122893429356281928) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 78068681310222) (lf 5973401685) (lf 5973401685)) (lf 9445854497302812360888) (lf 8043555114444149587984))) (node (node (node (lf 26939175854089) (lf 9372080982320913285148) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341815) (lf 1157552657918656538) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 909820588183601188) (lf 778333) (lf 778333)) (lf 3326221)) (node (node (lf 10478164998020239958028) (lf 7822347321140702724136) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259970569) (lf 141300532396102) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266891) (lf 1098969576328806438) (lf 8255266891) (lf 8255266891)) (lf 3178821)) (node (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 1044913185854963724) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 137447141425220) (lf 139104664576213) (lf 139104664576213)) (lf 3342711)) (node (node (lf 12416639143) (lf 8855401042256591503444) (lf 12416639143) (lf 12416639143)) (node (lf 14564368537) (lf 1044913185855258638) (lf 14564368537) (lf 14564368537)) (lf 114248139087094465260372026) (lf 8043483061248158040088))) (node (node (node (lf 1482905) (lf 8043600158137004769310) (lf 1482905) (lf 1482905)) (node (lf 12819226783) (lf 1157518573862993958) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 5503483940) (lf 1810593) (lf 1810593)) (lf 3440925)) (node (node (lf 270361) (lf 9298275998224501112872) (lf 270361) (lf 270361)) (node (lf 1486246157188956235) (lf 1157560359734657128) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 131956697825452) (lf 1044928579018194986) (lf 131956697825452) (lf 131956697825452)) (lf 3342667)) (node (node (lf 96218744414351) (lf 9372062982216054931510) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107603027) (lf 91264968343564) (lf 6107603027) (lf 6107603027)) (node (lf 69826975031351) (lf 9076843030437243453514) (lf 69826975031351) (lf 69826975031351)) (lf 3506557)) (node (node (lf 12416639157) (lf 9372081032898448162936) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356811) (lf 84665751076890) (lf 138003676356811) (lf 138003676356811)) (lf 14020102025498824769596) (lf 9298113859841822457880)))) (node (node (node (node (lf 24740957921293) (lf 7822203199355556839452) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916399583387) (lf 141302814277644) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 84667898675226) (lf 14832853197) (lf 14832853197)) (lf 9445881521099733975230)) (node (node (lf 10330573028833030774792) (lf 9372080983420424912926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1450145) (lf 93467146076202) (lf 1450145) (lf 1450145)) (node (lf 2023655) (lf 1126027458379579428) (lf 2023655) (lf 2023655)) (lf 3326247)) (node (node (lf 126456052383911) (lf 8043681230626878980140) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535523106831) (lf 909818389160312840) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161131920359472) (lf 108857154650162) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3408225)) (node (node (lf 11879686289) (lf 7822347338732888768584) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254343) (lf 1098987168514752524) (lf 65426915254343) (lf 65426915254343)) (lf 2039929) (lf 6862945479326081286160))) (node (node (node (lf 96217938927759) (lf 8855364982673246896156) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009373) (lf 1157518573057687578) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 1107970178647998490) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 102815008792731) (lf 8855274917277769089064) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035945575865450695) (lf 141304022384690) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803301) (lf 1107976775717503014) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)) (node (node (lf 1400875) (lf 9298086850338686091310) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 135247849619464) (lf 14966972615) (lf 14966972615)) (node (lf 16846332147) (lf 1126027458379579442) (lf 16846332147) (lf 16846332147)) (lf 3359083)) (node (node (lf 64325524299813) (lf 9371927884122838220872) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385289) (lf 7305658328797149446158) (lf 5973385289) (lf 5973385289)) (lf 2056315) (lf 9297969740255699828752))) (node (node (node (lf 82209907429036952849055752) (lf 8043537107742221467678) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 10804936740) (lf 4228309039) (lf 4228309039)) (node (lf 761937) (lf 1107978974740693028) (lf 761937) (lf 761937)) (lf 3326223)) (node (node (lf 1302559) (lf 9298113868637915480104) (lf 1302559) (lf 1302559)) (node (lf 1044953874766045382) (lf 1157562556476244038) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16980517093) (lf 9224416963235979001894) (lf 16980517093) (lf 16980517093)) (lf 3342661)) (node (node (lf 33538124898317) (lf 8855274924974350483510) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948559) (lf 84667898478604) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 9002920943954426413126) (lf 139104664461525) (lf 139104664461525)) (lf 3449251)) (node (node (lf 135802505322663) (lf 9150666042126304673878) (lf 135802505322663) (lf 135802505322663)) (node (lf 9150562459341049888920) (lf 909805195021025294) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204578857147) (lf 6641602569237720039448))) (node (node (node (lf 14295670941) (lf 7822320294045380313118) (lf 14295670941) (lf 14295670941)) (node (lf 516145) (lf 1157533967026012198) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 909835981346619428) (lf 2105553) (lf 2105553)) (lf 3359007)) (node (node (lf 1319065) (lf 7600842279266732589100) (lf 1319065) (lf 1319065)) (node (lf 13826097355) (lf 1157562559697469558) (lf 13826097355) (lf 13826097355)) (node (lf 16175128783) (lf 9002902914162754109482) (lf 16175128783) (lf 16175128783)) (lf 3359055)) (node (node (lf 12819226791) (lf 9150485882748046737466) (lf 12819226791) (lf 12819226791)) (node (lf 7718232147) (lf 93461844148236) (lf 7718232147) (lf 7718232147)) (node (lf 13798732086116386258998) (lf 1126027458379579474) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 3408255)) (node (node (lf 12416622761) (lf 10804936712) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051466) (lf 1107970178647621658) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 16980598973) (lf 9372062965723380514840)))) (node (node (node (node (lf 1206988891270283277) (lf 9297978754052024352796) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 138001528610971) (lf 1157516373229092878) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353237) (lf 1125984577425653786) (lf 16980353237) (lf 16980353237)) (lf 1056889)) (node (node (lf 14564139161) (lf 8043564134837543878696) (lf 14564139161) (lf 14564139161)) (node (lf 46734412161093) (lf 1157560355573907498) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 765703199473877030) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 22542605918217) (lf 8855419034664868462636) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322848423588720623686) (lf 93461844148232) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1990771) (lf 1126008766681628722) (lf 1990771) (lf 1990771)) (lf 3514795)) (node (node (lf 3691421747) (lf 8043735289215570313288) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822150) (lf 127550328815628) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 113643749955257345633878072) (lf 7895963147455695224848))) (node (node (node (lf 95668115996815) (lf 8855401011470265925660) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107357) (lf 141297579343898) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 91262820859940) (lf 17114587355) (lf 17114587355)) (lf 3178761)) (node (node (lf 102265185861787) (lf 7527172394363048755240) (lf 102265185861787) (lf 102265185861787)) (node (lf 126458200178887) (lf 8657715268) (lf 126458200178887) (lf 126458200178887)) (node (lf 136905372803241) (lf 1044926379994939430) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 1342130966160048171) (lf 9150548926545760272430) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465229) (lf 127550328815624) (lf 5436465229) (lf 5436465229)) (node (lf 64329148440629) (lf 909835981346619460) (lf 64329148440629) (lf 64329148440629)) (lf 3457393)) (node (node (lf 134153036562613) (lf 9372062992111659581512) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973286937) (lf 765690006542303246) (lf 5973286937) (lf 5973286937)) (lf 68727732002907) (lf 7822320286348798918672))) (node (node (node (lf 936845490254913678) (lf 6862963501421172195358) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8523341871) (lf 17247535140) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 111055640870948) (lf 1827037) (lf 1827037)) (lf 3375385)) (node (node (lf 10671579279) (lf 9298122875837170237480) (lf 10671579279) (lf 10671579279)) (node (lf 1044953874766045382) (lf 1157560357721391178) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16980517037) (lf 909820588183666730) (lf 16980517037) (lf 16980517037)) (lf 3260743)) (node (node (lf 103365905588394) (lf 9150485880549023481910) (lf 103365905588394) (lf 103365905588394)) (node (lf 14027432081) (lf 4563697676) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 1126008766681727046) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3219847)) (node (node (lf 3825655861) (lf 9150666044325327929434) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 9002902898769591320590) (lf 67626072694859) (lf 67626072694859)) (lf 9372081034555501002938) (lf 7896107267041817853976))) (node (node (node (lf 14429708441) (lf 8043708244528061857822) (lf 14429708441) (lf 14429708441)) (node (lf 96718788214909369626001440) (lf 141298384912422) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 23757471850) (lf 1126008766681628708) (lf 23757471850) (lf 23757471850)) (lf 3490079)) (node (node (lf 160532187643941) (lf 7527082324569524437036) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535388921925) (lf 78068681129992) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114652879) (lf 1107978974741020714) (lf 17114652879) (lf 17114652879)) (lf 3424597)) (node (node (lf 3288719377) (lf 8043699252721969889338) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369477) (lf 4563812364) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672215) (lf 9224471042715391262824) (lf 140204444672215) (lf 140204444672215)) (lf 3539327)) (node (node (lf 16711622809) (lf 10805198856) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820175514) (lf 7305658335394219212826) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 139104664395965) (lf 6862900449926877265948))))) (node (node (node (node (node (lf 40133852274697) (lf 7600815248872875294748) (lf 40133852274697) (lf 40133852274697)) (node (lf 67624193450027) (lf 141303753916424) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869853) (lf 765696603612069914) (lf 6241869853) (lf 6241869853)) (lf 14093889002893577273406)) (node (node (lf 117659959279768) (lf 9371909846634584522782) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548473) (lf 93461844148257) (lf 1548473) (lf 1548473)) (node (lf 1908965) (lf 1126010965704917028) (lf 1908965) (lf 1908965)) (lf 3309861)) (node (node (lf 161631296618535) (lf 8855247897879028072492) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249052440094493458444) (lf 3355738120) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131956832059566) (lf 111055641018418) (lf 131956832059566) (lf 131956832059566)) (lf 3490135)) (node (node (lf 7583703081) (lf 9298140900131284402234) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262711230546) (lf 134148203626508) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204310192311) (lf 9297843639466133225488))) (node (node (node (lf 43432789811215) (lf 7822320292945868685340) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227824150619963546) (lf 141296774299662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 891797394118197274) (lf 6376087631) (lf 6376087631)) (lf 2105585)) (node (node (lf 3959660571) (lf 7379517376979811090472) (lf 3959660571) (lf 3959660571)) (node (lf 178126521466949) (lf 111055640870945) (lf 178126521466949) (lf 178126521466949)) (node (lf 62129453998121) (lf 9076563787469136674854) (lf 62129453998121) (lf 62129453998121)) (lf 3162419)) (node (node (lf 128104984289447) (lf 8043618181331607306286) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448519) (lf 5503336456) (lf 14027448519) (lf 14027448519)) (node (lf 8255365235) (lf 1126010965704917042) (lf 8255365235) (lf 8255365235)) (lf 3260771)) (node (node (lf 7717969971) (lf 8043744296414825070664) (lf 7717969971) (lf 7717969971)) (node (lf 16577650887) (lf 693632411296284686) (lf 16577650887) (lf 16577650887)) (lf 136905775456441) (lf 6862963493724590800912))) (node (node (node (lf 1187857) (lf 9298239962830412316700) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 88521021472794) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 93461844148260) (lf 17114587343) (lf 17114587343)) (lf 3195149)) (node (node (lf 10478020867438799962124) (lf 8855337967672552390696) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 40136939708425) (lf 141304022384708) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 909818389697478694) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506497)) (node (node (lf 11678351531) (lf 9372062977818008420398) (lf 11678351531) (lf 11678351531)) (node (lf 7583965261) (lf 78068681129996) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 127550328815684) (lf 139104933028083) (lf 139104933028083)) (lf 3211639)) (node (node (lf 65425170161703) (lf 9371909873022863589454) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384921) (lf 891790796242960398) (lf 14564384921) (lf 14564384921)) (lf 69827243499579) (lf 9372026932528314974224))) (node (node (node (lf 1286297) (lf 6862999530218191224862) (lf 1286297) (lf 1286297)) (node (lf 12819292335) (lf 141303753916452) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 137447141163044) (lf 1810649) (lf 1810649)) (lf 3522841)) (node (node (lf 1318945) (lf 9371927866530652176424) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 141303753916498) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980222125) (lf 1125993373518676010) (lf 16980222125) (lf 16980222125)) (lf 3195211)) (node (node (lf 11879702699) (lf 9371900852629469298742) (lf 11879702699) (lf 11879702699)) (node (lf 63227757764691) (lf 91262820859916) (lf 63227757764691) (lf 63227757764691)) (node (lf 69827109511223) (lf 1098989367538106442) (lf 69827109511223) (lf 69827109511223)) (lf 3416479)) (node (node (lf 8120639541) (lf 9298276037806919712880) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357895706) (lf 1098956382189273102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020102025499227619420) (lf 8855364980474223640600)))) (node (node (node (node (lf 1188989885655154697) (lf 9371702679952213475356) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 67623924949019) (lf 8657600524) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241755165) (lf 84666959151130) (lf 6241755165) (lf 6241755165)) (lf 140204578889919)) (node (node (lf 1261056276323049480) (lf 9371927861033094037534) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1515697) (lf 1157533967294447658) (lf 1515697) (lf 1515697)) (node (lf 16577798375) (lf 137447141425188) (lf 16577798375) (lf 16577798375)) (lf 3227943)) (node (node (lf 100067236446375) (lf 8043618180232095678508) (lf 100067236446375) (lf 100067236446375)) (node (lf 120960239378634) (lf 5503221768) (lf 120960239378634) (lf 120960239378634)) (node (lf 1657395039200673872) (lf 135247849619506) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3539291)) (node (node (lf 11879702673) (lf 9298276008120105762874) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 5503483916) (lf 1761367) (lf 1761367)) (lf 9150697582724241866934) (lf 9371648630159615164432))) (node (node (node (lf 1216014782356914191) (lf 9371846795140289593372) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4094074925) (lf 1157562552718147598) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 909811792627712026) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 6107160603) (lf 7379535391378320605224) (lf 6107160603) (lf 6107160603)) (node (lf 179226167279687) (lf 141302814277682) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621357445551554600) (lf 91264968441894) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391797)) (node (node (lf 127555161366694) (lf 7822320302841473335342) (lf 127555161366694) (lf 127555161366694)) (node (lf 14966972619) (lf 137447141163016) (lf 14966972619) (lf 14966972619)) (node (lf 8255332403) (lf 137447141425202) (lf 8255332403) (lf 8255332403)) (lf 3211625)) (node (node (lf 33538661834789) (lf 9371909869724328706120) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 78070828793870) (lf 5973401673) (lf 5973401673)) (lf 9445854497302812229816) (lf 8855211853688846254096))) (node (node (node (lf 44531361882121) (lf 6420223629252828135454) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228341807) (lf 1157559254988521498) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 93463991631908) (lf 778329) (lf 778329)) (lf 3211535)) (node (node (lf 12684861595) (lf 8855364989270316662824) (lf 12684861595) (lf 12684861595)) (node (lf 99135754527527676485877768) (lf 1157552660871446598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255266859) (lf 1107976775717765158) (lf 8255266859) (lf 8255266859)) (lf 3195205)) (node (node (lf 26941055131685) (lf 9150485879449511854132) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 765696601867108364) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1126035154961088580) (lf 139104933028053) (lf 139104933028053)) (lf 3375481)) (node (node (lf 135802102669479) (lf 9298239993616737894484) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 1098956382189010958) (lf 16711885001) (lf 16711885001)) (lf 140204713140467) (lf 9371648634557661675544))) (node (node (node (lf 1745049) (lf 8043618172535514284062) (lf 1745049) (lf 1745049)) (node (lf 17114325167) (lf 91270270042150) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 127550328700964) (lf 1777873) (lf 1777873)) (lf 3473693)) (node (node (lf 270353) (lf 9372062974519473537064) (lf 270353) (lf 270353)) (node (lf 1486246157188972619) (lf 1157562558757945448) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 138554572898476) (lf 1107978974740906026) (lf 138554572898476) (lf 138554572898476)) (lf 3375437)) (node (node (lf 11745452199) (lf 9372080996614564446262) (lf 11745452199) (lf 11745452199)) (node (lf 7718215763) (lf 1044926379994693644) (lf 7718215763) (lf 7718215763)) (node (lf 13798732086666477846614) (lf 9076897073632771997770) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 3539325)) (node (node (lf 12416639145) (lf 10805583884) (lf 12416639145) (lf 12416639145)) (node (lf 122610245001371) (lf 84666959036442) (lf 122610245001371) (lf 122610245001371)) (lf 16980599029) (lf 8855401009271242670104)))) (node (node (node (node (lf 42333143965709) (lf 9297942725255005323292) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393243) (lf 141303619682316) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 1044919782925025306) (lf 16980353243) (lf 16980353243)) (lf 2105473)) (node (node (lf 1515673) (lf 6641602578033813061672) (lf 1515673) (lf 1515673)) (node (lf 2105521) (lf 141298653347882) (lf 2105521) (lf 2105521)) (node (lf 1892551) (lf 1108019656671526948) (lf 1892551) (lf 1892551)) (lf 3162411)) (node (node (lf 126456052433063) (lf 8855337969871575646252) (lf 126456052433063) (lf 126456052433063)) (node (lf 52232104534087) (lf 91264968343560) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974505) (lf 1044943972181000242) (lf 1974505) (lf 1974505)) (lf 3440993)) (node (node (lf 16174686381) (lf 8855365006862502707272) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 111056177938444) (lf 65426781003847) (lf 65426781003847)) (lf 66528440393833) (lf 7379454313390888255504))) (node (node (node (lf 113810124972175) (lf 9298086840443081441308) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 84665751052314) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 1125984577425915930) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 120407194837147) (lf 9150422822457658785832) (lf 120407194837147) (lf 120407194837147)) (node (lf 117661570236615) (lf 141300532297796) (lf 117661570236615) (lf 117661570236615)) (node (lf 136904835899593) (lf 1125991174495420454) (lf 136904835899593) (lf 136904835899593)) (lf 3424567)) (node (node (lf 32438747504683) (lf 9371873826633658515502) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165199) (lf 108857154650120) (lf 13893165199) (lf 13893165199)) (node (lf 16846348531) (lf 1108019656671526962) (lf 16846348531) (lf 16846348531)) (lf 3285391)) (node (node (lf 11363716799950966136882) (lf 9298239987019668127816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901717) (lf 747675608972312590) (lf 8120901717) (lf 8120901717)) (lf 69827377979499) (lf 9371765723749927010320))) (node (node (node (lf 96767761850510) (lf 9297915704756752678942) (lf 96767761850510) (lf 96767761850510)) (node (lf 4228309023) (lf 8657453092) (lf 4228309023) (lf 4228309023)) (node (lf 729169) (lf 1125993373518610468) (lf 729169) (lf 729169)) (lf 3440913)) (node (node (lf 10551960982613844549658) (lf 9371900844932887904296) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 118761216090310) (lf 141300800831562) (lf 118761216090310) (lf 118761216090310)) (node (lf 16175112397) (lf 9224480013630762303526) (lf 16175112397) (lf 16175112397)) (lf 3162439)) (node (node (lf 11068316686594672508940) (lf 9150422830154240180278) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448465) (lf 1098962979258581004) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 1044943972181098566) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3473785)) (node (node (lf 16577388711) (lf 9298239994716249522262) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 78070829056014) (lf 1794139) (lf 1794139)) (lf 140204578660539) (lf 9371765728147973521432))) (node (node (node (lf 1745077) (lf 8043681222930297585694) (lf 1745077) (lf 1745077)) (node (lf 466993) (lf 91264968343585) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 108857154650148) (lf 1712289) (lf 1712289)) (lf 3408159)) (node (node (lf 1319057) (lf 6715425585324827770924) (lf 1319057) (lf 1319057)) (node (lf 14631403723) (lf 84664140267528) (lf 14631403723) (lf 14631403723)) (node (lf 17114734799) (lf 909820588720734250) (lf 17114734799) (lf 17114734799)) (lf 3457359)) (node (node (lf 11745419407) (lf 9298059835337991585850) (lf 11745419407) (lf 11745419407)) (node (lf 7718264915) (lf 93463052107788) (lf 7718264915) (lf 7718264915)) (node (lf 140204444672243) (lf 1108019656671526994) (lf 140204444672243) (lf 140204444672243)) (lf 3441023)) (node (node (lf 16711622837) (lf 17247535112) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253801626) (lf 6272640667264605274138) (lf 999920078253801626) (lf 999920078253801626)) (lf 139105067049149) (lf 9372080980121890029592)))) (node (node (node (node (lf 1207006484530069517) (lf 9371765730346996776988) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 138001260044443) (lf 1157518572252381198) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353229) (lf 84667898822682) (lf 16980353229) (lf 16980353229)) (lf 1056881)) (node (node (lf 1269787) (lf 8855220874082240544808) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 1157562554597195818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15503777959) (lf 765703200681836582) (lf 15503777959) (lf 15503777959)) (lf 3326251)) (node (node (lf 57727112241189) (lf 9150666019036560490540) (lf 57727112241189) (lf 57727112241189)) (node (lf 100948774286038799349235726) (lf 93463991631880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 111056177938482) (lf 7986913395) (lf 7986913395)) (lf 3539297)) (node (node (lf 63225610018867) (lf 8855392028460266979400) (lf 63225610018867) (lf 63225610018867)) (node (lf 14564384967) (lf 134148203888652) (lf 14564384967) (lf 14564384967)) (lf 136905775554793) (lf 8043537100045640073232))) (node (node (node (lf 113260302041231) (lf 8855419025868775440412) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091067) (lf 141297579491354) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 91264028819492) (lf 14967070879) (lf 14967070879)) (lf 3211529)) (node (node (lf 119857371906203) (lf 7600959370658021179432) (lf 119857371906203) (lf 119857371906203)) (node (lf 1646665) (lf 17247649860) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 1125991174495567910) (lf 132506789159081) (lf 132506789159081)) (lf 3375425)) (node (node (lf 1342130966965354539) (lf 9298122879135705120814) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436465225) (lf 134148203888648) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 108857154650180) (lf 68727597867093) (lf 68727597867093)) (lf 3482023)) (node (node (lf 1499191) (lf 9372081006510169096264) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 7305676343195658960910) (lf 8120901657) (lf 8120901657)) (lf 68727732002875) (lf 7896107262643771342864))) (node (node (node (lf 114361021759633) (lf 7600833264370896437278) (lf 114361021759633) (lf 114361021759633)) (node (lf 12819325111) (lf 141300532297764) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 5503336484) (lf 1827033) (lf 1827033)) (lf 3408153)) (node (node (lf 122606218076303) (lf 9371909852132142661672) (lf 122606218076303) (lf 122606218076303)) (node (lf 127557846040777) (lf 1157562556744679498) (lf 127557846040777) (lf 127557846040777)) (node (lf 16174915757) (lf 93463991697450) (lf 16174915757) (lf 16174915757)) (lf 3293511)) (node (node (lf 1433647) (lf 9371846809433940754486) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 5503221772) (lf 16174948553) (lf 16174948553)) (node (lf 9298262528114529304756) (lf 9003056051943247773766) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3244411)) (node (node (lf 3825655849) (lf 9298239996915272777818) (lf 3825655849) (lf 3825655849)) (node (lf 50033349713947) (lf 9224263827654508593166) (lf 50033349713947) (lf 50033349713947)) (lf 1144052860663316666) (lf 8855337958876459368472))) (node (node (node (lf 14429905049) (lf 9371873817837565493278) (lf 14429905049) (lf 14429905049)) (node (lf 1564861) (lf 1157552658723962918) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 111056177938468) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 160532187676709) (lf 7600869300864496861228) (lf 160532187676709) (lf 160532187676709)) (node (lf 51132458688581) (lf 78070828613640) (lf 51132458688581) (lf 51132458688581)) (node (lf 15503843503) (lf 1125993373518938154) (lf 15503843503) (lf 15503843503)) (lf 3490133)) (node (node (lf 7583703087) (lf 9150512904345811009594) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 108856349179916) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672183) (lf 9224480049914646020200) (lf 140204444672183) (lf 140204444672183)) (lf 5756068777307456864272)) (node (node (lf 1531963) (lf 8657715208) (lf 1531963) (lf 1531963)) (node (lf 1126021967331803290) (lf 747682206042079258) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 9445872513900345000124) (lf 8043492070646436053020))))) (node (node (node (node (node (lf 40134926016521) (lf 7822176177757792567324) (lf 40134926016521) (lf 40134926016521)) (node (lf 67624193450011) (lf 3355713548) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820749) (lf 7305676349792728727578) (lf 6241820749) (lf 6241820749)) (lf 14093889002893308837950)) (node (node (lf 14362787992) (lf 8855419026968287068190) (lf 14362787992) (lf 14362787992)) (node (lf 1548465) (lf 93469293297706) (lf 1548465) (lf 1548465)) (node (lf 16443580645) (lf 127550328815652) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 161631833489447) (lf 9150395803058917769260) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249052440094493409292) (lf 4563697672) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139654084542638) (lf 5503483954) (lf 139654084542638) (lf 139654084542638)) (lf 3539287)) (node (node (lf 7583703057) (lf 9371927876426256826426) (lf 7583703057) (lf 7583703057)) (node (lf 16443449557) (lf 135247849472012) (lf 16443449557) (lf 16443449557)) (lf 9372063017957968363734) (lf 9371630615761105649680))) (node (node (node (lf 43433863553039) (lf 7896107269240841109532) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548349) (lf 1157552657113350158) (lf 1548349) (lf 1548349)) (node (lf 8523604059) (lf 8560181047596826542106) (lf 8523604059) (lf 8523604059)) (lf 3187075)) (node (node (lf 6107144219) (lf 8855256902879259574312) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 111059332055090) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 91264028917798) (lf 66527500509225) (lf 66527500509225)) (lf 3227955)) (node (node (lf 128105521160359) (lf 9297996778346138517550) (lf 128105521160359) (lf 128105521160359)) (node (lf 122609439695047) (lf 127550328553480) (lf 122609439695047) (lf 122609439695047)) (node (lf 7986896979) (lf 127550328815666) (lf 7986896979) (lf 7986896979)) (lf 3309923)) (node (node (lf 7718002739) (lf 8855401035659521736776) (lf 7718002739) (lf 7718002739)) (node (lf 1108007568621101254) (lf 693632413443768334) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 136905641238713) (lf 7379472327789397770256))) (node (node (node (lf 9346855575561) (lf 9372026939125384740892) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091037) (lf 84671053053978) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 93463052107812) (lf 14966972575) (lf 14966972575)) (lf 3244301)) (node (node (lf 10478164998020239958042) (lf 9298059825442386935848) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729796874311) (lf 1157536168196784198) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579047833768) (lf 9076707902657212792870) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522881)) (node (node (lf 12483657899) (lf 9372080992216517935150) (lf 12483657899) (lf 12483657899)) (node (lf 5436448785) (lf 909805195020582924) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320661) (lf 134148203888708) (lf 136905641320661) (lf 136905641320661)) (lf 3252619)) (node (node (lf 11437512784544570728498) (lf 9298239990318203011150) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564368585) (lf 909805195020877838) (lf 14564368585) (lf 14564368585)) (lf 67627146502203) (lf 9372080975723843518480))) (node (node (node (lf 12147990681) (lf 8043591150937750011934) (lf 12147990681) (lf 12147990681)) (node (lf 12819292319) (lf 141304022384676) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 108856349327396) (lf 1810641) (lf 1810641)) (lf 3375389)) (node (node (lf 270367) (lf 9298239969427482083368) (lf 270367) (lf 270367)) (node (lf 1486237360290627659) (lf 141304022384722) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554573095116) (lf 891806189405896746) (lf 138554573095116) (lf 138554573095116)) (lf 3244363)) (node (node (lf 11879702695) (lf 9150666024534118629430) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 91264028819468) (lf 5839167571) (lf 5839167571)) (node (lf 66528440148023) (lf 1107996566927065162) (lf 66528440148023) (lf 66528440148023)) (lf 3441021)) (node (node (lf 3825541145) (lf 9372063014101892137072) (lf 3825541145) (lf 3825541145)) (node (lf 121510733373595) (lf 1107963581578231822) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672658288700) (lf 7896161310237346398232)))) (node (node (node (node (lf 1188989886728896521) (lf 6641602571436743295004) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 67623924883483) (lf 17247535116) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369885) (lf 891797393312727066) (lf 8389369885) (lf 8389369885)) (lf 17114816735)) (node (node (lf 1261056277933719577) (lf 9298239963929923944478) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1515681) (lf 1157536166317735978) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 1099005860212703268) (lf 15638257863) (lf 15638257863)) (lf 3260711)) (node (node (lf 1035927981531660455) (lf 8855274919476792344620) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 91262820859912) (lf 1695823) (lf 1695823)) (node (lf 1657395039200477232) (lf 137447141310514) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3318163)) (node (node (lf 16174686383) (lf 9372062984415078187066) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 909835981346619404) (lf 48934106587207) (lf 48934106587207)) (lf 9372063017957162926262) (lf 7379409277394614468624))) (node (node (node (lf 1216014783430656015) (lf 7600977378459460927516) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094074909) (lf 141297579229210) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1044919782925287450) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 50031738740763) (lf 7600896320263237877800) (lf 50031738740763) (lf 50031738740763)) (node (lf 179226167328839) (lf 141303619682354) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361843598065704) (lf 1044926379994791974) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473717)) (node (node (lf 127555698237606) (lf 8855337970971087274030) (lf 127555698237606) (lf 127555698237606)) (node (lf 122609439694991) (lf 5503483912) (lf 122609439694991) (lf 122609439694991)) (node (lf 7718199347) (lf 1099005860212703282) (lf 7718199347) (lf 7718199347)) (lf 3309929)) (node (node (lf 64324987412517) (lf 8855419050058031251528) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 747675606824828942) (lf 8120901719) (lf 8120901719)) (lf 9445854497302006923448) (lf 9150359758868735950864))) (node (node (node (lf 82209907429036952849072140) (lf 7379454321087469649950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 1157562553523453978) (lf 4228341791) (lf 4228341791)) (node (lf 1056863) (lf 1044928579017981988) (lf 1056863) (lf 1056863)) (lf 3244303)) (node (node (lf 14832345243) (lf 9298086847040151207976) (lf 14832345243) (lf 14832345243)) (node (lf 128107132035271) (lf 1157559257941311558) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181262891) (lf 1125991174495682598) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 33538124898341) (lf 9372026952319524274228) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448525) (lf 84665750994956) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 909835981883523142) (lf 139104933028021) (lf 139104933028021)) (lf 3408249)) (node (node (lf 16577405111) (lf 9372026969911710318676) (lf 16577405111) (lf 16577405111)) (node (lf 14564270233) (lf 1107963581577969678) (lf 14564270233) (lf 14564270233)) (lf 140204713140443) (lf 8043492068447412797464))) (node (node (node (lf 1482909) (lf 9371783745845017919518) (lf 1482909) (lf 1482909)) (node (lf 17114325151) (lf 141298384650278) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 135247849619492) (lf 2105561) (lf 2105561)) (lf 3490077)) (node (node (lf 1319071) (lf 9372080988917983051816) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 1157560360539963508) (lf 120410416455883) (lf 120410416455883)) (node (lf 138553767592108) (lf 891806190211219498) (lf 138553767592108) (lf 138553767592108)) (lf 3457357)) (node (node (lf 12819226795) (lf 8043681238323460374586) (lf 12819226795) (lf 12819226795)) (node (lf 63228026216531) (lf 1107976775717404684) (lf 63228026216531) (lf 63228026216531)) (node (lf 13798732086666477846582) (lf 1099005860212703314) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 3359103)) (node (node (lf 12416639129) (lf 141303753916449) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356763) (lf 891797393312612378) (lf 138003676356763) (lf 138003676356763)) (lf 139105067245757) (lf 9298239960631389061144)))) (node (node (node (node (lf 42334217707533) (lf 6862999529118679597084) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015911211163) (lf 141303753916428) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 1098962979258777626) (lf 14832853149) (lf 14832853149)) (lf 1056895)) (node (node (lf 1777817) (lf 7379472340983537303592) (lf 1777817) (lf 1777817)) (node (lf 2105505) (lf 1157552658992398378) (lf 2105505) (lf 2105505)) (node (lf 1892519) (lf 1126034055449444388) (lf 1892519) (lf 1892519)) (lf 3195179)) (node (node (lf 1384489) (lf 9150485875051465343020) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 1107976775717404680) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974481) (lf 1098987168514752562) (lf 1974481) (lf 1974481)) (lf 3473761)) (node (node (lf 11879653521) (lf 9298086864632337252424) (lf 11879653521) (lf 11879653521)) (node (lf 65427317907527) (lf 1107996566926999564) (lf 65427317907527) (lf 65427317907527)) (lf 66528306077753) (lf 7527028265980833103888))) (node (node (node (lf 113811198713999) (lf 8855392004271011168284) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 88521021210650) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 9224480007033692536858) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 120409073885339) (lf 9297996775047603634216) (lf 120409073885339) (lf 120409073885339)) (node (lf 126457663258823) (lf 141300800766020) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904835899561) (lf 891803990382641190) (lf 136904835899561) (lf 136904835899561)) (lf 3522871)) (node (node (lf 58827026571307) (lf 9298113871936450363438) (lf 58827026571307) (lf 58827026571307)) (node (lf 8191291231262545068174) (lf 1098987168514752520) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 137455464251635) (lf 1126034055449444402) (lf 137455464251635) (lf 137455464251635)) (lf 3408241)) (node (node (lf 16443187381) (lf 9372026963314640552008) (lf 16443187381) (lf 16443187381)) (node (lf 5973385241) (lf 9076545759876487626766) (lf 5973385241) (lf 5973385241)) (lf 69827377979483) (lf 9371783738148436525072))) (node (node (node (lf 114359947894926) (lf 6420241643651337650206) (lf 114359947894926) (lf 114359947894926)) (node (lf 8523341879) (lf 17247387684) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 4563812388) (lf 1056857) (lf 1056857)) (lf 3457297)) (node (node (lf 86441664369572614550798350) (lf 8855401018067335692328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127557309112518) (lf 1157552661139882058) (lf 127557309112518) (lf 127557309112518)) (node (lf 16175112365) (lf 93463052173354) (lf 16175112365) (lf 16175112365)) (lf 3211591)) (node (node (lf 11879686315) (lf 7822320307239519846454) (lf 11879686315) (lf 11879686315)) (node (lf 14027432137) (lf 1125984577425457164) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 1098987168514850886) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3506553)) (node (node (lf 1107989974287311014) (lf 9372026971011221946454) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626206978131) (lf 1125977980356034574) (lf 67626206978131) (lf 67626206978131)) (lf 1144052860663513306) (lf 7600959361861928157208))) (node (node (node (lf 116560313417880) (lf 8855337962174994251806) (lf 116560313417880) (lf 116560313417880)) (node (lf 1056825) (lf 91270270304294) (lf 1056825) (lf 1056825)) (node (lf 9445732885817342951584) (lf 1098987168514752548) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440927)) (node (node (lf 29140078370853) (lf 6862999537914772619308) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631420107) (lf 3355541512) (lf 14631420107) (lf 14631420107)) (node (lf 17114734767) (lf 1044928579018309674) (lf 17114734767) (lf 17114734767)) (lf 3277139)) (node (node (lf 7010555477762724118670) (lf 9371846811632964010042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12470512453668972429395) (lf 891806189405683724) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 136905775538391) (lf 1126034055449444434) (lf 136905775538391) (lf 136905775538391)) (lf 3473791)) (node (node (lf 12416524441) (lf 141300532297736) (lf 12416524441) (lf 12416524441)) (node (lf 1126021967399051418) (lf 747682203894595610) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 16980549853) (lf 6346391615862070296604)))) (node (node (node (node (lf 1207006484530167821) (lf 8043618171436002656284) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 855787295844155546) (lf 141296774037518) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832738461) (lf 1044919782925172762) (lf 14832738461) (lf 14832738461)) (lf 2105599)) (node (node (lf 2080612379) (lf 9297942731852075089960) (lf 2080612379) (lf 2080612379)) (node (lf 1459212463857270853) (lf 10805084210) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1908841) (lf 7305676356389798494246) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 31338833174537) (lf 7822239238048180518958) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322848423588720623630) (lf 4563812360) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8255348851) (lf 1044946171204288562) (lf 8255348851) (lf 8255348851)) (lf 3162467)) (node (node (lf 3959857203) (lf 9150539933640156676168) (lf 3959857203) (lf 3959857203)) (node (lf 16577667287) (lf 135247849734156) (lf 16577667287) (lf 16577667287)) (lf 136905775554777) (lf 9297915697060171284496))) (node (node (node (lf 113261375783055) (lf 9150566931048665137180) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058221) (lf 909811795781828634) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 909818389160312868) (lf 14967038159) (lf 14967038159)) (lf 3293449)) (node (node (lf 981886983952629915) (lf 7822320299542938452008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 44535120453701) (lf 141302814277700) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 891803991187963942) (lf 136904835670185) (lf 136904835670185)) (lf 3408193)) (node (node (lf 1342130966965370923) (lf 9371909855430677545006) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583965263) (lf 135247849734152) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 1126008766681628740) (lf 68727597867061) (lf 68727597867061)) (lf 3506545)) (node (node (lf 31339772796967) (lf 8043708269816829296716) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 765690007481827342) (lf 14564384981) (lf 14564384981)) (lf 68727731871803) (lf 8855337954478412857360))) (node (node (node (lf 417819) (lf 8043555122140730982430) (lf 417819) (lf 417819)) (node (lf 12819325103) (lf 10805198884) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 127550328553508) (lf 1827025) (lf 1827025)) (lf 3424537)) (node (node (lf 12819095695) (lf 8855419032465845207080) (lf 12819095695) (lf 12819095695)) (node (lf 1663051) (lf 141302814277714) (lf 1663051) (lf 1663051)) (node (lf 16980418765) (lf 1044928579018047530) (lf 16980418765) (lf 16980418765)) (lf 3342663)) (node (node (lf 25841409253391) (lf 7822347328837284118582) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 134148203511820) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 9224416980828165046342) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3277179)) (node (node (lf 3825655833) (lf 9298276025712291807322) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 909805195557945358) (lf 67626072694811) (lf 67626072694811)) (lf 1135045111048782010) (lf 9298059816646293913624))) (node (node (node (lf 14429905055) (lf 8043735266125826129950) (lf 14429905055) (lf 14429905055)) (node (lf 1564849) (lf 1157559255793827878) (lf 1564849) (lf 1564849)) (node (lf 1990885) (lf 1044946171204288548) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 84665750994952) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114456239) (lf 9076843012845057409066) (lf 17114456239) (lf 17114456239)) (lf 3539285)) (node (node (lf 3288703017) (lf 9371873833230728282170) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 111055640870924) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 9224480056511715786868) (lf 136905775308983) (lf 136905775308983)) (lf 7379382255796850196496)) (node (node (lf 67624059232307) (lf 17247649800) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 9076545766473557393434) (lf 1810525) (lf 1810525)) (lf 2089087) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 40134926082057) (lf 7895963154052764991516) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439015923739) (lf 8657453068) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 765696604551594010) (lf 8389369941) (lf 8389369941)) (lf 17114816759)) (node (node (lf 14362787998) (lf 9150566932148176764958) (lf 14362787998) (lf 14362787998)) (node (lf 1548449) (lf 141298653085738) (lf 1548449) (lf 1548449)) (node (lf 2007269) (lf 134148203888676) (lf 2007269) (lf 2007269)) (lf 3162407)) (node (node (lf 161631833538599) (lf 9371756731943835041836) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027432139) (lf 108856349065224) (lf 14027432139) (lf 14027432139)) (node (lf 139653413453998) (lf 127550328700978) (lf 139653413453998) (lf 139653413453998)) (lf 3359067)) (node (node (lf 11879702701) (lf 9150666026733141884986) (lf 11879702701) (lf 11879702701)) (node (lf 16443482325) (lf 137447141163020) (lf 16443482325) (lf 16443482325)) (lf 9372063017957968363702) (lf 6198808649475800924176))) (node (node (node (lf 43433863667727) (lf 8855337961075482624028) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 1157559254183215118) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 9002902905366661087258) (lf 6376087583) (lf 6376087583)) (lf 3252619)) (node (node (lf 50031738724379) (lf 9150404808059149271080) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 141300800766002) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098120) (lf 891803990382493734) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309875)) (node (node (lf 101166882300070) (lf 9371783754641110941742) (lf 101166882300070) (lf 101166882300070)) (node (lf 13893198023) (lf 134148203626504) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 134148203888690) (lf 7986896947) (lf 7986896947)) (lf 3342691)) (node (node (lf 11289920815357227335731) (lf 9150548940839411433544) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1777753) (lf 9224065669270903930894) (lf 1777753) (lf 1777753)) (lf 136905641107641) (lf 7895981161854204739600))) (node (node (node (lf 26939175854093) (lf 9372062967922403770396) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564735) (lf 141297579606042) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 891806189405683748) (lf 17114587295) (lf 17114587295)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 9371846801737359360040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 108862456348742) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 1044926379995054118) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567)) (node (node (lf 12483674283) (lf 9371765743541136310324) (lf 12483674283) (lf 12483674283)) (node (lf 7583965257) (lf 78070828613644) (lf 7583965257) (lf 7583965257)) (node (lf 136905641320629) (lf 135247849734212) (lf 136905641320629) (lf 136905641320629)) (lf 3277175)) (node (node (lf 11437512784544570728486) (lf 9372081009808703979598) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885013) (lf 78070828908558) (lf 16711885013) (lf 16711885013)) (lf 114248065300118170422165562) (lf 7822122132363240767512))) (node (node (node (lf 14295474329) (lf 7822239229252087496734) (lf 14295474329) (lf 14295474329)) (node (lf 17114325175) (lf 765703206922960934) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 111055641018404) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 270365) (lf 9372026945722454507560) (lf 270365) (lf 270365)) (node (lf 1486246156383649867) (lf 1157559260223012968) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 138554573095084) (lf 93463991844906) (lf 138554573095084) (lf 138554573095084)) (lf 3293515)) (node (node (lf 105015105904807) (lf 9372026953419035902006) (lf 105015105904807) (lf 105015105904807)) (node (lf 63228026200147) (lf 891803990382395404) (lf 63228026200147) (lf 63228026200147)) (node (lf 65428660084791) (lf 1126010965704982602) (lf 65428660084791) (lf 65428660084791)) (lf 3473789)) (node (node (lf 8120639513) (lf 9372081028500401651824) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139035) (lf 1125977980356149262) (lf 138003542139035) (lf 138003542139035)) (lf 14020102025499227422780) (lf 8855392002071987912728)))) (node (node (node (node (lf 1188989886728962057) (lf 7379472334386467536924) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 94905178124558541550665754) (lf 141300532297740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853205) (lf 909811792090644506) (lf 14832853205) (lf 14832853205)) (lf 17114816703)) (node (node (lf 10330573028833030774792) (lf 9372026940224896368670) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 93463991631905) (lf 2105529) (lf 2105529)) (node (lf 15638257831) (lf 1108013059601661988) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 126455515512999) (lf 7896107278036934131756) (lf 126455515512999) (lf 126455515512999)) (node (lf 44535523139655) (lf 91264028819464) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161131920359472) (lf 909835981346619442) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375457)) (node (node (lf 11879686313) (lf 9372080998813587701818) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254355) (lf 108857154650124) (lf 65426915254355) (lf 65426915254355)) (lf 9372058511608756486326) (lf 8043492064049366286352))) (node (node (node (lf 1216014783430770703) (lf 8043699236229295472668) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107765) (lf 1157516374034399258) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 1098962979259039770) (lf 8523604047) (lf 8523604047)) (lf 3449251)) (node (node (lf 6107389979) (lf 8043618178033072422952) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 141303753916466) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 1098969576328544294) (lf 136905372803303) (lf 136905372803303)) (lf 3506485)) (node (node (lf 127555698294953) (lf 9150485876150976970798) (lf 127555698294953) (lf 127555698294953)) (node (lf 13893197967) (lf 127550328700936) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 1108013059601662002) (lf 16577896691) (lf 16577896691)) (lf 3342697)) (node (node (lf 64325255864357) (lf 9298140907827865796680) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401625) (lf 747675608032788494) (lf 5973401625) (lf 5973401625)) (lf 9445854496202495295672) (lf 7379481334988652527632))) (node (node (node (lf 82209907429036952849072136) (lf 7822176178857304195102) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 3355738145) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 1098971775351734308) (lf 761945) (lf 761945)) (lf 3293455)) (node (node (lf 990895282853224602) (lf 9371873823335123632168) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 128107668906183) (lf 1157560357452955718) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630370142498668586) (lf 9076843010646034153510) (lf 1630370142498668586) (lf 1630370142498668586)) (lf 3293509)) (node (node (lf 24741897609229) (lf 9372080995515052818484) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 84666958954508) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 8560199086184591867974) (lf 136905641074869) (lf 136905641074869)) (lf 3424633)) (node (node (lf 12819292327) (lf 9372081013107238862932) (lf 12819292327) (lf 12819292327)) (node (lf 16711884953) (lf 1125977980355887118) (lf 16711884953) (lf 16711884953)) (lf 139105067229371) (lf 7379454317788934766616))) (node (node (node (lf 1745053) (lf 7600959365160463040542) (lf 1745053) (lf 1745053)) (node (lf 516153) (lf 141298384797734) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 137447141310500) (lf 1777825) (lf 1777825)) (lf 3522845)) (node (node (lf 1319069) (lf 6641611587432091074604) (lf 1319069) (lf 1319069)) (node (lf 119860593524939) (lf 1157562559563251828) (lf 119860593524939) (lf 119860593524939)) (node (lf 17114734823) (lf 8560181056392919564330) (lf 17114734823) (lf 17114734823)) (lf 3490125)) (node (node (lf 11745452175) (lf 8855337977568157040698) (lf 11745452175) (lf 11745452175)) (node (lf 6107619411) (lf 1125991174495322124) (lf 6107619411) (lf 6107619411)) (node (lf 13798705064518622036022) (lf 1108013059601662034) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 3383707)) (node (node (lf 16711622839) (lf 17247076360) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 84667898560538) (lf 138003407790235) (lf 138003407790235)) (lf 16980599005) (lf 9372026936926361485336)))) (node (node (node (node (lf 42334217805837) (lf 8043591149838238384156) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610987) (lf 1157509776159227918) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 1107970178647736346) (lf 14832804045) (lf 14832804045)) (lf 1056893)) (node (node (lf 14564139161) (lf 7822203205952626606120) (lf 14564139161) (lf 14564139161)) (node (lf 9445588753034933305504) (lf 1157559256062263338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781959) (lf 1126035154961088548) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 26940786663461) (lf 8043708252224643252268) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232104534031) (lf 1125991174495322120) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175145137) (lf 1107994367903711282) (lf 16175145137) (lf 16175145137)) (lf 3490145)) (node (node (lf 16174686377) (lf 7896161336625625464904) (lf 16174686377) (lf 16174686377)) (node (lf 12618104422856315822162) (lf 1126010965704917004) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 113643749955258445145505848) (lf 7600815242275805528080))) (node (node (node (lf 113811198828687) (lf 9371900838335818137628) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 84671052791834) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 765703198936973348) (lf 14967070927) (lf 14967070927)) (lf 3383707)) (node (node (lf 120409073901723) (lf 9371783751342576058408) (lf 120409073901723) (lf 120409073901723)) (node (lf 126458200129735) (lf 10805198916) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108474212521) (lf 91264968589350) (lf 128108474212521) (lf 128108474212521)) (lf 3391803)) (node (node (lf 1342104577880981547) (lf 9371900848231422787630) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1712209) (lf 111056177938440) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1126035154961088562) (lf 2007157) (lf 2007157)) (lf 3441009)) (node (node (lf 16443220149) (lf 9298276015816687157320) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 765690005334343694) (lf 8120901705) (lf 8120901705)) (lf 69827377979451) (lf 7600959357463881646096))) (node (node (node (lf 936845490254913678) (lf 6641602572536254922782) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228243487) (lf 10805084196) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 108856349179940) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490065)) (node (node (lf 10551960982613844549646) (lf 9150548923247225389096) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 127557845983430) (lf 1157559258209747018) (lf 127557845983430) (lf 127557845983430)) (node (lf 16980517069) (lf 891806189405749290) (lf 16980517069) (lf 16980517069)) (lf 3227975)) (node (node (lf 12684992683) (lf 8855337975369133785142) (lf 12684992683) (lf 12684992683)) (node (lf 16174948557) (lf 3355738124) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618382004) (lf 1107994367903809606) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3187075)) (node (node (lf 1515577) (lf 9372081014206750490710) (lf 1515577) (lf 1515577)) (node (lf 52232909905947) (lf 891790797048430606) (lf 52232909905947) (lf 52232909905947)) (lf 1144052860663513274) (lf 7822320290746845429784))) (node (node (node (lf 12282224793) (lf 8043699237328807100446) (lf 12282224793) (lf 12282224793)) (node (lf 1056817) (lf 91268122820646) (lf 1056817) (lf 1056817)) (node (lf 942187) (lf 1107994367903711268) (lf 942187) (lf 942187)) (lf 3473695)) (node (node (lf 160531650773029) (lf 7379508371979579588652) (lf 160531650773029) (lf 160531650773029)) (node (lf 1679437) (lf 5503025160) (lf 1679437) (lf 1679437)) (node (lf 16174932143) (lf 1098971775352061994) (lf 16174932143) (lf 16174932143)) (lf 3293523)) (node (node (lf 3288719405) (lf 7600977394952135344186) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 93463991631884) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 1126035154961088594) (lf 136905775538359) (lf 136905775538359)) (lf 3506559)) (node (node (lf 16711622825) (lf 5503197192) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 747682205102555162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980549821) (lf 6641539521041959993372)))) (node (node (node (node (lf 1171471) (lf 9371783744745506291740) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261226) (lf 141296774184974) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1826911) (lf 1107970178647883802) (lf 1826911) (lf 1826911)) (lf 2105597)) (node (node (lf 32437673631771) (lf 9371729708147047514152) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 108862456250418) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642313) (lf 765703201621360678) (lf 66528037642313) (lf 66528037642313)) (lf 3506477)) (node (node (lf 57727112241161) (lf 7896026214343152943150) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 108856349179912) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 1098989367538040882) (lf 7852679251) (lf 7852679251)) (lf 3195235)) (node (node (lf 7717953587) (lf 9298113886230101524552) (lf 7717953587) (lf 7717953587)) (node (lf 14967038151) (lf 137447141425164) (lf 14967038151) (lf 14967038151)) (lf 136905775554745) (lf 9371702673355143708688))) (node (node (node (lf 927837191354318991) (lf 9298140883638609985564) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091061) (lf 1157536165243994138) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 91264968343588) (lf 17114587351) (lf 17114587351)) (lf 3326217)) (node (node (lf 119859250954395) (lf 7896107275837910876200) (lf 119859250954395) (lf 119859250954395)) (node (lf 48933166964805) (lf 141303619682372) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579048063176) (lf 8560181054193896308774) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961)) (node (node (lf 102816082665643) (lf 9150666020136072118318) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465169) (lf 137447141425160) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 111056177938500) (lf 66528305913909) (lf 66528305913909)) (lf 3539313)) (node (node (lf 65424767508519) (lf 8855392031758801862734) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 8560054940210190172174) (lf 14564384969) (lf 14564384969)) (lf 69827243630683) (lf 8855391997673941401616))) (node (node (node (lf 679963) (lf 7379481342685233922078) (lf 679963) (lf 679963)) (node (lf 12819325087) (lf 141302814277668) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 134148203626532) (lf 2105567) (lf 2105567)) (lf 3473689)) (node (node (lf 14966579343) (lf 9150566937645734903848) (lf 14966579343) (lf 14966579343)) (node (lf 50033081294923) (lf 141303619682386) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980418733) (lf 1098971775351799850) (lf 16980418733) (lf 16980418733)) (lf 3539273)) (node (node (lf 34637770743823) (lf 9298086854736732602422) (lf 34637770743823) (lf 34637770743823)) (node (lf 16174948497) (lf 135247849357324) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 9224471024023693590598) (lf 2023543) (lf 2023543)) (lf 3375485)) (node (node (lf 8120639543) (lf 9372063002007264231514) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 9224281842053018107918) (lf 67626072629275) (lf 67626072629275)) (lf 1144052310303523002) (lf 9371846792941266337816))) (node (node (node (lf 12215107736) (lf 8043744273325080887326) (lf 12215107736) (lf 12215107736)) (node (lf 1564833) (lf 1157560355305472038) (lf 1564833) (lf 1564833)) (node (lf 1990887) (lf 1098989367538040868) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 30239724216359) (lf 7896017206044386557996) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 84667898478600) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654084739278) (lf 9076897056040585953322) (lf 139654084739278) (lf 139654084739278)) (lf 3359063)) (node (node (lf 3288702993) (lf 8855419042361449857082) (lf 3288702993) (lf 3288702993)) (node (lf 64327403610181) (lf 5503336460) (lf 64327403610181) (lf 64327403610181)) (lf 140204310421719) (lf 7600743184681767469072)) (node (node (lf 67624059232299) (lf 141302814277640) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869909) (lf 9224119719063502241818) (lf 6241869909) (lf 6241869909)) (lf 14093889002893577470046) (lf 9371657643955939688476))))))
set_option maxRecDepth 524288 in
private def p26604 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ec3f78ab308960eb44ea807900f6223c032825304f2035c00f80570f860124311861d04e2011c06b8079111d012630e86230c42279455983ad13aa112c32d8e7b0fde078c35e86730c3e279c11980e70c2601e403d888f00ca094c13c80d7009227ba559c61d0c42188c4f281e30c3e279c29e86130e9a166424e861d0c42188c4f28293051e38e45594e7b83c6039c1dd808c9cd303a47344e79846639d22c6c6210c3a163273bc7510cb91afe35f82789c3f188c70f46fb8c3a13fa329c65d0ea2194a038c9cd00e22532319c6330df51ad631a86b48d631dbc3584e758c261d842f44e738eaa39c638c866095770b04560839315752ace09788c693ff128c4ff422f8a7a08ba2aec55d156539be311861f1ccb121c27348c78c461874463849f1cc9231e311861d118e26d2736c293051e04ba735c6710e1d397632e87510e2519562418e5c8c6318c432a470b8c6a1c2a338c76f0ce12ace5598abd058e27ca734c0910cce03223a1c7590e85397e310861d074616122aec55d0592397a733c46d08e20b4c3118621090a39742624e3f9c7e0a82732c4a511cd231e25088c693ff00144ff4e638c3e187431089e90c46279c238846d05b626ec24f800313fd3986310861f0c3a27a42b289d69cbf0b0c5654e5d8c461884238846d05260a3c09382d3091e12fa72dc29f1cb338fc07c4e579b3211e234ecde30d3939560308a789ca7086c6de4e5195ba01845554e4f955601745244d8d88f2363417349f5853e25a671f80f68e73121c71446678cce1d8c32d44c78c621ce2262c4c708f613122aec9f513e60b044ff45578aba11f42ab495b85260a3c09447d38c5e197404747b38556114e15080679b3a1b4a032c95b0c3a18844b4862312ce187c4b5861308da119c032844f08a60ecc1dd89630fa60e2429b8067103608cc2f487610c5a392439a87b3030a1442032c61f0c3a18844b4896b08da119c03285370a760e244b1406592b6187431089690c46259c30f896b0c2611c414a829300ca206c20682331c9e17a413987610c5a1cd4288834b00b61eca032c62312b61874310896912ce184c03285990e9e18bc39b8e490f66251e0c2834b0a2108be11785e880cb079c0f187d300ca251a727c233081a16642f4874d1c9b1d8c3b04e4b9b2204ea724c471052a0a4c02d4e479c860a8a722c4890981390e368868501f539064e881049c7f1a0c367c70d0d9d38f631a86629c7311c471c495b8c3a18844b4862312ce127c4ad8e3b88e2127471cc46d05b538de14f8e3588f21b24719c7570e3938c62068233018a19b431987690bd138be24884fe9c5b124c15c4db185fa36c2715c1031ba3003434386398eae18e2348c6911ba20aaa714c6230c3e1392713c61d088611d2712c4b90b5d388e30c83ad0842115a710c3ad0c32077c128856504f2165c70986be9c2338440644e1f8c3a14025b9cb7302ba2d9270ec28108be038270cc61507fe170c22b8e190c01386e22b8ded1c333824387423981de08e412d82969413282450682969c2f105c1854d8f85da0cd2494c6bd04f121be23c8d8f0271217e43780250046217a437c86f004224a22c6c52f0b0d16262c4847f0b19385631a871a9c2718bc3a74e1188ae199c3b18710818737ec0614e0f8ec61a72706c0ef083a033a38bc6330e2e115a705c45b06691bbe38c86ee9c131dbc3b646ab84f21aac3b186bc94af296452b82969c0f12f42d74e05831e08f40ac4e038a661202700c23d037137fe24184809bfb08f40c782969bf719b413c86330d852a165438a85052d29a6307850094cf299c53482968c97192c3ac86e29b7311e46dc81029bf300bc32686d69bef124c2404df5892212026f9c02f0d171a2c326c7450c9937c630384910b1d37be30a842f0c0937b630a86049bd71d8c3334de98c36379e2878de584f21ce439d86c09bc71d8c39a475b8e8a1d6a37fc76f0dfd36be3b786f093c336bc17445b98c3e18742dc85bb0b8217144f048b18c46188445988ab093e22c22dcc61f0c3a378c4c285b9131d378e2df85b31305372e6e582a88d2f1c3436d46278c4e1a5a6f0c15d0279377e0818ddd81f227466da86868d37188c31089d08c5718ac34d4ddb899a37661758dd79b5e04f26d2cda50551375631586909ba71a441568dd18c561b726e7c7590c9537363118621097e130415d81150552040c6e5c6db0e1a1a3a6e4c2c1158125963118621094612944b249d1894612944e84dc7827e139a6e2c2e505ee13926d9cdb308f11b963a286e49b7b36f4523805d155136f60308dbc8d0b18ac3424dc381f637066da86929b7f0df41514dbd80be28e237bc70d0ded1bd639986f49b7711e46dcc6890eb21c7a6dbc11b01f136d63ab867c8c831d5c32046298c520ba26c6cd8d0dc9250e2b489429b671c9437382ea9b630ba46cfcd9f053d36be34c86e78e1a1b9a6d6ca5902362af2314c6e708f218a43924dab94c2046c5734da985d6369e1568da59b2e1b8a6d1c2e91b430a8c6cfc6e11b3b1d5c3644d9b9b1604f26ccc71f1b2f1d6436a46978d2e04ea6cac4791b1e04f26c9c7450d2d1c8639084789b2311e46c7c6971b1b1d143904d8b8d2a36263ac86889b0f188c30e816b0a0136166c2852d0a3e2ab26c2cadf0a422aa26c1c3470306128c2874d8185260a3c6bfc1090251) (q (ReplayFast.packedGroup 6 0x1f2e1c582ac8f8b278c47284a513651f0e238846d05a11ed62e185bd00411e1617b82e88e9f0b0414f473993c204f239bc023004a2182385c4791b320aa236fc47108be198c24983348cc7188c30e82930502141427f849502e9024607381e501210b2e04882cb0dbe198a2a4c5490aa2120216bc921128624e216ac2d508d60b5a378c34d1b1d1a461aa841108e9143e30d850e8cf705ec286465d8c3e07cc2a685aa8cab08cc2f34599877e10f41a78474860b0a641a08304898b115c73580d685b3039c11480a7018908c606983e10e1619ea0f1c3af01190326075801308160322039c0e704620044064406d83ce0eec034c4571cba0232010c61f0c3a18844f4829508e20a4c02d87c501d600843f981e707761a443a8865d01190086238846d00420b6c24e861d0c3e0a4c14a805b0f8a18844f480470c2601a44a781e300d6273c1d9853f0b321d3c3a886548043008430e861f08e20a4c14a805b0f8a01cc036862113d2011c311828f1376127c37887f300d2253c03582d9139e14fc57384c5024e12340b482b700f200e2378c61f0c3a18844f483b708e20a4c14a805b0f8a03ac0f3869100061f4a348c61d0c3e11c4149829500b61f14731849d008e184c32ac737128d12de29985d680e70a4c14484b702b201ca25bc4710042119c1858655065212da32ac61d0c3e11c4149829500b61952330c69102090f7e0b4814687af25a415040218042287c0368a270c3e187423684670e72288a02cc159061613aa010c61f0c3a188414a8471052601643e283d7004201e403b896b0b12398450180451429008637887b5051e0a4c010812707bd008630f861d11221e14378847105260a543da80590f8a008c4e382af010e00844a2810907bf120c1ef43d78c3e187431089e90fe60eec0f387b5008e11c4149829500b21f141a5818501d61274309808d07ae19823dac61f0c3a18844f480470f6a128473688ec8f6b01b45738a5f0c3e1874147828903722aac0d6894e8f0b1e1430f861d13761bc43108623052a11c4149828f00b21f1400288ed025e12343c5c483097d1e164f9806d1402187c30e846d08ce27f439cc38906fa273a378c61d0c3e11c4149829500b219563e282d988da11c416986230c420b6432a84c48dbf1b1c36f466d8e7a195e38c86568c5b06141a5804c811f03a4047406d8c3e1874336806d00d618b2336c06d0c42187c2ab861d00d218b63f9862d1c921f12316ce671cc514462978485091612021ebc7190e7a143a16cc0470c3e1874238846d05260a3c09782d911da27fc4dd406d87ae026c29b86210c3e1874309847108da0a54149806d00b619b431682db093a144407486f113d238c442346f181d2079c1dd808d1ce61662316c0470c42187431685110fe2127c3ef466d8c42187c03580690aad18b602386210c3e187430980e90cda38c44f487c50c5a26ea336c0470c421874309884710561e2c316c1e7093e18b44a3465b8ed218be38c866c8c5b03a4310861f0c3a1cd439b862d0c5e1974046844f077627a473c88468a23011c30f861d0c261e143e587f30696061420682330a22378c73a4637955e01845714625891a0b6a1efc6230c42123426043d785120a041eb822107bb14c41ef43db890e12021ebc46705120a54067861d07ae0f6c1ee83df08fa11fc28c814502921ce417b86370c4a17662ec8841103e02b43ff463788e2119c14a8e1d0d920c2a312c6230c42293451686251492130425f8115057627d451d46258b72011c310861f0c3a11e438e86250cfa03dc08a84a10d7a27a42de89de8bb3196c43680a113090f7e2438df687bb119c22f83f487af119c22f83d707ea0f6e30f861d0a62175a1ebc3d70c3e187429885d887af119c1448295019e187423882930fde082c4c283d700ae38743da886d0142285c011897d064e01ba1ebc61d041626142338289052a033c3f783d7149a1b2451f83d9148d0f5e00f861d0c3e263c119840d130a14dc15280470c260f7457285e507b60f5c3af8adb0c6e0ca4378897d067a0c6a1eec3df07ba2b4c364c32905e9082e36487c30416083454347ef8c3e18744248841103e16f436487c39536081c55847618c3e18742ed46358c6a19ea364ca31149a082451c46bd808e188430e898d094222da32dc0a7013e222a29ec20d027512de311861d04e3124c27f407194f62ba40e08aaa80df11c4233830b0e71011e038804704e2284a023c61d0c46011c422806d8c42187c036806f0aad09c6138861d0c4611c4149829500b61f0c03884670512011c42280cf08da28040228a27096e1fbc00189b506160b4c19482f5016600ea25bc61d0c46011c031884484e31874311847105260a5402d87c300e2011c4228739140209c44738001096d09c630e86230e7201c4138865b136901c630e8623008e211430f89e70c42279429d853d00e1196e30e862308e20a4c14a805b0f86011c4228a01000612de03187ee84e339b425b8e28845f039c0488667018901ee36482a280e7188c30f84ea808f011c31687610c3e187431189e70466103431089e50c2608bc2f4894d0a7601cc4e6404981ce0322023c61d0c46039c31089e50cb6011c3f783bb03ce0232023c61d0c46011c034894c808f1af4339865b0c3e187431189e70466039c31089e50c2611c414a829303c6) (ReplayFast.packedGroup 6 0x1c563ab8728899f1cc426744798e4a11e222bc71b08ad1c4e38a84568e231c4c22b470f8e22115a361c70f08ad09e636182788d831b0413c46fb8c46018c37d40d381ca034a06ac0e501a9013e075804e81af039406b462d81d618b216cc40305b1237e30d894691bb018c72f48c786aa385a02dc0f300b50156079805480a703cc029405781e6015a067c0ef019d230626682e89163186c6c145af8c4216ba2d6c6210b5916ae31085aa8b5318842d440e181da0382308c61d0c2117ee30f85fa8b1b018c2c648ad84823832451c4951b0d227e284830d0a051b1613c84571c2a1b1244dc061187122660308c7a8d771aec13c484d84f21b1c362484b81b200ea422c49306660ae240fc06119091fc608d81048fdf1f0c3f78d370a5a35da3f7c5290a5634a23efc4c907260f646d447c38a4a149c2918d2a8edb0aa43aecd970cfd082e291820a8e8f2b641c98ad28e6719f407b471d8e3a11e238fc3d31b651bc603382aa80f71b4c3ab807a8dbf0b04229c45305511b6e033829e8dab086c25bc61f0c3a12da34dcad300c22a9a038c0d90181019603280708ad3187c30e83ef0a661752038c0631b0e2372032c8eb08e21874031862309fe117c280816f066a36f403288b70c3a018c31184ff061a14040ad807102de15a43ac871f0d36146423e86d50c46187c22f84e508f21bc42dc46d580c601c430e862309fe0c34280815b0d3611f430f8dc68d130b0431bc37d054115a6310861d0daa1a241568569020d01c60318d8711ba1874031862309fe14040ad830d00e223ac03184831b9901c647586370c3a018c31184ff0a02056c186807107aa1b6c55d892280cb187c30e821b00ca176a36dc3930fbd1a6e03186210c3a161c2c281bb07161fc2038c0630c3a188c280815b09fe0c346c387f1055a070403886db0e1a1a3c081811b14a9194635c86508cc737cc083464f8e1a193a309ca8b152a0b0454446058b2615ba2b4c38b0376162216bc11f02090b163998746837b1ccc3ae406b80d60202031c49300c501961f78dbc80c712542488281051e0754236845f074a018c00f847f0c3e187414981bd02ea1b7c33182c50bae1a6c3f7884509f6057416b806504122aba27dc89f15310b1623f861f0c3a0a24140821f03fb08741f785d4837b1224140828f03aa11fc30f861d0c261a6c1ea8845058a051c2eb84fb0fde1f0c4ad881f114622942b4842b04aa27b45678aaf0c0a06f43b6876f0d76212c153884d03fa16dc13c81831189213631088c71161212e45286210c3e249c2db88ad094225ea3f7cad10fde2bc2162ce53058921164978a7e858b122434d83d5058a0a0414781d508f6188c30f86130512088404d87c312b6207c4518569085609544f68af10c0a1ddc38c867901a6371c31088451132226c05b884a8d37122434d42c589120a0414781d50512056c0a38e5304421a6c3e1895b103e0f5445182c50ad229fa1eacacb15d20e4c56e42c58856096404d8613114603fc2b489ed159e2b8c3028af10eda1ddc3b787190e1e19e406982c507aa02dc6e4884c87ab188446042c58c42187c2da83d5118a23a41628e228d371f0c4ad846d08be0e9434d8e5091af36446f048c191ae237c24f88c0925f29c41c98a78913f2a4c1c98a8a8d37188434d892e8fdf0e4c572469b8c42227c34d87ee925f227c4d384a1117d238e07d867d88f238cc33e40478c42187402389df0942238a14ac6230c3e011c4ed85b712fd018e031847f0c3e187414a8e530bad249e46684a313292266310889911362112492c61f0c3a26ac4d185b51351248e6e5810692433624365491f9c6a0a8a475caa100c22b2246ece5514d9235e3118621135a276425288dc908b188c3108844918f12844b842958502231c031828902de051c110829508e20a4c06c805b0071018e2488062913f188c44f4063892a018c249861d08fe187c2ea85d708da117c14782890502075410e80b7074a021a40fc841103d231e51180611439229642086230c421f142db88b1130e12944b747c58c46188430f87c491431a5c156489f91aa1a6c4d248418c42187402388c71082128c4dc489b8942128c49748998c3e187444f889d0b6a2262422c93f11361294496422381b2021a105c52915c5019623d86230c3e187449389250b6a248c17684e480c7125424880631436211403240218b761704010406585120a04111849115320a4c147849514ce122454a8a8503aa082c0e088a080c7018c03247238e4611e2451c6230c42228c4b2895709422562031c49509220a3c1448281043e075403188a4916f2ac4453c06115c9229624a828109220a3c0ea8289043e12241058e4f11422294517805d14d9228624a84890c4618844a889530942256c45048a58926124424a848912b61f0c458811b14c6070452a4065892a124c2488489144a019451048a38c46188445288a7093e228a032ca19145228ac3118621051e0a24140821f143a07540e0820912a2254c03284a1093e158433048479b760412422c281051e0a2410f81d500c52106310861d118e23aa031c0d90172018c03f42d78c42187416b88410ac6158448f48418c3a188416b80650aca24f2415c0d90081207e147828103aa01c403247f3861a0baa3f8cdd3020d1fbe24f88d68fbf070455447278e4e11e23e9c71f08f1))) (q (ReplayFast.packedGroup 6 0x2834728846d08e20b4452b8ab10a4221bc2c98af108f21a5c56880630c42187450d858490df14dc310846d08ce0e24572837d133907f62dc8a4b15962834728846d08e20b44032853708ce0e2443781fd0ad20184507c5370c42187c147828915920b045718593136e26742a081b9129515a614482810ad121be29b8d8483fb292c032861f0c3a0a24140886f03fa175a437ca4b00ca2acc0ad86230c3e11f4273886f150d15a625b8569043928262dc851d141a292c5658ab302b6188c30f8a5909d60bdc561871d1b3a0a7c5048a0f029e2b3a561c6131c6d2966525806505260a240ac470b85821c2a506ca4b00ca188c30f8293051228340ac84ea941b2b3423e8a5914962b2c0328a890b722acc0ad861f0c3a0bdc506814f1be62b0c2ea82ed0df537ce0328a890a3a132c5674acd94960194311861f05260a240ac84e6952f390c14f4a4b80c6188c30e832709fd16e637d83270df60c3452585b9157e01945658acd152e2b9c16084cb0e321c2a556c14901ed1c662958aac8b731bec2dc832700c916e6193861f0c46121c27282ed0b620a241408719043e16e473782f70a320524559815b15962b3a525ca4b116e14c438c4a4b95de2afc559815b00c6188c30f861d14962a5c27f830d064e2b2c5668ae705820aa436986d71b3a364c6f984eb09ca052423e813703f6175a6f9cabf1bc70bdc14f4a4b8ec22b7c1768a4a95bf2acc311861f0c3a13ac272813f08fa175a3b0cab30c46187c30e85d50ec211f46e34a4b85ea0fbc525805f15bd1d5e3ab85d68c0b146c3024dcd8a3e0df41ba4dcb95de147c5724939927204ea52fc1390292297a6e4ce4d0e1d36f671a82a09447288c2564dab8436051a6d4cadd06fa2b9a6d3c3a3057136967048dec9b3313346c64d919c8203da6c7cd890209361e3e9871b095900fe03e803e9b0736941734a5f85ee13aa52dc6230c3e139427382f7029204e430f861d0d32364c3738721118214641e985d494af2b4456182c115d50166311861f08e2119c149828900b1283e149828f05120a0452f8a570582296a504c293051e0a241408a11141e0b045044adb858227d2567c0650e4211e46c986cf02722a24309829e9597018c311862108e211b424182d3097d1cce0a787328db70b0436d4abb80ce0aa236dc6db05512ace0318e1e94fb04546d58a7d0df6018c087815b15660c9c56b4ab3861a188c30f82f709d6052430e8e29114611f454b84cd02721a6437382eb07a6175457783d915bd1c4e07587130e2218c473b804f04e6023a557c26901c12aae15d84c295430104545c03b0316016a53fc393055929ee02e8d0494f3017c5e34a71969a017c5bf4a6d83820412534c4890901299e18682ac94c708f40c3829694ab124c15a4a4783823412521ca4714860a5a526c17114d129262c984ac947f0f4c460410183820402437c14910dd28ee5e082c315f128e628484aa946306ec0824a2f80ba2dfa516c05d178d28ae18a82e694530e4c1554a278dca0ba2512c061195d288e15d838b056d276e4ed86e88ae30e2c2b841ef83de16aa510c323059a0ad2340c05d18b5189e3138680943f17f40dd856c943b0afc1c882aa94370e2c1554231884e08c23a8c2bb0ea128666da89d886d31c8423c86e50d9e0da250bc2bb0569284e2478a12914311e418a88a0942704940e48110940701845d44a0180c22d5a4ffc48f02ca048c08749fd8a6227ce242848093df017c4f6c061181927a60308b7a93cb0a7c4f1c01b13c3192436849df861a0aec47549db8c5604e24ecc11901ed275633c82789377057408346f38de61c4a4dace57055526b61e085aa935701845b149a980c232924d3c1ad01f526960308ca693471c840ae8d930271265608c8db88adf0b0415544a58ade1294082436985460da4174498f82ba04e23acc7590c05263616382aa930f06ec08a8110930b0184680497f862a369c173497d81b200e24bdc21304320a5a4b7c5cb090125ae30684fe92d30df414d4965808a006a4adc1a90ab1256616182aa92af018462a47518ea20ad24a9c06118ad254609080f6929f018462e494d822a03da35fc17b0d7d251e0b9810e92870aec14f493f822604440ad8115027224e66e080f6925f056c2848502924f05cc41548eb9b3e0b9a3f9c62b01ee04e43b7c11502b6043a3b1c05f17e91d6638b87768eaf07ec09e4751861a0b9a3a2c061195915ae2fe856a8e77141c1e987f28e630c54156472b8a1a131c38942cb87720b2a118c0e504611ca60738e108187039c0614725849e386238cc06307b501b6074806c8c27019430944fb80ca13ea048c3b5012119ee30d867a83c703a40f14305880a0c1232ac6170ca91c363108e248e0707c46fe46c78c42381a2cbc6190b2d031e07380c6818b039c06246018c2a1802301c6150c0517fe30a85fe80a303ac028404d81d60132285c61b0a15022e074808a811b03a404645e58c2e17922f4c6170bd1178e30b85e28bcf185c2f3450d8c361432350c6c70d4119be363866e8d731c6438146798e3219e2354c6b90d51192635c86488c7f1ae431f46478e1a191a31ec70d0c791bce39d86f28ddb1cec37647018ea21c0237cc7510df11ace3a886b28e131d8c38446b78ec61ada267c76f099d1c1e3b787068c8b1d14322471b8eb21caa31dc7590c75) (q (ReplayFast.packedGroup 6 0x8e6010823888eb008423a429780420a5a310c1550285187e0108143021e044c0aa81eb052d187617b8613861a0bc222fc45f111116e631380fa8b6b396415045b3905e21dc04f89788b1b1fd442e80a710b115a610d81448abb18b42a0c6310cd513ee1ec8628896f079c1dd85970a1e131c3a944a1823e040a238c2091b2911b6291847888cf0e8c0ea445f9306027c41f42938cfa03e2147c2fd1b190a26709871084171b3c15041fd82321982084c64f0d0501be2da886c80c70c546c140598cca19c40694021804213ea023c2090279008601080630ab90086023802108e2119c1854047808e01bc02c8293051e228c09482890576210455986230c42187c2758adf027e1d1c45285b70946127c459406f80c61bec1868059152a07f4037810904162b9a157c14913b107f602c81fd1579018e37d830d00c616e2140c28109cd018e2668ab30df60c340ad80630c3e187428c8481090e117c1578dca88bf147438c43d59bae0b9a168c11b0205082e1058d8c855f17542eb83d303f63762144c2bb0c42187c3e284a3093e23a2140c14905ee0a5202cc0470576018c31186210f15011e02380588417147c56e40658a3611e2023c0210c46187c2388467008e120c105404780de011c0328ae680df0084037420b86161392032c047157a07f414f8d9d02120194574851b0e3907f60108ad505fa2842084c02115aa13242a08aea80cb14dc0238abd00422b54236846702122b746d4854107122bac1ec8e391331011e02380650042082c0848761093a184c149828f114604a2032c0470416019455986230c3e04fc273847d11b90426233845f07e21b541f94047808e042401084a08213082c0238109096e229c295806103fa2a4a084c56900420a24140821f00c2361456985b31525011e10582890502011c10f856900420a4c147828905022a9c5428d850b65011e10584b71562011c0108ab30c421874233845f0df61634168810907e22aa42c48aa707b20abc1ea458d8df6082c25b8ab1008e12740108ab308e2117c149828f066a05cc0944047896e0084233845f07e2011a2b4c4870c3e163424e80211566056c311846708be139417b855d1b021d5c1e983f1096e07ec2b48061154e133439c4569804215a456947578c3e14bc30e82890502175410f8613808e22da2aec7571525082e105854109f6157410586130eaf01845434613899a2acc0ad86130eae2bb42438a5a8eaf147c2d946138a4a16ca105c4fb04162acc0ad86230c3e1bec186861315de121c73784e502920bdc3a38a9b052b133414a474782922acc0ad88a314ca2a0435ec11b01ee1a6e4e881028c271bec186855d04162bc429284fb1566056c2c985b91536228c5328a81023612b408185ff9baa1cba2dccab302b6188c30f84cd0e4e36343158a5e8abb082c57284fb0aba16cc2a08a928b672acc0ad861f0c3a133452d872108fa364c3ab45699566056c311861f0c3a121c2988e6f09ca175c2ea8149027e0bdc1e98a93118213344ed455d95c6149c5544541804211c4233830b15bd13ee010869a89430184569429593b60b9a023c295008d0b4655980630c461874149828102ea0ccc27f420b9c76082a023c6bd0f6a011a14ac6230c42187c14a87b50b6a26244c584a111690a5630f829505a2128447085b7115d0b46310861f13ba16dc4c0420b841614740108ab30c46188430f861d05a213ec55a8ad9151a164c4db89b90b6e16cc4b88479027e1b3c6f184ea89f70b44105851d093a132427d8a891582164c3e9871b095a228c6d68a6e89f70164264820b0a3a14dc55986230c42187c30e828f051213ec2c989b7137211e42db86cf12e204fc27581b905ee252c2a0829a89f711e4367829f05fa2852168c13100b3008402c420b8416127401082d115ae2bb4264852314c21c9c38e86851b3a2afc311861f053e0bdc53e8aad09d50b4627d85b10042119c22f828905020fc4168821f07a90b4627d85b105120a0410f87b50c3e187416844fb8b620084559861f0c3a119c22f8e6f027e0fc41ea87b505a10f5630f861d12da26c42db89ae85a325d42da8972841700842d8846d08ce117c168820b03fa0fc41d283d5124907f626584790e4e1b9c31581fc87ab1d1c56242d18b6211b4233845f07e20e9427d892483fb132c559815b0c46187c09c813d02921ed43c284ea8043188430f861d08e211b42dc8a4b00ca2b2c168802103fa16c4504861309962a5454c8593136e16cc4dc41fd80422834236847114962b2c16885b90a6e119c22f81fd0aba0e241d283d51b52265a2aec1fd00422acc525806510de03f4236847115960b442dc85370c46188430e846708be0e241d2855d132e26844ce899b0856164c2ca84a10bfe22f43b981090d66255412a81c68abb00842368a4b08ce16e429b83891596283423882d106fa283a0feca4b15961572010ca4b00ca2b2c2b481fd0c26008437d46138c26132c52b40219496019414482810ad2087c0fe846d08e22b2c168861f0c3a25a401089750b6625ca4b4c30d149601942b48a0d15622b4415486d31b6a36746f185b90c46187c2758149134e2992437c0630c461874149828102ea0cbc27f41fd949628240fe8acb14ae16e450686230c3e2ac4290871d1b3a21bc23e84e515ca0bdc4b4486f941207f42dc8a4b1596) (ReplayFast.packedGroup 6 0x218412488690002214452d849d0976237c41d4011852221ac3e4809f00de09e40398add107a0eec07680ef049e17641258861049221a410080f30f1e08a407184f510760d2c008858d09c621dc009840b0a9a1cf432b86ef0e2e0134181831709fa21e22a6c0f301da1e3c239c34b146900461a5801102a61a7c70786570e6a01442878001093a296c428427981e603b4148886b013e1e3c30d86171076222426b8877002627aa037c0f301da0a44435809f0f1e05e40c28861107613d407980ed052221ac04f878f030a20ec077817f0b1a136c43b84d90f9a117c114806f0caa1da431780c880e703b4148886b013e08a43e480e301de0a1c23480730896113c1d783b507760ee443f887d107a21cc56f854f0bb2213456a85b1159e152c2fd407381da0a44435809f0f9203bc03981dd03ce0784434883d10ca2b5c2ec827908be1f3456786550ed21d7c7048473085621fc2be89810bca20ea239c0f301da0a44435809f0f1e038c38b834b0c0220ec2af898084f311bc14384690cba153454d85fa80e703cc076829110d6027c3c782290f9211bc07180ef08e61b04426892904f2131c3b58deb0d8e21cc3ab8d8500e61b143e6840b0b66135c41d82db093a2212039c29110d6027c07680f30f1e08a4224850d107601cc22f85e700de13cc27a873710f101ce07980ed052221ac04f878f01de1364039858c9b0b038c435822912521d5c36084c70c6203cc0768291013e1e3c077804d0022004c2c685b309b628d441d475781e603b4148886b013e1e3c11480ef068a0d2c2d9883b09ae136c22f858d00221d5a2f4c40d0bd121ae14880ed013a21aa442c1850696379a41dc0ed01de20ec04f8884930311bc14685130b5920f6148883d1301117e14880ed01de117a6c0c24f0c01205e04f8816907b03b4077883c9aff03b4078808095e313744b74aef89321202576c4fd0bb52bae241851314c62b942e584e495d3181c54d4ae78cf2034a572c51309121402571c61115b712445564a43865e0bd2148c0ed01de02f41484a35830a1432395c18506961caa484c0031211222e33780c48b7b12142cd84be8b6f046c56d429582ba0a52148c27f050e0a341488a4300c228d2037c06f0b7a16dc445406f80de21aa569c2790c5e0312363ce7107722b4a2a7c46f01da07940f0885110ca153c3634ad588de0a3407687790ed618042af85ab0a6e152c56a4adf88de1184146827f0af216b4561cac30b552b7607680ef0492093c4348ad70bb11796076809f01e61e3c114846f051a19742d681ef0f9a222424e85370bca1d9c56cc4c711bd2b5e2378461051a09fc2bd85ad158607ba56ac5e511112b4e001808e8ff702a43fd46bb8d761ac40e24ad18e221c041cb48879c7a023241ec83d013e221a3e6c09f081a22223e4c0ed01de03c43e6809f0f910a2630c81e707760a242cb4acf81da03bc2e185b708bd177e27e85de959b053c07b4a0f9562283a565c2c113692b2607380eb00312b160b4810e95871d843084ac1875610a422b4abf8322016a55ec16f028d2ad671688e114a92ace0e9898895630adc1a782b88b7311dc2dc4aad8a5e0f6a554c243154f061c0ac4a9b8a66177a54cc2f3069a0bd254ac5310bd61772549c71b0cfd189622386108567116c22e82b90c4a0aca546c29f05c20aa24e8c9d1020d119e14680ed04fe03c403f846701012a263038e2e950f12540b58502950b03b407881d300fd2a0607980ed065200ea34dc1190d36276253ec2c314df04644fa45558b36155202cc05901890126333804894cb07b40884a578592164c1508a570959298e2418a6893cb0bf44f24a61811e194c0274a5f85f20bec3884a5b83d606246bf4a59878a0ef415b4a578d9e1cb2525c32905e1251e24a8946943312647014a15865e0bc2508c6390019073e0e78112941f0b6c15b4a0d84da111c0704a0986a6016a2e9c4390ba618424eec26b04c2051a451c2631145276e221826784ce18424dcc44304c21842470c43511c126de17e829e9363110455749af82b6050a4d0c4930a05267610d80be93330b2414f4997808a00324c5c3cb0b5d262624a81730225260e4ba800c92f7344c1618d0692f30e8c04249758c7e1b424b9c04516ad25c6161829e92db07d403f49698936044a4aac83f095922d60b48495116a0f7a4a5c147046e050a0cbc161032e043a492c16b028523a624a850691c30efc34848dd8436030245ec16b1b5522de24d8147116b043c0a1825b03d62292459c147114a050a457c16b092a203c12f81430226043c0e488a4914f0c34021803c914b063c11b82968217042c451c25b028d21be07980ed02d200e2436c4971b4d217650c868690b3106c2fd4841858212ac154883f8d2e1cb2417c49b0569203e0b581468feb10f423a47c58922181c2c247b59b2e18ec6c482ab001e04141c58089037602122b2cd891b2e0aac2b281048317016c0c581428f1715f40f74785878216b23b0c48913f91b1e0fb86c68eaf10347268deb1c1e179c063820d02a5160e21f82670b06184200bc7570026005c3d24757901e00543c445ff823e12b42ff81048ccf199c0464747879e16ba39cc5331be91c6628984890e0609ac27f47038912144c28146fb8a2613a2010c02114c51b56010897a8d230084348459980421662311c0210e05)))) (q (q (ReplayFast.packedGroup 6 0x377e08c8dde82470594091810c9d1f05b47474eab892a065c2804ea190c23a82176c41105da0fda754c4910a053a9e11483f51d4b10441784ea38d6a1de22adc5310ab6154c1e581f30b5925ae249833112d52aae2418aaa9d430ef43fa4e9f881e0ef421a84749d3b017464c4e9b85fa0ba22d3c5a7079e0214040826503a93a6654c8e2705e93a5e28984fe951b0b045464e9580c2327a749c061193136161948ade83fb0b0c0fe403f892600fa336c61b0cd9155624285548a7b132c29e48af892a22ba437c52d1b09092e241824a90d31234434478f892e1e3a32bc86f0cad3a461f582f49d1f058c14b42798a62121c13c421d846e0872746c3d31d1717ac2ea4e89859204844cb4e8792a200540064e858236364230ec61d053d3a0e24789fc82d3123c0b44c4f98fe1334627469f86521a7a2aac52f0aa913b62f584ec958b07044dd4aab8a2612fa1efcd971b120aa4555810282d321bc0b483df158a050c10b812511492b061608a9b0d2e1b3c5604e81829213b273fc1490d7939f62458e0299df0a446774e7b865e1c0a73cc52f1be92bbe2978aee956b05bc55e894b156a2b923e6cdd50f9939d62f584e49ce7055c10881449cdf0d7416d44c38a26130a555c115155539b62668cc29c8714c424045578bee155a01fc03f0a26390a735c5eb0ab5399e0ad87029cc731ec2648c8a837311bc0dc4e619cc233cc2648cfa9cc3132c2668d66837311a41c481b89cbf104c2724325863e0c9472e8474957706a455d85588bc31784276401184fe11a414382210021397618483e505e53956293852d199530d661a85251c71394e0a4815b0d791a7e15a869f05712a06067807486f30dec1bc86c492b716444ad45bd82d616f2525cded01ae18d43bc469f95020ca434f8a4a9ca30c3443646b98d721aba2c2c59b0b09393e2938c889c9333ec2958cda9c870ccc0b989a09c7707cc3c24de38576378a71ccc310a4630ca71acc890a46322a719cd290a36349a718c2f705e138be2418d529c5b14946904e2987462112712c14907ad388e23e847b0746162a70fc4871991387633786fc9c3303ec70bc6830ea31b3c3738751053d3856342894c8cb7196c2d94e1187de0bca3e6c11b0f990a360448074837303c414380ef051a06e403a4a358a52346201fc845066605cc4c48947146a00fa131c26302e937ee6fd80c886331bcc18c4e0f89063472706ccdf090a3372254c61b0c3212a2703c6f9070537f62418cf49bf3191c3414df782de00f26f9c487190d37c624384831a59379e2438d448f970c343e54dd982362b326ebc14f127d372e0e9893e9b4f369c38e476b9c7a1daa6d6c16b040936a66fc82a89b4f36743a74d8f9b1e1b2a6c2c5210a5635d26c0c52119552b7e1f782f495bb18ec0074ad7858625c256acd250a5635c2309c2f70c260aa2567c2c10dba1b44560c2a90c3a1d3a55dc59109592ad613082209537046c341868f0f9b03dc3e682d0949b044c0f5810e946b06545104a278a5a147c6964661838219824b8cabb12e12886087811303d604ba501cc5d023e30e23b4c1210ed127ae29685251a1526be16182a893030b2409089f492db14ac5f349498a5214b45e7492986fa0f5a474c51f0a5a317a45bc51f0a5a2f2a45ac11b02422c4a457c16b0225222617b891e910b133438e482f85760c34417486582ce12aa431c2f505e210d420883f4902f38d414848158c7a1a0a3fbc2f1086e0fd2149c11b052502b612d82968143028405687f7014e2192056c0ad102d028640a89490142218a3fac2f515321fd243fc1c912da044243ec6070ba921e60e9811090ef1b441514873978a13345db44b588fa11ec0e986070c4a04442c3839d096a07dc2d7486b85860a82434c2cf07360ada430c40f082e0bca428c4cd05d51bbe3778bb2909b18fc397483d8112003a41dc2a100ce28a240ec2c114911fee16187b28ff304644ec81030f9b05244d747c9864e0bc455a82f48f8b280c5d5478f87460ada3c5c6970d9e2a323b4c0f90a7e12b23b2c11b035a03e23abc92105411d1e1b282a08e6f0b046de4735944e1b32395c20902751c9608d82c10b691c3616181190b69163e27e858e8ddf01845d646c782b6141a008c3f500211a7e47082f48cdb03ac39542cb81d20b2a32ec4250e4901be0bf806e851303a4144426f86762b02036c61900d9092e244826e82cf0614125410b82ce042a0c5cabf031516f645b896881c707dc071412d891616f2095c12d051604aa32bc8b51311195607688ae8c4b14cc6f845e78a661f122f2c16b11d1176624a8a4c85cf133417345d3892628822d9c40d0ca915f624d82b88a9f09b4312454d89360ada25dc1f90e8d117e1e0878a87f709842e943f985820c0e2b284ac85230b24150427989361202137c5130981092e1a5804d0cda28d2114c3fb08b20fe2102c49903a6044a100c3b7093e165a0a9c4130bf503ce0c3817481c70f1c38640a582f6143a037c01502a500461488011015e004414880a5052201bc00840738b863602037c0ed01de02ac3fc401181de004440e829101da1fea008c29101da21ac3e4809f00de09e4039826f040a2b7441e83bb0022117c3e686550eca39dc047829110d6027c07680f30f1e1f24037827900e609bc10280110f9a117c32a87690d8e21cc3b384c70496) (q (ReplayFast.packedGroup 6 0x106c20c85f90826016c40688f90f42004c47a880d1202029c47e80bf0f4a2d4a1dec243047e01641de88fb047623d41268245101a027c14283fd089e102420188fd120210dc23a83c9078a1f4447b81e701a619d473b808f0cef000c02d87a080b3090c11d823f11ea0934122880d013e117423580590816100c47c89010d220d641ab834d11ee1e8448188fb093e008c06a8ad90ced016619b8243047608fc47a8245101a027c30c80e71afe19c436183b711ee0d5402c88f895cf186407388fd076638e21dec243047608fc47a824d048a203404f8285077a37bc332867101aa007c0118c0e8c07170c30143bd847e090c6e888ff048a20342048ae7077a23f26f7c23f048608ec47a8245101a027c11280c49ba3090c11d823f11ea0934122880d013e186407383ad01a619c46f786c3067a0ce46e84e3d89ae23e26f7c23f04860914406823b11ea027c12680d30cea1c041d6827b0812100c47e890115ce116c1e288f7054e0e642af8561120e17343084ae7848608fc122880d080624041fe8475048608ec11f88f5049a0914406809f086a10e447f89070ac237bc57387769c731b0c3388d7e9c4f152c2d54059848608ec11f88f5049a0914406822508160162703c09f014e215c4808df9887603826e9c243047e0d041a38dd191f2362e26b89029aff23d4126809f01a530d61a0870f1bd6031c0098c0f80ae1e825a7c0e5067e008c576c43109892b0e1aa8474956f0d6455f4a0f879e07e42d5440f92fe103c1ab82f107e11e1615383988d7f186c35f45798af20f0421f87848cab0d2c32a478595861e12501c23504ba0a5a27dc52909f525ee2948ab68c3f018402f8c0e84b705ac0a38495115e096c30f491b80c2017c60a491995be36ac1f7821b15d9245e2928e57145124560838d8b1d911b1e1a98eb68987122424184c28b93172409e85fd0d8d244e1e5834f08e924465018119024232b2487cb1d05822c7a486c97b12170b1c1648d00921326a465b48f18d0e36246da88a581f2067c3e94323864611d20b3c15d02cd216e71f80fa84cb0994070485580c233da18ec33905be0c723d6c51309c91eae5128cc88f53018462547a78f4e2e1c1038b548f4f08341048b4c8f4b2d3c1be8b508173036405c47a39c0e1c4232dc42306720f8a2c6c06118850b2e32d80c4806b015c1658033006a2152165c85b006223c2117c46b059608bc2c6805b0f4d16361d3846b01d210842c684570cde016c16c89090f451636044861b12360f1c03a422f874e03a42c684210f4a115c30d8275121a029c11747a58cde38f416c808f03c223d22c6c3a708b603a44858901122224640f0861b045e023c04d809f0cbe38f42c6863104de038448b801f00661ea432ac185009d0b2e1d380e90c32079c32a808f1ce239dc3aa87110842244448c849f04020e5416546558b220e2c235805b0caa1e943d38403084201b448a80030f591e9e48880030f511e963d3891306961e923d3c003068e1eaa32ac90f00061e9a0e7c16b0caa12540a38143021e073c43f88a4856710dc159458981b20202089c1d30746125c2be854d0226044461a8a0f097b12f42c44c358796162627e8588958f30d42948e38956f0f646d94a9f80c2300254ecc3304123042542c06118150b8e28f87310da61b646cb8d9d0dea1f4c15182e31b9929d66e9810294d7047c52b401180223a3a52ec0111d6929460088ea093f3004474c47f580221fd24f8c0111d5925fe0088e9e815b00440564269802209a22dec0110b790c9600883248f9300443e448e180222382459c0111165229600888a48c3f004430f40218022008236ac0110da91a4600886908b3300442cc489d8022389a311c0110c4511d60088474852f004414b479586fa368a06dc0db15411a2e1c9897e8c4f03ec276cdf912c911be24384ec87ab13341ea4469829e189c566446185fa230204ec09d003107f637482e681e3125c55640ef8232374408240ed823203e2008c011071635fa008c0ef153a03bc4f88011153e11bc23080ed01e229446bf807f074a06ec54281fd14d5119e0228794864f2274466802710a50a1e0a785b8843f3b0c6f041b9805a1a2c08140ef81de0a9410f81b884ff0464081421f81da03c403f8081071606ec54280ef054a018453a8a5d13f106e6237846101da03c41d2808081df0184563801188ce3b2c0dc846104fe03bc13c8611043e0042077c27901dd087e23483270bc903be00880ed01de0a1c13f821f01710046230801094bb2b1c55b81fd14b93b2e07680f107460202764c4cd02713b1e1638ec58b2617fa761cd8b13753b060ae86bc88d3118407680ef08d202ec05c821b07e121f6299887c826f056c09b4ebf82ba040a134ceb9022609a414b4ebd85821eca75dc2fd1b4507be1e581ee9d7304440c481129d6f065402d4eb5877a106423a426584ca0212547c34d0e130c2c20d84e687c70b7c200870f0e120f8a541c24102b121061ac830a86c30d841f046ad951e0184541434382360b0436d88410552114c1a186d30dba36d438a8dd501f212b408281030456077c29f8199036619ec3564eb386d61f4a33dc4c70cf502b60f480ac9d6317ac54a85d70872103c1f944a58e8636246cb852d072607042528a2882e305c40e7466187261982757c48d09013ab6207843908e9) (ReplayFast.packedGroup 6 0x23c47d4033848608fc0198907006a012447b805712060d1c0118245101a08ec47a8283044a0a1413d83a700d20f041e788ff0fa208bc2e686110af623cc0ee808d03c6197c4c484c7025222c44494069848608fc04588fd074e00cc483804911ee015c481834700460b7c122880d01ce09ec482849f00ee1c5c36187550e7a1c1c03488ff01aa18442af850f04e6165a06ac245048608fc406823b11ea16c42e68901014e0d82034c245047e01a203bc243047e012402b8903011600cc4838245067e090c11f88f7120a127c122880d01ce08941c58429085a0f4447d885709fa23bc0bd8e2100ee23ca045c243047e00cc483804911ee015c4818347004609ec52e83c701aa0f2447f89050b9a1f4424f86110abe12dc144817b085223bc27e88fa8067090c11f80571206008c02488f7006611d404583c7120a127c158408b804600cc23a83a7048608fc02488f700ae240c1a382df048a2034142808b120a127c176842b067f01a447f42ed81ce1c5c39e850a81170e9c07383c1079e23fc3e8842b0e2239dc33b808a8067008c16f8243047e012447b8245101a08ec47a8225050a106c20c841311f223f448083b100650ac6121823f009223dc02b8903068e008c20c8a5d08ea23fc1e4842b0ac20a243e84035848608fc02480571206008c16f8035082611d41d38489093a090c11f88f7068e091440680e704f617c4555850b0b420f0439e861111fe1c5c21589068143093c21585611c3500d6050830d093a015c01182df0092090c11f823b048a0a144808035014b090c11f804911ee015c481834700460b7c122880d047623d4112828508ea106c20c88f911fa0ec4019890709fa23bc052873d0c5e0b6201ac3a711ea203448088f712060d1c07382d90cd637ac263870f11be029421380350f410356121823f009223dc02b8903068e008c122880d04760894142827b14ba0352050c0490046028206ac8ff079208bc3e840a1891209ec2f88e9714c62aac2b98610811f23f41d8834701ce035202bc023048608fc024823b011e241c27784f509e6050402b80a081ab108c22b80bd8cde0b62050c243047e23f447d88f7047623d413d85f109ae134430888f909020a642bf88ff05620a9c6808d3d0412339202bc243047e012447b808f120e008c27988fb0676015c48283b705be091440680e704f6297447f84290be21c4430887010abe1e12047c243047e38f401180a108ea090c11f8245011e090c11f804911ee0d04011823b11ea093c02b8905076e0b7c122880d01ce1b0c7048ded0ac2158c47f88f314ba2b9c03e885680670d0407380a70b86196c2128c3511f6115c00f866f0c6a03540638857002600cc3d040a1848608ec11f88f5049e012447b8057120a0edc01182df048a2034073841b082623e448083410b8610943ac408f885623fc52e8069878601d202bc02305be090c11f804911ee091440680e70506134402b80a10bee135c48385af097616a447c83a707821f446fa8577068223fc479842b03ba01a202bc4d1095e1204121823f0046015c48384b911260b7c02488f7048a2034073823b11ea150c047855f0b4215d423a88ff0836106420983ab11f223f448083410cb9023e121823f048a20340738283135a16ac50788ff074e1f44215800703ca023c73b8dd30e21015e25784d104f602f402b42df847e090c13d861b0c2a18644818907120a015c26880a1095e02f62d0896f0c210286268828309de17dc24085730b51015e141827b08ea17cc2fc86110b5e12242b984b10901008e121823f009223dc122880d047623d4112828508b2116c3d2802311f2028402b8615120e111c44e843911f6240405e82df05de28f2050c45b048608fc14183b1076e0eac47e890511fe0e84713405786821e9420f80e7186a115c00f863501aa215c21d8447088a240448388fb0b860f8a011c23f048608ec47a8245101a1e9422d841f08b2012447b80e7044a008c3d080a110ae093402b877905da0cfc22b833b11f6227421b89070c06240219fc23f0486186c6c542ed88b6107c121823b047e23d414183b1076e0eac47e890511fe389c21a843f0abe240448385c30c01015e142863501aa007c02b40a18f4a039c22384450882241c47d88ff0c2a222c1374023847e090c11d88f5048a20343d2804911ee0894062834911ea203422d841f08b2039c332866f014238241768857004623ec44e843d120e23fc30a83ab08ad01261228243047e203411d88f5044a113c02484750f4a031447a880d08ea1e9420f86651c1219c4176869110ad0bb620f843b088e2404483824f0c05028633287070ce2382433788f5101a1e9420f80e7014223fc06a88570876111c2228901120e23ec30a824f0b86180419f83e1071e115a024c23f048619d43d08245101a08ec47a822504f60e9c1e583cd120a1f440f381e3003e0124734808f0026197c47c86310caa362a0f1c04b0cce0312025c09b1c0d012611f8243079a1f441e5890503ce0efc47f8245101a116c11d88f5044a0124009804b11f2078c06282d9013624040368429085623ec48385cd05d901261e687d1079624140f383a70091078e3348e7703c51e9604f80a710ae10ec4804691849a034a050c41f11ea110421a88570142035612680d48ceb0a1402d444f848a090c11f823b050a))) (q (q (ReplayFast.packedGroup 6 0x1d2112cc73035a35520efc48700c2077a0f3c0e3090e01841648291053e0bdc70882f1061a079c6438b9b04021b4c4d787c91aa9080609086391b6a3a1a0f3c2c9033e066403081ad0a7e322c2ff8c3f0f9231cc4d78d970fa6132c62581e39ce6096a0efcb0b035a2cea0e3c30d15bd06163a7829f03030b2459940e381c601846f38c69035a2cb42418d4302f61f2469d40bd8c76365c16380bd0551038e07180611a7d05ee09082c701f219fc6cb863b0e360aac007800d095612b41d681e7024f023423984c70cbd038e24380611a8a14842418c691a8606b407184c91a9213346738dab0ad2056c0b58e7f196d038e38e8db501f2048459640d582c20a5a064c5210cf9031e16086f10e9d030e08180bd804a0032052c7c918e5028628382b90bfa15c204fc6070a01023e0ed80ff038d022e2198027149501f60fa812680f3094c21880d680e709ac308406989ca2aa427440598bea1eb202bc23b052d0146294852d1831012e37b86e706ea11dc17440498a3e14b459340358e2609d413b8a60806707dc14b403184c22b8a011c2330bd1004e073840d1b9216ca001c243047e008c00987a1000623f41ac835f1206186c1a9827b044a0a0c11d88f5048a203401a840908ba0cdc23280e70062115c33780c505b2026c48082f107e500c6121823f0046004c3d0835311f60d7447b835f12060914406800311fa102422e833701ce08ec47a8283044a09ec2178429084610c448388ff1202215c2e685790b06184448288f30abe077c24f8249040237a43a6817b1bd623bc06280310095004e0018023047e090c122880d047623d4141822504f600cc226804911ee0d541a7835b11f223ec4818013019210bc2148423030a19ac48388ff120218c42e685790c5a160c482801f11e6077c02582490185012613d82250506091411f8243047623d401180030066203447e84090092012c06286690cd6384c37680571206016447d834d00a10166011845d047e090c141827b085e10a42118431120e23fc48088570b9a15e403e8611120a23cc2af81df0401015e1128245048608fc406800311fa102411d802304f623d4024804b018a19ac376835700a323e40098304809309ec1128283048a08fc121823b11ea008c0018033089a117419b8465101a039c00f804911f610bc2148423120e23fc48085cd0af2160c48288f303be0924028890306ae13d447c8a1511de004c1fb81790136030a028c185093e37a2024c34d06a223e448180130aba0322019c80d006a23f4204845d066e119407380750092240c30d87290d86115c0098daf0cde23e406282d906aa026c04f804b120223dc42b801f00f20fcc47f82dd00660a9c18d4049901a23f4204833706b60d5c47b88f90532004c5058728806b23f4204846b08960ec41d983b5075223dc48287d111fe0d741ad85790f42240c483824f006a031404f808e806b19943358e09098e37b446f855f093a16b2001c023048a090c11f880d01ce08ec47a82250006240c1ad835f06ae23dc3d088f9006a11541db83ab120a23fc2a5845f01c623cc44982490302076c6fd4035848a090c11f880d0046000c481835711f2102c1a888fb06be1e841ad88f708ba0cdc0738225019219ac3378631006a115c137842f084623fc48389010b9a103a01ac245048608fc40680230006240c1ab88f906be1e84009835b11ee0cdc30c8277120a01442a580e3000a224a001c023048a090c11f880d01ce08ec47a861b006a2404201800306aa0d3447b88fb009223fc05e826e8093090c11f8035120208ec47a8245101a0b64121823f006a24040118003069a23ec211835511ee091440684030c3611ac19b80e7047623d4141827b0cca37ac704870f076e241471385790abe01cc4834003848608ec11f88f5048a203401a8901014e100c0118337044a23e402484210846109c47f88fb10ae0d4c1a787a111ee004c0c280c70cd618c403c805100061f42024c243047e0124482823f048608ec47a8245101a008c19b861b006a240402c88570806039c16c8deb0e1e0eb41dd87d100f223fa01ac02308d6119401a85ed071100d6011845d08ca015c121823f00922414011845d08ca0914406827b11f2102c01a855100d20fc403b89070116112c1dd80590fa2023e03c885681170b741228243047e203447c840b0c36008c235845d066e039c04583a5054a0c7c47d842f0631022e2a88e7880d3090c11f89050046117413d88ff00d2241c03bce790c2101a61d6861b00460cdc1228243047e2034073823b014223d201ac02308d600d202bc30707e10126011846b0a9600d6232838880670d3447d4023847e090c122880d047623d4141802308921144204840b11fa23e401a8907049e012448283c70a96389c2d7855f093a135c4818ded00661dd2024c243047608fc01a8907048a203401184031202102447e897f081623e422483fd077a215c21d8475078a0f243e88d8b03ce23dc47f856111ea093c1008da50e9500d6121823f048a203401184031202102c47c840911fa27c41e283c7079223dc48287d11b16079c13d8243047e09144068403120210e42e686110abe114424f82010ea600ce263850a80470914121823f101a08ec47a8283009223dc01182df00ae240c01a803308ea10642fc84130b5e2404482849f014a) (ReplayFast.packedGroup 6 0x164c0a4831e85d30804030805d066e308c16080d505d21d3c36586d11b121c6c3a1868517de0d1c19f8bfa868f1fc408d82e4867f125424085190a6230bc24a8a191862164c25384ad0a12045427f8a1f02210ba671882e88403018402e833705d20354619852b184630cc100830d067e301c54e84cb1c96369c390814905ee1d6c17783d30bc2171a100c2c105521b6c3698b5115fe08045f7433f85e20bd417b8ea7030a2fbc21c86cf0bca2a6c5fd43378f920ba218fc46f185d0c6633f88a485db14ac23842e980ba018406a8c2b05d2308c18f83191862149c19b8c07099a0bb219bc06100ba035461582e918460c7c18c8c310a4e0cdc176cd8d05da1c7219bc06100ba035461582e91846132461984931c8630bc19b85bd17f50b6e16d82b6866f018402e8c2b05d2308c24980d5063e0c6461881c1067e18141c58336867f1d246ea82d715fd0cde030805d01aa30ac1748c23063e0c6461882b70576042c57f43198632125c2648e0318650c7e02e80611856018402e831a85b7020404a82da85d3018402e8a4514820b041748c310a4e0c7c6d3871d15960bec17c8d9d0e2a0e441ca82a114be1c5c37c873d0706164c25684a70306143218fc4cd180e0c6c3a786db0d9e0c545d2865717f62a6c5f742e980c2017406a82e909921ce461942e980c20174174831b85fa2d42174c06100ba1d3c6d386cd0a3214ac29086e5186630bc17486071d190c663c789df10d90bb66ce830d053e0aec52a427580721b1c02040d584ea0354243806100ba30bc5f781ad05da308c2418c2d02f62bfa176cbef05da120c616830582422bfa176c2ed090630b41648afe85db2fbc07c86830d9e19fc31d847b053e2bfc0068b5105fa0114615869f17490b960cc80f885b307046c84273823209ca13ac05d00c2035460d42738382038a12dc14f0e5508ee1708452842314ac2908d7c8217070476240e39c8203e206ac0e3090e0184085823b04ea03540ce819f035a358c5cd82fd042233dc59d825b029215a41768d7484b7260416c4211899a07260a78e4a81ab035403080e3047609d4182825b0422121c2418b99024203e46da8b9b16ee148444240d580c2038c11d8275060a096c10880d50cfe362438d81c916d204642418b9905920b5c25681bb038216447118b9c839316f413a40d588f603e407d8115023205245b4811103920352108c47b05fa0c6413982110d061b3c3738751053e132415d82b5061a0b941e98dfd0636120c6b8431b88fa36ac10d85de842311ec07c80fb022a04640a4831b022207246fe80d5828a050c10a821101a90c6e2418cc685db1324176425b860a09d411d80e300c22bdc17e831916360c6c34180f909062ce4739825b11690c6e23e847b0d9e1d4414f84c905762cfc15a85691b56086c27e84df0bad0c6617e847b099a053c70c430584ea08ec08580e3090e01846b18b93166e120c6b082c9024209cc07c82010cfe1d0431d8e89001e2f7404480d90b1201fc1c583a3037618146b242758476042c243806104ea358c6a681ad060a120c6b0430582f62cda13ac23b01c6121c0308275060a0894599827305fa2e3a182c0e304760184182874f0db61b2c368830d062a3624342831904e603e408a811b15f6251c5894319890e08ec0308199035a1fc45f189271c3d0c16071823b090e018417e8305035a2e6a182c0e3047601840bd82fd15ed09d6071806104ea0bf42418b9884eb121c03082750a420b662418d6c84eb08ec071848700c2120c7178d6d035a2e6459c82c3053e2a5c3678149029e11e467a84c90ad235c211fc2c30232396a11dc0610476120c642423b847608fc24e810b01c6018416c8c7316b60bf417684cd1cc609d46258dab175615a42de816309c230fc0298b0b0256047c23342ed88f60b7e6c6871d061a36744a182b485b3042c44c423f8216038c030823b18f608fc266827505632eac18a86db05130bf45ad42759cc6312c130c21b157908fe160871d0fa62b2c31c8d9707160aa41868315175603642c4803b0112010c0058b0a847701842908df283bf0e8c0e980850976162a085c1df01c6121c23d8061047e120c6b68b39058608bc3418c85035a03e407d8b99022a04640a78cc719ea043c0858161022239cc11d423f83be01843e48e2e83bf038c243806103be08fc13087c904e909de40a80f884eb2ccc6aa8181024203e42da867f06fe18ec38d800d001e12b42558595024d09ce16481211cb5098611f8061014908fe071848703be0184160822f0d0609bc43781e7047e098462584cb191509be56f8e11061a0bdc36d426182f603ec58d814f15ed08fe03080e303be0b0411786830e5a1a3c23e847b1cba08fc54d8b0b023e0b5c08184ad095606ec0e0815b0b221424644858b0b0e0e742818321113908fe739823f04b630fa127c2f71c2108fe23d817b01f22c4c08a810f0222042c0b0823b83920a5a117c6970d9e18741544181858206020f3c7d31b4e365c30941df8332067424e80e3090e11ec03081df0592079c3658d971b120b5c11787c905aa08944d782ab061a0e2c17a82f107d60f9418384d308ea13fc281809500e6021404081d314b602dc61f88b5115508be0718487035211f423d806107de2b7c708830d05ee0c2426e86db0bba17544fc8095044a0e6c52c80810162)) (q (ReplayFast.packedGroup 6 0x132427d41879216243a06dc45d01b501662418058815b1214056418389120efa0b8c3af0469058629783ac8253149c10841258a5a0d7a091c1611d5503a62448aaa81cf123c09140e586662952070c49502e1035e0b08620815b123c09285a50981027e21e843f09fd02466f2850c811f01144f2408b80c22c4a03cc37d1d7900d60308bb2804b0cbc56f40238eba03da010c31d08021bca009cdbb0fe1000629884870002004c2788480802700042198255032614c424385eb0aa607cc11e8297004602b412f85310bd610cc12a823d090e154c0f9800103260a5c0108012804717ac29884ae804309ac12e85d6802709540008487086608f429885eb0aa607cc0c982970a26183c283849103f238ec04140018a62298c00040078876097c05b80e0800317ac24384e508660954298855303e614dc2d880790b5a07e471d855b08d60e9c0458021011e12dc56f88ad157e0004011862313ba3812000c8ad0002027c074800701ae004c072803508520cec25880250f8100d641880911389009607484290962210c4a08409004a00d2072c83913a60246048876b0b65004e3df8835139627244df83490c2e004a06bc00709460f8c59c409f813e0d2406b87c70fce1fa43f287e10c36004e214801281af0d2407580e50fda1fac06b87e281cb00142518b3900be2c02000c8ad0002027c3eb87dd0fb21f6c3ea80eb01c900060008027892a1202000c0e9115a039c000826d03aa0212000c00113361ee44c8899f125621c430d840d004d000620480010f7a26cc4c9892d10ea185c013c257169d000630d80010f5e1edc3c6833d04ae009c3dd80e908521312000c18303ca000442f834b14c1039e3c4882710422094414882301cb0d2c06bc4290971008e07380230f26231445f88c31176103406b4023825203941a486170046004c3b384c708e6235421488ca82531e643cb84710f39039e40188010f0e2014403880908520cec07584b081cb234446c88cd11ca102406bc4290cd9027e3c0877b0efe1df42388782811f022c29884f907b5022e2988433090e17ac2a981f304aa139403c8e3b0b5a175c04581f9047a087424f408b88560fbc25b40798bd6121c272843304aa08f4298855303e616740c3809f052e182c2eb842b043210441f984330a62121c2f5855303e6095457784e50b3a027c094823d052e182c2eb8219115a10ac20883b704be280c05682470abe14dc2d8841f086a01e4193825901ca0ea404580e70812023c06b8891128a279c013861b067a2bb206bc6150c021dcc3bb87010cf21c5c1cc8311067a035c446408f92be271c49886011d46023a072c3a9080e1d7c70486710d621bfc30083e9097a039406b84b10732023c1888932897b185c3ff888f097a21ea1f4c61712c2206c25e896684b308f40f98297048e14dc12c84070ebe382433886011386220c49e802701ad096649d888113ae09644e04327847a07cc14b8247064e076c1f48601106e24dc4e789cd0466023c35980e70d7d0fa63b887731c9a1acc04788110b6624d2193c96310ce247412c895c80f30fa426886010ee21ddc7268679080e22a4429832700f22332268c8db11da233c473880b0752185c25ec33d00250fa6469884f112e09644644187860e0c2423a83e90c1210aa04fc255030e027a25cc3a90961101e20385e28963185c20384b0843b055413e821c896f118c235830a896b10441f9845d061512c63878e4d0bc500861358020895f183c2eb43c1882210d423a4255890e17ac27385310aa609542578dfe84ab0f0424385eb0a62154c21981f30e7216b2045c83310921ff4409881904aa022a1e0c531090e17ac2a984a70b3a0f0424a85a6894f14c41ed449f852e02b412f808288e310a419d86170025119e1e78b2f02362c3a0e8c78f10da0e8c24681d3040a12f443c41cb83a2072c14b41e78582079a232c16f02862adc01e445f8936043a22cc5eb1cc9115e15484531b2e3aca22ac4b50e7111460f08383110e1bf2227c2130bad11360308b2c889701846a143cf960a31ac08f8c3a84cb099404041f9879e07e42d6425984b2022a224c0b10105111e62a806118d111062fd854307b50efe1df83c1155510ce29884871cd5038e08d80e2885f14a438e442b8a623a2a212c4891d2d108e1be87b2883302d403a435d88f611fc2ac403b869e0d7401d43a18a5e166c2c5839d074211d2198c4c912f50c8e1988322881f132418a897a87ef2a24283818d04c50f8e0308b24879b074c31243c9858228a21dec82b0f96088a1ddc3bb1aea148c6b943bb8a5214946be422988d6382a01bc43b07760fd411480371d490eee21d8aae841f1adc107423583ba0232056c23501590ede21b834d08e90ece1e585aa875b122c2c2427b84f60a140ba409f8922027a1c7c31505510e2628d85931b0d0dfe0a78ec886c3070416b435f8a4e14846b9406d801e01b425643578412132c7254351858e1db44a843478ad2394c6d5433f863e0b440cf8ddc866f068c0cf80e2863f046c172c7d30e3a36246da82e502090c1617e88ea84030174030820118350ba624982b68403018402e833718460b04174830d05521b4c36e8db51baa08045fd834717dd0806030805d066e308c174830d0db60bdc16082a90da6080406a8a1918622fbc61183050e2a36d416084ad01ee) (ReplayFast.packedGroup 6 0x13242638dd50be61f4a304cba5062a0a3c5a8460582920502301c1c10ad918060fc800e87f31c6c6098c0d02360fe22fec2fd0e9d17ce3a185f30adb041c082815b022a2b9412585fd0b2215b22ffc047027617460ad857782920c9a270c4c9099a302207ac0f5034d12e661682011821085e2938c10804300842ee8c308043174401085e117f501e642381c1181500862bb8021150a27b41c984a700c2304c03c8c14804315dc54285830bfe00844f680610726305425c823505762e8c55e80e9098605bc10b81f71165008629289ed07262a7c26689170fa61c8c38e806112360af415f8d970dea367451b8a3306fa08d415684e105460c4c01045ff8a4a160c000837713da0e4c03087b30576175415186cb1b2e1d0c53383668bab0bf45a64577983617542bb8bee8bf3070429388468aef15dc6118c2d185e304408d82c1035a15f22facc25184e1d94606457780020ddc6118c2d023615dc2f9c1c1182117565f785d5182117a617b85948bab27f42ea8c2e8ba317442f485dd0bc22a142f684a700c230541be8a6b15f917b60308c128bd330c42e88bfb094e2fbc6178c11038206b40718c2c8bbb018460b45d18bba2a143b085dd0ba213c22f1c115098517462f0891b00c20df424185830a2625ac5a682fd05461b4443486850ba611d42f784e70292276457e45af822a16ba2e7c513090617442e78dc715c917860308bf48bbf01845a645dd98621d842ee40a182b602822eecbfb17de30bc60885d5835a09cc57f45c78382211a2e1c119108d16d60b5826795ca099c38145b386ee00022d7c2bb098516b603f89b1010916a604281151079169e08a824a897b126425e459d8e4e1c746de86850e2a0ddc55d80f88b2f126443c459582920e622c7c39312b107be26181ef049516262c48a288b170e4c163898d0b1320fc5244585872601e22c1c61f1855160620d830a8aff0b0c25c43f388c6116c1f944bd822a21e2258c4b112b612f22beca49152603e22bdc75d01f515e615d8dbc8ad71214757454389160db62418e0286cf03a421285910ad50d8e1868542853711dc1b382ab06c60db439a829a86cf1b4c36b8d9d0dca0a6c1b388c08aef041416087568aeb13ec0a245718996245a2b1c06117ad15862a78500887f0824295843e81eb03d4423455d8ec632aa2adc05f19b5099e22182668ab32c4c59c811b161513ae27b84ea863b0c8418e435989d21394121815280b706541ac805a89f7001c17a407793ba01da233c14912c910f624689fc87830c9417842ef86120c1c1e087f4849b10d421e82ee844f3874062421f951620aa107c2f703c9034e266815d122a26ec10f8663044e1a3c12686e710a20b9c213840101a608c43398061041d0f3e23383cf09f6048465c455380be3082176c52d05d9099e2c082668aa3056c6ca454b80ba2fea2a1c4a1125e13e229fc9211331145e184830708e9143e02e8cda8a1b059443f82968a17018468544fd81162c3227dc119079d13e608f84aa856b0c2415a44f599aa017460144f380be13c60308be8873f2d741be8b58856b0ad415c839f158513be682805f181513861ba852500be305a26ec06119cd135e0308cd489670bdc4b2440d83a61fba0fac14f0d0a1fca0c7c14f05fa0dfc002c6990d26191c3678db500360a7c00280f6814f26f441680a712ed00ce0c7803283e307c40fa80748597103416540df942a290c19784111056010406f83f4893f0e4c39842458966262a067c0cf048a055c27543c590c20f1423a447d88f614042818407888618420efc0d516ae03542438b8309ae101c24f80d515ea2de426e812116f20a443658d89090e127423e81df068a28c45b144dd86fa2dfa26bc487080e03545c28b7f16f22e0c26ac37d098a2bd2269c7151b6a0b24090876914ad13461a6830a898f148c2648726898b048452b44a3823605746dc449f880e128c24f44bd848e12ee3ae898c894703542438b83097a12ec25180d516fe0b0423e847b0d121b2c6cb871b170a21e40e98115095a164450d858a897b03545bd44bb81aa2dec24f80d5090e0b045c18b7f09730df441d44b182420b1c4aa898c895f188414b4471820e0c3423844a3880e03545b180d5093e121c08d8b8316f6128c365868916fd128e6c4810302b61c6c6cb847b05820aa444f84aa893f03545bc447182b620aa1a2c9790976388a0bfc2c9024236e439387d308f218fc3428dd50e361b3c006800f13b20b5c255899902fe0d140f0822b0cf60944360446b86860d4222bc58313b60ae2228c3150fbd10fe26588d68867132c0e08209043d10c6293871c880f0354203441f858618da203c48317010fee0ad837e87d31a0c34787f8877f0bf470b8acc813b053c02289d902ba19fc3418dcf0c8e027401443b982323afa12ec0d51be1015e12e8056876f0ee404643ad8862034a1d0cea907f50c9e3818399061a0c9a1ccc4830df50d7e1648996869713540a1434992d2125c2c7857c86772a64179830908e90c9e17b82e6863b0cac23a431183ea2992176c51f0a5234d2171c6850f9909b60fd83d315d109ae0d6824684bf164c511860484b30b1c08f871b0605095e28b8e4484ab2d1c0a78baa848f048407c41df8932077a11ac37d05c5087675880008433122c1d042118582115a0fcc3b508a107ce26582ec83cb))))) (q (q (q (ReplayFast.packedGroup 6 0x18c608f835e8c33175430c462d858608ba30dc48d0d3d186602f8c5a8c2b14845f146099676144459e45d580be18242ea805d0bfe17d459146098c12017c517416782ce0032304c5d500be29ec287814f00ba2c8c302c2c313b208bc34145ff80be29ea2fac2c3045e0fa22f9cb3915ee164c58d45ed80ba2c8a2f3c119135e0b0c061431389220c4a2eac05f0ba917960308b268bc3144c24185dd80d22baa282c5250a5a345a1d0c3a10a0917666928b7f178e164c66d45d58f9216d602e8d108b27053c76043d582920b860b78142832f008417083d5032d15de248849517f90f5624883d4832f12440cb8c3087f3124c61142e1842e008417084b907f1154624a8bfa87f312545fa42e187f2160c01082170aa215dc25c82a509220b8460545778042085c25c852e8aa312e45f4454d8c0a03da1fcc2170972304a170c11b182e30341fc82c10cfe1b2c3e9829f01ee0b841a1452f89263032270c49509262fe2203c4cd08f21a5c38e87150c720484163800d0e660e3c4324217891200820cbc3d5042d014602885e6824705ac0708a21032e048c2038a86897705ac3818ae51372203a25cc0610be50c8e02b83118a26139a0a0c593024212b202cc4bb12a1008602c8a85062205046d680208623160c19180590622050401080611832300443c81d3040a0f6408a8989174616b418a808910a22bf437182c315b90c8e0a080211b5a0c8a097c87903a604bc10243238622050402c80211566160c299806118022e8c2668315042237fc609431180b205040108061022630320a0c05902822a1401085830bba073c30c852508f21a5c2c7862e8283016419189ed00b22a1402c81410042160c25c861b115e115c31685e4825f3ae42d68311025d12e656384e108f21d4417e85de87ab14942968c16828301642ee805900420f540a084b900b2008413c891a828305046ff43d580b200841ea82790bba246c25cc37d00c2304c2628afc87ab01642c18a9f099a37fc28c802104f20f52217c5f101d2092c27382bb022a052449443d588f21b3c48d86370576284c2a689ad01d10c8e278805980b200845f784b90b060db46d68c330992301c2f3872703ea2d4218dcd97135d016602c84b882d3035424040598042160c0b480591862306c61984c9184611b43738323180e0c6c32b842e864730cc264846d0dce131c3158c11153a17fa138c30d05760d9a0d3c6830d4e03e44c381a6822304540f7811080b305a45f780210b060d145638c33180e304454e855108ae14bc0d68c2f10d2144c572827102b60c3419183d505ee01622a8c4c90aa225a2297c4c9041214bc0dd81a70d461a946da8d9301f21dbc023452f899204444b4811502b603e46e0804686f30bdc1cc416997de0de44fe8c3102d2306a217ca2b174905a66118c2f0042160c2178c0702d22e9418a831b15ae2bfa217c51b099a019439386cf0d0a1854608437997de00842c18379183637fc2178c070283144c4ff816b0b9e1764526814102ae0a5a217cc2f182206b426685130bb227fc2418a1310d216ac14b824b0be2045427280f905ee385a1bcc27900410d166ff85b5115d00861a280210bc10d160108bfa862736246cb8607020a040c0dd815b0c4a1f2c283426d8cfa09aa064cdb501d900861368a85004209b40648051068a160c278861b0a5e17b4264842f1b6a36dc08d80f704561f4c6c4806105a2211c0f28331146e28cc606825102ee076417c831306f21cda1a2c26d150a03241368021068a186c2c183d90992018448d85d50f2914be7288330868b12142978480854f0f6415342fb8a5e15aa153c4790d9e1bdc31b8db3054e3732136cc1b019200842af85830aee17d45f78a41148a30cc61684c904da308c2f382fa84db30b40788345185e09b460845f58bea30cc61184c90bce2ad430445f598661324436878f061a0aec1828b508aef15dc25c42fb9b4e1cdc565870b05f20bec1d4831315a117ce1008c2c8aef03242c184e1180e2a742f38d950e42392c0ad86e50aed179e619852b18210d16619851d185d03262fa80c9150908ee1b582a0819317cc01085f509e2160c1a28aad0c6217b408d89ed052603241be891a81930b0411d873701910d162998481155a09161d1878f068a179c0e682448c63147c2968c148c33133454f45f58be612e2149c2c10e9e1b6c365830d0e3628e4544426d835a0a4a064cc27181a03242fa413d899a120c3038513084a2b94186815b07be1a54371813d04da0baa2f9c543004106fe08c873280f306b41394021837e307c5fb80211842148c2c184c917d617cc60e811b00f117ce5fb8c1f1842302c29184c90fa61d0c26384d39baa180a0dfc5f30bba17cc0df85e08533132439186f507b20e4c48b8375053207920dfc619004217cc56385830c62186c26483d908f21b9c74d84c71baa10bc5798db5023206fc53684d3182518c62c1861b158e13242638dd5085e36d46ff85350a6e06fc317c06115f906fe08c85c301da27645368db9037e070c11581b302ee28dc51986aa8c5b0c3419846238a26120c08c89d9020605240ad8399151e1c0a310c33302de1c0a30dc0611831186627885f28c2f0c3450b45f38be630c230ac1ad01f203ec08a81490c2517ce2f98bfa8c27130c6f183988c170b043c545f3897200842c18ac71866) (q (ReplayFast.packedGroup 6 0x14645e58bc106fa21a42e9847507ce17bc27282f7083a247c4ce887281e70424053819702ea120c0798d111d5e1464682822919b636ac2b48e7302da05245bf803305fa0aec5378b2281e7120c39c80f2838736841734161890617ac0b0842b025a238427240f38212029c0cb851301e6086c6d585691ce605b401981c312d60b34167847507ce033405f41c38906144c6d5816d0ad239cc01981b10576345468081491252046458f41b1800217ac46384e483130d3c19a83ed088a2372079c10902ea144c24180fd03623abc1ee81c302ba06244d0871901e50626241830d04ae09ec0c481590a26120c140ca8f0731095e289848315ca2bac2e582808453133428984890906268c1148149061a0e642738af1084908a626689a30bd236620e1c3dd0212337c66a837d16e20bf415186cb0da236243428623163106c62828cd702ba13344d184791b72052436781150c2634020d7c49f0a4a395a0bac109178a06bc08480a7032e346c0ba8dab02da056c2b48e730a8600cc69082bb14521b746ea810302322c820bac49d1c1e33640ae81b081e7144c079817508b206220d8c2a501fa1ce43b08d21072606c40c481750e320c343318b208313062414582570766130a0d8cae50e062bac306834d066906be0848bc5035e042424e8e0e835f042468d8109014e065c68787611a3e1ce46908aa5154621a42e9822919b20574289896b08ea340c1fe85ef06fa139427382f702920a8c7238b7d0d961b340d781b11b1219140838103003a070c08b8ad2845336ac2b4815b02921a6c59041b7836e0a5a0fbcd9b05a107be08d8023862a0b041a18023071d03fe17e8876819f149428f8d32815307ec6ed40a780be28b4084805f03de176c18a80a700ba02a466d8543019d029e0f7810900be176c18a805d0152336c05380cf9a4a033c1c782e30db9033e69282c11a09029e02e805f03de04242ed83150152336c152809b0a26298c28c85310b9e2dfc07f868f0d2e0e3c15d84c301d207dc2d58d0508c608a41f984b705fa033c05340ff815619fc6948315015e0aec1c786d70db21934162856d0c1e056c07f854c8c1f00b40228b22815f0a9426180e9022a07dc2d5860f020502ae24183151b2e186415d838e815305740578dcf005e02a40558dda815f133434a86e3015e378220bccf519b6105c67c461989120a9426180e90a2607dc2d583df0c1f08a473340af815e21422ffc3dd19ed156607e81190ab1176e02e8d1a896b14942968bcc882f046c536438180c22c820f8c2bb001907be2ff838100ba017c5bf805d00be04245e3805d00be026c68d82fd03de34942ea8b2283df0f742418eaf1cfa21a428c860519b6173c2e9851312d611d42f784e709ca22b40aa8157096a105c2ed8a0d0c1e0a5c04981f103de01fa019c4c3006603a2302c4cd029e268a2eace8912ea26621c0c05f0b69042608483810c322fbc01285d502120e045ad8bab02ba186c3028b0b008a18d4642865b858e047c715463587020424634838102120b0c2418e7d191201740e08bef038e248a30dc38102120292302c3810212316a2eac1090702312c1c0810909c618645f743818baa00941c045d58baa042460d85d50212186c603860516a1186e2ea81090cb6308c31a83810baa186c25c4635870200943334605829e1f24611860515fd10b63478ebe870304241c08bd302120e045c58109070210b42718ce702ba34142c98d430ec2351459681ad1bbd10b62ea83810212306a1c0c1090c6a199456f8e1109c60c3417b86db15ae2c6c5918b3915f6057456f830d1c220bdc56b85430ec22bdc0a78b3b035a2a5c07d8e47057e0af433f86830702365c6e78d890c8e0ab40178ac5159210b45708ad08ccb19942ea810916a22e9432f8afe8ccf17540848c108ccb18d42ea8109180e196e2fa8afe8c6b042431a87c917ad18d63e481090c6a138c32e865b171e164c6a985430ec2355c1128273166519763e48cec8cb71f246884635821217543e48c228c5f0a7c15182bb06ee0f42278c061163d06e63e48c04821313c470882f715be0c340dc810900c2315456b8b02837306e4084862f15be0ca44a9462f821218643e48bec8373042450084f115be18bc0848061061a03f45d48c5702ba2c0c02281b90c6a2442317c10909e2138c2c644f18c320424278452f82323642084c109004a14ba2efc06119ad14be30c85df0c3214bc32d8a85029e1814317465b8a5e186454280610cba3002297c1090c3227b434f80610a5d042632d80610212199456f8e11061a0bdc5bc8ad715e9199632d80610c322d3232fc14f0232217475f465b80c2042430c865b09c6302c32ec5f515f9196e03081090cb6197456f8e11061a0bdc33285930cbe341c56b8b248ccb2f0456b8af88cbf150c56f830d02ba197c6858b1d0726198e08c8a748cbf2b7c1868e1105ee2b5c5948a7f0ec21b4c5938d9d1b7d197632d80610c322e8c6058593182618640308109090639f460b8a630a6230542bf8afc8cb70184084865b15be384418682f719aa2b5c58c465b80c21864600465594221b4a084c061021118d643483248213186432a863515be0c343e48b1f17862dec08c804502ba2b34084802c8cab186431a84e30f92335a271ce110ad2138c48c46358f923032232c32f08ca285230cc05d0c31) (ReplayFast.packedGroup 6 0x1ec16182570632365c31d8d89135e2564007800d020a040c187817102f2194c026423f899a0464025848d031e23c45368e291739063e26683be80f72e3c2668119031e2b34234815b0d0607ec0ce86e704e601ea0ccc2cd19da2ddc161811905fa08fc14f81991b1d0b36246876119ee06b4139836d19f101e60308cf300f235341668b92869b113404d81b100c22c6c12b8af683df035439c413d827a3414025804302122c7468181ef19aa133408c8b7905b31ccc56685250cfe0c4c68541ef8762340209ec109027a07bc59182d919b507be59181191a36336c2668d11091a0efc5bf407b80f6355a09ec34d03de0ecc16183df099a245c13d82fd027a122c5c243df858604645b882fd053e1ed436543b38086012c1ef83b283870bdc0e143df899a09ec17b85e087670ec466b41ef869a046408483b305860f7c68f86370afe07bc36543df858617ac00083770e1a0a840d486cb0aaa365c2c78d208767010c02581091a1e0ec619985d3043f036410f434d869a2c64266827b06df0bf457a434f85fa09ea1a6c1091641088e1c581bb0445095e12b8174827b04f45c2433f80c2340a19ac7d31b66365c1b782ac84f70da41b583731b4502ae6c48db50ff1010e0558109032e29ec025833504f602ac084819700ba2c8c08c82c307d21a5c31e89af001a0c340218df6866b09ec0558109032e29ec287805d16460b661668b7e859f019434b89ae859b04640a78acd0d3619fc0ad8d970e060c344d74295824a38ca13dc04b052a188414a827b009602ac08481970ec217b408c805d19b613347148b7f1c661cca14ac0ab021216d40cb427b8212065c02e81090156346a0f7c3131a4102ae08480a780be065a025c1ef014e042402580ab034209ec2938295099a01845f08be502360c4c18c42958a4e018414a427b899a018418f8be104f60a565f2848b027909ee2668723058a134c3934257829e06940cf85b883df02ac12b81ef17a5095e0f780a70212012c05581a1099a095c13d81a3034a067c0718287169109ee18f8be084af07bc0538109009602ac0d08bd7091a095c28c8dfe84af12345a384cd029e0bf470c819d1c9505d6266872708f2192434286cf0dce05d2053c0ab014d09160308bd2814f0424053819703de2ef46d5856902b6052434d8afa83df018402541a180c22f72069ccf3068e3582055c04b0212029c05580d3034207bc266815d00c22e6408d833e83df05742c9837f00c21a6434986470d9e1b9c6da81751a8506860f7859301e701846b040d38156012c08480a70b6203cc0f78245062a034c266815d034606846ca42458212012c05580f303de01840ae8b8f091a133457b8dff0a3226520f7c061172503ce055815d0096029c0a7806101e63b2434a86990d26362432386cf0dce36d456281750a86351a079c04b00c203ca0d8c061166d03ce0a7813102122cdc4ec86830bc2191c25940ab809604240538197015603cc2b481491b56056c34d806115ed03ce0308b768157012c08480a7032e018406a81b103de15a41a380ab1a8605241228b388157042405381970ad2052402580ab165a046473e82d91a8d02ae08480a7032e36ac2b4814902b6012c12280f316661d8459d81ad01f619fc2a180aa81e739f421e8b3b167a06b40794245823206220f7c1ef19ce0bf467a85d50be507be0f7804a83ef2b5c58d41ef8ec233dc0d6873919f209cc58d41b180c233cc6d5815b0ad201840a4869b166d01e606a8061087a39f459b8d6300f235920c4c2fd09da03da0bac14f05fa118407d801d05460a7c1ff81ad035603141d88e1d070503ce07d81c113a101ee24886070e762ba2025c07b0212029c0cb804b178e2f241a38bc902362edc43980a9116e0f740008bc306ee2f041b88ebc81531ccc5a1404b80f604240538197009634941a385d8809703cc03d8109014e065c02580a9068e14cc3038175031213342c984a30a3e2e0a0c4c5330c0e05d40c481b082eb0f742f585d703f606c40ae84cd03ed02a6025853301e601ec08480a7032e02a466e821b0ad2124430385d709be380a054c53302ba181c0548a2702e906261228df481530f742f5842b1a26175c1e983150151012e079807b0212029c0cb818900960d1c0f7404b82ba133476084a305a20524067836b06e20dcc347846f05ee012a0f7c109014e065c03d80f30312046c0f78ce119be3354114c37d14ae2c620f7c3dd0363335c0f78cd4831334bc0c48cdd1b5615a40ad81490d362c920c4c52502eb18145c040f380f604240538197178a34741a38d1d19b2164c5be40af899a06ba03dc1750212029c0cb84830a2603cc152807b178e034466d821b1b5615a4739815b02da00cc15d81b1031210942a180ae81a30c5428984890906057426683df0d2a1b8c12b407b8a860a94289848300f6086c6d585691ce6056c0b68033057606c40c48425015e2f345e5839308462f02057c51309060c546d480ab01a21b8c06083d30b9a371203dc513090601ec5e684b510e608a448b87d3057636240574229800217ac1bb84e511122f0203dc51309060c5403d80ab0d2a1b8c114815d099a095e09c85e905cd08a66708cdf072608d466a407b862a00042f5845906ee13940a482f7052a338466a807b093d03ce08480a7032e144c24180f3178e2f0c75783dd12d6))) (q (q (ReplayFast.packedGroup 6 0x3322092c519091a27cc09242b18562010c18c8d7109920c4a18cc237056215640268319066e010c1a4834f87da2f9a1a4c043063e13246a4826d173d0c6607e843507e62ce2189c55900f50ace2958b3e8563091c11b823f198e32dc0268bb316d209b617e85d4848f2c4c11fc5bd046f08dc6258b5b18d20bf411f8c8905661e3a11fc237047e31a42468b5b1896149c1df423f847e08dc5ad8c4b190a012c1fe8c68847f08dc61f8b5b18961334634834f05620e8c0e98519069108de123823707f209b41898119047d0a060a482808627133465b8b6905fa053c00289810276331c0ce848d1c3109b604d8435165a14ac0ba8af6848f08dc64f82dd0086398409e8b1a846f08dc12385210936107418c834d06260f7a123c23704da091c24d84cd08f21d4417b871d1b6a1c84372834d06c22e7c10481f30ba2392a1b0c279173606b42ca80fa84db08dc26683471715091e1b08237048e350c1a68b98848f1334090871d0e6609b431c8db51b3a2e2c123829113320b24202860086c308dc24d843d0a5614841b0443d899a0d1c57b423781fa0b7411b44359626010c59f43f985ba01741fc441d824a129c3f743619676129c59f430b8c9600b211bc41706c2327c11b803f177908de6258b1b01aa2ddc17e85d519ea284c0e88869046e33dc2d581ad01d2092c15d81151cb226da11bca1313fe174c28980e1052e032c2fb84e509ce0c2c11b8411017d0d861b08cb6882f0a9402e83fe85670acc436436985fa0da21a6c2fd093613341a642e5899a31545bc82e5068d0fe615283f900410ffe270802087fb0ff4645852b09260efa1fec11b0926063a1fdc52b063d0fde1ec8e9a87e7046c1f6c4c900f50f9e0308d4887bf14ac2968d48877f0bf426684791b321b3c1868a17136d0ece17e81e4876301845fd438980c232da1b6c14f02750d862de8ce6868f1c9c399862b022a0d1a1adcc3f0b7a312a1a7cc69187e32245ad85270561012e02580431909033e3f784a7019d0d360c78751022a1a641a3c3fb08bd0c660ef8aef17350c4e13c8d4485cf14844378cc90086321a14ac0cf05290b964f58d470a4e3412106c20d08d10b7e29f82d685b71c0c039842485b313342658d22859b09cc62442cb899607220ccc4cb03310ace18682bb014109ce26684c918a504a6094827285630bf438e8d9d1b1a20bc14f41c98412072214cc2fd05bd07be18681ee852713342648ce284e709cc28e851b1a6d09ce69985231a69097e29282988467125428641a38c0e068a114c2330595011e2658046840310d415940cf8a5a033a0f7c4cb0b91068e24883f6833307d4393416785fa2592080c1af18c1034e08f82c90942059c27c40a19b3e0b9a025c043014232240258c5b09260f746438b0b0382047c1b086870d1a1c54162825e8143010c0f78c5a809b124c19980e502de140c01e814306b62afa025c04318b631a4639804d1896012c55e82b0809b010c62d84cd00862c2c08f81ef0bf23222025c21b0401010e06980a103460134021804b021233d4071c05d0331034e050804d008604246b080a10346013402184cd027a2ce2050c0e3009a010c08480a101a6176c0cb40a1821201340718b370212013407180a11a9a046c1638b930f6a19fc6ec40a18096013408480e30346010c5c980a101a60802050c11b1bb219fc6c487430452124c19981c10a4e0284080425780ba065a071c04b0236068c026804304ae0b340718ce704e633e420b81c10a4e1a3c305884684e7046c14982fd16ed038e12b8ced04e6070407181ad0bfd0b360d18043068e09ee02e84b884e733b47148cf884af046c11fc4cd00f5081e0a78207127108a66b283131c52353210ec00119ed068e0d1804d0452336c5bf804d0212346c26680431a4a046c0258dd9029e1ccc33f8e850d7a24e428c8d97062606ec0ad81fb1c660ef410e4229809a2dfc02681091a36010c69282e30da217f468241a383460134021804b1a4a344408d8e2901ca34a415d822919b613341c483dd1a4d00ee01d821e834701340848d1a809b018402581a3009906661308196809b013411f825703322de412b823f009a012c08482c100be065c13984cd0476365c6c4856f04461fc211dc6cb04761f4a139c04d047e095c5b881998236066466a84cd05b1066608d819905fa0a4c063839319c1095e11f804319ba341c0cc8b80847f0134021810919b23474681811b05822df4681814f12520f5c2d98d1e845305bc422833301ca0e6c737803c809b012c02681a3821203220bfc47704f503260b78dab014d013602580c9009a38a4680404d819201340218d0719aa342c08d84cd0a4a05e63998b7881930134021804b021203240bc817f092e0e8c55882db00be03640cb417f9a262dec08d84cd05fa3764234868303f61b9c51f8ae882f338a466b40c9809a010c0bc817f099a06645028b85140e2e0429280c8833313341a7417f8232010c6708cd719ba08a41ee8cde81931c740bf80c882f3013457a8043163213345948b250a4a05c608d8732809b010c02581091a1e211419980e50c3e0e6c737884a8087010c0268261009504f608c807b866e0b9203cc06119d901360218109027a0d3408c804d00c234fc67384cd1716053c39981a31b21013608c80430136012c00f810900f201840cc84cd047e) (ReplayFast.packedGroup 6 0x3fc09880650f9202ec2658209022601840928b3701aa00fc5c9814f04b6001423482f7022a117c0bac51300d1044e07f80650f9202ec10484cb02ce018459b8d61024224e4088c14f172503fe3e480610b7a083205dc061040d01960db817500ca315c5d487c901762c0c62c8c5518b62d5c17e82790906317c1be82a30d9a174c32280cf88ce0c6205dcc570f922c0c62a8c5d059231642668c5b09362d5c4db81130d9e033c23c406582ea02ec68881b7017605d468082e516f6044468784cd091e019407f41119a222dec7418d1506fa123c6ff8533049e1a0c0888acc849f1b3c12782a285cb05d405d81b705ca34446878d01092a01945bd84cd01fd01961bb837d00c90b960ba80bb1a2205d405d8d1302ea02ec0db8b7b029e340458f8981049f093c4f740bb84f202ec16e81b702ea0b9421e803e85cb044c05d8175036e117414a84cd05ca0d345c1837d10d2284c2d5857901d111be58e834d15e9117614a84cd068e0894172444d899a0d1c57a40bb82ea02ec11bc7c91a3502ee0ba84550f92347c69080bb1a3a383c28985d312d6340c1be8869142616ac23a824b01d217bc08a82bb1c4a139a05dcb210176340a112cb81170613545c24175846e10bc11b8061171e08dc03081b7044a01746a684951a7611342908174889b129c6aa4225846e158c11b8225085f01846394225844a1254226422580c208dc0db805d166608945c78c23029e384407d82f709d9090e28985dc846f06dc09882430f92018411b8bdc848706dc3e4806104f204c411b8b37086e00fc2d88d63035a017406a8b93029e011407d867f0d0618ec3238e890032358411489ff0ba60384509805306320a5c70082430f6106de0db842f19ae344402f88bd181910be0db85bd04f2310c66a8cdf08ba33742418a190906336c66f8a1310d216ac4ff80e1052e144c217445d99aa336c1be8b19098a044c670441780c22eaa1a8c061086d09d60308b8e836f06dc13a87c900c2083213ac079036f017403085bd117a308a01fcd3f024a341201ec03f0cae00f20b9cd2516460d4468840bb86fa1312032c0011a2900f601e80bb04ea34445598cdb1a36133462d8947022a05cc6948d05036e349c14a80650e4e1f4c37386850e3603dc0a48327103a349213ac03d0176251c0b980fd00ba105c06c8274838700042378377038507f60fa82fd03f903fe0fa80fe832b27dc4fd86c2817700f403081b715660a540ca8d0f0176335a0cac1b7052a065466a8cdf19c215fc58c419588ba02ee05384cd092a05cc52689471312036401c8041032a0c3438f80ba88bb340c6908d1f0afe2c820dbc495094e06da227c63b1b2e0b0c1b0c361055502fe14b86d5017d032e2f8844e817f032c05f444d8a6205a21fec5251a95083666d812519e5081e6b381251a5506de32b845d01fa06dc1fe803d082e11344a38115040e143c1068a2e840f33ec5cf82071a55117607e81b707fa00f4340841687fb06dc01e83fc88b30e4c23687210d2e364c4ac8afd04b62bca010c4950041113601e8e60888b35646b38b3f05860c1221ec34d16fd10de1a98c5a847334145bf82390da226da206ccdb16fe053c11c893f081a1c9a21acc6319c62e1c1a68d22883b0a4c16c8cd8836f05cc24a80d90839036e21b80da836b032c03a4099813206d40db4099870a01d42ab8099052d107602080390d8e043a20bc55100410ff624a805f00410fe6296852919c50fce090873287db35bc2918d70807b12541978173007a28521dfc0611a2d0c6e2968a3484732dfc0fa8cda818321bc695851d1a4d016e38587d306362ce201ec03d00b6043a05dc0c1047202ea196c3f508ba0cb45504353824a31ea100c3290d920804753418b86a6062a123c2c3048d04be24c812e82a305444ea43a380c231821b1c5290a4a325a1b0c38b06b7074c2d48596869f018462c434995be384418682f715ad0bee72b89ae808f056c02342e98a5a393a16fc52b0a5a322a148c51f0a523252033cc5700ce3162105c11f0b15019e61c8c5d18b631540338c5f15b631841e48b570da618e46ce874f05ee28545d486311605019e160837d0846082c1c9868f0e5a31842488b030522019c14c42b1802212ba14cc2c70531030e163811f01860aa214cc3630551091e1178478847f145c178416780c2049209ec121059225444cc800d095601bc34e8472824b0b7409e80d516b631a417e8125092e380c4368c8b1cc60c342958d8c824b04f411b8125009a2eaa092c13d05ba2c2c644816718d22d6c17e81c105be321406a85d3063205244b286431b121d0c0924167827a08dc098835a824b04f464481250c0504f60b380430562123411b823f009a091c08c834f02ce08dc158848d047e091c08c80d500860a641a482fb027a13241f483a30d9e0ba415d89b7173d0d2606a82dd038236440a483138a260e6427385d30b010bee16e85d3173a06240a483188533059c158848d047e091c0218d49099204f213bc2770019091e07e8435165a132414c8af6847f059c07e82b1024a0bec1734167848e0ac411b82dd009a08fc65b8bb3082e059c66684c9062632dc24682dd01aa2da42e98751008a1a0c18c814901ee16bc4f243198a261c241cc431385fa2da20b3c04d176615a418981490d06191c0b38b68862715a43b08149134e)) (q (ReplayFast.packedGroup 6 0x14b44b6405b858e3502015c00500ca043c03084cd062a0b74152802b01d6082429584cd039207cc725815b0292133423c86e7064e016c5c540eb9a9211145cf402b800a01440018065021e018418a809b0b6200ac0cf81a5050e16e40a481c3171500ae26683151b1a1c9c23c88a11b66194434b842108020e3c1f0802b07560d0438380eb032a1b0c4d78ab8821f01940018005025e01840878d670a5612540cc8b92821f03540308aef0fde043c09b84cb00c2091c0e48b8a826f12540cc8af6821f01846a48b3f05862e7c24a822f029e1a0c34c80f701f604540ce8137021d04be0ef800280cb0014001805100c203540328b1b025e33cc18a815f1cc2339c161830516ed057e18a853719ce0b0c1078452825f2ddc673804505860384013824f0c7e0034744800b022a33d4044824b142627fc089c5470a8a06d414b4111872629fc1388a2880cb078c0284003800a01440018065034207440308afb17c606b40f18bbd099a101c5f0848f04aa03ec49f8db503a610c45f240a1861a1092032c051000a018406a8111062a01940d6852102261334097870b099a04c418a849502be0b0c16780a1060a2e7417b8b9902ea08120afc4cd03fa2bda097c4cd165a101c6a1848f025e053c5c5412f927e03ec0e98db50862351a089c113035a0c540af868301f6052409782c304d60e3c3698d9d136e0a7c1bc8b9882bf1a5c4d7812f83c62c6a089c1e319cd01960028111062a018402880651a8a078c67b84cd060a2e6a088c06101aa000c02880051a7e358c0d681e319e6044c341811101f5044e6b18b37035a0b0c367829f05ee18f46798b9304ee3a246b382431ac100ae016802b02be08c207fc2f7061a25c2001c051000a000c034811300c22f8c5f381ad099603fc5a3411380d2384417b806117a62bec5f182c3035a095454b406980c2073c5de4003800a044c09781ad03ee018406a825d026206b44378295058605ec00184cb041203fc5cc848f14c6144c0d385350c7a08141ad806903060bba001cb9f1ae2053c11c8a1301c2144c4ff82f7052e000c272429595ee2cfc13bc4cb01fd09766a484cb01fe2e2a0fbc12f035a044c002806103ee035403081cf16ee2c6c02282c302f633d424784810a6a165c08a827683ef073c673412f822604bc03080d51aea132c5cd814f092a009c49f81d30a6904be03081cf19ed044e0288005022604bc0d68e1105ee2b7c18683ef00c207dc11c8ad7171508e60a7862683ef2cb436d8b3901c227fc50980be825f384417b8adf061a138c03081f719cd044e0288e1105ee00140898061167635140328b9b053e01140a789e28227138c42a40518226001411c812f17460a546058afd18222d340a7825d18263a0c2428e791832014460b84cb08b10a56002812f02262bf411c8c151816304420f857f0da2305c3428597022a2b345a6412f822629e409782390262044c02f8b2316fe053c24a8d0504ba34947418d2b09961032146c4cb03be2caa13ccd1f1a36107c681425d9d1220544a8412f822629e408982390262001402f8b231a4e34141618b7f029e0384097851314c6120c50989ff052e09742cb8205022a01a417b89f484bb120c2898b7f0a6a17c412e84e50c9212ca097c00502262c8c1618d25025e096c694426d854a0a54136839314fe28a418682bb06ce2432136cd0b083e34ca11cc1130472073c6004141858e050212ec51309060b0c36e86d1135e0a7c18682f700d21c0a12dc1211d122134524424f85861b74368861d135d08e60e781130ab5087602f8b228227044c02e80611749083e1bb821c841b03540134113800a073c02e80611836044c6038aff041a09ec2478e8316a201440cc8c32841b301c61781ad04f6284c5a88045029e03ec54b885b0cfe0bdc1bb863b073227fc0058a831c020a32103c4cb04b5077e24a84a683a314b430a411395fe0b0c60d406596760b0c6a2402180ba0082002c00500ca10bc62b4065800a01940898c631752316c3e48c59160613241ec85bd18862d5c62a82fd08c21e5437086411b3a25944cc814904ba0c4c62e4113800a1f241a8406d857600ca002c00500da019468889ef03c6044a0dbc3b316f5044e68c8cd706362dec24a819881ff096c0a78dc280db0014032806d017601845c780cf899614ac0e440bb80c23562036c00500c2073c676400580ca02ec0678005178e2f3c294849b03322d0a002c7c900da033c05d806501fe001421e8d1a800b04c421a81d1142600141a681df13fe03845318513052e14d42fb820f09c90016098849b05b2044c0e88b7d029e24fc22b84830a262b940ad806902720bdc002411388de2c8207fc0bb0f92033c032803f1a1a0b642948d03068e2de2036c0cf01fe132c09880bb093606dc3e4806d1a4a346c11c82c9164501b626585290226081c5c08b7d02420b241ec8dbd047618a4198837b0c761c6c17c831700d9081e24d8198836f1f2468284cb0a52044c68383f316f1044e2268b2081ff033c05d8065170e34c43e4814f09360b6449f8b2b0242074c3f78732819f02ec06785bd176d033e05d806501fe044c24e87c9036e2c6420e8cd919b60f6466a8b7105fa1e5474d8e0d0dc2174c32080ce836f044c24d80650689044e05d87c90b7a2dc466e8b1919b209b466a40ff817601942de8ce28177) (ReplayFast.packedGroup 6 0x65c10d8c610a4a0e4c24f86d900022a5437a837707a60dd2073cadb00d90386030810081a3044400180d1054a01840338c5918aa2d5c6308b03058601142c786d30c72003408a80ff01cd034603682a500060184288806680db000c0708113187e042463d83150096048c64480d11896316c0e0806c824730fc0848c7b0a86012a089c0031136048c4ab811300c20e4c11a8c5e8247044c070806118c2150c18a8c5f18aa31741be86de82270384088c109069d01b612b85691b5639cc0ad816d00da248a087c4cd1885038608780e10006044461f8c8b087e312a087c10f01c2000c0888b5b18d2321c61f82a516160b0c316872d00ba03545f78e5d1ce617ec08981230a26139c272814905ee0a7c4f0896482472c2c61f8c8505aa04ac08f84ad0a762312089cb5b008a0b0c15084530d960c3431d82f505e218c400683eb0a2e321408a82db0b42092a088c06101c1043e070889905be0c540308c691cc60a246c640e1800603842af810f18b60a4461c8a53149e318c621815d09961c9c6dc8d95134637540ff820302fa26ec0ed86ba821f0a940018c5b021e0b7403384830a26315462f8b5706fa017c5f48e731cba17ec27284e705ee052415186cd0c8a2594581410f98b2040462d410b862a36ca080c40f18c5038600182a501c20b74033853514c503fe19585130906092c26183cb1226145c72f833a81cf0bd416d84390849038662d80e701c203fc633857f161103fe1c98451046a31ba073cc81081e325a070cc7f190e114464a40d7858e042a065c70315ca0cac4ee8610817f26dc5b0405193c60a8a010c52907f9001636e87490221000e010800318b6032c63180bf18b20f640028ba9062a014462188510dc6373c2288c61040a056c58189730059032e010800300a2310c05f8c5918aa2ea400284cd062a316c1088c5d0a86133408040bf8006008462a80511752001405f8c4318c6132c62d852916060b0c0f38b5718ba01140658c610b2e144408a8c5f001a25d431b40cb96060b0c621857118c502fe010800318aa316c0028b03069213ca028c0030042316c00181e309e500860108003082d008600180210196014405f800500c231ec18a800318f602bc06b800480a30144065c0bf0006008416f800500ba01845f781e31616322c62584cb048d02fe00184468043001400180cb017e018463d831518d2008445e8c4b099a035e5ad82fd1b060b0c58540218006032c01080bf80c201745f780e114260fbc4ff80be8197032c28c820c8197000c40f80050006032c13d88bd01ae018463d8c4b062a133438540d798d2319c62284cd035e22841c583cd18d9032e002800304f62b7c708830d05ee018422386db190902be13982cd0996320a056c245178101a636886dd05821d1c155405183c60082024c61f1a35009e2958d66801714b41594003804e002c0018051000a2f1c51d8bc100922f3c26483d91b622d0a024c2dd15f222f44398917179a08ec6cb863b06c1009e001800b178a01440028af9178e28ec5e0802712922f3c12384cb039e2eda013c0ff1781002e002800b062a009c0288003009201a4097849505f6030455687ee80d3125418a8b23021e2cac26483d91b5a0bac58c86e903ea2bd2024c027000a002c18a800300a222f402482c3135e114c3698d9706ee367400089b700b2133411d8b7e80b3336c1be8cde809322f424a831516462c6403484cd066a01246e581490385009e002800b062a000c0288d05004e3434264845107b2342c17586e90c5636b41028cd502b60dfc5bc4027800a22f466a84cd062a06bc68586070a66032c24a83350a3e03840e98205046634242c3859f04d1002e002800300a2058406b805900162b6c68d82c301ce34841c981650f660ddc00081e30839002e24a8051000a0d2455687ef000a01440018349092a2ab424380270246093c123863f02d6065428980af015a009c161810d008a00340058115011203840898e4482d7093c31f8e890219048e24a84bb024501660b084951a0a077c5568d0d026e342c1c9805919aa132c0b2c2a5122e11e439181651219016649284bb0292016468340d7800a0144001816102ea035c68d8d1f04f215fc365844f1a41035e0028051000605e41a480c1049e091c31f868501ae04341618045097a0032086cb8709962dc206bc49501ae39cc492816b039605244a6810c82f30d24060853514c6009c12782470c7e05e40ca8e89044a2dfa0cacd31099633720bcc16b028e0d2c10a847c81ff2b7c07f8e1082eb340c0ba8d051a12147c23c87230d2e1b3c162826d0b2e36b408a817919a905d60ba8d0d0996073c66a41759a0a22f47088cd505ee2de4022814f0036190c32284551b2e1d0c366826c82c32c745908b2302c22b6c0ef87ef16522cac0e78b19051a079c2368723164a059634b82c5022105865918495009205940f38b2514c6058429a81d31b5a2c646eb8af482cb058459584cb039e2c620b0cb2706fa012456f8e11061a0bdc36d82a3164a1b2c22a8d970e860444594415f9a3614a469141379a1a14a468240c185da0302097c1e30525043e5918b2b08a22ca2075cb230a522caa073ce2d1a3502be0b2826701cd01a658c80af165101960a78b7c8057144c0b0400380d200ac001806103be2d1c03282cb17cd01a6015806880cb)))) (q (q (ReplayFast.packedGroup 6 0x19a069c0430236034c56080df1aee034467c40df85822924117872c81a735940d781c11a3503460688070819b124c2488c731aae046c0c080cd0af9028e0258129014631cc6ab8d59098e1a146db80cd835a3442051c2c10096033436782a10096028c066c2dd0e5a11e42648e63167e05046bb40a385821a5c3678a8d136e1c743e98db50e2a2bdc12c8769191100b62498491091200b46428d6f1aa6010c28d8d711672046416180a31ac213243da87d2814712242498d5316720b0c2448c85167204640218b99006e2f84022865f001a33d431e83e8805b124c244802d014502a626480cc805b122424880a91682323c0218d7b005a35a428f8072815312242bf83e2814701846894073808635ec316824707d2132c67e4071899600ba032c55d00ba0ec2028c7f705e5013e296852b199900ee15d80e8805f007c3e4802f009e0194393868500a2010c00f8071023227643998db902662df401d8b8680e32cac590836f03c9019600f87c900a200bc027801f008603ac08c80270fde125c294818f170d014600f8237005e013c028871d0e2a1c9c6ea868508f21b9c31e8b23023227643998db90292034c0ad83271a490146017804301821f0c0de404f963a00bc5bc8043014e06fa01dc49300a100be00f802918b6017c01d8be8803f007c5bd804f005e1c9c31580650086007c0a781391346056c06f8bc280cb074c032801f1a1e00bc02181b71a31019600f8d10809f007c62b804306363442017cc57003f074c03980a3003e013c0548af9005e268a027c01f0e3a36d401789d9034e01c2017c14f048e2bd200fc01f009e268c0178064809f2f140278b4281531f4c6c484790c7a1a5c08c85e7015101c610e8afc803f007c0388117029e29c208bc71d1b6a03dc08b811b042e304a038c0430296053c5c38b7d16fe097c5c28071092207ec028414b808605f472541178e42364c0218e4b0a7a1e9c0278d228147028c039804315b61fba085c227070503162948d308147074c03980c501461c746da84790d9e045c085814f1346276457c4117808600da085cb8316fe107c57a40c583a601cc05187211b26010c0628d2316fa053c1b689a30a7a07ec5e280710b050316021802f009e2e1c5c1802d16fd00be3e98d890e42364c23c86e70c9e1a5c0ae89a3062a042c1c78a2b1bc226ec75f837f029a052c0178401084e0afc15e824903b6281c50286c4814701cc02180c080e7028c01480fd0fa6362406282dd021201cc03340c598b2028c0e98b5706d2316a051c51901fa028c06282dd03a2019a062c1d316ae028c62c82fd18b6149414d8c6105760b0462e859b01d1028e4748c5a809f1c746da87211b2611e43738647029e1ccc14782fd0036007474d836d13b203ec08b830f009e028c201822d0a8203120efc3631c69074e096802917822c7432f8b78804300846a385231a9104b662a8d010086029c2778b1d02321f4c2e18db91b2e06ec09641d1890a29a20e5c52d15a907260b1832283870b241b483731b6106f656d8d28833f365c0cf822312b1036606c8038836b13245e741af9aca358c6b08ec7166d00de0d38a43142a037c2088037065902e610982410171069e197819c80e7298c1978a431cf610940ad843900e615cc2d3810281cb056c06f403b81b20394199803a834b123443483c1064a0ad20cec19d05e106660cc82f4833f365c6c48471135d0676183821e83330fac16d418b970e13245be404189962caa01cc041031600e2080c10119ad05f60fd807082f30184683417580c2342206dc0611a1903361ec8eba80e301c405c80cd01b60fc20b5c043021231620afcc81099a3142097c2c7025d01262c1805d0091009e0af852d004d05960308d1c82c30184595415180c2346209bc70308862b92097c0450caa0e3a096c15b0779048e0308d30823b0184730411380c233d2080c7c919b1039e0308cfa805b132401640d189960fea053c3df026d029629682e6811f0fe4724406d987e018e01e8002805300a43e2405187b2132c29487270e460cc431581bd03dd00b629482a6805300a40168c7b00c60292016c063005231cc16e84368053039c03189530f920d3c0148051005a1d84030844709e62c0c62e8569059205240478b56805b00b4028806d09920342036c7c900c2111c5818b5700da0bf437186e10c761904318896518ba05242428312805301441ee8029005b1f241a740298f92029c3e480af0926026c0308c631606310c5298a4f16ae01b41ec815d008a1ba40168617005101b66318c5507ee2d5a028c06d02120d3c036810100c2111c2798b0318be2d5c2b4804506fa0bf40a4805082030404266858c820323a4030844706d22d5a036c06312a601b406884c905220cc418681e507b211e437b849305720e2c1ba839f05fa111a068c06118c500b61858850805301140ae863f0ca23754315800d005a00a44dd898f02fa04741298151075901b60308c590f92018462b8063800601b40688c3f00c6042463d87610095018e61f8c5b05be31a40808c7b1cc6044c144806282270c543858c850a260aec09684c3191204542e3410198d2322c06a8e79191210cc0e08c4b161618b434782d7020e32140ad80ca81a30344073c00311350386030806681a301b406880e101ce01840808c61021e06ba080c2dd00be) (q (ReplayFast.packedGroup 6 0x10c06d40a398ca010c69e4073805a035c633407180d200b40638071067e131c03082e318a901c60168493018e01a4232802900c2340417186dd019228a2034c02d091205e46a1402d818e1244244801f00d2010c0168d7107da35bc0388cf500e635842648d250382170c59c4071899601c439381c1041218ac35480f50e5501ce244801f005a124c6a980c700d217d459c402d818e01a402184910fde01a4063811b00861244249801f005a11fc23d80730152028c730859d02e20b0467640a380e6010c05180d305c602fa069cd590992353205fc72f0da2046c16085fd054212b46b283770aca19fc09140a9817e1244249802d018e007c03480730086034c05480d1029e164c35e80e517cd02a667c8a910d5a046c29b80a90d1e29b466d40a985821a5c367856f143a0aa43a782a1085202a2069c04301a6356205fc493005a031c00f806900e62b0454d84650c7a2f5c3188b3280e72e3c08d804308fe11ec160859d173e03442648b7715822e4a034c491003e031c6448489190a00a42498c7316160964365818505ee285463d804b03be398c3e9401f803e12441d1801f018e1244244804300d201cc6bd8cfd00c201c2039c06119c2010c0688d3680d3031c02180bf003e1244244807301be0b8c03440df9af635a429484c906d22e82039c0c7008602fc00f849109122b046bd852900e62d0205fc01f092612441df401f818e124c05f801f01be010c014816f022d037e05f80df00c2124c07085251a3213241b48b7a81c3124c68740df8926031c05f801f08ca00a4249848900c2344c08d8a9b0c7a2f0c58f835f16f5007e2ef80df0086007c265815081bf311c06f801f80c2007a06fc4cd099631c40848c78817f031c0168493091212541c980df01c20b041e487b30da60ddc6da8715024602fc0308067000209ca091cdb7023606a4256859106b902fe07083c90da63674160849309121254014816f022e0184033825f017d045e6d584f281c3031c24480e10086253a070c489018e037c07081170052324423284c918f9045e24480c701be038408b80610bea2c9208bc12309920592070c0e10086042462684cd18f90386030819481bf12241c98525122e0b0c56583e281af31a42498489092a0b7407040d381a21972066c5250a5a32c2063c0cd005a124c2488489092a01840638ca7194a32b46588ca905820e4c3d9825f06ee000465940c7819a01842498491091212540698ca5194e32b4658806505820e4c48b80c709960bdc7088cb281a70334030849519320334030802d09261244244849508fe11ec2328ca5194e32b465882c107262c343d98377096200a2066c4930912125465b8cbd198e033464f80d3198611945d98b6900da2c4c567863f1d11034e2448495198e124c65e8b6905fa1b6c1868315176605bc4158064819b1254244802d092632f42488ccb196e03345b48cc3099a32dc66382c1136e36742188caa819b12542498cbd0912331c1608491199614dc5b480cd199a00041bb8453061a2b7c03240cd858229dc539852309962b2c3858da71b7a0e441ca80a986720bfc3d1402d892a00b40548cb7199203346618495162612542448cc7092632f42488ccb05822da44db86cb0e36050403640cd892a00b40548cb7092a2da46648b13092632f42448cc70582124466580cd006e2ecc12d806c819b0d2403240a9892a00b405489a90922122424a80d301ae125424480cd01a6045c06f84910912125466786890d961b4431d8685162a12442448495199e3a244a883d51769045e24a849101a6310424a848901bf16143a240d796d616145b640d3892a2892066c495144a122424a87450a3e0df42488495058216146518dbd0996133402f8cd3198a114c0e38576815300b42498495134900b62498491091200b40548985005a12442448493015205d401684910912124c05480cd091205e2066c4890922124c01680a9019a31b41058b04819b00b42488489092602a406684910086352c0688ceb02362cc416383e905c61a5c31e872f0556003c00684ab02f60e340f08126819b046c2448491092600b405480610b1203262498186815334ec6348d431a8e35140218d4901a2339c05482c7165902a66348d4302362924171872e805b12242498491005a02a46aa8d731ada321c160804302360eec6ba80d119ee2b046b184c90e3a1f4c38a8302815300b424484930152356c06482c9166903260168493091202a46ad8c750086357c0688cf1019235445c884930912356c63a8b3508ca0fa45ec863d1d11032663a80431abe13241ec8db1172102a624984910912125405480cd0582034c0148c93192a245c08480c9189d034e06682c10086046c6be86611a69033664680431af102a605480611a5902a623d80a904be033408d80e0819b0f2436987151b3a36d4160866100ce03dc14f84ab02920bdc28484e8815314a464980d119fe2b046b584c901470b8c393402d892200b4051851f06fa02a408d80cd05821cdc39286890b120f5c0d686cb02923624168815b026a050c67040cd80c2124c2488d1706fa29ac2498b1e81530df42498491015231dc5358b06815300a41be851f0926124424484950582108c1c98b5f1b7a038416e80a900be057c64b826117e1028e244802d0926124424a80a3019a034c6448b0b01ae) (ReplayFast.packedGroup 6 0x39cc0e7856902860044145816f005200c400a84830a26122406383110732169426084bf08360bdc08a81eb05760d5410c803f01ca0fa431e86cf001a0a7c037403f87320bdc002814302b615a43e48199061a00fc04c8ca4807f001414f8ad70d9e0fa46534015828605bc014815b039e0014095891100d602d401f87c905aa243444a801507d22eb40228b62802b0014367862d053e00545bd403f826200140728ddf07d2040c31e86cf0d0e36d438a89d9045604f401f40b5800a02d407283e90c7a0034164803e816b00143e4805305aa24343c9406b994a01ac05a87c91a0102d668684c91a0501ae0a1815b000a01ac04cc06f1c5502360da8bc480df050c0b78005178201145bc406b854a2434002403f9a62132468e4031828600440b7828b039e001401f87c900a600c404c812b05aa03cc0358b65175e32e465a8045058e1e4a035c1cf028600440b7803f0f9200c4145809901e6001416a812b00a601ac5d88b67016a32fa035c1cf02860514008816f007e1f24018828b03ae024c04c80f3000a0b54095805300e200a4098862d05861a0c3c987cf112a03e411581a900d6230c239873d0e7e39c4350808d00de0e9c28b88b881e70014014812100c2331a05ac04505921e4a018c14302b600142b48145002205bc01483e90d9e1a5c6ef81a9007e39747398093013200c42fd806b01aa139a035c16f0a2a13dc17a8575016a01d44bf806a806301c472e8145028615a47398031002603cc28a84f708ea0bd41c2841881e7121c3e482d509ce13a427f84410a920bdc28b830d07a20e2c15680611aa6061469d40998022024c2b48145042a01c472e828b1ce6120c2898489018e0e642d2851105b6130425f8517013216640f58448807f00440eb85690286043c264816f0052056c7398131000a046c1f4863d0d9e00fc06a80f30a26122406383990b4a0c641aa84be807f0014014811902061a1c38a8db51bbe06ac09e8bd117120114030865b007e34e2087c14302de00a40e7810f022e046e03081cf0ad2039a08bc0050ad204c405183e90232133c5ef863d0cb22e5c0228009076e0032087c0050ad21f2404583e900c2041e0028d490c5a3562008c1431ce6004207dc90901c7038c00240f59952133464c40ef80c20372073cccd0992330a071c34901c1037e66684cb193d03767368c9e81a720ac504897c81a3068c312408b80c23332020c145028e055c0084005800a034c068808b008204c426480a31655035e02f8d2a81a3035c002808b01c62c42002c00501ae034406b80051625032e17884db0a0500ee0b684830562055c0e4814480730c741784005800a00e43e48029008200ec5998ac1165900ee00287c91666001459c80050082022c06e85370a22182459180cb00ba07040ad8aff020e39cc3478b2d002208bc2d2803a81bb010401c80050a26120c014808b16762cb406e8b23035a017457f80711ce6397406385fb0292139407d82f70a2e1a0c0c185a1012a1b3c31740dd94c6022c29a4005800a0f8c3e484f1007200a40208ac101b9001600280dd80c22c72002c7c909e20104045847701be032c0ad80611652017c0028afd1baa037206fc0390052144c0208483011614442f2806106fa017c57e80711ce6397406385fb0292139417b8517054616843688e150495037608180df033100e6020816f01b201040b7894b157a022c11080dd0071039665984c91951038e2648b16811701040e7808b0212010404584e300c9035e0e780408117010409880d70115038665380db80c232f2045c041039e2c3402080e30006022a06bc0431612028c581404181ae010402180db021e036c06b816b0081036e06b8041017e1334021810911310246160811b159e08bc3428dd50e5a36dc07b82d1020a12a425581d9068608ac0bb8251067a0242020c0db00822c6a06fc11501fd0106030804081b7132c0b08b3e81af018c27e404180822c62069c381166d00ae303802a805b00b466140d180c22c32064ce9d17e502ee05d80bf80861ea205dc04300520b7407140a38146010c01482dd01c6018405180431895028e05182dd0239028e05f80bb00c2028c2648b9e8147132403082fd01462f9c18a8ad7167d031e18888590731028e17e84c900c2322c170816f157a05242db805d00c235c40518c33026e2b942af82150c2102ee0b384c9017502fe26483e68153133401740a380460b74021806101aa04946bb8d591ae2028c0a48b9f05fa29f459f40a38a26050c0a2831909d207241aa85a301d1008e08d833702ce0c7c02184c901460f9c264811b05ba010c0308be70046034a051c11b093a0b7402180a302923a1435e80f70376056c33f8d9700c209ec1de80d28147132426682e101cd01ce6ae84c91a9d01c61958e9080d30184659402d80c232a2010cb13116a04ba009c491018e00b4034807118d2351c0218d49004201cc69f84c9148e004a039c02d00e2031c034849118d2010c6a480d119ce11945e98d47092634ec5c58d0503822cb4163804501dd01c601680c7019202a424980c7005a0324051849100d201c405f8525005201cc62284cd0fa6129409640c9818e00b403884930b62032401480d7015e018409640c9818e00b4034807101a2135a05fcc6d19d6010c0688d4a80e300b4248850b005a031c03889570153))) (q (q (ReplayFast.packedGroup 6 0x9ec00a40198012119400388a30022006419582f510c637e40404019801200440e78465000e228c00c87c90a2e00e419d826510c2104c20a83a5003601d456d81cd1c010066231845b07ea0994528839d03aa0a0c0f48a80800f11940048007028e010404985ac800f00840aa8149000a119401487c90012073c09f8033061a00f4179800700fe01f407f801915b6019413d84ef023205cc4868929123500f6195800909b6145c04a801300fe28342804033827e0bc417a84db074100862328009028605140b185ad0126025402b801b06120bbc18e84fb010d006e0a184eb05e1006600987c9010e01fc1e183a5013e136c126401182120036004806300c90026004800d00c61f2408480fa801b0044004802100b200f403580190036016c002814901ee19fc6c4810302b6051c10a863b1ce61f240068bc316f618c402280791a2500363e4814901ee19fc6c4810302b6051c10a863b1ce600cc006856280671f2413a400d8f920014318804500c2003415d80331aa5016e00d80090f92014e68080611a75006e00280110292008403580f70d060024316801b007a006433f8d890206056c0a382150c76365c739805316f2030c02280791a0d014e004803d002205240108019000a01ac07b86830c5a19fc6c4810302b6051c10a871b1b2e39cc002801301960a6418682a9057600cc225401b80b202b200cc01102920014010806b01ee1a0c323867f0c7600f4098800905ba018c3e4801b00b62dbc2678cc1008a259400c86eb0c5a00341a0840b0601006e004801102920014031802100b201ac07b86830f92191c070862d00a60bdc037801b16c9014e0088149004201ac07b800900c600f433f87c901c2397403880391ce6014c0a382150562025c6cb82f105e60c3405b82ad07160202029c06300b200240088149004201ac07b86830f9201bc01e816d002204fc739800900e20524002802100d603dc33f863b00b20554029806300e604ac03cc1f1006501ce3c885c50b7617043cd879d0f3e137c03b815280df0014037862d176201145b3406f975e01145b240398a2e00e2035c00500420024031812102320454038806b0e8a331a01ec021001200140318071007a0454090811900d632842658cd080d7120c28984c31c8a03fc1e5823e807b00243e480050042018c008814901ee19fc3418d89007a132c02d8ebf198218b465d405b80220524002802101ee1a0c00487c900b22f6c3168bd4807b00440a48005004203dc34180090f92016401e8bbb0c5a2ee201ec0110292001401080f70d0600243e48063007a32743168c9a807b002400881490042001407b867f1b12040c34186470c76365c3e48063007a0bdc4b28b750bce2dca01ec00900220524010803d037603dc33f8d890206056c34186cf00e20bc4179832107ca004c18e805b012a01ac03a823d010a01fc0ac839d03261582035ca83016609f40c980830a020e74308405b8f920f140028d89020618ec6cb8377078e03a402d85e719dd016e0028ce9017a339202cc1a7001100f62978004804300240d38028801300840148011001202bc05c8aa7004200a401e8010804300240108043083a00840048043023900f6069819112f900260028021002205240988e7302aa00f4021811913b20fa46c8867f0d2e18f40dd8d890206056c0a380d3042a0a5c004818b014607045a28b95012625e45c485e71719002600881550042001401e81190292276433f8d890206056c06981310012010c0028045011a028c0d04009802205540028021007a04640a489d90cfe3624081815b01a6014c0a382151b2206ec1f4863d008639cc0988063013600240068089057600cc0958059092625e403f80070a9e02c43cd85010f3e1e1c26c85bf04521e7202cc005121a028c02c805b1a71016600282c9058601ca01ec035005100860318021005230f42668035186d0086031805900420184073403582de0362010c063005a0164031803d0022059c01a8e951b5605bc0308b69197a2ecc0108cc6806b3a540a48e731b5605bc0b6876100660aec01a8061197a33241c781ad0af5016603180f5195203947398dab04362d8c55e816d175a001402280630022052402c89110312329202cc1490066329415d89e4807b04c401880611cd90046008805900c601ac06e8061007901ae03584cd00b200f40378043113101be02c803d00220472035c03d00b2004408e8011007a02fc02c806301dd0166008803d00b2069c01480631d2a1f24356806b05ee01e4037809109b901be3e4807909ba001408c862d05862b5c347829f061a040c365815b1b2e18ec38185e7177d01ae008803d00b21f2403c801100b2069c014803d00c63a541cc86ad09ba02440894059807a1f2403180590212038c1c44059834e00a401e80630f92132c04584cb000a04640308be7020e10b201ec03d034e00a4008806b00c601bc02c80c7016a0432063c00502322edc6708b7105ba1f2404c8005008a33541618cdb0caa28a202cc2dd00d61f2404c806f000a00a408c8491155a043405a8bb7008a335402c82c3130621aa05ac0050996197c5e740998202132c68c406f9932132c659406b800a04240318ca5069200fe3e48ca6807b0044018c41d006200fc021803d01e900fe62184cd18b100c620e80030052010c07a4011800a) (ReplayFast.packedGroup 6 0x135c03082dd163201e40804025800a00fc7498025009a2d8a012c03f00ca00040158529029e0d5c032800100560094016803f07663292012c7c900490136030803f800a013464f4025809a018400f804d000a013c028851f0a5203343d5802b0a2232b4160802500b2365c15582a907160c340684025807e0134028802d0a5200ac012806480a3013c00f803f005a01e4586404d99562da402e805117f500fe01f8cab05ba2da402e8051032d00fe4d589a9007b0bf40bf806e803f018c070801f009a00f40018061007a000c021803f019e3562026cc47008a31ca01fc9e9171d00f607e801f007e33b200fc05300d601b45bd806b000a007c0848c57063600f200fc06b18ae01ac002804300ea007c3728d0f009a346203ac00500860c6a036cd1100d701846398021166501361ec804c80d30184036403f80c200fa033c2bf0812042a02dc1b3070618cc35740518002033c015404f80063292020c003187100fe0438cd6807b003458f4035807a0012006c00d000900860448004801b00840558008800b018c0068061000a00fc01680350dde0c545868ca5058601045b14035806a0192006ccab001a001401f802d01aa2da45898cb705860bf414f8d9d1cf20144665400d809e2da465b87ab011a013c655806d000a00fc016804900960c54006404f80ca0184652803f005a26ac3d5807f07b200040154005807e013c1ff805f0009013e07080010056021401f802d000a0f6407089090022059c373804d16c50016070803f000a00b201fc03f039e32ac01f81cf0a9600fc0e7804f0f9232f2027c4e3007e073c655804f007e073c5898079196d012e0d68016807f073c4d4806100ca138c586802b0a5201e401f400b801603aa022c061000500ae0348ccc801b052417086ee800f11940144005824a32aa000c00d00c2018c0068007000a120c65280011c2239f417b80cd00fa1d846574001800e32945b1800d005a0bf40408007001a00b4000838716c6329417e804b000a120c289802b1cea32c442084d1008a212c5d6404b800e02440318b63000e02440318ca5000a03843b087ab001a019c03e82fd034a00b2006c007000a120c031804b00b6003456f8cb71cfa395418680191625016e03180071955012e00380911955001e0218109009610dc00380fd000a31cc62d8c69161601ac01580a500b501ae02581090086316c0038b0b18d210dc63982e900b7067c004404b808604241a780070086012c05d82611885012e03080a8800b018c035800500c2018c025806b000a010c02d8d8518aa317462c8b0300e701ec5ab406b80960a940318091195632946568067161a01d41bb837d000232ba02dc04b054a018c003809100b6019e655808d019a03c4657405b800e018c02582a5012232b465286ef0052002431d8b631d122c32025c0630096038402189530009012e025806300ce3294656806b005a2d8c1608cab05fa016c01c83d3019a0234303842b195d01ae1378ca480cf0184031804b001a384417b8adf061a32dc36d8cc68097018c021800704c2019c03080058212012c002406780ce02a4621400d801a01845b4400d805a0184048806d196e01ac05282fd001a0b0c589406b80020ddc2f582fd054601ac3668d9d07a6364c0288a9503f6086c039887d1945024604880930a66125c0b440938122018c04984a70f56395404a8adf1c221a7c19282f7034a0e6c01482b7006206b415d868501f200341e740958122018c0b3802c8127124c048c06301b5023628f8d808117000c66c408982320152043c003194d021628c87ef0182125c1ed408395aa072c0624081805e1eaa03fc37d00d501f61be8032805f0df428f80328007000c017407b8006070a03cc003048d01d6001881680e7000c1b6406f80060da2035c0031d75016e0018db080b3000c11d4057800636f202ac00300f501460018430809b000c74d404980060a3a022c0030d1501060018304807b000c18f403b8006360a01cc0031b4d00ce001891e8063000c393402180061c7200fc0030e41006e001813a8033000c17d40178006238a00ac003136900460018478801b000c71b400980061f4a003c04300510016661804318f5000e0018009000a065c02e8030800b000c0048049001a04c4051800700520134170816f029200a40028c5718aa2d5c16182fd13ca229c56b4007801a010c00381310146132406b4007800600240cb40038006004400480070996154c6a44007800e000c00484f48007000c50a8029000628540038009000a004403187c9002a132c00b8bff174e197c5aa40178996001400c862d0d1e017c06f83b917cd00560018a1505e20c8417980110012014420a8055000e104c03187c908c60b4c18680c9002a005c00cc05f0035005e178830d000a18b4235868300be37f474089d8802b00140dc8b4b0c5a0b0c56b8683055e005a001c011006e006400a87c9000e004416e80090006301402e8098800700a4001800509962f6c5cf8c29013a330200dcced0996356200cc011000e002418482f7000a0b0c56b829f061a1b2c17a8d9705560e2c0098018802b007c003800906120bdc0028011002a2b5c18682f510c600661fa84390876141c27f818d010e018c13140158f92017c0dc84cb1851001e00388a30022002400c81ed05620a140ab894b0076)) (q (ReplayFast.packedGroup 5 0x3603080028013001c02180008007001c0018004800f018c0128001800a018c0208069000a00a4001800718d200241a9801f00ba2fbc0008695033e2c2a000c005000e000c634800906a631ec00f8b5b05fa01745f7800105be00e464285131916082406a801b050200140008703008e322a004c109006e00a2003c045000b00ac00380051a0a00340108b2c800b01840158007000a003402180a70011003600384468013003458e40078056001c0048061000a00240078015003200443678125003e00d400b8055022a2bdc4db80130576130c5f04017801e0b840a48017009606ac0a48125003e017457b80110d9e191c17e89b7003a019c0194019800a010c29687ef018214ac0118d710b36169c02a4015800a00240078043001606c4002800f00221f2400f8035045e0aec0308b390bc60152007c061161500265818b2300122c845918005001e007c5608b2500be2c8c0028043002a2c9c01782f705e6144c2418358802b2c8c002800f003e010c0e8851900221a5c242851115fa2ca40388a7f00ee0282009c315000a010c02482fd0db6146406081d10105003e3e48b211646002601e8af4800f00ac004800f000a010c003801f010a0032007c00f00c2004c007806f16ad004e003801f001e146429688e90ad601cc62e40098056001c00f80050012010c00687c9004d0026015800f000a04440158007003e00a4004802b069e003e007800d000e007c007800500860212007c007003e10dc003801f000a00a40848009807e0802003c005054a0b0c00a8009000e00a463d816f00260b84007830d0a060a2407e870309b6321416a812b023e22e2007c009002a001c63d82c316b60bf401d4009805a00541618005023200244d7801915ae1b4c36e84050c7236d46ea800f01da03dc08283b503ba14e4115819b00b50026002802d002a0144161804f053e1014004867f01da14e408c81f9001e18f431c868f0da609fc08282ab04a207642b3819b075210a402640518586001408c87b4809f046416186cb0da21b3c6cb863b1b121a1400882ab001e041407680f70a720ea421481dd0ace066c11583970d7206ca016c0150586001401687fb0e1a046402b886b08a61b2c214863b1b12003c13f8105075e07741288567033601361cb81c50d6a1c12016c01516b60014014801302de00540038c7b05860bf414e803b0d960c3438d85030e06142427c8c84802b0b0c00a8057002a0b0c1b887b2802b0dac1618365002900ae016802b0b1900b6625802b805600b201fc329033900b6031802519b6015408c8b1a8057018c0128043011e00ac0308cd519c62dc41d9808a8057) (ReplayFast.packedGroup 0 0x8007000602240048003000a0004006800b167e00c4315820715ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26604 : (runProg 6 (evenMask 217) (s26604,get4 s26604 0) p26604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h74 h75 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s26604 := ⟨⟨⟨⟨⟨⟨Z158,Z5078,Z158,Z158⟩,⟨Z1480,(R Z6020 u68 68),Z1480,Z1480⟩,⟨(R u48 Z2350 48),(R Z7423 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3234⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5301,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),Z6448,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7544 u82 82),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3491⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5438,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1945 u54 54),(R Z6787 u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z7688 u89 89) u98 98),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3719⟩,⟨⟨(R u32 Z1218 32),Z5744,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2153,(R (R Z6986 u70 70) u89 89),Z2153,Z2153⟩,Z3038,Z4745⟩⟩,⟨⟨⟨Z308,Z5149,Z308,Z308⟩,⟨(R Z1515 u89 89),Z6136,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2402 48),(R Z7452 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z622,Z5352,Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6500 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z7572,Z2646,Z2646⟩,Z3534⟩,⟨⟨Z1005,Z5529,Z1005,Z1005⟩,⟨(R u119 Z2006 119),(R (R Z6831 u68 68) u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2902 49),(R Z7710 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3769⟩,⟨⟨(R u9 Z1266 9),Z5773,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u75 Z2234 75),(R Z7025 u70 70),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3086,Z4800⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5186,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R Z6321 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R Z7499 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3372⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5377,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1821,(R Z6564 u98 98),Z1821,Z1821⟩,⟨Z2676,Z7604,Z2676,Z2676⟩,Z3617⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5582,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u48 Z2041 48),(R Z6872 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z7742 u98 98),Z2965,Z2965⟩,Z3850⟩,⟨⟨Z1375,Z5826,Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R (R Z7118 u89 89) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3120,Z4899⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5230,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1602 96),(R Z6392 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),(R (R Z7520 u82 82) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3437⟩,⟨⟨Z774,Z5410,Z774,Z774⟩,⟨Z1874,(R Z6647 u105 105),Z1874,Z1874⟩,⟨(R u118 Z2779 118),(R Z7641 u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3661⟩,⟨⟨Z1175,Z5686,Z1175,Z1175⟩,⟨Z2084,(R (R Z6958 u70 70) u82 82),Z2084,Z2084⟩,⟨Z3005,(R Z7797 u105 105),Z3005,Z3005⟩,Z3874⟩,⟨⟨(R u32 Z1425 32),Z5868,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2318,(R Z7152 u105 105),Z2318,Z2318⟩,Z3158,Z5029⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5086,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1484,(R (R Z6062 u70 70) u98 98),Z1484,Z1484⟩,⟨(R u48 Z2361 48),Z7433,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3249⟩,⟨⟨Z565,Z5305,Z565,Z565⟩,⟨(R u96 Z1651 96),(R Z6456 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7550 u82 82) u105 105),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3500⟩,⟨⟨Z967,Z5454,Z967,Z967⟩,⟨(R u118 Z1958 118),(R (R Z6798 u68 68) u82 82),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2840,(R (R Z7694 u89 89) u98 98),Z2840,Z2840⟩,Z3735⟩,⟨⟨(R u96 Z1232 96),Z5748,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R Z6993 u70 70) u98 98),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,Z3048,Z4758⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5155,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),Z6164,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2406 48),Z7460,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3326⟩,⟨⟨(R u9 Z630 9),Z5361,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6508 u89 89) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7580 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3561⟩,⟨⟨(R Z1037 u82 82),Z5543,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2016,(R (R Z6837 u68 68) u89 89),Z2016,Z2016⟩,⟨(R u49 Z2910 49),(R (R Z7716 u89 89) u105 105),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3793⟩,⟨⟨Z1307,Z5777,Z1307,Z1307⟩,⟨(R u48 Z2243 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3100,Z4808⟩⟩,⟨⟨⟨Z359,Z5192,Z359,Z359⟩,⟨(R u32 Z1573 32),Z6328,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R Z7504 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3380⟩,⟨⟨(R Z697 u10 10),Z5390,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1834,(R Z6576 u105 105),Z1834,Z1834⟩,⟨(R u49 Z2698 49),(R Z7615 u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3632⟩,⟨⟨Z1095,Z5603,Z1095,Z1095⟩,⟨(R u48 Z2048 48),(R Z6895 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,(R (R Z7753 u98 98) u105 105),Z2978,Z2978⟩,Z3857⟩,⟨⟨(R u75 Z1394 75),Z5839,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2281 112),(R Z7122 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3131,Z4916⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z5253,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u96 Z1606 96),Z6404,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5415,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6668,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7646 u98 98),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3670⟩,⟨⟨Z1186,Z5706,Z1186,Z1186⟩,⟨(R u9 Z2090 9),(R (R Z6964 u70 70) u105 105),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3018,Z7806,Z3018,Z3018⟩,Z3878⟩,⟨⟨(R u96 Z1440 96),Z5872,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2335,(R (R Z7400 u82 82) u89 89),Z2335,Z2335⟩,(R Z3184 u54 54),Z5040⟩⟩⟩,⟨⟨⟨⟨Z261,Z5108,Z261,Z261⟩,⟨Z1500,(R Z6080 u70 70),Z1500,Z1500⟩,⟨(R u112 Z2376 112),(R (R Z7437 u89 89) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3260⟩,⟨⟨(R Z591 u10 10),Z5312,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1655 96),(R Z6467 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7556 u82 82),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3506⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5468,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1984,(R Z6810 u68 68),Z1984,Z1984⟩,⟨(R Z2866 u54 54),(R (R Z7698 u89 89) u105 105),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3759⟩,⟨⟨(R u96 Z1241 96),Z5761,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2197,(R Z7006 u70 70),Z2197,Z2197⟩,Z3052,Z4788⟩⟩,⟨⟨⟨Z334,Z5168,Z334,Z334⟩,⟨(R u32 Z1533 32),Z6304,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),(R Z7472 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩,⟨⟨Z647,Z5369,Z647,Z647⟩,⟨(R Z1812 u97 97),(R Z6532 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2665,(R Z7586 u89 89),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z1042,Z5564,Z1042,Z1042⟩,⟨(R u119 Z2020 119),(R (R Z6846 u68 68) u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2924 113),(R Z7722 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3801⟩,⟨⟨Z1325,Z5782,Z1325,Z1325⟩,⟨(R u48 Z2253 48),Z7098,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3105,Z4836⟩⟩,⟨⟨⟨Z379,Z5203,Z379,Z379⟩,⟨(R u32 Z1577 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2462 48),(R Z7510 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3390⟩,⟨⟨Z724,Z5401,Z724,Z724⟩,⟨(R Z1865 u98 98),Z6600,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u118 Z2771 118),Z7622,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3641⟩,⟨⟨Z1103,Z5659,Z1103,Z1103⟩,⟨(R u112 Z2064 112),(R (R Z6939 u70 70) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,Z7773,Z2989,Z2989⟩,Z3861⟩,⟨⟨Z1404,Z5857,Z1404,Z1404⟩,⟨Z2292,(R Z7129 u98 98),Z2292,Z2292⟩,Z3144,Z4953⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5270,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1629 32),Z6416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R Z7531 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3460⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5423,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6712,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2819 119),Z7657,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3680⟩,⟨⟨(R u119 Z1192 119),Z5714,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u9 Z2099 9),(R (R Z6971 u70 70) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3025 u51 51),(R Z7822 u105 105),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z3882⟩,⟨⟨(R u96 Z1450 96),(R (R Z5986 u68 68) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2342 u105 105),(R Z7409 u82 82),(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u118 Z3193 118),Z5055⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5136,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1508,Z6120,Z1508,Z1508⟩,⟨(R u112 Z2386 112),(R Z7443 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z607 74),Z5335,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1723,Z6488,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R Z7567 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3524⟩,⟨⟨Z992,Z5499,Z992,Z992⟩,⟨(R Z1998 u55 55),(R (R Z6818 u68 68) u89 89),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2893,(R Z7704 u89 89),Z2893,Z2893⟩,Z3763⟩,⟨⟨(R u9 Z1257 9),Z5769,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2214 u11 11),(R (R Z7016 u70 70) u105 105),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3078,Z4793⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5179,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R Z6308 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R (R Z7490 u82 82) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3351⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5373,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6543 u98 98) u105 105),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2672,(R Z7591 u98 98),Z2672,Z2672⟩,Z3613⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5574,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2032 48),(R (R Z6863 u68 68) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2956,(R Z7733 u98 98),Z2956,Z2956⟩,Z3829⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5787,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2260 48),(R Z7108 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3113,Z4861⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5211,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1581 32),(R (R Z6364 u82 82) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),(R (R Z7514 u82 82) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3432⟩,⟨⟨(R u75 Z761 75),Z5406,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1869 u68 68),Z6624,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u118 Z2775 118),(R Z7635 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3647⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5669,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u112 Z2071 112),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2996,(R Z7781 u105 105),Z2996,Z2996⟩,Z3868⟩,⟨⟨(R u32 Z1414 32),Z5863,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2312,Z7142,Z2312,Z2312⟩,Z3154,Z5015⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5287,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1642 32),(R Z6424 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7538 u82 82),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3465⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5434,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1925,(R (R Z6737 u68 68) u89 89),Z1925,Z1925⟩,⟨(R u119 Z2830 119),(R Z7671 u105 105),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3710⟩,⟨⟨(R u32 Z1209 32),Z5720,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2138,(R (R (R Z6982 u70 70) u89 89) u98 98),Z2138,Z2138⟩,⟨Z3031,Z7841,Z3031,Z3031⟩,Z3886⟩,⟨⟨(R u96 Z1458 96),(R (R Z6002 u68 68) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2346 u105 105),Z7414,(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3203,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5080,Z159,Z159⟩,⟨Z1481,(R Z6024 u68 68),Z1481,Z1481⟩,⟨(R u48 Z2352 48),(R Z7424 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5302,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1648 96),(R Z6449 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7545 u82 82),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3495⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5439,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u54 54),(R (R (R Z6795 u68 68) u82 82) u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z7689 u89 89) u98 98),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3722⟩,⟨⟨(R u32 Z1219 32),Z5745,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2159 u10 10),(R (R Z6989 u70 70) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3044,Z4749⟩⟩,⟨⟨⟨Z309,Z5150,Z309,Z309⟩,⟨Z1516,(R Z6144 u105 105),Z1516,Z1516⟩,⟨(R u48 Z2403 48),(R Z7454 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u9 Z624 9),Z5353,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6501 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2647,Z7576,Z2647,Z2647⟩,Z3553⟩,⟨⟨Z1022,Z5537,Z1022,Z1022⟩,⟨(R u119 Z2009 119),(R (R (R Z6832 u68 68) u89 89) u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2904 49),(R Z7711 u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3771⟩,⟨⟨(R u9 Z1270 9),Z5774,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u75 Z2235 75),(R Z7071 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3087,Z4802⟩⟩,⟨⟨⟨Z353,Z5188,Z353,Z353⟩,⟨(R u96 Z1560 96),(R Z6322 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),(R (R Z7501 u82 82) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3373⟩,⟨⟨(R Z692 u10 10),Z5378,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1822,(R Z6568 u98 98),Z1822,Z1822⟩,⟨Z2677,(R Z7605 u105 105),Z2677,Z2677⟩,Z3618⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5585,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u48 Z2044 48),(R (R Z6890 u70 70) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2973,(R (R Z7748 u98 98) u105 105),Z2973,Z2973⟩,Z3852⟩,⟨⟨Z1378,Z5827,Z1378,Z1378⟩,⟨(R u112 Z2275 112),(R Z7119 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3121,Z4900⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5236,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u96 Z1603 96),(R Z6396 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3439⟩,⟨⟨Z777,Z5411,Z777,Z777⟩,⟨Z1879,(R Z6648 u105 105),Z1879,Z1879⟩,⟨(R u118 Z2780 118),(R Z7642 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3663⟩,⟨⟨(R u119 Z1178 119),Z5692,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2086,(R (R Z6960 u70 70) u89 89),Z2086,Z2086⟩,⟨Z3006,(R Z7800 u105 105),Z3006,Z3006⟩,Z3875⟩,⟨⟨(R u32 Z1426 32),Z5869,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2319,(R Z7155 u105 105),Z2319,Z2319⟩,(R Z3179 u54 54),Z5032⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5087,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1485,(R (R Z6063 u70 70) u98 98),Z1485,Z1485⟩,⟨(R u48 Z2363 48),(R (R Z7434 u89 89) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3250⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z5306,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1652 96),Z6460,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2603 113),(R (R Z7551 u82 82) u105 105),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3501⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5459,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R (R Z6799 u68 68) u82 82) u105 105),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R (R Z2861 u54 54) u55 55),(R (R Z7695 u89 89) u98 98),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3741⟩,⟨⟨(R u96 Z1235 96),Z5750,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,(R (R (R Z6994 u70 70) u98 98) u105 105),Z2189,Z2189⟩,Z3049,Z4767⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5156,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1530 32),Z6168,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),(R Z7461 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3328⟩,⟨⟨(R u9 Z631 9),Z5363,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6512 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7581 u89 89) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3564⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5544,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u119 Z2017 119),(R (R Z6838 u68 68) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u49 Z2911 49),(R (R Z7717 u89 89) u105 105),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3794⟩,⟨⟨Z1312,Z5778,Z1312,Z1312⟩,⟨(R u48 Z2247 48),(R (R Z7088 u82 82) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3101,Z4809⟩⟩,⟨⟨⟨Z366,Z5194,Z366,Z366⟩,⟨(R u32 Z1574 32),Z6340,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),(R (R Z7505 u82 82) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3384⟩,⟨⟨(R u74 Z703 74),Z5393,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1843,Z6580,Z1843,Z1843⟩,⟨(R u49 Z2699 49),(R Z7616 u105 105),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3633⟩,⟨⟨Z1096,Z5614,Z1096,Z1096⟩,⟨(R u48 Z2050 48),(R Z6934 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R Z7768 u98 98),Z2984,Z2984⟩,Z3858⟩,⟨⟨Z1395,Z5848,Z1395,Z1395⟩,⟨(R u112 Z2285 112),(R Z7125 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3132,Z4920⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z5263,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u96 Z1607 96),(R Z6406 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R (R Z7525 u82 82) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5416,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6672,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7650 u98 98),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3671⟩,⟨⟨(R u119 Z1187 119),Z5707,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u9 Z2093 9),(R Z6965 u70 70),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3020 u51 51),Z7815,(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z3879⟩,⟨⟨(R u96 Z1444 96),(R Z5879 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2336,(R (R Z7401 u82 82) u98 98),Z2336,Z2336⟩,(R u118 Z3189 118),Z5043⟩⟩⟩,⟨⟨⟨⟨Z262,Z5113,Z262,Z262⟩,⟨Z1502,(R Z6092 u70 70),Z1502,Z1502⟩,⟨(R u112 Z2377 112),(R Z7438 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3264⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5314,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1656 96),(R Z6468 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7564 u82 82),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3517⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5469,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1988,(R (R Z6811 u68 68) u105 105),Z1988,Z1988⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z7699 u89 89),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩,Z3760⟩,⟨⟨(R u96 Z1242 96),Z5764,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R (R Z7009 u70 70) u105 105),Z2203,Z2203⟩,Z3054,Z4789⟩⟩,⟨⟨⟨Z335,Z5170,Z335,Z335⟩,⟨(R u32 Z1535 32),(R Z6305 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7473 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3337⟩,⟨⟨Z648,Z5370,Z648,Z648⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6536 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2668,(R Z7587 u89 89),Z2668,Z2668⟩,Z3575⟩,⟨⟨Z1044,Z5565,Z1044,Z1044⟩,⟨(R u119 Z2022 119),(R (R Z6849 u68 68) u105 105),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2930 113),(R Z7730 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3823⟩,⟨⟨(R Z1330 u10 10),Z5784,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2254 48),(R Z7100 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3107,Z4848⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z5206,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u32 Z1578 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2465 48),(R Z7511 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3394⟩,⟨⟨(R Z747 u11 11),Z5402,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6604 u105 105),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u118 Z2772 118),Z7632,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3642⟩,⟨⟨(R Z1119 u54 54),Z5660,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2065 112),(R Z6943 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2993,(R Z7776 u105 105),Z2993,Z2993⟩,Z3862⟩,⟨⟨(R u75 Z1406 75),Z5858,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2295,(R (R Z7130 u98 98) u105 105),Z2295,Z2295⟩,Z3147,Z5001⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5272,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u32 Z1636 32),(R Z6421 u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),(R (R Z7532 u82 82) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5431,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6716 u68 68) u70 70),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2821 119),(R Z7660 u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3684⟩,⟨⟨(R u119 Z1193 119),Z5715,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u9 Z2102 9),(R (R Z6972 u70 70) u98 98),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3026,(R Z7830 u105 105),Z3026,Z3026⟩,Z3883⟩,⟨⟨(R u96 Z1452 96),(R (R Z5992 u68 68) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2343 u105 105),Z7411,(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3194,Z5056⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5137,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1512,Z6124,Z1512,Z1512⟩,⟨(R u112 Z2388 112),(R (R Z7446 u98 98) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z618,Z5336,Z618,Z618⟩,⟨(R (R Z1733 u33 33) u50 50),Z6492,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2617 113),(R Z7568 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3525⟩,⟨⟨Z993,Z5503,Z993,Z993⟩,⟨Z1999,(R (R Z6822 u68 68) u105 105),Z1999,Z1999⟩,⟨(R u49 Z2895 49),(R (R Z7705 u89 89) u105 105),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3764⟩,⟨⟨Z1258,Z5770,Z1258,Z1258⟩,⟨(R u75 Z2224 75),(R (R Z7019 u70 70) u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3080,Z4794⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5183,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R Z6312 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R (R Z7491 u82 82) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3352⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5374,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1818,(R (R Z6544 u98 98) u105 105),Z1818,Z1818⟩,⟨Z2673,(R Z7596 u98 98),Z2673,Z2673⟩,Z3614⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5575,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2035 48),(R (R Z6866 u68 68) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R (R Z7734 u98 98) u105 105),Z2958,Z2958⟩,Z3830⟩,⟨⟨Z1360,Z5788,Z1360,Z1360⟩,⟨(R u48 Z2261 48),Z7109,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3114,Z4862⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5214,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1599 96),(R Z6368 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3433⟩,⟨⟨Z765,Z5407,Z765,Z765⟩,⟨(R (R Z1870 u68 68) u98 98),Z6628,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u118 Z2776 118),(R (R Z7636 u89 89) u105 105),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3649⟩,⟨⟨Z1148,Z5671,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R (R (R Z6952 u70 70) u82 82) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2997,Z7784,Z2997,Z2997⟩,Z3869⟩,⟨⟨(R u32 Z1418 32),Z5864,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2313,Z7144,Z2313,Z2313⟩,(R Z3155 u117 117),Z5017⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5291,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1643 96),Z6428,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2506 113),(R (R Z7539 u82 82) u105 105),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5435,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1929,(R (R Z6741 u68 68) u105 105),Z1929,Z1929⟩,⟨(R u119 Z2832 119),(R Z7672 u105 105),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3713⟩,⟨⟨(R u32 Z1210 32),Z5729,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2141,(R (R Z6983 u70 70) u89 89),Z2141,Z2141⟩,⟨Z3032,Z7842,Z3032,Z3032⟩,Z4733⟩,⟨⟨Z1466,(R (R Z6003 u68 68) u105 105),Z1466,Z1466⟩,⟨(R Z2347 u105 105),(R Z7416 u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3207,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5081,Z160,Z160⟩,⟨Z1482,(R (R Z6057 u70 70) u89 89),Z1482,Z1482⟩,⟨(R u48 Z2359 48),Z7425,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5303,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1649 96),(R Z6450 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2550 113),(R (R Z7546 u82 82) u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5440,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u54 54),(R (R (R Z6796 u68 68) u82 82) u98 98),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R (R Z7690 u89 89) u98 98) u105 105),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3724⟩,⟨⟨(R u32 Z1221 32),Z5746,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2178 74),(R (R Z6990 u70 70) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3046,Z4750⟩⟩,⟨⟨⟨Z310,Z5151,Z310,Z310⟩,⟨Z1519,Z6148,Z1519,Z1519⟩,⟨(R u48 Z2404 48),Z7455,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3318⟩,⟨⟨(R u9 Z625 9),Z5359,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1765,(R Z6503 u89 89),Z1765,Z1765⟩,⟨Z2648,(R (R Z7578 u89 89) u98 98),Z2648,Z2648⟩,Z3557⟩,⟨⟨Z1024,Z5540,Z1024,Z1024⟩,⟨Z2014,(R (R Z6833 u68 68) u89 89),Z2014,Z2014⟩,⟨(R u49 Z2907 49),(R (R Z7712 u89 89) u105 105),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3773⟩,⟨⟨(R u9 Z1273 9),Z5775,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R Z2236 u105 105),(R Z7075 u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3093,Z4803⟩⟩,⟨⟨⟨Z354,Z5189,Z354,Z354⟩,⟨(R u96 Z1561 96),(R Z6323 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),(R (R Z7502 u82 82) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3375⟩,⟨⟨(R Z694 u10 10),Z5380,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1824,Z6572,Z1824,Z1824⟩,⟨Z2679,Z7610,Z2679,Z2679⟩,Z3619⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5586,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u48 Z2045 48),(R Z6893 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2975,(R (R Z7751 u98 98) u105 105),Z2975,Z2975⟩,Z3854⟩,⟨⟨(R Z1383 u11 11),Z5833,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2279 112),(R Z7120 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3125,Z4903⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5242,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1604 96),(R Z6400 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),(R (R Z7522 u82 82) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5413,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6652 u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7643 u98 98),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3665⟩,⟨⟨(R u119 Z1181 119),Z5702,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u9 Z2087 9),(R (R Z6961 u70 70) u98 98),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3009,(R Z7801 u105 105),Z3009,Z3009⟩,Z3876⟩,⟨⟨(R u32 Z1430 32),Z5870,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2330,(R Z7156 u105 105),Z2330,Z2330⟩,Z3181,Z5036⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5089,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1486,(R (R Z6064 u70 70) u98 98),Z1486,Z1486⟩,⟨(R u48 Z2364 48),(R Z7435 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5308,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1653 96),Z6464,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2604 113),(R Z7554 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3503⟩,⟨⟨(R Z984 u81 81),Z5460,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1977,(R (R Z6807 u68 68) u89 89),Z1977,Z1977⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z7696 u89 89) u98 98),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3756⟩,⟨⟨(R u96 Z1236 96),Z5751,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2191,(R Z7001 u70 70),Z2191,Z2191⟩,Z3050,Z4774⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5157,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1531 32),(R Z6296 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),(R Z7468 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3331⟩,⟨⟨Z634,Z5365,Z634,Z634⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6524 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7582 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3568⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5547,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z2018,(R (R (R Z6841 u68 68) u98 98) u105 105),Z2018,Z2018⟩,⟨(R u49 Z2913 49),(R Z7720 u89 89),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3799⟩,⟨⟨Z1316,Z5779,Z1316,Z1316⟩,⟨(R u48 Z2248 48),(R Z7096 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3103,Z4810⟩⟩,⟨⟨⟨Z377,Z5198,Z377,Z377⟩,⟨(R u32 Z1575 32),Z6348,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2459 48),(R Z7506 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3385⟩,⟨⟨(R u74 Z704 74),Z5395,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1850,Z6592,Z1850,Z1850⟩,⟨(R u49 Z2700 49),(R Z7617 u105 105),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3635⟩,⟨⟨Z1100,Z5649,Z1100,Z1100⟩,⟨(R u112 Z2058 112),(R (R Z6935 u70 70) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R Z7769 u105 105),Z2985,Z2985⟩,Z3859⟩,⟨⟨(R u75 Z1396 75),Z5849,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2286 112),(R Z7126 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3134,Z4932⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5267,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1608 96),(R Z6408 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R (R Z7529 u82 82) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5417,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,Z6704,Z1899,Z1899⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7653 u105 105),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3675⟩,⟨⟨(R u119 Z1189 119),Z5712,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2095,(R Z6969 u70 70),Z2095,Z2095⟩,⟨(R Z3021 u51 51),(R Z7820 u105 105),(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z3880⟩,⟨⟨(R u96 Z1445 96),Z5946,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2337,(R Z7402 u82 82),Z2337,Z2337⟩,Z3191,Z5052⟩⟩⟩,⟨⟨⟨⟨Z263,Z5116,Z263,Z263⟩,⟨Z1506,(R Z6096 u70 70),Z1506,Z1506⟩,⟨(R u112 Z2378 112),(R Z7441 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5317,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1657 96),Z6472,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7565 u82 82),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3519⟩,⟨⟨Z989,Z5470,Z989,Z989⟩,⟨Z1990,(R Z6816 u68 68),Z1990,Z1990⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z7702 u89 89),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z3761⟩,⟨⟨(R u96 Z1244 96),Z5766,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2206,(R Z7014 u70 70),Z2206,Z2206⟩,Z3067,Z4790⟩⟩,⟨⟨⟨Z336,Z5174,Z336,Z336⟩,⟨(R u96 Z1546 96),(R Z6306 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z7488,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3339⟩,⟨⟨Z654,Z5371,Z654,Z654⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6540 u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2669,(R Z7588 u98 98),Z2669,Z2669⟩,Z3579⟩,⟨⟨Z1046,Z5570,Z1046,Z1046⟩,⟨Z2025,(R Z6853 u68 68),Z2025,Z2025⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7731 u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3827⟩,⟨⟨(R u74 Z1349 74),Z5785,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2255 48),Z7105,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3108,Z4858⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5208,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1579 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3395⟩,⟨⟨Z748,Z5404,Z748,Z748⟩,⟨(R (R Z1867 u68 68) u98 98),Z6608,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u118 Z2773 118),(R (R Z7633 u89 89) u98 98),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3644⟩,⟨⟨(R u118 Z1125 118),Z5665,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2067 112),(R Z6945 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2994,(R Z7779 u105 105),Z2994,Z2994⟩,Z3863⟩,⟨⟨(R Z1408 u89 89),Z5859,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2301,(R Z7136 u98 98),Z2301,Z2301⟩,(R Z3152 u117 117),Z5013⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5273,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1638 32),(R Z6422 u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2487 112),(R Z7536 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3463⟩,⟨⟨Z894,Z5432,Z894,Z894⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z6720 u68 68) u70 70) u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2822 119),(R Z7667 u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3703⟩,⟨⟨Z1195,Z5716,Z1195,Z1195⟩,⟨(R Z2104 u33 33),(R Z6973 u70 70),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3028,(R Z7831 u105 105),Z3028,Z3028⟩,Z3884⟩,⟨⟨(R u96 Z1456 96),(R Z5996 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2344 u105 105),(R Z7412 u89 89),(R Z2344 u105 105),(R Z2344 u105 105)⟩,(R u118 Z3201 118),Z5058⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5143,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1513 u89 89),(R Z6128 u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2389 112),(R Z7447 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u9 Z619 9),Z5338,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6494 u89 89) u98 98),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2628,Z7569,Z2628,Z2628⟩,Z3528⟩,⟨⟨Z997,Z5525,Z997,Z997⟩,⟨(R Z2001 u55 55),(R (R (R Z6829 u68 68) u89 89) u98 98),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2898 49),(R Z7706 u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3765⟩,⟨⟨(R u9 Z1260 9),Z5771,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u75 Z2225 75),(R (R Z7020 u70 70) u105 105),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3081,Z4797⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5184,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),Z6319,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R Z7493 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3357⟩,⟨⟨(R Z667 u73 73),Z5375,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1819,(R Z6548 u98 98),Z1819,Z1819⟩,⟨Z2674,(R Z7598 u105 105),Z2674,Z2674⟩,Z3615⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5576,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2038 48),(R (R Z6867 u68 68) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z7740 u98 98),Z2959,Z2959⟩,Z3831⟩,⟨⟨Z1362,Z5791,Z1362,Z1362⟩,⟨(R u112 Z2269 112),(R Z7111 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3115,Z4864⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5217,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1600 96),(R (R Z6374 u82 82) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R (R Z7516 u82 82) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3434⟩,⟨⟨(R u75 Z767 75),Z5408,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1871,(R Z6632 u105 105),Z1871,Z1871⟩,⟨(R u118 Z2777 118),(R Z7637 u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3651⟩,⟨⟨Z1160,Z5680,Z1160,Z1160⟩,⟨(R u112 Z2074 112),(R (R Z6956 u70 70) u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2998,Z7786,Z2998,Z2998⟩,Z3870⟩,⟨⟨(R u32 Z1419 32),Z5866,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,(R Z7145 u105 105),Z2314,Z2314⟩,(R Z3156 u117 117),Z5019⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5293,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1645 96),Z6440,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2508 113),(R Z7540 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨Z936,Z5436,Z936,Z936⟩,⟨Z1931,(R (R Z6782 u68 68) u89 89),Z1931,Z1931⟩,⟨(R u119 Z2833 119),Z7676,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3715⟩,⟨⟨(R u32 Z1212 32),Z5731,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,(R (R Z6984 u70 70) u89 89),Z2144,Z2144⟩,⟨Z3035,Z7852,Z3035,Z3035⟩,Z4741⟩,⟨⟨Z1473,(R (R Z6004 u68 68) u105 105),Z1473,Z1473⟩,⟨Z2348,Z7421,Z2348,Z2348⟩,Z3211,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5082,Z161,Z161⟩,⟨Z1483,(R (R Z6059 u70 70) u89 89),Z1483,Z1483⟩,⟨(R u48 Z2360 48),(R Z7427 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5304,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1650 96),(R Z6452 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7549 u82 82) u105 105),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3498⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5442,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1953 118),(R (R Z6797 u68 68) u82 82),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7691 u89 89) u98 98),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3733⟩,⟨⟨(R u96 Z1229 96),Z5747,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2181 74),(R (R Z6991 u70 70) u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3047,Z4752⟩⟩,⟨⟨⟨Z320,Z5153,Z320,Z320⟩,⟨(R u32 Z1521 32),Z6160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),Z7458,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3322⟩,⟨⟨Z628,Z5360,Z628,Z628⟩,⟨Z1770,(R Z6504 u89 89),Z1770,Z1770⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7579 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3560⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5541,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u119 Z2015 119),(R (R Z6836 u68 68) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u49 Z2908 49),(R (R Z7715 u89 89) u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3774⟩,⟨⟨(R Z1276 u17 17),Z5776,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2242,Z7081,Z2242,Z2242⟩,Z3094,Z4807⟩⟩,⟨⟨⟨Z356,Z5191,Z356,Z356⟩,⟨Z1572,(R Z6324 u105 105),Z1572,Z1572⟩,⟨(R u112 Z2437 112),(R Z7503 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3378⟩,⟨⟨Z695,Z5381,Z695,Z695⟩,⟨Z1828,(R Z6574 u105 105),Z1828,Z1828⟩,⟨Z2680,(R Z7612 u105 105),Z2680,Z2680⟩,Z3620⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5597,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u48 Z2047 48),(R (R Z6894 u70 70) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2976,(R (R Z7752 u98 98) u105 105),Z2976,Z2976⟩,Z3855⟩,⟨⟨(R Z1385 u11 11),Z5837,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2280 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3130,Z4914⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5251,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1605 96),Z6402,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),(R (R Z7523 u82 82) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6664,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7645 u98 98) u105 105),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3668⟩,⟨⟨Z1185,Z5704,Z1185,Z1185⟩,⟨Z2089,(R Z6962 u70 70),Z2089,Z2089⟩,⟨Z3015,(R Z7802 u105 105),Z3015,Z3015⟩,Z3877⟩,⟨⟨(R u32 Z1432 32),Z5871,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2331,(R Z7157 u105 105),Z2331,Z2331⟩,(R Z3182 u54 54),Z5038⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5092,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1489,(R Z6068 u70 70),Z1489,Z1489⟩,⟨(R u112 Z2375 112),(R Z7436 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z590 u11 11),Z5309,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1654 96),(R Z6465 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2605 113),(R Z7555 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5467,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1978,(R (R Z6808 u68 68) u98 98),Z1978,Z1978⟩,⟨(R Z2865 u55 55),(R Z7697 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3758⟩,⟨⟨(R u96 Z1238 96),Z5752,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2192,(R (R Z7002 u70 70) u105 105),Z2192,Z2192⟩,Z3051,Z4779⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5160,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),Z6300,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),(R Z7471 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3333⟩,⟨⟨(R u9 Z637 9),Z5368,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1796,(R Z6528 u89 89),Z1796,Z1796⟩,⟨Z2659,(R Z7585 u89 89),Z2659,Z2659⟩,Z3569⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5548,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u119 Z2019 119),(R (R Z6842 u68 68) u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2921 113),(R Z7721 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3800⟩,⟨⟨Z1322,Z5781,Z1322,Z1322⟩,⟨(R u48 Z2249 48),(R Z7097 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3104,Z4816⟩⟩,⟨⟨⟨Z378,Z5201,Z378,Z378⟩,⟨(R u32 Z1576 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),(R Z7509 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3388⟩,⟨⟨(R Z721 u70 70),Z5396,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1852,Z6596,Z1852,Z1852⟩,⟨(R (R Z2705 u54 54) u55 55),Z7621,(R (R Z2705 u54 54) u55 55),(R (R Z2705 u54 54) u55 55)⟩,Z3639⟩,⟨⟨Z1101,Z5652,Z1101,Z1101⟩,⟨(R u112 Z2061 112),(R (R Z6936 u70 70) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z7770,Z2988,Z2988⟩,Z3860⟩,⟨⟨(R u75 Z1403 75),Z5852,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2287 112),(R Z7127 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3138,Z4942⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5269,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u32 Z1628 32),(R Z6412 u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R (R Z7530 u82 82) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3458⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5418,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6708,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 Z2818 119),Z7654,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3677⟩,⟨⟨(R u119 Z1190 119),Z5713,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u9 Z2096 9),(R Z6970 u70 70),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3023 u51 51),(R Z7821 u105 105),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z3881⟩,⟨⟨(R u96 Z1446 96),(R (R Z5956 u68 68) u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,(R (R Z7404 u82 82) u105 105),Z2341,Z2341⟩,(R u118 Z3192 118),Z5053⟩⟩⟩,⟨⟨⟨⟨Z267,Z5122,Z267,Z267⟩,⟨Z1507,Z6112,Z1507,Z1507⟩,⟨(R u112 Z2385 112),(R Z7442 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z601 75),Z5333,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1658 96),Z6484,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2615 113),(R Z7566 u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3521⟩,⟨⟨Z990,Z5483,Z990,Z990⟩,⟨Z1992,(R Z6817 u68 68),Z1992,Z1992⟩,⟨(R u119 Z2873 119),(R Z7703 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3762⟩,⟨⟨(R u96 Z1245 96),Z5768,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2212 u11 11),(R Z7015 u70 70),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3077,Z4791⟩⟩,⟨⟨⟨Z346,Z5177,Z346,Z346⟩,⟨(R u96 Z1547 96),(R Z6307 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7489 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3341⟩,⟨⟨Z660,Z5372,Z660,Z660⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6542 u98 98) u105 105),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2670,(R (R Z7590 u98 98) u105 105),Z2670,Z2670⟩,Z3591⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5571,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2030,(R (R Z6856 u68 68) u105 105),Z2030,Z2030⟩,⟨Z2946,(R Z7732 u89 89),Z2946,Z2946⟩,Z3828⟩,⟨⟨(R u74 Z1352 74),Z5786,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2259 48),(R Z7107 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3109,Z4860⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5209,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1580 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3397⟩,⟨⟨(R Z749 u11 11),Z5405,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1868 u68 68) u98 98),Z6620,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u118 Z2774 118),(R Z7634 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3645⟩,⟨⟨(R u118 Z1130 118),Z5668,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2070 112),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2995,(R Z7780 u105 105),Z2995,Z2995⟩,Z3866⟩,⟨⟨Z1413,Z5862,Z1413,Z1413⟩,⟨Z2308,(R Z7138 u105 105),Z2308,Z2308⟩,(R Z3153 u117 117),Z5014⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5280,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1640 32),(R Z6423 u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u49 Z2499 49),(R Z7537 u82 82),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3464⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5433,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R (R (R Z6724 u68 68) u70 70) u105 105),Z1924,Z1924⟩,⟨(R u119 Z2823 119),(R Z7670 u105 105),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3704⟩,⟨⟨(R u32 Z1203 32),Z5717,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R (R Z6975 u70 70) u105 105),Z2136,Z2136⟩,⟨Z3029,(R Z7832 u105 105),Z3029,Z3029⟩,Z3885⟩,⟨⟨(R u96 Z1457 96),(R (R Z6001 u68 68) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2345,(R Z7413 u98 98),Z2345,Z2345⟩,(R u118 Z3202 118),Z5060⟩⟩⟩,⟨⟨⟨⟨Z300,Z5147,Z300,Z300⟩,⟨(R Z1514 u89 89),(R Z6132 u98 98),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2401,(R Z7451 u98 98),Z2401,Z2401⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z621,Z5339,Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6498 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2645,(R Z7571 u105 105),Z2645,Z2645⟩,Z3533⟩,⟨⟨Z999,Z5526,Z999,Z999⟩,⟨Z2004,(R (R Z6830 u68 68) u89 89),Z2004,Z2004⟩,⟨(R u49 Z2901 49),(R Z7709 u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3767⟩,⟨⟨(R u9 Z1264 9),Z5772,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u75 Z2233 75),(R (R Z7021 u70 70) u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3082,Z4798⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5185,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1558 96),Z6320,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),(R (R Z7494 u82 82) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3359⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5376,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1820,(R Z6560 u98 98),Z1820,Z1820⟩,⟨Z2675,Z7599,Z2675,Z2675⟩,Z3616⟩,⟨⟨Z1070,Z5581,Z1070,Z1070⟩,⟨(R u48 Z2039 48),(R (R Z6868 u68 68) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R (R Z7741 u98 98) u105 105),Z2962,Z2962⟩,Z3832⟩,⟨⟨Z1369,Z5819,Z1369,Z1369⟩,⟨(R u112 Z2273 112),Z7112,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3119,Z4885⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5225,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1601 96),(R Z6380 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),(R (R Z7519 u82 82) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3436⟩,⟨⟨(R u75 Z768 75),Z5409,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1873,(R Z6644 u105 105),Z1873,Z1873⟩,⟨(R u118 Z2778 118),(R Z7640 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3660⟩,⟨⟨Z1162,Z5685,Z1162,Z1162⟩,⟨(R u112 Z2076 112),(R (R Z6957 u70 70) u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z7795,Z2999,Z2999⟩,Z3873⟩,⟨⟨(R u32 Z1420 32),Z5867,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,Z7151,Z2315,Z2315⟩,(R Z3157 u117 117),Z5020⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5298,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1646 96),Z6444,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2512 113),(R Z7543 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨Z941,Z5437,Z941,Z941⟩,⟨Z1942,(R (R Z6786 u68 68) u105 105),Z1942,Z1942⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7685,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3716⟩,⟨⟨(R u32 Z1215 32),Z5743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2150,(R (R (R Z6985 u70 70) u89 89) u105 105),Z2150,Z2150⟩,Z3037,Z4743⟩,⟨⟨Z1475,(R Z6008 u68 68),Z1475,Z1475⟩,⟨(R u48 Z2349 48),Z7422,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3232 u55 55),Z5072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26604 ok26604)
