import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 7748515306650433257508) (lf 57349)) (node (lf 1319057) (lf 6862945485923151052828) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 141296774529038) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 8707502790911056789516) (lf 16980353229) (lf 16980353229))) (node (node (lf 1812062219) (lf 3408201) (lf 8707746006181656166450) (lf 1812062219)) (node (lf 15906349229) (lf 7822257243650597011486) (lf 15906349229) (lf 15906349229)) (node (lf 129206509478091) (lf 91268123050022) (lf 129206509478091) (lf 129206509478091)) (node (lf 974887) (lf 1098955282677874700) (lf 974887) (lf 974887))) (node (node (lf 97316511015053) (lf 3473789) (lf 9224434995226674561094) (lf 97316511015053)) (node (lf 16443154611) (lf 9371864823832450269238) (lf 16443154611) (lf 16443154611)) (node (lf 16174948557) (lf 115457378861138) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 9224263827654508593166) (lf 2007157) (lf 2007157))) (node (node (lf 50029725442059) (lf 7379508356586416799760) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001528610971) (lf 725164211529007112) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 9224434968838395494422) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 945846089620799524) (lf 13221568645)) (node (lf 1026919682362613892) (lf 7379535384781250838556) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111478853765) (lf 738678859909857306) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 6125057699778824273932) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000834017453136196747268) (lf 3391829) (lf 945853786202193970) (lf 81000834017453136196747268)) (node (lf 105015105872015) (lf 9371873817837565493278) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 141299190448178) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056427) (lf 6051225688587089690638) (lf 2056427) (lf 2056427))) (node (node (lf 12147990661) (lf 981891933230809140) (lf 1126010965705211978) (lf 12147990661)) (node (lf 93696104730989123407757334) (lf 8855419042361449857082) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 141304022384750) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 1125977980356378638) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119859250954395) (lf 9372062961325334003728) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107373) (lf 1157559253780561928) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 747672312853348360) (lf 51133398278171) (lf 51133398278171)) (node (lf 140754603163870) (lf 747682208457998362) (lf 140754603163870) (lf 140754603163870)))) (node (node (node (lf 1122313) (lf 3391789) (lf 7748515307749944885286) (lf 1122313)) (node (lf 10920724719606218145800) (lf 8855419025868775440412) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 118211393167559) (lf 88521021767706) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 7231925394598193938444) (lf 1826977) (lf 1826977))) (node (node (lf 17043571204107) (lf 3178861) (lf 8707773037675025088580) (lf 17043571204107)) (node (lf 11879686289) (lf 9372080988917983051816) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 909835985037639750) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 738668411596603406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327047) (lf 6862873421732043227152) (lf 1099008059370274924) (lf 30238650327047)) (node (lf 8120639543) (lf 9372026965513663807564) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 630578722004631560) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125068344) (lf 7748380190965030502422) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8117414157133615939724) (lf 7379454317788934766616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 1157532865769537548) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 882780301674709000) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 891797395997245466) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 8707809049979369701414) (lf 79791760533807327459983364)) (node (lf 15772115117) (lf 7600842271570151194654) (lf 15772115117) (lf 15772115117)) (node (lf 119310502125705) (lf 1157559255659610148) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 891789699415851020) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3252619) (lf 9224471022924181962820) (lf 113811198713999)) (node (lf 133053122248883) (lf 9298086850338686091310) (lf 133053122248883) (lf 133053122248883)) (node (lf 936862535504150670) (lf 1157554860163170378) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735087) (lf 801718806916775950) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330573028833030774806) (lf 7379409277394614468624) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 9224011622776840503304) (lf 119311441748167) (lf 119311441748167)) (node (lf 138005018534075) (lf 9224254824853300346902) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122606218076303) (lf 9372026936926361485336) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056817) (lf 725164211931660302) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 9003074032256896827400) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1125984577426210842) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 7453376408669798318116) (lf 1597573)) (node (lf 1315079681447624741) (lf 7379472334386467536924) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663171) (lf 141296774594574) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 9224011624975863758860) (lf 6376087639) (lf 6376087639))) (node (node (lf 1155085) (lf 3195211) (lf 7453376416366379712562) (lf 1155085)) (node (lf 130304812884109) (lf 9150422816960100646942) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053955576194228418) (lf 91267384262689) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16712081577) (lf 9224470992137856385036) (lf 16712081577) (lf 16712081577))) (node (node (lf 114908697043081) (lf 3383707) (lf 1098987168649347142) (lf 114908697043081)) (node (lf 16443220149) (lf 8043735279319965663286) (lf 16443220149) (lf 16443220149)) (node (lf 1728595) (lf 141301337997394) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 9002920913168100835342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 8043600150440423374864) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 801729253485199368) (lf 16845856923) (lf 16845856923)) (node (lf 8120901657) (lf 7453223270889304653832) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 1098960780370280470) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1351813) (lf 3178789) (lf 9224434976534976888868) (lf 1351813)) (node (lf 10846928735012546469894) (lf 8043618171436002656284) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8412670172896167502018) (lf 801729254693158938) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778333) (lf 7748371178268217606156) (lf 778333) (lf 778333))) (node (node (lf 95118293082253) (lf 3424599) (lf 1098976173398802482) (lf 95118293082253)) (node (lf 7583703087) (lf 8855419026968287068190) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 909834887673495620) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 7305604285601620901902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 98966516727940) (lf 981891933633462330) (lf 1062964968163213394) (lf 98966516727940)) (node (lf 105015642841255) (lf 9372026955618059157562) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262711230546) (lf 1126034058066739316) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040562678857908) (lf 7305604289999667413014) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 725157614727577612) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 7453286321284087955464) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 801725403449671706) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666164743) (lf 3227955) (lf 7453376409769309945894) (lf 22541666164743)) (node (lf 92919941079177) (lf 9372026939125384740892) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570228418) (lf 1157516374705487908) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810593) (lf 801717706868277260) (lf 1810593) (lf 1810593))) (node (node (lf 25839664226311) (lf 3285391) (lf 9224281871739832057924) (lf 25839664226311)) (node (lf 16174686353) (lf 8043699245025388494892) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 108862456578118) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167116) (lf 6567788565847425204238) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777044239291973655) (lf 9371630615761105649680) (lf 137447141720174) (lf 10256777044239291973655)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 5682236760618164142088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410180837560) (lf 747680009434742806) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52228882915351) (lf 6715425574329711493144) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 1157540562351046668) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356763) (lf 891787500392595464) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326211) (lf 909811794506760218) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001325701) (lf 3473729) (lf 1062940778907402278) (lf 92919001325701)) (node (lf 15704998060) (lf 6862999530218191224862) (lf 15704998060) (lf 15704998060)) (node (lf 13490495625) (lf 1157562554194542628) (lf 13490495625) (lf 13490495625)) (node (lf 1876165) (lf 7748542315054057996300) (lf 1876165) (lf 1876165))) (node (node (lf 113261375783055) (lf 3473785) (lf 909835983762571334) (lf 113261375783055)) (node (lf 31339638579237) (lf 9371765743541136310324) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 1098989370558283850) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 7748515294555805351950) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12416393367) (lf 8855148803294062952464) (lf 12416393367) (lf 12416393367)) (node (lf 67623924949019) (lf 88520082333708) (lf 67623924949019) (lf 67623924949019)) (node (lf 118211661586583) (lf 7231799291609604079624) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034554964132026) (lf 891795196973989910) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191075032088930599054) (lf 6420178592157042720796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564849) (lf 801729253887852558) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1125974681821495304) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 7748380198661611896868) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483101701) (lf 3244315) (lf 9224263839749136498724) (lf 2483101701)) (node (lf 99517413531813) (lf 8043564128240474112028) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336097181701) (lf 747686058896179222) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 675616917838544908) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957921293) (lf 3342667) (lf 891810590673649714) (lf 24740957921293)) (node (lf 61027123585039) (lf 8043681222930297585694) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388921925) (lf 882803394304573490) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549839528) (lf 6567716508253387145230) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7674638256168252850312) (lf 981891931620196380) (lf 9002956974950468698186) (lf 7674638256168252850312)) (node (lf 34638307680295) (lf 9371927874227233570870) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505580115) (lf 1157559260491448428) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576213) (lf 9002956941965119864846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10404369013426366930954) (lf 8043618164838932889616) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124061) (lf 909815644542287880) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 9002749773083725561864) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 7748371185964799000602) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1098968476951674916) (lf 2617319431)) (node (lf 12215189671) (lf 9371783744745506291740) (lf 12215189671) (lf 12215189671)) (node (lf 8412670172895966150788) (lf 909815645750247450) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 9224110704167666089996) (lf 1056857) (lf 1056857))) (node (node (lf 112711552966797) (lf 3318163) (lf 7453376426261984362564) (lf 112711552966797)) (node (lf 3288670225) (lf 9298239963929923944478) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629957) (lf 107762944950340) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441399271468) (lf 693632415859687438) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417860) (lf 981897981551394894) (lf 1098993765584846930) (lf 116560313417860)) (node (lf 7010591510958326464662) (lf 8855365009061525962828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206611) (lf 5239505895649074839560) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 7231862349700968775702) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020239958028) (lf 9371648634557661675544) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 1157509776025010188) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 801715508381892616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 7453367395972985421850) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133315338245) (lf 3391797) (lf 9002902911963730853926) (lf 40133315338245)) (node (lf 101716168335497) (lf 7379454321087469649950) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101460473106039095304) (lf 891802896977936420) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 7453367388276404027404) (lf 2105553) (lf 2105553))) (node (node (lf 43432789794827) (lf 3457393) (lf 945863681806843972) (lf 43432789794827)) (node (lf 168228903354419) (lf 9298140892434703007788) (lf 168228903354419) (lf 168228903354419)) (node (lf 61029271330831) (lf 1098987171535028294) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298226494919463764140) (lf 747675610851360782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171548823) (lf 6862891436130552741904) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 9298276022413756923988) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 7231763262812585050120) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 7748434234160559046678) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 9371765728147973521432) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 141296640311308) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 7748542312855034740744) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 945840592062660634) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756688309946753156) (lf 3178821) (lf 91267384852518) (lf 756688309946753156)) (node (lf 11068532865974057410572) (lf 7527091324072197799966) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1663051) (lf 891803990382395425) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 9224281840953506480140) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3219847) (lf 8707809067571555745862) (lf 9346855575561)) (node (lf 11363716799950966136882) (lf 9298113875234985246772) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965257) (lf 111061479899210) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 882783600209592334) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14563877001) (lf 7379454313390888255504) (lf 14563877001) (lf 14563877001)) (node (lf 138001394393267) (lf 141303619682337) (lf 138001394393267) (lf 138001394393267)) (node (lf 972895731106496662) (lf 675614718278418440) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732084845) (lf 909809595483504662) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 7379409283991684235292) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 909805195020738574) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 5534662810227242549260) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 9224119724561060380708) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 4630814725) (lf 3375389) (lf 909817292601770020) (lf 4630814725)) (node (lf 125906229502117) (lf 7379517370382741323804) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463588810756) (lf 141297311399958) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587355) (lf 7305604284502109274124) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217805837) (lf 3227987) (lf 909824989183164466) (lf 42334217805837)) (node (lf 97318524477583) (lf 7896134291938117009438) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 945853789087875122) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 675618016813301774) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295474329) (lf 981891932425502760) (lf 1062960570653573194) (lf 14295474329)) (node (lf 65424633258007) (lf 8043681238323460374586) (lf 65424633258007) (lf 65424633258007)) (node (lf 981902380739748034) (lf 141303619682414) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641074869) (lf 9003074035555431710734) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 9371864802941729341456) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 1157554855733985288) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 7453232278088559411208) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 9224110711864247484442) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 8707664934791293583398) (lf 4764852231)) (node (lf 31338833174565) (lf 9371864809538799108124) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839118407) (lf 88521021702170) (lf 5839118407) (lf 5839118407)) (node (lf 1827037) (lf 747674511339733004) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453732493) (lf 3473761) (lf 9002902928456405270596) (lf 918828892453732493)) (node (lf 11879702697) (lf 8043618178033072422952) (lf 11879702697) (lf 11879702697)) (node (lf 8707800064226900869260) (lf 141300398473284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 7305649321597894688782) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 1144052856904466556) (lf 1126015363751788626) (lf 47830836387863)) (node (lf 855785096552431766) (lf 8855419052257054507084) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16443416787) (lf 7231754255613330292744) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 738672810179985430) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 7379409281792660979736) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341879) (lf 1157516373094875148) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 7748515291257270468616) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162371) (lf 9224254827052323602458) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 909818391576526886) (lf 40133852274697)) (node (lf 11879653513) (lf 8043555122140730982430) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 1062939682818326564) (lf 13490512069) (lf 13490512069)) (node (lf 1990885) (lf 882782500697964556) (lf 1990885) (lf 1990885))) (node (node (lf 81605370651179753903570950) (lf 3178869) (lf 1098986069003452484) (lf 81605370651179753903570950)) (node (lf 133602945179827) (lf 8043699246124900122670) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 141300532691014) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 7305712371992677990414) (lf 7584210991) (lf 7584210991))) (node (node (lf 117658348617879) (lf 6198817656675055681552) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622837) (lf 9372081014206750490710) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 8707502788712033533960) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140467) (lf 7305793441184017317910) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 87421577519247) (lf 8043681219631762702360) (lf 87421577519247) (lf 87421577519247)) (node (lf 499769) (lf 1125988426924900364) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 8707809033486695284744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 1098962979259269146) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812294652559497) (lf 3293509) (lf 1125991174495977510) (lf 900812294652559497)) (node (lf 12684992677) (lf 9371765731446508404766) (lf 12684992677) (lf 12684992677)) (node (lf 1486230763086635018) (lf 945847192018108454) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 974959) (lf 945832895481266188) (lf 974959) (lf 974959))) (node (node (lf 82209907429036952849072140) (lf 3342715) (lf 9224317901636362715206) (lf 82209907429036952849072140)) (node (lf 12685058227) (lf 7896107283534492270646) (lf 12685058227) (lf 12685058227)) (node (lf 14027448521) (lf 1157562556744679498) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 8707754993589701623822) (lf 16846315731) (lf 16846315731))) (node (node (lf 17044376608779) (lf 7822203192758487072784) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325107) (lf 1157502079175065608) (lf 12819325107) (lf 12819325107)) (node (lf 5973401673) (lf 7231817306008113594376) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419804) (lf 945838392502534166) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270353) (lf 8855148809891132719132) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 1157540562485264398) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 7231763265011608305676) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 8707664933691781955620) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 882795694300626980) (lf 90117)) (node (lf 1351717) (lf 7379454319987958022172) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 1098966829294845966) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 639588120282644492) (lf 14832738461) (lf 14832738461))) (node (node (lf 5033287691) (lf 3457353) (lf 882803390882021426) (lf 5033287691)) (node (lf 15906218125) (lf 7896044219945569435678) (lf 15906218125) (lf 15906218125)) (node (lf 129207314800843) (lf 141298385141798) (lf 129207314800843) (lf 129207314800843)) (node (lf 581671) (lf 76973733691404) (lf 581671) (lf 581671))) (node (node (lf 114908697059469) (lf 3506557) (lf 1098987168515080262) (lf 114908697059469)) (node (lf 12416622757) (lf 7896134305132256542774) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 141301337931858) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 7748542316153569624078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 7379517363785671557136) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824091) (lf 738678858701897736) (lf 12550824091) (lf 12550824091)) (node (lf 5973385241) (lf 6567779555349635563528) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245805) (lf 1098960780236013590) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1155205) (lf 3522845) (lf 9224317882944665042980) (lf 1155205)) (node (lf 1026919682631049348) (lf 7527109337371195686940) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 1157515274522755098) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587343) (lf 6567779557548658819084) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000834017453136398098436) (lf 3424597) (lf 9224317890641246437426) (lf 81000834017453136398098436)) (node (lf 855780697969049742) (lf 8043735266125826129950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082829) (lf 97867340365874) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925323) (lf 6125012664882062114830) (lf 1925323) (lf 1925323))) (node (node (lf 14295474309) (lf 963877534855512118) (lf 1098989367672602698) (lf 14295474309)) (node (lf 101717107957927) (lf 9150566947541339553850) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 134151224082548) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618513076) (lf 1098956382323769358) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119859250970779) (lf 9372080975723843518480) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107357) (lf 88519813808136) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 9224119709167897591816) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061709118423230) (lf 9224119719063502241818) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13745036271623) (lf 3359023) (lf 882796793812254758) (lf 13745036271623)) (node (lf 10920724719606218129416) (lf 9150566931048665137180) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 963883583378350274) (lf 141297579900954) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810649) (lf 7305712370893166362636) (lf 1810649) (lf 1810649))) (node (node (lf 25839664226315) (lf 3244397) (lf 909834884250943556) (lf 25839664226315)) (node (lf 16174686381) (lf 9371765739143089799212) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139599) (lf 945864784204152902) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127590573) (lf 9002749776382260445198) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 7526956208386795044880) (lf 1126029657402949740) (lf 47832447049751)) (node (lf 3825639449) (lf 9298276018015710412876) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 9002641686692668473352) (lf 14832804037) (lf 14832804037)) (node (lf 16712114393) (lf 8707610882799672016918) (lf 16712114393) (lf 16712114393))) (node (node (lf 1302559) (lf 7527028270378879615000) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 891801246301208588) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 9224254817156718952456) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 9002902905366661087258) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 945847188595556390) (lf 79791760605864921497911300)) (node (lf 15772115119) (lf 8855220868584682405918) (lf 15772115119) (lf 15772115119)) (node (lf 13490512009) (lf 90170758971428) (lf 13490512009) (lf 13490512009)) (node (lf 133056612303042) (lf 9002902897670079692812) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 113811198828687) (lf 3408249) (lf 1126007667170394180) (lf 113811198828687)) (node (lf 133053390684339) (lf 9371873826633658515502) (lf 133053390684339) (lf 133053390684339)) (node (lf 999913480378728590) (lf 111061479833674) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 9224173755661961019406) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 7526983229984559317008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487963) (lf 9372063014101892137072) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441649815) (lf 6051207670890045292552) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034555501134042) (lf 7453376400973216923670) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 105014031999119) (lf 9372080980121890029592) (lf 105014031999119) (lf 105014031999119)) (node (lf 96718788214909369626001440) (lf 738678859104550926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1062924286769856520) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1589380) (lf 3490073) (lf 891802893555384356) (lf 1589380)) (node (lf 1315075283132653572) (lf 8043555121041219354652) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1728707) (lf 1125988427059118094) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 6124994649384040972300) (lf 8523604059) (lf 8523604059))) (node (node (lf 15944059559947) (lf 3244363) (lf 7748524321546269409330) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 9297996769550045495326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053962173263995074) (lf 91270270599206) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16174882985) (lf 1125976880844816396) (lf 16174882985) (lf 16174882985))) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 9224471024023693590598) (lf 6493974569610265067656)) (node (lf 16443154597) (lf 9371900852629469298742) (lf 16443154597) (lf 16443154597)) (node (lf 50033618231379) (lf 1126015366369067090) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675405039931916340) (lf 909805197973864462) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50031738707979) (lf 8855256889685120040976) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 882794046778015752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 7748371176069194350600) (lf 14564384981) (lf 14564384981)) (node (lf 139104664395965) (lf 9224470997635414523926) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3195173) (lf 1098968476817408036) (lf 1613957)) (node (lf 100617059377319) (lf 8855274910680699322396) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 882794047985975322) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 738667312084975628) (lf 761945) (lf 761945))) (node (node (lf 112711552868493) (lf 3539287) (lf 97864454619186) (lf 112711552868493)) (node (lf 3288703017) (lf 9150566932148176764958) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629963) (lf 945863684692525124) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 7748326143371455447054) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 116558702772356) (lf 981896882039767116) (lf 9003074072938827055186) (lf 116558702772356)) (node (lf 105015642841239) (lf 9372080998813587701818) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262711230532) (lf 1126034055919255668) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8523817079) (lf 693636813369327638) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020867438799962124) (lf 7379400274593406222360) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091061) (lf 1157503178955145228) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 8707664918298619166728) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 9002812833374113513498) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852209159) (lf 3277107) (lf 7748524314949199642662) (lf 40133852209159)) (node (lf 11342766245) (lf 9372062967922403770396) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1157522971775352868) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 801717707405148172) (lf 1777873) (lf 1777873))) (node (node (lf 25840603766799) (lf 3375473) (lf 8707809066472044118084) (lf 25840603766799)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 52232104534031) (lf 108860309094470) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298240007368016167084) (lf 7231871352502177021966) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256777044238889312262) (lf 5829873768000938803216) (lf 1126034055449460852) (lf 10256777044238889312262)) (node (lf 8120639513) (lf 9372081009808703979598) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 6051171642093026263048) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9224119716864478986262) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 7379517368183718068248) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 1062938032141598732) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 9002902895471056437256) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 9002920919765170602010) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 3506497) (lf 9003074048749571244070) (lf 110512261111941)) (node (lf 15704998062) (lf 8043591150937750011934) (lf 15704998062) (lf 15704998062)) (node (lf 14027399305) (lf 801732003941990438) (lf 14027399305) (lf 14027399305)) (node (lf 1876133) (lf 909804097925365772) (lf 1876133) (lf 1876133))) (node (node (lf 927837191354318991) (lf 3506553) (lf 9002920943954426413126) (lf 927837191354318991)) (node (lf 64325255864371) (lf 8043618184630142189620) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 1098989368410800202) (lf 5436448841) (lf 5436448841)) (node (lf 16175177937) (lf 8707745986390446866446) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563877015) (lf 9150296708473952649232) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751533025091634) (lf 111061479989322) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122609976533143) (lf 7305586267904576503816) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298289549712696230074) (lf 9002902903167637831702) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627843104918) (lf 6641539521041959993372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564833) (lf 882794047180668942) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1098953083788886024) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 8707610890496253411364) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 4630585349) (lf 3277083) (lf 7748542328248197529636) (lf 4630585349)) (node (lf 95119098552453) (lf 6862999529118679597084) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463857270853) (lf 882794047717539862) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 6051225687487578062860) (lf 8523603999) (lf 8523603999))) (node (node (lf 42333143965709) (lf 3457357) (lf 7748542335944778924082) (lf 42333143965709)) (node (lf 11142328850567662002214) (lf 7600977379558972555294) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 59928551710789) (lf 1157532868319674418) (lf 59928551710789) (lf 59928551710789)) (node (lf 131956697792680) (lf 7231799294908138962958) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 7674638256168252833928) (lf 963877533244899358) (lf 945866980341727306) (lf 7674638256168252833928)) (node (lf 34638307680279) (lf 9372026953419035902006) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823505596499) (lf 141303082827884) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576181) (lf 945833994992893966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10404369013426501148682) (lf 7527172381168909221904) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107771) (lf 945844441561317384) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 738665113598590984) (lf 14564368585) (lf 14564368585)) (node (lf 9445872510601273245884) (lf 738675008666370074) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 9224471005331995918372) (lf 4764803079)) (node (lf 12215238823) (lf 7527172387765978988572) (lf 12215238823) (lf 12215238823)) (node (lf 1630279) (lf 945844442769276954) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 7231871351402665394188) (lf 729121) (lf 729121))) (node (node (lf 774704907479523460) (lf 3375457) (lf 7748524331441874059332) (lf 774704907479523460)) (node (lf 7583703081) (lf 9372026940224896368670) (lf 7583703081) (lf 7583703081)) (node (lf 130305886822541) (lf 141300398407748) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 6125057700878335901710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 981902379597906006) (lf 115456640663634) (lf 1237015)) (node (lf 855785096552530086) (lf 8855392030659290234956) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832804051) (lf 6051162634893771505672) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 7453223278585886048278) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537361549) (lf 6198817661073102192664) (lf 10537361549) (lf 10537361549)) (node (lf 4228341815) (lf 738678858970333196) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 9224173752363426136072) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 7748515301152875118618) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852209157) (lf 3424565) (lf 891803993603883046) (lf 40133852209157)) (node (lf 12416524455) (lf 8043537107742221467678) (lf 12416524455) (lf 12416524455)) (node (lf 12101460473106039078920) (lf 909817295487451172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1712289) (lf 7748515293456293724172) (lf 1712289) (lf 1712289))) (node (node (lf 25840603750407) (lf 3482023) (lf 9224317900536851087428) (lf 25840603750407)) (node (lf 168229171789875) (lf 9372026947921477763116) (lf 168229171789875) (lf 168229171789875)) (node (lf 114912858300615) (lf 1098987169387544646) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007367613317292) (lf 9002758783581515202574) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782161559) (lf 7379400270195359711248) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 9372081013107238862932) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 7305550239107557474312) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 801723204426416150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431767) (lf 7379535382582227583000) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 1157559254048997388) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 909801898902110216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 1062934181837635610) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900803498022609028) (lf 3195205) (lf 1125991174495911974) (lf 900803498022609028)) (node (lf 11879686309) (lf 7600878300367170224158) (lf 11879686309) (lf 11879686309)) (node (lf 50032947060747) (lf 891803996489564198) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443547845) (lf 8707809035685718540300) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 3244411) (lf 945864780781600838) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 9372026952319524274228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436416017) (lf 111059332415562) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 9224254820455253835790) (lf 16846332147) (lf 16846332147))) (node (node (lf 14564139161) (lf 7379472327789397770256) (lf 14564139161) (lf 14564139161)) (node (lf 12685107355) (lf 134151224172660) (lf 12685107355) (lf 12685107355)) (node (lf 999917878962077846) (lf 9002686722688942260232) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727731888189) (lf 9002920917566147346454) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 270367) (lf 7526983236581629083676) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 909815644944941070) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 6051171644292049518604) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 7231925407792333471780) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 9463472261) (lf 3391773) (lf 9224281854147646013476) (lf 9463472261)) (node (lf 810742502202318980) (lf 7896026204447548293148) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857246212) (lf 1157559254720086038) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070879) (lf 7748326142271943819276) (lf 14967070879) (lf 14967070879))) (node (node (lf 80999653353768227677749252) (lf 3277139) (lf 9224281861844227407922) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8043708244528061857822) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 1062947379399721010) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 9002686725987477143566) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147957893) (lf 927848737165393964) (lf 9224434997425697816650) (lf 12147957893)) (node (lf 65424633159703) (lf 8043699252721969889338) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771796639938) (lf 10805493870) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664461525) (lf 1062927585304739854) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 102265185861787) (lf 9150512881256066826256) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107757) (lf 88519813742600) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 7453232287984164061210) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 801732000519438374) (lf 2617434119)) (node (lf 22542605918217) (lf 8043708243428550230044) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 141297579835418) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827033) (lf 9002758782482003574796) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453707908) (lf 3490145) (lf 891820486278299716) (lf 918828892453707908)) (node (lf 11879702673) (lf 8855355982071061905448) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 1126007669787672644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 7453223274187839537166) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238247673863) (lf 5756068777307456864272) (lf 1099008059236008044) (lf 30238247673863)) (node (lf 855784546461073558) (lf 9298140910026889052236) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771141) (lf 7305541231908302716936) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393785) (lf 6567788570245471715350) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12684861581) (lf 7526983234382605828120) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 801729253753634828) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 8707745983091911983112) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 7453376403172240179226) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 9002920926362240368678) (lf 40134926016521)) (node (lf 12416524425) (lf 9371720695450234617886) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 1157554857613033508) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 7453376395475658784780) (lf 1876163) (lf 1876163))) (node (node (lf 81605370723237347941498886) (lf 3277173) (lf 107760059269188) (lf 81605370723237347941498886)) (node (lf 133603213615283) (lf 8855355985369596788782) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439662223) (lf 945866983227408458) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574799) (lf 7748434229762512535566) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117659959230615) (lf 6346391609265000529936) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416524441) (lf 9298239996915272777818) (lf 12416524441) (lf 12416524441)) (node (lf 103366625961301253300994070) (lf 639585921259388936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204713140459) (lf 882787997719232534) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 105014032031895) (lf 8043699234030272217112) (lf 105014032031895) (lf 105014032031895)) (node (lf 499761) (lf 1157562552583929868) (lf 499761) (lf 499761)) (node (lf 9224362949183415074970) (lf 945830695921139720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 84670315085850) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 7305793456577180106802) (lf 1006739467)) (node (lf 11611185293) (lf 7379535385880762466334) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360156401674) (lf 1062940782329954342) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 909383) (lf 1062926485256241164) (lf 909383) (lf 909383))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 1062958371093446726) (lf 82209907429036952849072136)) (node (lf 134702859460787) (lf 9371846809433940754486) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948559) (lf 1157554860700041298) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 891790798927478798) (lf 16846315699) (lf 16846315699))) (node (node (lf 32437673631771) (lf 9150368766067990708240) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610995) (lf 725157614459142152) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901719) (lf 693629116787933192) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 945838393039405078) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 1062938032275816462) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 7305550241306580729868) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 9224173767756588924964) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 882795694837497892) (lf 90119)) (node (lf 29140078370853) (lf 8043537106642709839900) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1157559254183215118) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 9002650696090946486284) (lf 16980353181) (lf 16980353181))) (node (node (lf 5033385995) (lf 3539273) (lf 882803391418892338) (lf 5033385995)) (node (lf 130304007577741) (lf 8043618172535514284062) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226456770) (lf 1098969579348983846) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15369576617) (lf 1125976880844750860) (lf 15369576617) (lf 15369576617))) (node (node (lf 97316511015049) (lf 3539325) (lf 108859570896966) (lf 97316511015049)) (node (lf 16443187381) (lf 9371873831031705026614) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 1157559258746617938) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 8707773007988211138574) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673615371) (lf 7600878292670588829712) (lf 32437673615371) (lf 32437673615371)) (node (lf 16845856947) (lf 1157515273314795528) (lf 16845856947) (lf 16845856947)) (node (lf 8120901705) (lf 7231862342004387381256) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 82471291830294) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 9003074047650059616292) (lf 11074117765)) (node (lf 1368103) (lf 7600896313666168111132) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 747686059164614682) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966972575) (lf 7231862344203410636812) (lf 14966972575) (lf 14966972575))) (node (node (lf 86321394720901) (lf 3539285) (lf 1062947375977168946) (lf 86321394720901)) (node (lf 3288719405) (lf 8043744273325080887326) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 141299190513714) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 6567734522651896659982) (lf 1941613) (lf 1941613))) (node (node (lf 14295670941) (lf 981891933365026870) (lf 9224471026222716846154) (lf 14295670941)) (node (lf 101717107957911) (lf 9298140900131284402234) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995625029) (lf 141303619698804) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618382004) (lf 9224470993237368012814) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 141296371941384) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 7231925392399170682888) (lf 52232909905947) (lf 52232909905947)) (node (lf 140754602934462) (lf 7231925402294775332890) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 22541129293831) (lf 3162419) (lf 9002893904764476096550) (lf 22541129293831)) (node (lf 97318121824421) (lf 9298140883638609985564) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263121064130) (lf 1125988427864424474) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810641) (lf 7453286323483111211020) (lf 1810641) (lf 1810641))) (node (node (lf 43431850270731) (lf 3309933) (lf 9002920942854914785348) (lf 43431850270731)) (node (lf 11879653521) (lf 8043618180232095678508) (lf 11879653521) (lf 11879653521)) (node (lf 61028331806735) (lf 1157554859894734918) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 738668412133474318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256632915856673923078) (lf 7895891089861657165840) (lf 134148338385006) (lf 10256632915856673923078)) (node (lf 8120639541) (lf 9372062994310682837068) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 630578722541502472) (lf 16443482325) (lf 16443482325)) (node (lf 16712114361) (lf 747680008897871894) (lf 16712114361) (lf 16712114361))) (node (node (lf 17044242358287) (lf 7527046284777389129752) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 909815644810723340) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 7453376393276635529224) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 891797396534116378) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 945847189132427302) (lf 79791760605869319544422404)) (node (lf 12483674284) (lf 9150368773764572102686) (lf 12483674284) (lf 12483674284)) (node (lf 14027399365) (lf 141298250989604) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 891789699952721932) (lf 1941733) (lf 1941733))) (node (node (lf 95668115996815) (lf 3424633) (lf 7748542346939895201862) (lf 95668115996815)) (node (lf 133053390700723) (lf 9372062977818008420398) (lf 133053390700723) (lf 133053390700723)) (node (lf 999913480378695822) (lf 141300801060938) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111225898279995991998988336) (lf 7305793436785970806798) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10330573028833030774792) (lf 7895918111459421437968) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624059232283) (lf 9372081028500401651824) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631495) (lf 6124994647185017716744) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501134010) (lf 7748524306153106620438) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 122606218043535) (lf 6198817663272125448220) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564861) (lf 1157515273717448718) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1098953083654619144) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 7305658340891777351716) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 9002902910864219226148) (lf 1089541)) (node (lf 1315079681179164676) (lf 9297933718055750565916) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1613893) (lf 1157562552718147598) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 7305586270103599759372) (lf 6376087583) (lf 6376087583))) (node (node (lf 15944059559941) (lf 3260747) (lf 891810590136778802) (lf 15944059559941)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 1053962173398212802) (lf 141298385207334) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16711753897) (lf 6051207674188580175886) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 1126008766682021958) (lf 7674566190327676371080)) (node (lf 9002857885867424759972) (lf 8043744286519220420662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1522266157846528083) (lf 1157562557281550418) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407238955171892) (lf 8707809036785230168078) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404224882845128286218) (lf 9371765723749927010320) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124085) (lf 1157532865501102088) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 8707601867903835865096) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 1125982378402955286) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 90167873224740) (lf 1006706695)) (node (lf 100067236446375) (lf 9150422815860589019164) (lf 100067236446375) (lf 100067236446375)) (node (lf 8412634141899923931268) (lf 1157532866709061658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761937) (lf 9002749775282748817420) (lf 761937) (lf 761937))) (node (node (lf 112710479093893) (lf 3359067) (lf 1125997771565678642) (lf 112710479093893)) (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 1062957275004371012) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 693632415322816526) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116560313417880) (lf 1144026468625399884) (lf 1062964968700084306) (lf 116560313417880)) (node (lf 100617327796375) (lf 9372026963314640552008) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 137449758998646) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 693636813906198550) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958042) (lf 7526974227183351070744) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12684992669) (lf 725162012774154252) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 801715507845021704) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 801725403986542618) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134925950983) (lf 3309875) (lf 8707755006783841157158) (lf 40134925950983)) (node (lf 97318121824393) (lf 9372080982320913285148) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 882795697723179044) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 9224173754562449391628) (lf 2105561) (lf 2105561))) (node (node (lf 43432789811215) (lf 3408241) (lf 945863681269973060) (lf 43432789811215)) (node (lf 32439284441139) (lf 9371864818334892130348) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 141300532625478) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 7748380186566983991310) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777044239291965446) (lf 6198808649475800924176) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 9298239993616737894484) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587207) (lf 6124958618387998687240) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979483) (lf 7231925400095752077334) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 7527091320773662916632) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 1157554856002420748) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 891787500929466376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 909811795043631130) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 1062940779444273190) (lf 110512261177481)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 882796797234806822) (lf 14564270217) (lf 14564270217)) (node (lf 16443613413) (lf 9002920912068589207564) (lf 16443613413) (lf 16443613413))) (node (node (lf 113261375897743) (lf 3539321) (lf 909835984299442246) (lf 113261375897743)) (node (lf 33538661834789) (lf 8855355988668131672116) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965261) (lf 1157559258209747018) (lf 7583965261) (lf 7583965261)) (node (lf 16175177905) (lf 882783599672721422) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715094462601) (lf 9297870661063897497616) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107379) (lf 141303082745889) (lf 12685107379) (lf 12685107379)) (node (lf 999917878962176198) (lf 7453160220494521352200) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9372076526007534436538) (lf 891795197510860822) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8191210140627843104910) (lf 6715326497336932417564) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 1157532865903755278) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 9224470989938833129480) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 747687705479266340) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 2483134469) (lf 3293467) (lf 909817292064899108) (lf 2483134469)) (node (lf 125905692598437) (lf 8043591149838238384156) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918762827780) (lf 891801246972297238) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967070935) (lf 6567734521552385032204) (lf 14967070935) (lf 14967070935))) (node (node (lf 42334217707533) (lf 3162451) (lf 909824988646293554) (lf 42334217707533)) (node (lf 11879702695) (lf 8043699237328807100446) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 891810593559330866) (lf 42336231399437) (lf 42336231399437)) (node (lf 136354744303784) (lf 7305586271203111387150) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 10537345157) (lf 981891931754414110) (lf 1062960570116702282) (lf 10537345157)) (node (lf 30239992635415) (lf 9372062982216054931510) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 1126029660020228204) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 9224317870850037137422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008792731) (lf 7822320286348798918672) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 1157540562082611208) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 9224110701968642834440) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 9002749782979330211866) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 1125990074984349732) (lf 1543626759)) (node (lf 1384489) (lf 8043681221830785957916) (lf 1384489) (lf 1384489)) (node (lf 5839069255) (lf 1157540563290570778) (lf 5839069255) (lf 5839069255)) (node (lf 1056849) (lf 7453232280287582666764) (lf 1056849) (lf 1056849))) (node (node (lf 918820095555379332) (lf 3408225) (lf 8707755023276515573828) (lf 918820095555379332)) (node (lf 7583703057) (lf 9372080983420424912926) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 1157559257807093828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 6567779558648170446862) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17044108140551) (lf 1144031966183538774) (lf 1126015363751723090) (lf 17044108140551)) (node (lf 855785096552530070) (lf 9371900864724097204300) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 134704470319301) (lf 6124949611188743929864) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 8707601875600417259542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861595) (lf 6420178589958019465240) (lf 12684861595) (lf 12684861595)) (node (lf 4228341791) (lf 1157515273583230988) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 7305793433487435923464) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 882790196742488090) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134925950981) (lf 3359031) (lf 9224263840848648126502) (lf 40134925950981)) (node (lf 11342766217) (lf 6862963501421172195358) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614661) (lf 945846092506480676) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 882782500161093644) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3506545) (lf 1062957271581818948) (lf 43433863667727)) (node (lf 168229171806259) (lf 9372080991117006307372) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858267791) (lf 1157559257941311558) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 747675611388231694) (lf 8523751535) (lf 8523751535))) (node (node (lf 118209782210711) (lf 8043483056850111528976) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 9298239994716249522262) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 7453124191697502322696) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 9002812831175090257942) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550798358) (lf 8043618169236979400728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516157) (lf 88520082243596) (lf 516157) (lf 516157)) (node (lf 8191345281055680184474) (lf 9002920909869565952008) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 9003074042152501477402) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294115631236) (lf 3227973) (lf 1098969576463302694) (lf 900812294115631236)) (node (lf 11879686285) (lf 7896026205547059920926) (lf 11879686285) (lf 11879686285)) (node (lf 1486237360290627659) (lf 891803994342080550) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547813) (lf 945832894944395276) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3277179) (lf 9002956972751445442630) (lf 44531361882121)) (node (lf 12416622771) (lf 9372080995515052818484) (lf 12416622771) (lf 12416622771)) (node (lf 7583965201) (lf 141300801126474) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 7453376396575170412558) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822190145161576584) (lf 7527046280379342618640) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845873339) (lf 137449759055994) (lf 16845873339) (lf 16845873339)) (node (lf 999917328870719638) (lf 675614718815289352) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 909809596020375574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 7822131141761518780444) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 909805198712061966) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 6124958620587021942796) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 7453286336677250744356) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1122437) (lf 3440925) (lf 8707809048879858073636) (lf 1122437)) (node (lf 1026919682631073957) (lf 8043600157037493141532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747322053) (lf 88520753332246) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 693631315811188748) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000833945388945089052676) (lf 3293523) (lf 8707809056576439468082) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 8855364983772758523934) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 1157554858552557618) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941739) (lf 675618017350172686) (lf 1941739) (lf 1941739))) (node (node (lf 14295441541) (lf 981891932693938220) (lf 1098989367538335818) (lf 14295441541)) (node (lf 93694038668630720082395158) (lf 8043708259921224646714) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089990970819895490) (lf 8658010222) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664461493) (lf 1098956382189502478) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119857371906203) (lf 9371873810140984098832) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107741) (lf 141296371875848) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 747672312316477448) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 7748380193164053757978) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764917767) (lf 3424553) (lf 801732001056309286) (lf 4764917767)) (node (lf 26940786647049) (lf 8043735265026314502172) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839052807) (lf 1098966830100152346) (lf 5839052807) (lf 5839052807)) (node (lf 1827025) (lf 747674511876603916) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980976582788) (lf 3514795) (lf 9224263857341322543172) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 9371864816135868874792) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 1157562556342026308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 7748371179367729233934) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830433718279) (lf 5829855753602429288464) (lf 129750291824748) (lf 47830433718279)) (node (lf 3825655861) (lf 9150666036628746534988) (lf 3825655861) (lf 3825655861)) (node (lf 14564368581) (lf 7453115184498247565320) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445950812216) (lf 7231871356900223533078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345229) (lf 7600770210677578252312) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 1157522970164740108) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139035) (lf 882780301137838088) (lf 138003542139035) (lf 138003542139035)) (node (lf 3195139) (lf 7748524308352129875994) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 909818392113397798) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 7379481342685233922078) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 141298250924068) (lf 14027399367) (lf 14027399367)) (node (lf 1990891) (lf 7748524300655548481548) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044522893318) (lf 3309941) (lf 1126007667170328644) (lf 81605370723245044522893318)) (node (lf 133603213631667) (lf 8855364992568851546158) (lf 133603213631667) (lf 133603213631667)) (node (lf 999913480378728646) (lf 1157540566511796298) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129856700463) (lf 8707664921597154050062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117659959279767) (lf 6715326490739862650896) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622825) (lf 9372026973210245202010) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 9002650693891923230728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067229371) (lf 9002893895968383074326) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 122606218076311) (lf 9371864807339775852568) (lf 122606218076311) (lf 122606218076311)) (node (lf 466993) (lf 725162012908371982) (lf 466993) (lf 466993)) (node (lf 9224371956382669815962) (lf 945830696458010632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 1125984577426145306) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3211591) (lf 7453367409167124955186) (lf 1812045835)) (node (lf 15906218149) (lf 7527109338470707314718) (lf 15906218149) (lf 15906218149)) (node (lf 1486237360290619402) (lf 91266847391777) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 909351) (lf 9003074034455920082956) (lf 909351) (lf 909351))) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 9003074066341757288518) (lf 82209907429036952849055752)) (node (lf 12148170917) (lf 7896125297933001785398) (lf 12148170917) (lf 12148170917)) (node (lf 14027448465) (lf 115456103563297) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 9002902898769591320590) (lf 16309182643) (lf 16309182643))) (node (node (lf 50029859676187) (lf 9371729694952907980816) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 1157503178686709768) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 9002704737087451774984) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 1062931982814380054) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 1157554856136638478) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 7453124193896525578252) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 7305793448880598712356) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 141837671120900) (lf 3424537) (lf 9224254832549881741348) (lf 141837671120900)) (node (lf 10773132750418941878276) (lf 6862963500321660567580) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1630403) (lf 88520216461326) (lf 1630403) (lf 1630403)) (node (lf 9298154428528259072156) (lf 639588120819515404) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9814001127880497659915) (lf 3162443) (lf 9224254840246463135794) (lf 9814001127880497659915)) (node (lf 130303739076749) (lf 8855274911780210950174) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300482) (lf 1157559255793827878) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712081609) (lf 1098955282812141580) (lf 16712081609) (lf 16712081609))) (node (node (lf 97316510998665) (lf 3359103) (lf 1126008766681956422) (lf 97316510998665)) (node (lf 12685058213) (lf 7896161326730020814902) (lf 12685058213) (lf 12685058213)) (node (lf 16174948497) (lf 115459526410322) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 909805197436993550) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859659787) (lf 7896026197850478526480) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001260109979) (lf 747686057956655112) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 7305649318299359805448) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527069) (lf 1125982378402889750) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 1062939679932645412) (lf 13221601413)) (node (lf 30239321546759) (lf 7822257242551085383708) (lf 30239321546759) (lf 30239321546759)) (node (lf 125907840311429) (lf 1157516374034399258) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587295) (lf 7453223273088327909388) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743109) (lf 3359063) (lf 1062947376514039858) (lf 95117487743109)) (node (lf 3288719377) (lf 9371909846634584522782) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 891820489163980868) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 7231817309306648477710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670917) (lf 1144021519950659638) (lf 1126010965705277514) (lf 14295670917)) (node (lf 101717107859607) (lf 9371927876426256826426) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 1126034055449444385) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 1125977980356444174) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 33537051025421) (lf 6198808653873847435288) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 1125988426656464904) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 7305712368694143107080) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 7748434236359582302234) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338247) (lf 3195187) (lf 882796794349125670) (lf 40133315338247)) (node (lf 101716168335525) (lf 9371927859933582409756) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661167575234) (lf 747687708901818404) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105565) (lf 8707664920497642422284) (lf 2105565) (lf 2105565))) (node (node (lf 17043571204103) (lf 3342701) (lf 909834884787814468) (lf 17043571204103)) (node (lf 16174686377) (lf 7527172396562072010796) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 108859033698337) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 9224110705267177717774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777031044749778950) (lf 8043465042451602014224) (lf 1126034055449444462) (lf 10256777031044749778950)) (node (lf 3825541145) (lf 9372081008709192351820) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 5534662808028219293704) (lf 16443416773) (lf 16443416773)) (node (lf 16711884985) (lf 9002758787979561713686) (lf 16711884985) (lf 16711884985))) (node (node (lf 34636696870935) (lf 7600842268271616311320) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 945844441829752844) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 7748524298456525225992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 9224263834251578359834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454789) (lf 3440961) (lf 9224317884044176670758) (lf 92918464454789)) (node (lf 15704899756) (lf 9297942726354516951070) (lf 15704899756) (lf 15704899756)) (node (lf 14564270277) (lf 1125990077601628196) (lf 14564270277) (lf 14564270277)) (node (lf 2007269) (lf 9224263826554996965388) (lf 2007269) (lf 2007269))) (node (node (lf 113260302041231) (lf 3449251) (lf 8707773038774536716358) (lf 113260302041231)) (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 999912930287337614) (lf 1098989367538040865) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323012656) (lf 7453367389375915655182) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10268893321) (lf 8043492064049366286352) (lf 10268893321) (lf 10268893321)) (node (lf 34638576115739) (lf 9372081032898448162936) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631447) (lf 6567716504954852261896) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034555501002938) (lf 8707754997987748134934) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7010483411371519295630) (lf 6346391615862070296604) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564857) (lf 747686058359308302) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 74774710435848) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 7453232293481722200100) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 872488965) (lf 3195163) (lf 891802894092255268) (lf 872488965)) (node (lf 1315079681447600132) (lf 7379481341585722294300) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734412161093) (lf 725164212468531222) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 675616917301673996) (lf 8523604055) (lf 8523604055))) (node (node (lf 42332338626565) (lf 3293515) (lf 9002902918560800620594) (lf 42332338626565)) (node (lf 61026184060943) (lf 7896107270340352737310) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1125991177113255974) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 6124994650483552600078) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 7674638256168252850316) (lf 878304192388087836) (lf 945866979804856394) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 185823237144659) (lf 141303082762348) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641320661) (lf 945833994456023054) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10404368998033204142090) (lf 7379535378184181071888) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124077) (lf 891801246032773128) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 738665113061720072) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 7453223280784909303834) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 1125990074984284196) (lf 1543577607)) (node (lf 11678318759) (lf 9297996768450533867548) (lf 11678318759) (lf 11678318759)) (node (lf 8412670170696942895236) (lf 891801247240732698) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 738667312621846540) (lf 729169) (lf 729169))) (node (node (lf 112711552835717) (lf 3391835) (lf 1125997771565744178) (lf 112711552835717)) (node (lf 7583703085) (lf 9371927861033094037534) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 1157554859760517188) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 9002704740385986658318) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116560313385092) (lf 963883583041880142) (lf 9224435001823744327762) (lf 116560313385092)) (node (lf 105015642742935) (lf 9372081006510169096264) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 141304022384758) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 6125057705276382412822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 8043483061248158040088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 725164211797442572) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 9002812823478508863496) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 7305793443383040573466) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271621) (lf 3326259) (lf 891803993067012134) (lf 13745036271621)) (node (lf 11879653543) (lf 6862945487022662680606) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095364) (lf 1157532867380150308) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777825) (lf 7305793435686459179020) (lf 1777825) (lf 1777825))) (node (node (lf 43433863553039) (lf 3441009) (lf 9002956971651933814852) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 8855419034664868462636) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61028197523471) (lf 1098987168514752545) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 8707610878401625505806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985504407) (lf 6715317483540607893520) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 9372026969911710318676) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470535) (lf 6567680476157833232392) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979451) (lf 7305712376390724501526) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 7896026202248525037592) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 88520082178060) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 9224263824355973709832) (lf 138003407855771) (lf 138003407855771)) (node (lf 3449251) (lf 945840591525789722) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 1098969576329035814) (lf 110512261243017)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 1157532867514368038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 909804098462236684) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3187075) (lf 9224281872839343685702) (lf 1187857)) (node (lf 64324987412517) (lf 9371864822732938641460) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 111058593857569) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 9002893891570336563214) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393353) (lf 9371657637358869921808) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648923) (lf 17247879201) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917878962176150) (lf 8707538817509052563464) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072701) (lf 9224263832052555104278) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 6862900449926877265948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548473) (lf 891801246435426318) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1125974681821560840) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 747687706016137252) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 4630618117) (lf 3326235) (lf 9002920925262728740900) (lf 4630618117)) (node (lf 99517145063557) (lf 6863008536317934354460) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459208065542299652) (lf 88520753266710) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070927) (lf 7231817308207136849932) (lf 14967070927) (lf 14967070927))) (node (node (lf 42333143932933) (lf 3195219) (lf 9002920932959310135346) (lf 42333143932933)) (node (lf 11879702671) (lf 9371864810638310735902) (lf 11879702671) (lf 11879702671)) (node (lf 59928551710733) (lf 909824992068845618) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549610152) (lf 8707538820807587446798) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 12147990681) (lf 927848736896958504) (lf 9003074068540780544074) (lf 12147990681)) (node (lf 65424633258023) (lf 9372080996614564446262) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 1157562559026380908) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 1062927584767868942) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194837147) (lf 8043681215233716191248) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 1062938031873163272) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 7231871349203642138632) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227999) (lf 738675009203240986) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 7231925408891845099558) (lf 2617368583)) (node (lf 26940786663461) (lf 8043699236229295472668) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528711) (lf 1062938033081122842) (lf 4899528711) (lf 4899528711)) (node (lf 106390194915959185433296928) (lf 8707610877302113878028) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828891648401540) (lf 3440993) (lf 891820485741428804) (lf 918828891648401540)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 107762945015876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 7231862345302922264590) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650343447) (lf 1144046259834699888) (lf 9224471030620763357266) (lf 30238650343447)) (node (lf 828762948696850582) (lf 8855401037858544992332) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14295916741) (lf 6567671468958578475016) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 738672809643114518) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345243) (lf 6862900447727854010392) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 747686058225090572) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439131) (lf 7453367386077380771848) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 882790197279359002) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666230281) (lf 3408183) (lf 7748542329347709157414) (lf 22541666230281)) (node (lf 11342749833) (lf 7527046288075924013086) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125765) (lf 1157540563961659428) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 9002893890470824935436) (lf 1925349) (lf 1925349))) (node (node (lf 81604190059559036492267526) (lf 3539313) (lf 9003074065242245660740) (lf 81604190059559036492267526)) (node (lf 102816619602099) (lf 9371756733043346669614) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439695047) (lf 108862456643654) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211023) (lf 7231925395697705566222) (lf 7584211023) (lf 7584211023))) (node (node (lf 100066162573463) (lf 9371648630159615164432) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416622745) (lf 9372026971011221946454) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 7748272096877392019464) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 801723204963287062) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550765582) (lf 7896107267041817853976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 141296640376844) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 909801899438981128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 1062934182374506522) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652502148) (lf 3260741) (lf 9224471006431507546150) (lf 900812294652502148)) (node (lf 15906250925) (lf 8043600158137004769310) (lf 15906250925) (lf 15906250925)) (node (lf 12175256455500821782538) (lf 909818394999078950) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15369543845) (lf 9002956940865608237068) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398537) (lf 3309947) (lf 945864781318471750) (lf 44533509398537)) (node (lf 134702591025331) (lf 8043618185729653817398) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448525) (lf 1126010968322555978) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 7748524301755060109326) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 8043555114444149587984) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 725156514947497992) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 9224047651573859532808) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 8707809041183276679190) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270361) (lf 8043492070646436053020) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 945844441963970574) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 6567680478356856487948) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 7748434241857140441124) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11074084997) (lf 3473693) (lf 945846089083928612) (lf 11074084997)) (node (lf 1026915284316102788) (lf 9371765730346996776988) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112713432342661) (lf 141297311465494) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 693631316348059660) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017446539126980612) (lf 3342675) (lf 945853785665323058) (lf 81000834017446539126980612)) (node (lf 12819226767) (lf 9298086841542593069086) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 97867340300338) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 9224047654872394416142) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295670937) (lf 927848737702264884) (lf 111058594152522) (lf 14295670937)) (node (lf 93696104730989123407855654) (lf 8043735281518988918842) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1089990970954113218) (lf 17247944814) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664330421) (lf 78073245319182) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 9372026932528314974224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 1098966828892192776) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9002758780282980319240) (lf 1794139) (lf 1794139)) (node (lf 140204578693311) (lf 747682207921127450) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4765048839) (lf 3506473) (lf 7305793449980110340134) (lf 4765048839)) (node (lf 31338833158153) (lf 8043744272225569259548) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664488512367419398) (lf 1157559254988521498) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105567) (lf 9224119711366920847372) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3539297) (lf 7748542345840383574084) (lf 1171471)) (node (lf 11879686313) (lf 9372026945722454507560) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 909835981346619425) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 8707601871202370748430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 6198790635077291409424) (lf 1126029657402884204) (lf 47832447000599)) (node (lf 3825655833) (lf 9298239989218691383372) (lf 3825655833) (lf 3825655833)) (node (lf 16443449557) (lf 7748263089678137262088) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710259286072) (lf 7305658333195195957270) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14832607389) (lf 8043492068447412797464) (lf 14832607389) (lf 14832607389)) (node (lf 8523341855) (lf 882794047046451212) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 9002893888271801679880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 8707755000186771390490) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 9224281855247157641254) (lf 79790579942186610048679940)) (node (lf 12550791341) (lf 7527055295275178770462) (lf 12550791341) (lf 12550791341)) (node (lf 14564270279) (lf 1098968479837356068) (lf 14564270279) (lf 14564270279)) (node (lf 1925315) (lf 8707754992490189996044) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3342709) (lf 1098986069137719364) (lf 96217938927759)) (node (lf 102266796671155) (lf 9150512897748741242926) (lf 102266796671155) (lf 102266796671155)) (node (lf 8191291231262545068174) (lf 1062960573539254346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 801718806379905038) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 6862900443329807499280) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9372081016405773746266) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 639585921796259848) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067032763) (lf 882787998256103446) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031887) (lf 9371909843336049639448) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056825) (lf 1157507577135939598) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 1062924286232985608) (lf 6241869909) (lf 6241869909)) (node (lf 3358987) (lf 1098962979393536026) (lf 3358987) (lf 3358987)))) (node (node (node (lf 5033271307) (lf 3342663) (lf 7748515314347014651954) (lf 5033271307)) (node (lf 12684992653) (lf 7600896314765679738910) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 91270270533670) (lf 120410416455883) (lf 120410416455883)) (node (lf 974919) (lf 1062926485793112076) (lf 974919) (lf 974919))) (node (node (lf 79724190736521) (lf 3441021) (lf 1062958371630317638) (lf 79724190736521)) (node (lf 134702322573477) (lf 8043699250522946633782) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 115459526344786) (lf 14027432137) (lf 14027432137)) (node (lf 1126034063570387122) (lf 891790799464349710) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 32437539397643) (lf 6715425569931664982032) (lf 32437539397643) (lf 32437539397643)) (node (lf 16845889723) (lf 1157507576733286408) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 693629117324804104) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 1062931983351250966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 88520216395790) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 7748272099076415275020) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 7453367401470543560740) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p36534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c043538469173115ee27a80fc889f199434e86a50f621ed458a87b716261ecc58b87a70c9a191c31f86cb0d922dc4227862b0c5e15ec2c085850b122c3c5858afb13a210742a487010232287c1ce87810ade23ec0b387cd24c223344c682b50dd1113e5b887b70f661a7436486a50f621ed458a8b170f4e1934323863f24ce1c04381870516162ba42a4811f024a1034253841d13a2287c57d81f70be20e7422787cd103623ec0d6877f02ee175458885ad0b5e3372227c7b10f6e2c4c27887b5162a0d2c0fb87a70c9a18fc402888111c60584227873f026615642b78b0ea4cf1a943d887b5162a1edc58987b3162e1e9c328840107fe499c50f81f50be20e74932878107ba0d241a588fb12062adc4e887cd0fa6233441086e9036213c427a808915f626340378112a4cf1edc3d9869d0d921b2c35287b10f6a2c5458987a724ce1d0447188e511d61f343e787d311f6233c405926b13a207dc0b2804124c22634936c2b509ea1ba2935c7b30f622c5c3d38119022e2c2c57485e924d30e5c3c0526786960d144e8811715d149961ce85f10e821e04471926391fa23ea930c65108020ffc055811296e32dc492f525d8032497420d525f8f6a1edc348525d90f6496e419820ea4b320c492bc8b110f12dc63db87b30d3a1b2c3d887b5162a2c5c49383fb24ae198c37e91ef15d21c1434e87b70f661b2c1418b70a4af1bd433152558faa2032927c06b001549361088690a49717c40d84cd58cf234625b8cb7119aa1ec449386510c9a002c00e802b174232d4237844d15f52dc63d8892700162dc45e987b10c8e0fd420081c1143e19441ff801d0056044c926898d01262c0425b84d901d20a749254b7182ee1ec43db8b130f662c5c4938b710f4e0ffc1fa924f143e17c41ce81ad10421f4c48187810d4a1aa45619253a32e0a2a927c7b10366494408a924f13a149463d889270015493e5e987b10ca210041ff83fb003a00a45d08113249a263402b8ab704ba0a74904524d980a1ec4328840107fe2e8408880f11319492e0148c870f620ffc1fd8c61003a2e8412e823b156d492637d838705c9491e041847885ff19d437b82fea48b144c44dc007113623243e05243870e066a920c1d9033948fe00380650f721f6647787d8a47b15a4224523b8b52144291cc7b70f6a00641059237846a1a4291ac7b70f661a743644a0d857e084412e439b87360e4c1c78a0c8737281c1cd8a2ea467484c433522189fe4882908d211036148c61f6863f03d948be335821ea41b18dc906852aa45b2144179522b84560a8a914c1fd07460f0420152278cd608824dac0cf019a26d2910c41d08dd487620284f90c2e488490e865508fe164c2185225977e2f042015223883a17ec25b52218be617d421849c7937a032c4e3521f90ca0f8a90ec4f9243a1952217c405085d487622b84dea437093c19c52198c36068290bc7d5117d48561158330a4271f3c47252118c6e206c47e88b4a3cf479c0d5484191fa2102907c1fd0c0602c40e0520d916a482e47e88a091771f4c45d8636920f242448347fd91e21ff2904c23304b9408e81185ab2035481e47e8850a40b0f041e18232a4071444900c193113220464708810a3ff19a421751fd853609aa8fdc6990da147e61bd83290df60b928fbc6990d9947d65da8bb30805319e6338c69080547ce0ff91df0c9a100a8f8c1b105e620744738852a3df08441d3830ca3db1a648f5c6650cc547a61d382bf0805079e0fd81e6a3cf20841f187d310d50c0e203800a848f0c0c1238220a32b144c8ca87fca3cb0bf409451e38cde198a8f0c6fb0cc5477e0ff8174a3bb132485951db880a002a8ecc1fb078a079a8ebc00d0015475628891d388f647464458898a39f22c447b51cd8d42198a8e5c6a30cc546ee1ce91baa39323843f751c7851a46fa8e2c4090015470e20486a309191e763d4860f0f394706205800aa37f1a848df485f9212217a8dfc38504d5110e2038442a37b1ea43ce51bb8f5617c41f181b110ca46e647e881aa36f1ebc37391b587c6234446988688f87000c0c988130f86223423e51b391fa23328d8c89911e7238447951af84f602ca8d6c6750cc546ae48488a68893101c22448c191de23028d4c66b0616088a3ffc8c90ffd469e3288647001600848d2c01b097d468e328840107fe02ac08751a1a2d611f23dfc7bf000d467e2a5919d861e057241dd16910211f1600387c70f891f2e3e5883aa33707140c980dd101e1fb647887eca33315a40ae51978052002a8cac8f1112d222e470888aa327006410751918cce3462419c7cb1065460e3db87b32305463e8ae8894a30f1edc3d99186a2a7001c8a9820ea31b0b4c8bf8510913b22c444e518b812a2f328c4c8c91135461e13e86caa30b11643475183894e1b228c0c51305aa45fe44e88b1109945f66928527197145ee013800aa2f300a40985177862e0b528bac84522e723bc414517185de0b4a3f0c8ef0fc145be3da87b30a721c82425c8c9109545b623d916b800e222c8b4c8e10f7d459e00c820a85ff1ed43d982ff0e4545968af8416a2c722c44475161892611ea8afc88722bb23bc438515b81fe03a28acc41d0969455e1069155800e454e41488ef0f7121f6478887ca2a3197c32e914f8ad2147a8a6c6810cfa347a5adc6ab0d5a2d6a41bc8f1106d) (ReplayFast.packedGroup 6 0x1ec45a084f5056a07e405e808904061ed45a287b3168e1e9c5778397068a0bfc4ee82f310a2214c3e687cf0fe6219440e80f907c61cc49258a388e6302fc3da87b30f6210040d9811924620abc54b81cb187d0bfe3da87b1168a16241a287b3168e0e5c3db8b4109ea0ad40fc80bd0112080c3d3863f08020fb417988510f9a1fcc402886501f205841f180bf026607440f78a96842f194420083ff00da044a05ec44f0f6a1ec45a287b3168e1edc5a082ff15de085c3988211017a2b3451c86a91a2204943818b348e6319ac92f42178f620bfc1858aee817b1ec417f8aef089e1ecc5a387b71682194420083ff0422085c12b8acd022602f44cc43118cd61edc3da824b0d210bfe3da87b1168a0d143d98b47072e19ac3db8b410ca210041ff83fb07da23a417f869104ae092c0898333133201bc0fc82b509ea1cc46528c8d0cfa0c448db48e98f621ecc5a387b5168a1c144744927862e01ba474c66b0f6e1ed4348824b190e19f468c48d184321a42394c4170e4b496410546d3903623f440246cf8fa223422bdc6d30cae1b3a227c66524690ace00d828a817b069413686a9012202f45e642af8e52196439241d38cca1a3a0d7c01b001502ae00f800a80df1edc3da87b30f621e9c58b8b13162a01bc57d84f10b0a02ac4e881f7069606bc56182af0d521ba446787cf100e05940e980890f6202ac4e8806f15f6194420083ff00820164089898c83a71ec43db8b1300de2bec27887b5162a1ecc58b81af15861aa43d382af0dd223443e888b910d2233c3e78807119a1f3440d857b089e34443828ae9015627441a581f705661614092816103a6287a0d7c7b105661ed458a87b3162e249c0d7870515d2114e093800a835f1ec43da8b15015627441a5857b0f6e2c4c0378afb0b0a13c422787b3162e1e9c32886471a221d0435388e916021f444418b0508a606bc20684be960b1ec405589d100de2bec020805924c22632055c2b30f621ed458a806f15f6161422787b3162e1e9c1ff83f516162c1408f811915d2287c1cb83450e8202ac471828b0f9a080c9164b0585661ec43da8b150f662c1458b4b0b8af60acc3d887b716261ed458a844f0f662c5c56186a91a222c16382811f15d115ee3db87b500de15ea0d7c0890f621edc58987b5162a01bc57d858509e21e9c1a5874111ca1f3c05581f70fea287c054898d056a03f2055c0890f621edc58987b5162a01bc57d85850f662c5c3d39265035e1a9c4c680ab16010ace3d8806f124e0acc01591fe85671ecc3d88b170f6a2c5458587030f6e2c4c0378afb089e249c328864705662c0425f8ab71a221aa42748ac2956f1edc3da857b8cce1a3a159c6a7081e32ba037c44f0f621ed458a87b716261ecc58b892700de0acc58086a70af62c2c3818d1114f232bc333869100261ca4390823505ce1bdc64e82d1108a0c2c3dd8c5b1052083253cc673110300ac218457b8f621edc58987b3162e0acc58086a700de0104227865108020ffc5828113179a263404992510246287a159c44f0f62249c328864711021ec43db8b130f6a2c541598ab70692113c3d98b17124e1e9c328864716161c0c2c085e90e82238c3e688a114f21aa4561852b081a15ea53cc7b30f622c5c3da8b1516161c0c247844f1a22199c58842b38566113c53c8d11091e194432386851622107458284be962301bc225844f0f621ed43d9864d0c7e1ca439082e70dea1bdc6898cfb193a0b4442287bb10e22c446578459198a15b42a98b0e9623004c20b4b058f62249c3174a79889e1ec43da8b150f662c5c49386510c8e1c0c5858881883a12fc317c02300150ace22787b10f6e2c4c3d98b17124e194432386a915860acc2bdc4bf09d302bc00541af8f661ec458b839d0be21edc58984f5056a07e43da8b150f4e10043a088e311ca1f343e7881b0fea22dc0d780f90c6e05dc0e680bf246229e2159c7b10f662c5c2bd87b5162a1e9c206841d16161c0c2c085e90e82238c3e688a10a55074e09987b30f622c5c3d3863f08020fb42f8839d0c6e06bc1f181d302ee07ac53c406f889e1ec43db8b130f662c5c328864700de1aa43538ac3160215ec159862f097e022405580b1131a287c0fc82b50be20e7427487f30f9a206c0d8457b8f621ed458a892706960d144e88ae909db046c00542b38f621ed458a8b0b0b021ecc58b87030f6e2c4c03786a716021aa4561844f0f4e0ffc1fa874111ca1f3c3fa82b324c22e844c68667056a1ca4274924d05150ace3d887b5162a2c2c2c087b3162e1c0c3d3874111ca1f3c3fa87b7162601bc3538b010d522b0c22786510c8e0acc2748469097d13a604480ab131a07e42bd406f889e1ec43da8b150f6e2c4c3d98b170f4e2e642318469056613a446787cf11ca22040378b0b0e0616043a0406f8f621ed458a844f1732220423184690f6e2c4c15984e9119e1f3c41e8cc509da16244e8806f156e1a0c120488186920d2c55b806f13a113b62278b9908c611a43d887b716260acc27488cf0f9e23944038b6d0f6a2c543d98b170f4e1d0439f870511022ba40b1811f13a113a622787b10f6e2c4c3d386510c8e18fc37484ed09d213d45808b05131a12fc07f84e485670acc15a8ab700da2632440c133089e1ec4326863f08c633142b98559161d18be22787b10f6e2c4c3d98b17083a)) (q (ReplayFast.packedGroup 6 0x2acc0e481c7236e2d3c3d887b50f6e2d8c2c088fb02661ecc5b2839d0be207d45b687a70ca210041ff83fb07ea0fb400e811323e622844cf89e10f9a0d2c4028865116a05941f180f70c6d46de3d887b707da18fc099840103d62acc326811d13c2469e09c8b57189314542b74b358cda12fa4ccc39d0be21e9c323863f0e0219cc8db8b3491f71ecc3d887b716ca17c491687cd0f4e1ed45b188fb13321a945808af3073a1e043818b4f024e2d024ccd22d0f9a206c92591a70f621edc5b683f507fe26641458ad30c8e194492684bb08020244137899f021e1a8c133829d229a31228d3c7b10f6e2db41fa83ff13320a2c5698651249a24dc2008bcd0122267c8d38112a49b26645b687b70f620ffc1fa80bd249a0a2c569882901322f32926d22d0f9a23ec3d987b10f6e2d941ce85f1126e1ed45b187a70d4a2c043c08af30e06114c5a749999332007c5a24bb9897620a405e42f38e0a0d141794999a45a1f3440d87b30f621edc5b285f103ea2db43da8b630ca210041ff8113133e49343828af3160a0244569821113321ec43db922d0f9a22845dc8b4ea49b1edc3d8922d0f9a22845a788fb10361ecc5b2839d0be21e9c3be87810d4a1d2c3d887b70ca20ffc2008b6d0226267c3d98b65073a17c40fa86470c7e2c140d6809302ee02f425f85470a6e175c68285ad16b922863d887b70ca20ffc2008b6d0226267c47d88a110361ecc5b2839d0be207d43da8b630f4e191c38185810f021a94582852b0126103425f80bca4971ec43db87b316ca0e74919c5f1245d2ee618887b10f6e19441ff840116da044c4cf9233083a02f4049914d177148ce33587b10f6e19441ff840116da044c4cf922d0f9a23ec40d87b316ca0e742f887b516c61e9c3238691245e02440498ad3017a084425f8af30d4a2c02917c1f5036148b63d887b703ea1ed45b18805245a27842c4834b02c148b63d887b7245a2bcc49b84eca45b20143d887b70f6a2d8c91689e1245e16045a787b70f6224dc53c522f8f621edc3da8b63068a1ecc5b2870511c61e9c3a0522d868a07d42c48160a44f07dc2f88b04926b07dc49a51f1873a2c528dbc7b50f6614d437a8720a2df0f8c0b188671a23239c4034cfb90ce0f8a670c7cd11c61d0266ec6690d1d331691983e2993b07dc0b280fd18b7201c47387f4977b2d3c0928af297332d5c09f806e96e3194432386ab22de19b433984b496db008c5a2485d8f661ec43db8b650f6a2d8c3818705169e047c57947d591da0c843ea885c968b1edc3d88b41926e002a59ac5d70e961df258ac7a70ca2191c40d88fb160a1e040448b138d4a12fa405c8bd10152c463db87b50ca21934574846f03a52c2e0a991de960b0e740d84b018e0a49a257dc6370fef201c47388b68fa31f443fb4aef822a002a412c90910492ba62028acd8056002a561c4050cde220249ac1650da606c2355c9350d561ed43d9865b0cc21c8249ac0bd0f6e1ecc3d8864d0c7e14e435584070cb6197c49b89390d921a9c6628cfb0ada344c2a98934957b199c3914ab78a1e45fc16846ab91d21aac50fc01d001526360b3815a91d3101447446ab8d56249e326865108de2ada355c0bd0f6e1ed41fd83ed080e199c348868f046a112c91a88d1157a1aac65c898d06220ccc4938c6e931b2b0c65748298f6e1ecc3d8898d143e2d92355c6670f6a1ecc355872308a61c82355c235017a197435582e7061620a4561c62f10f30ffc1fa828b131a2772414c3ff07ea2e6462d8013041a20a43dd884505a60d8400582690f8f008c14546ab8dea1bcc32e82350f6a1ecc15785210d562e6467d8d170026106443887bb112a14442cf85a909163382355c0bd0f6e1ecc3d8849b1586006420c88790f8e20c4355820a958718bc8cb8bb4957b234405e8c9d1926126c55e8bbd1896009400548d18f6a1ecc4684abd817a1edc3da87b30f62006455e8521083221e43e38831041a082c17387230dee3274355c6ab0d5a2d9255ec7b50f660abc1808c9d093618bc5de42078032081c92c8418952f044c4cf4a79823a002a51cccb9092633d2399c7b50f661ec45b3873316b1287e3558ad493bb1ecc3d887b716ca194420083ff07ea044c14589a315aa02543558bcc93a319b491a498d8f6e1ec44c649998f6e1ed434b498d8d4e1ab4569492d8f6e1ed4328864d08de1a3a474c54714f1234637b83010e452146234842c8ff71edc3da82550d2102f605e87b1125a002a227c25505ff0a7411740bd817a113c3d887b3168e1edc5a083ff07ea0bfc011828b159a1aa400e8b988e631f543fd42ff804601041fd83ff017a1ec417f8abd04ba113c3d98b470f6e2d04328864708020fd41458113159a26643548bcd012203c451c8bfd03820a74132819501c90bfe02080bd089e1ec43d98b470f6e2d04328840107fe0fd4011828b02262b344cc86a918b62f34102809115de048451c40bd817a009417f922f0e620bfc3da87b711a11cc617f80bd004a489a17fc0bd004a1ec43da8b450f662d1c17f87050e062bbc59a8211024a02ea17fc0bd004a022410187b50f622d143d98b4705fe26643988a39017617c41ce821115de0d140fa91f08e6302f4012844f0f621ecc5a387b7168202a456686a92352344217fc44f0f621ecc5a387b716820bfc1088acd0d520c2c68842ff8f6e) (q (ReplayFast.packedGroup 6 0x228c5b387cd134522b603787b50f621e9c52589570f9b0d2c3e6926c914717c41ce8781035a208648187cf917a20823e6c1f70f6a1ecc3d888cd119e1f343e7880702c218ac2c48b6723e2292a450c06f0f661ec43d389491362278c0fc84f5056a17c41ce86e923662c52432c64d0c7e21948e185cd0ade1122432c63f08020fb426c847f03de067240dc13f183d206637b866281eb101c1fa83ed01ea206c1c586f71031206e07a84070de6206635586510c8e098440c84bb097e1a8c20fc6730cc5098645182610cc503d632383f5080207043d888a101ea206c32c865d04d209ac13686ab091e107c21088d104fa22b2210c421148e28c40c489fe883f101c3288647080248c40718865088a12dc20f800a91a31edc3da8bb118460054348868f046a112c22c8729185922b645080f510361974355826b04d2194432383ff07ea0fb425d828b10ca0c44151442188422a340be8b269037191c32888ad0d3a1a8c40d48ad880e09a433188a387fe0fd433ac6750cda0a2a450c7b30f621bcc350876481eb1944323863f0bb2175c35186f504d203d4450867316692286323863f0bb21a8c2eb86f510e3101c33140f5880e46b407a4865880e1ed43d986510c8e1364243848d0cae197434d84450e42217620e84be90a7101c37a914e90531edc3d9866d0d95206e25d86aa90331edc3d9866d0d3a1b2a2bdd1b50dd110860c1817b155d049e1b4918081eb0ffc1fa89d1051501be3d887b701ea20645b6806f024e2f4a037c7b10f6e01bc5248b41032f1ed43d9812102460aba093c1270f621edc32883ff08022db4089899f1032191c1fa806f1492070449b864d174203c4602842113c201645968b45005612dc25f846f0d361364246819701cd10863d887b700de292449b8aee824f1ec43db865107fe10045b68113133e20640378a49126e1aac5d08127157e015c21041278f621edc3558819024e15ec59648198f621edc0378a490f662d943da8b630e061c145de457b8f621edc32883ff08022db4089899f00de292449b8ba100b2108657789e0824f1ec43db865107fe10045b68113133e049c2108685246910865b683f50f621edc49b83ff24a5049e05e8b6d0f6e1ecc3d88ad30af620a48c5406f96da1ecc3d887b716ca1ed45b1865108020ffc1fd83f507da23ec0998127022647cc4cf89e100de02f40498b7900b2015c5968abf0d562f4c3828af308421f4e2bd8829179910861ff83f504221a14179d235051501be3d887b50f6e2d8c1ff83ed07ea0fec47d8133024e47cc4f0834b0b1219442008b6d0226267c03787b316ca0e742f882f30e062d3c40c9223165a016407b42f38ca22db4037864709761a943d887b50f6e2d8c1ff83ed07ea0fec47d8133024e47cc4f0834b0b121ecc5b287a724c9049e3d887b7008210845a782f313c21ecc5b285f1073a20643da8b630b12049a07bc1f501ed0bce40c806f0f661ec43db8b65073a17c40fa8b6d0f6a2d8c3d386510c8e0ffc1fa885d023e2bcc0d6881d10421f3c3e9885312060bcc3c082030d4a0a2c5dc481980de23ec0998b6d0f6e1ec432886470c7e10041f6817703d62acc0bd817d16522d742ec85d50ec221944f0885d16e214dc5e98cb519da12dc24a80bc884301bc47d81330f661ec43db8b65073a17c43da8b630f4e191c31f840107da1c0c2c0842102ee07ac559817d16ba17642ea874b0a121df43ebc8ff0f771f3c8d344218f621ed43db8b630b021ecc5b2870300de0e742f881f516da1e9c3288647035a207441087cf0fa6228c481852b0f02103425b80bd0d56126c5e9412783ea0d2c07bc1650da606b2037c7b10f6e01bc07ac937143d01be3db87b100de05dc0938b4f01ee1ed45b183ff07da0fd41fd88fb026647cc4f0834b0b1203d45ae85cd0ba21ecc5b2839d0be207d43d3864d0c7e06b440d87cd11c61d04380870515e61bfc2b782d91731049e3d887b50f6e2d8c1ff83ed07ea0fec47d813323e627841a585890f662d943d3870319c2228207bc7b10f6e24dc00585210f621edc1ff83ed07ea0fec47d813323e62784328840116da044c4cf806f01ea2d742e6800d01ee2cb402c8b79172a024c288889500561eec5c68871083503de3da87b30c9a191c2108549024e2af207ac59f00de23ec09981a516da1edc3d889370c7e10041ff83f507da1a8c8e1819d03de038c26c8267001600a400e8b11051501be23888fb02662db43db87b10c7e10041f681eb156601bc5ae817d0c1a2ec407b89e10f621ed43db8b63069616243d98b65073a17c40fa8b6d0f4e194420083ff035a206c3e68805116a059431b804101ea2a5a07bc7b10f6e0fb431f88fb026610040f58ab30c1a05f43d98b65073a17c40fa8b6d0f4e194432383f510ba06b461f881910421aac3eb87d3115a240c2d887810e961d443528b29097e0e2c33988d080df1ecc3d887b716ca0e742f881f516da1e9c328864701ee01bc4f0885d035a30fc41086ab0fa6240c3c08999162501be07b87b10f6e0fb431f88fb026610040f58ab30f662d943da8b630c9a04e409b8b5700de46dc6248b4ea36f1ed43d983fb07da14843818c3f055e0c0419a51a7914614a207bc7b10f6e24dc07b800a90cb1ec43db83ed0c7e23ec099840103d62acc32691a681ef1ec43db83ed0c7e23ec099840103d6) (ReplayFast.packedGroup 6 0x26c614e8232934703c406d47f191621fc2472c7b30f621bec472499994ea03344c3495794ca03344bd49499542032c4ce4401880219441ff81110036043a49cc5cd0919249e3288647124e09ec25f49378f661ec42e5876291eb232447a411d801604740ac48fb8ba21d8a472c3850ec92346053828a919f1a9c05e48cd810a229e2d7847c91471d5c8d88512910b1d4c3a8811491072b143a78ad090f32f6c24b8d1690cb2cec59c86a915911fbe0e2803501ba001c8b487ee901b07d41a3816488a30594228888510191c6e02c82ad01223272388c7110e36198a42ac2c1021d214630c87a490770cac17283c502ad20a628382c902210ec61d88790904313fc2fa86548dcf1ebc373415183fe05440f748078a0a043a3fbc2a90dc91f4e38f85fd0f1d1cee3d983590e2e1d22399c39d0efd1c96010866910a11b762c6861d09f219522c2c57d027205820d8c1f9012617bc0d8455b83ea0e6404881b089db1eac2f487090f010bce003883b031905d637a840b0a72147208dc34b0b1218dc3fb8160822b23443d987b10f6a2d9c200865107fe219408989a303f2046c099811513c60d2c2c4858511ce201c0b041158ca2156c3d887b307fe100443281131346228c3da8b67127201bc3d3864709da2bd40058345022a04745268b530b021c1c5e98741012623945a388e7097e233c466411b8f621ecc32883ff0802219408989a303f21ed45b3864d07f605d44f1834b0b121614473880702362cbc02c816482371ec43d9840107f619340ba89e30b0a239c403865107fe219408989a30f6a2d9c2c4834b03f2046c560805702c9046e3d887b30ca221942ad864d08de046c49c8685232e19441ff84010226191c31f83fb07ea0fb412e829d04660394074833503d613641c184b705e609922c2c7b10f6619441ff840110ca044c4d1855b00de13d415a81f9023602fc3d386470fea233c07d926d00ae1a9456084bf168e161443c8213105116163d887b3168e2b5404a87d28ab700ac414431d853a09aa08dc8fb023606563db87b508b2337208dc8fb0f661ec4200865107fe046c4d181110082118c2c2411b823620a42908821032a2f945f680190f661ec400e8023023a048c5be8bab13c6293402c80570122065e39284188237228c0ca8c051042065c47d87b30f621ed45b38939080218fc1ff83fb07ea0fb45a9870715ea0c3437e851b0ad207bc5ef8ab51052007408d8b7d13c6016402b8137165e2b0458b844104ba08ac36e4197832a2fb44518c050f661ec43268647126e2fe20cac8fb0f661ec449c84010ca219341ff83fb0e76118c08889a3032a05d40cb8151029e2c5c3998ba501e206ae3178bd6832f23ec39d846308021ec43d9865107fe04444d183ed156a032c57382a30f661ec455a873b11f619441ff840108c604444d180cd1696110441083fb0c9a06540ba815d01962b9c451893907ea0cb4115830d24be2bd432c8a7911f61cec231845908021ec43d9865107fe04444d188a30f6a2d9c49c8b530a361c1c4a480f10c5e2f4a0cac7b10f6619441ff840111f61cec231811113461164410864d0c7e0fec1f689e30ab6252402b8ac104ba06540f7856f156a065c0658b1704562b9a0cac82107f60ffc47d873b08c61ec43d989e30ca2100408889a308b2156c4a480571582097411288a307ea191c326854911060c3416580f10f6a2d9c2c4834b03f218fc1f68133065a058458b81571006201c0f6890911ce05dc42a881d063a0f541d981ab16560654526455b8f661ec43da8b6713c616241a588fb0e76118c32883ff080204444d181f9086618fc1f6850912ae04cc2b4923d02c22d640ac880303da2424453855b0c122d7c2e684e292af1ec43d9865107fe100447d873b08c604444d1863f07f60fb40f78ab5019603345738b4b08822d6409c819716fe2c5c02b833904562b02441c7b10f662bd447d873b08c619441ff84010222268c45187b516ce2d4c3838ba101e22f4c011812e8e77255c2c2c7b511f61ecc3d8806f165e13c45b385850866114444188d31012228c200864d0c7e0fec1f6899903de2ad40f988d1174205d45d289e30e7605924ccc7b50f6e23ec34786690f661ec449c84470ad2287c4a449578f661ec459788fb11461ed449c87b708021944326864707fe0fec0208111134603c402c89e302ea111c34785690cd215245a9886517822f4c2938bc890431ec43d98029104125265c688a317421ecc3d8864d0c8e2e5449bc5490a4e2d4a496c69d124f19c48c348fb8f621ecc410886511a200ac01486510f661ec4323892d0cca12fc4ee8b4691c712a405a488590de2212468c7b30f6224e450f48cd8d4a49b236ec7b30f622d2c0378ae70dba1ecc3d88b4b15ce033c60047f9917a1fe2456c2b509ea03e2451c86501ea1ecc3d88939001600ac00e89269143199c3314865804620a63d987b1104324e400547cd853a03b2391c65d0e451aae2f88b0510421e0207ac40701ea1aac56687cc903715a40ac47d38f6e1ecc3e980bc88b7101c010845b08591f363288647096e12fc34d8828832f1ecc3d8873310362d6207ac0f502ee1c0420386510c8e10041ff83f50d56002c0148197003a00ac1458113096e1a94432813311461f3445048a38f6a1ecc08e811b055d1f3603787b50f661ec43d381f7115a)))) (q (q (ReplayFast.packedGroup 6 0x497a954c2b509ea4a9e46a86e8a54b07041d4812ea54717cc2ec52a184d64a7e24480e325354a761298230a5370f3c0f64bed97d62fb432a52998df2173c28e529788961a4a94ac2bb02252c061468b00a5271df4931921ea523155c287528f8926106c23d85210b3e1472946c30f04614a2e1258230a5131f8c3df52538cd6095c2319253043e11141618ccca50f111c22e84e2a50b0bf41715283802e483a940c035241d49fe3e08813031d49f60f580eca4f70e9c15b8402a4f3124c93bc02d241d479e3b687650bee479a5e4cbc9178e100a61acc351866100a386c5270e1949d618b82d0a4cb125c2498e3299db499443a888b08f213046768448a4e70b0c3785271a4261d025ccc557173149be27d8444a4db009412b8463166949ae445847aa4d3152c22452678a42167c28852658826112c2238ced8a9633b2929c66b04ae118c34952518a1e4936225854b088d492e125822ea46b13dc271523180263602916d2090459291e2348a46a4471a4c910c2bd199948462b4923d088e13e49085217802600bc3df52158926106a908c4472306117c2e0520f8f7e33844458ac0a3ff0b548f9c84b0f8147c614687eea3df1be428e851b0ac21702428c76b0eca0f3442851e98eda1d8c1d28792a3cf0eac3c951cf86a61d228ddc45d08890cee18c82d4866f0cec1f38336a36f1be422e845f0b82460c28e85650a6219528dac59f0a3a46ce29091af9676106a8d6c5330a3946a620b8ac1958211e25bcc68116f117062da85c10ca9469e3b5879307ca1e928c5d1731609461e29a851aa3071be428f4101820202ca8b4c253045d453e8ae841699db143c44c88951116457423c8ac10825338659d841699bb094c193823099b314043784ccd89f61bc2616c47d17f347442884bdf8a1e00b444d4bbd849e08ba5dcc6f311412b562d58ad497570c645a04ba19136143a5ccc31b007605325cac449088e1304225916508f12dfe22a84448ed3116422247678ed219743b3442b805610aa582c23b1609291e0108a4696fb19e47f64b798cfe2db25b8c01115a52db633c904e96cf152c5ac4b658ffa05325b1c2ef00222ad25afc82707c52d7637d8b4e96b311642234b578d261a3c1ae8b538b1e1d225a7c4050cd2198a5a5c167003a01da5a3d15f08f12d1600c80111b2d2d0617782d0967745740034b3581fe01d2597c23504612cb60b38070965700b43e24b298f8a2c9e42682d0962b0d3c19a437786ee2c5258bc50302212c561c08402860f0c1c1114b138eb2198a122c245045d2c46078809e960b00441054b01861e08ca57ac47d15e7152c577c4c108912b9e2d58445088e13042a58ad588fa47444704ad3805e1f12566c3af0f252b0622584c108892afe01680f1001e1efc3f1809e957b0bbc55ac2d1156745d41074a97865a08ca4e3c6fb065a0b924dac0150415107e20286f3083d23be20388ee9213149c28748fd82ce04aa1c3c6fb070e0b8a478c50f231e106a477c6f32359239e0d981a091c316ac28948db8d9e22ca228c58708a123660fa921091a707d48f3471b89e61c6a08dc1f702351aae0fa86aa91931eac93248c3936a271a45fc1f5237520362c1880c8fef1ebc3fb458583ee1612399c7ab0e6522f63d68b00916307d4582486f86aa47a2430c34f24291d063d687408e7f1eb439f41ad83ea06b23ccc7a90f311e6e3d4879a8e7b1eb439e477b8f561dea07ec1f901f903e60fc80f88dd31ebc374416583ee05920b0c1f702c1058e0fb81628efb1eac3be47818f561e023bcc7ab0ef11dfe3d5877e8dcb1ebc372482390de208a413c8bd104d1f2643087c8909f2184427481790c2205a400c86110011fa643087e88fbb21843ee4815916220523f3c8b10fcd224e46988929153239c454485991ce2162457c8fd115d021e48480869173232446d48139192204a45bc8e111851f8e47087e28fb723c43ed48b591de236231bc8bf0c6d22ce45c863690d722dc31b4869916a18da3efc8b30c6d0f8e43583e28f7321a41f140878fbe021a003c7b9000d1f263e480068f7b1ef40034a79880a45ea0eac1f303a903ee0fc80fa83af07cc0eb41518c420542428c7b110a11f4e3d987d287631ecc1d8485584022152403c201100d238e01388e289db0e5c2764a65805246a2456c1f9115929363d7926c910310144404a4b8b264882506c3551419292601291ae948f10148ff4a3186aa47ba123c029048d044e1008112821b0804086410b8402042a088c201022110b6202842c821f080408741c183fa0702244c409091107be0fd81ee83d707ec0f546f18f6e1bc2215c405085510c620284308a37102c28d451988161462214c4050851111e2038446888b101c222451d8816147228fc40b0a3d12162048484891b102424644878812121a245c409091527fe34d91828f271ecc3c947a58f621e923a4c7b50e9107a60fd81e883db07ec0f647a38f621e8a3d0c7b10f411e463d987908f1f1ecc3c7478d8f661e32414c20110511c96202872490cf0eb4907424184820f8c433883d91ce20f2436c3e30c6e485c436486390c60f8a4f1c3e310de21b2273c0ff016d1386273863d09c11fbe04087ee9087242442149dd93ba333433c8cd893c30a2c13349dd8cf619fc68f48e58d422392447c757239e223a4e8c69d050609a23e0c7c1000d) (ReplayFast.packedGroup 6 0x298a625c92717cb277426c8c0097af195c3f5848a97a7173424547eb924e1fac21184d913b9108e328864700da1964493847f0a3a108c25f89e10cb618fc1f681ef033a02b400547eb8fd627725e0ca8314da04fc4db47eb93c2249c23f848f0982195c32d865909b2306461d8c01006a0714040867704ce0a3428e800b01ba1484211800d0fd632cc8ae841a951b1d3454646778cb601b41ff83f50cee2f02493c657176a122233bc6570cee249a5dac65b00da1944323800b084e2ed25e0c4e9051527864f0923d13b92ed601184be971b12a424449e1971a196c32c851f001611fc2e6851b0cae01b431f83ff07ea04740148023253e27825c6c56913b92e1625f848a95cf02145734b6f84f6009410f4b638ca218fc14e84e2962300ac2164969803e25a2572c40723992b8e67c849319792b862a5851295bf09b45824add8032106a4b4c249043d01b64b4806c8e530064394406d80da1edc3d986510c8e1a7433286cb05521b2254ed18f0a1d27fe271844492df00648b247fb98ba32cc6508019082e21ec427917083a70e244e8406d93fe1a6c0e98cb300da1edc3d986510c9a191c31f867d18de199492f87fb0d921b2c1158b8d091e12bc13689b11782210c5f649378df224da496c4490a2e470a0e9c7b70f6a24b422581d2925b1a6c3db87b312de1994136869b0f661edc36484af125a123c54e8bd118ba005c20b887b106648e256bc23522cd2a7633c848f24be08d4461cbd711863192533c67d190d298e19a823094c32f443ca8bd693d31dcc690499d81021f124cdc89d24ae266a286c5270a19266e2938419249a1432036c06d13ba101c4bec69d23d525ee34e828304cd25be33286ca92d7498c43440d583360294072406d80da0354442c6e10db201ba06ac9dd032a27744428233061e035403687b70f66196432e86cb04da25ac65c896d196a19643db87b50f2a32f437d868f0622118c6498c4f16c62e324b6c6f3197a1e5465c496b93ba2214117823301aa1edc3d986590cba1b2c3da87b1022a2b944b58cb5050603d24b5c7010e0a2b5c16c8a3092d306544ee488580da1fde33e867919191e9e1c4826a88271e5433e8c8c877b19f46374217832a32f206ac7f70cb21ecc3db865d0d920ef425780d50d9609b424789dd080e4aac10b841304fa1e9c4428447046a112c005924f001a105c43a887b0fc620cc8b38bb517ca2e144abc07b1621221693085690dfd104e95587f7110a08cc3fb830f01aa1be432c87b30f6e197436486cb077a12bc11a806d04da123c3da827d04d60d8420988cb88961a3a209c8cb0826252633c8d0891972f4c63088c3802e49644da44138a4e104c43d8833109e459c16a8c4a910b1edc3d986590cba1b2c4ee83fb07da0ccc13e87a6842f136407482170889210e03d8abe8fef19643d987b70cba1b2c4ee827d04d60b7495587a78f6e1ed41ff83fb2412118c347479b9a121e5468647738cf234ba391c38304d50ef620686590f661edc32e86c90ca2191c25b82830d95035620687b70f66196432e86cb0d92194432380d505530a0c25b429381ca138a06ac6590f661edc32e86c9095e24b44ee86f30cba1edc3d9865900da1b2424784070f6a002c006801d052608bc11a868f0896105c43d88330e460354634429387fe0fec12e92aa81ab31943ca80f480db19643d987b70cba1b24365806d19ca27fc65984af17a2005c06a829305521a0468f42a9990608bc650826d091e1ed43d982a91a321bcc37a8d211a060ef429082af05ce084455a8c5c877b106c43d8877109e462416a88850a210aa61368c83157a0c4462e42938cb21ecc3db865d0d9201b467284af17a227fc6598017091e1bdc37e8d1f1a32340c293841b10ee46248a68c8304660cb49488c1881ab0c3c119828680db11c43db87b30cb2197436586c913ba1a943da87b10ca218fc68f806d09c630048d18287044a08cc22492610266054c0aa829301aa25ec395897c81ab1a9432c87b30f6e197436486cb0ca211c431f806d09c630048d18287044a2774119844924c204cc0a9815505262dbc3da87b10f4e1dcc26184cb01aa24f44b4896f12d625b41de834b0b120aa23b9c6a50cb21ecc3db865d0d921b2c32884710c7e01b42718c0123460a1c11289dd04661124930813302a605541498d1f0f6a1ec44cd872b13390aa615487f71196235446b89070ee50a4e3db87b111861e6c0678949077a0a9c0658a9d09ea1b94465884305251e6e5b787b70f6a1ecc3d3879b0986132c4ab80cd069616245318a67056a1b9446a880b1176058c2f880f113d202c45e8479b8f6e1ed43d987b10f4e2b8c56e8ae115be13d415a86e51196235446b890714c20d2c2c48613077e1dce4f188bb0ee61e6a930c64d0c7e0fec1f683350dfa15ba143d2611a3d01b6238828700d949863408c82850f27743db87b30cb2197436586c9080e0a1c27489dd08e21edc3d986590cba1b24328864716b212da143c9dd0f6e19643da84410d1d01b64ee87b70f66196432e86cb0d921114143822f01d201b4930428793ba11143db87b30cb2197436586c90ca2191c1ff83fb24be065423184b7050e0972959c249045d1c8e3db87b50f66082c106826d05ce1c8c36552b18ec6348292cd259082d4abe34d84af091127fe33789fea55b1a6c24452ab8cca)) (q (ReplayFast.packedGroup 6 0x299a571c3ff07f60fd41f68bc911ca277420384e700de4734350826907121d845718bb083332774273819503312b8e2d5870295c319e46504ad1880e2b4256dc52711e12b460378acf8df24732564ca37152a05ec58d4a598b9e067252ac9e714b2060c52a4a678e56310a47dc0ff00e5230e350838904d119de48181ad8f9e06b2209c4070c5d100618189dc835701b40d58677080106ae0d584010ca2191c03689dd032a12d420980bc83571004328864700da27740ca84b5017a1e5418881ab18c902f647d80bc8e071edc3d9870315922b443538ace83570c44533806f0f6e1ed4347844b0d2208d44ee819509ce06ac0448497118632e2533c26f0357277420381aa8e0709b43db87b316b61c0a200cd1f13ba065465987b513ba1004328864700da065425a84e70f66124c05e8a670ca2191c03689dd032a12d42738401092602f43da87b700de1a443478adb089608d462e87290d521cac59e4adb86220a1a55dc47d09822b842244ab180364702533c72b168528e618a82d08f4f1a843d349e1964a05ec52248858ad2147a432c06d15c6345a396c72d16791c0e3db87b310c906661ff83fb07ea0fb43818497244a124c381406f80de1a140cc470380da32bc24a8bcc842b0cb40ab419983320854273cab119c90ef600d84e6842b239433481990cae194431f89dd088a138c3818267053a0a1c1de866714ce19440cc864700da19a425a8493017a1b5410a47038cd601bc4ee8445098223943348667046a196c32c86570f661ec41ff83fb04da221412e87031a3231746599167092620c44169163116e11d4358859f0ee24ac2442c06d07ea0ffc0d7828a8e0706645b186690ca20664323806d096a2d3444242158ca20664323806d0cd212d432d87b70f66085459f84530e05221605e87b7110a1b5456d48e580da19dc68748cfa2e60832396c7b50f662d0c3548aca842b1edc3da87b3167e2cf43828aec822b16ac288406f842a01bc08a86d50f661edc03788cf1692277447287b70f662ed459f86690f661ed43db8b61022a066451c86970e5a11045aa406f919e2774472866b042a066403687b70f6a19443238669096a1a5c2318b3300de2d3459e8abb1662110459b872d18ca2e9411d89e119192d360cc867914712cce32881990c8e01b425a86a70daa02f2558c67919e9296e042847c93c32d8c11748cf8cd2233a4bac019082d233e32881990c8e01b425a88e5042a2784467897493c31b7c08a48cf8db6233a4bac6df00dd2396036867704291fae00c879b8a4e10623b9c84b05a11c0e3db87b5167a1c0c5994219836602ea10ac6590cd21edc3da86510332191c03684b519ca343c6598493017a199c68c86570f661ec468f914d0e56320c5a18b3d045e1dc43548d211596097c3b241998ee61e6c0cc8d2100da343c10c87b50f6619343238d1f0cd2199c65985491a32149c3b881150e562d420ccc657033209b43b986590f661ec43b2914d11ca0d8412f8c83194208cc187822f05aa08d410a884518ba45cc105800d0fe110060368d0e83331dcc10c865700da191c31f8d0f13ba09a43348cb30fd61fc44ba848f093612242458bd109b2175c2008199017125d63f886690ee627740368d0f0cae194432383ff004600a400e8bd1097e31745ce811304de12244ba84d901e230023f5c7730cd232cc32b8267229a1fac641829d0fe230ec6008081133701b46878023005200745e88c5d173a126c1378abe901f008c3f8c65b00151e6e3b982191a051dce10c87f10ee6203c4cd8773101e08643a5879b0229203e3b9880f0fe2199c4f086a90ee201bc3ca8d2493c3191c333864d043219a42a487730f6e1ecc08a87950daa45f45a641278b5a049a4cdc6670ee23412493c023036604c2357c6d50d5d203e3b987f104321d2c40788fb0f361e543db87b30c9a191c3338d250ee219a465c85490a4e1b545a648fb80de1a9c08a480f8cf2342440786671a49203e3b886b1118a495c334866b1972319400c852708351dce40786570f621ecc32c87630ee5203e40788fb0432191c31f88e50bad23ee2cf82190cb2195c3d987b10c8e18fc40785d70eca0d8433388fb0cf2329247dc9dd0cf219a43358d091a4a32e4632801922e2266c426480f8fd61dca3f8c06d0ced1fae32c86570f661ec447d4423836612fa10cc2190cae24dc3b9821900da108c33bc6791a25108e49389dd09b2108c32b893704321fac4f0863f07da07bc3d887f10f2a01bc08a86a70d521dc433380bd183630fc0e2867714b51fc649389dd09b2108c32b893704321fac4f0863f07da07bc3db87b3183e310c0e286671a4a1dc408a86d51561108e32b842317a51fae0368bfd181a30243ca81150ee2199c6024219924e2f9410c8bd70b3e195c3f58bd313c224dc0368d0f1832348461d8081038a064c40a88f70eaa1dc48c842198432195c3f58bd3124e13044f089370cb619641b0826904d609b413d8c191a4230ec62e8035010207141b48ca105c6002c173800d041e0a3406e87f11061098604080352335086662580bf124e2f5c2cf86570fd62f4c26089e1126e196c32c806d1a1e30646908c3b006a02040e2821906c2064c40788150fda23dc06e8755051a1dc413382611a31086632b89e10cb201b41ff83fb07ea0fb4134826b05160a8c10c821505c6) (q (ReplayFast.packedGroup 6 0xdbc19a4d1388c611124b2c07100ee141442a494592ca04dc4a24b4d807213245a687be9a1f0b1415c80e898b70ad427a86e68aeb0d2c2c4816318b603ea2b8c5750c7615c2686c34b0e79159e37e8d0f05ca47641e281ed0ace3432687c6fd07962ccc0f68d0d8c36147a684c5ad0a213416119823105c20b941e182b906aa0bec07a4d038b26162c2234cf98bb6176430b8cf58aca1122672c6390c8a138a66ac50f197b463c20c4cb988ae111a3e9c3ab0fa50a8615080e5079608ca65ac4d9091132ce1978232995f15542874ca58492007c335924b044225a4650c23107920d340364c9386a208c2646c27b04d1321e3c687930c7217dc3d2876c98470a5412f8c22990709a4135827904e60a6c07a4c6f84960d4c1184c6984be492a611c24b04ce09a4945864d05360d346114c6784f6099c134863f0049319615d80e1021d31862938a6098bb09ec13e84be98af1a8c1e883c704d5313e3518c4b87920f041354c4987a22f6a621c7670eda1bcc3c94c3f8d4630ee24491c3184f111422482878c2a0a1a602c495082d3006310929a804b009413d8b6f180230141114c23873e03d260fc5a91859306e4b5877c98330a341334c0d803e494a602c39f180930261c481a0980b0ae407a4c0184f600945b7835504452ff631081ec897b007c12484bc8fbb1f740314be58bf6065225ec21f074e088225cc4bd0c8a12e23eec7dd10f52f6e31187a497af0d6c0ab4b9d8b522e7259dcb3b06392f462a98ad4979b172c8c14bb584d60e841334bb184aa08ba143c58d050d2e96266847c973b11f45c2d1d10a252d8e34e866296c30e240d14b5b85022d561ba826896a321d45a6c88b248d2d261418023016d2d0e252845703292cfe3518b3d84d62cee117826707820d3c5764b3784d62bb41334b3387960554598c62103dd2bce1e5862509c2138c0f784f902aa111a578c6a304d12bb615f83a101e92b2e10081ff15952b8e5db821517592b2e00f8aca842b07ec0ff821495c307ec0fe8ad18706066a565c24900e12afe10081fb13d1299e01481fd03fe4792530ca09083528be1c285d693d30a74072496d83fa07fc4b68521004604aa4b6c1fb03fe05642a5850f113e1f244b689e917d128268c7851093d3020c64b807b17762776204862e9337462c41a496d926e0a74635867d193d25268ae8974926f08040fd80e491cb32543418c6a91a300ac09548cb83fa07fc0954879840207fc00e807090df1bf428d48658c021e3a420c62103d120862c587fb8c3a06523fbc5cb09151f1e37d82e28f6f0b0446841978032065a3dac6fb05c11ece08987b18576099a3b0c58b189118ce31586310c661d3c1db929284e32104138472d894e4ab2381c703012602644b94703941202544a946dd8d0a198a369cbb90f251ab60dd8655804604a2328c6d302c11936335821c8c8f196c348463f84ce0f0c13445c18bea17ec28e44e7817602d41608110880704c4095835723bd0ffe01a87ed0ffa0374579814c80db01b493d43fb80da46da1fac06d24210fb603691ee86ef01b42e0431180da0dda143c06d1041085e03686dc842701b490e420780da21ba0d5c06d24510656036865481eb01b420140bd84ee099a037c06d04ce08bc1198277069e100a036c0bd01ea1a7c49b81ab01ea01bc05e8409239a01b410b8c43229a32341038c0901021bcc4ee87b70f6a1a3c0ca8463089632e48be8ba5002600b459d841880db03d403780bd08124734379806d19a9081e03780bd081203d48e689dd0d3e0c7426c8761238501b61098ae1017a03d434f806d06c209a4136806f13ba45343db87b50cf21a443478195190608d42258cb30622149c62e82ef040d01b607a806f017a10248e686f313ba1a7c8a68213126e01b43db87b50f66193432383fb07ea19e4348868f032a343c6418235089632cc2a483110a4e317418687fb05de081c3568af0842f03d405e87b30f6217441c48766842702f407a869f081201bc8f041ab9292340a07ac0f50fee0a1c07ac0bd0812002c0d5865d01ea0fd4133822f00da0ffc10987c681eb02f40d5865d081201b41ff83f50016008c07a821704d103d64ee80bd0356102400580f50dfa008c32e806d0ca2191c31f83830bae06545c240f581ea277405e81ab0812002c0ca86ff017a06ac32e806d0ca2191c1ff83f507da00a4011828b097e09a45e9838a81eb277405e84090016239414e8311004627a407a8a6109ce300403d802b133632ca273c1ab13d21e546048c6504de01ec015801d12da2e9424d8abe89772784556440182fa28ba10bc311051506ae05e840900de472a0ccc4d9091902f620080bd0356277410b80bd03560ffc1fd83f507da06640148c66833302f40d5802317b60664472826f09ce12ec39444e780de1edc3da88ca897701bc3db87b5246d066605e81ab09ce01b4432802710f102f64ee840103322b4405e419980da194432384bb004e12d205ec40100461004037806d0f6e1ed41ff83f5017a0a2c1098690817b066447280bd13ba101c273806f15c6299c13791cd0d4209a41c487610e061cb45658c230b56315a396c7b70f6a1cb2565c6a104d20e248a684e715da16ac1888c2694cf239405e87b51596299c576c72b1a11299e47287b5159602f427389dd080e01bc8e686a104d20e243b087030b56) (ReplayFast.packedGroup 6 0x112450740d18c821f74284864f0ade167c06080d10892251418c867f1929251633f8c1481a3192432087dd0a12175c0fe81fb0b3e03440cd820103f60d844f48be917ba228e2ab9180827f199c1fc83eb10320cd2062c1fb03fe055c18788a311c6192432087dd0a1210240fd81fd03fe0014001859f018a0cb45dc81590bae152c0cd8361230225b2062c66708120fe41f588190665030628481fb03fa07fc4e98c07010231045708ca3143202046208ae10c9e19041fc820103f60fac0ff856f066a307406880c112ba03144a2813f1279030610081fb03fe03040a1894492bb07ec0ff89bd027e2a62068c20103f603444c280c114e5034610081fb018a03444ae48a3840207ec07387dd0a12193c32083f9040207ec1f5859f114601ec0408bd5175e2b845dd8a510ade0cd45d6855706322662528c1fb03fa07fc50cc19b06c2055c0ac830f0a964602451c7dd03f607f42cf8ba9180e01f45f085d11816228c0cd408b80fa2f845708be9180e1424327864107f208040fe83eb0ade2f7419a85570632022a451c36117fe1e54451854b0aa611245f748e391c6122410081fb01ce10244ca87dd0a1229445d4808114322eba528c7dd0a1201f403d8be11433174457086fe941f1a046394a038d0619fc64548e38912123c10081fd11c629244e987dd0a12193c324854907f207f41f981ff141e300c0408a031879283e32483f30fba142432785490c820fe40fe865303fe167c4ec8bed010230ac501cae113e30c3409649d9800631824ebc67d199127065dd807b17d126563298649169e198c33284be8fbb1f744e08987132927063ee89c100fa01ec4e549c193821f745d4808112e5274e10081fb01cd26564e0820103f62654040807d13a62ea24cac9c10fba08040fd8973132a01ec4e589e913ae17344c049d78fba27044b9807b139608040fd89e90d0631e24cac9951985274e4f483d6930f08040fd84d901cd022e4c3808b1435272e5fb85cd17c126664cc8b02938327743ee49b997fe19e460349ab988219e461c49958b9a30ba4c7ccc90cfa31ca4c1c23b0e5126063418c2492e70fe41f983fd07d62f242e68bae92a730bc2268b808fbb1f7410081fb03fa254c5f9807b01022f146188a4918a6066c5708361192e008c10081fd03fe02cc136897305ce04a24b9c00312c125c610081fd1069258655982d292a71f7410081fd00fe020c5d48bf70816254c41a807f01062ea4329864922f612d24a9c08300fe2ea410081fd0506008c05948d38cfa2ffa41ac023016920ae22680488fbb08040fd80e70c82194c55f84dd080e1d8431787dc903719f461c47dd80fe0b3a3b0cc770cfa338a328c1fb03fe206a1ebca0f176d0126011804887ab344467d419787aa0f5c328922e81930e743be40c3970e1a045d140658dee0b82024c20103f601244b081fd13e220d40328a6f0ec2234c528822b14ba03945d480c9018600ac5df800d07f20fcc1fe83eb005247d40fe81ff0f92001c43d917c80931d8410081fb03fe065c09a8bad02ae1f7441a801d16ee00b40248ba912e208ac07247dd83fe07ec3b08197026a2eb40ab8201018e010c5d48b7701ca01e411582cf9a422eda0cbc76100562efc006801d16ee254c41a80651056089416788d30fba2b8c5dd819723fd1f761f583fd07f20fcc01491f5003a2ddc00681fd03fe065c5b887c9106221ec8a642cf803a2ddc4a9806500521d84004800d0402260c4c787dd1302114c4ca85eb0b060b3c16b8bba859f08044c183eb07fa0fe41f991f505960b3c42388450fb645cc031820f068e0e64917881d1a22058409983348fbb00745bb883500562efc014800d03fa07fc173812d0a4225cc3ee841892e70fac1fe83f907e647d41008235045e081412f897291a708040ff823500ae01e45bb48738982039a3b0c1ff03fa26ac0fd89b9105601944e58761177627642cf83f907d62f5419a81590a9646045e385690cfe2f0a415c1fb03fa0d840bd819b175d1d8641a89d9044a190410a8ae317aa21cc3b0882a90e707fc4eb84470ab22f0a415c1ff00ca272c0fd89b903fa04b416b89d302f607ec0fe8ad1175d019641a81fb03fe0c3c0ab8bad105608cc1468b2f00c920ae0fd81ff028204ec4dc40658052019400e8b76832f030455f8ba880cb00ac5df83eb07fa0fe41f991f503fe07ec1878157175a20d4006864f0c8207f441587db00ca018c09b833f027e2a3c0cb820d10622dc455f8ba9018a1fbc0418baf178a06742e6856e832f00340ff81fb061e055c5d68b6903fa0b9c1ca812d0a42065c20c82ad10f61f2455f8ba9018a1fbc5d788d303360e0c1898bba905707f40ff882b10e6453241ac02b177e00341fc820103f60fcc1fe83eb03fe2edc501807916ee00c401491f5047625c452889c1143220d4114830f026e055c5d6483583fa07fc41c883524ae45f68b9914d88320834697c5211a4b0b9c0964a19840207ec50c49d983fe07ec4dc81fd033a27640be8bae94330a3406580e51751283e3418bc294070fe41fe8029003a09724a9c04107f208040fe83fd03fe254c4d580571406283c50c822b0052097250cc1ff03fa26ac0fd89f102ae286409b8bac941f07f40fd89f10402254c0728a0f01962ea2690c68117a9319627e8c649a3f0d541a682309a3316b42894d1781ea))))) (q (q (q (ReplayFast.packedGroup 6 0x306a369c17f125207ec542888303fa0fcc32487a90f562dd421089e10eb61b4a234c17f23b21e5c23481ff13aa07f45148201132207ec542888303e20fcc32483fd07c6487c67d87f910162aac931883d1632469455c8057101a2c7c452879313c21a1c2f8873304862c8410184f50d5203f45628089051546960bf91d90f2e11a48d251d983f62a140fe91b1877e1a123cbc1fd02fe28a40fd8a8507e619241ca839d15d61e5c4f051a583fe2754100899103e20f8c555868d16312aae4058587236d2296380871513c217c43be44698402264415882b515721a24590417f910608040fd81f1121a11a40bd839112ce05fc318862b0b06161c2c48aa315222aac382836b10be278c15882b514a61a2c554485f83f60d1c3468a5286d7193c1fc81fb120a1d24380871506d51c160fd81fd0e0905fe0fd846902f607f40bf8a5310be1a121eac34707a9217e4868347040207ec0bd8967072207c43d483b707a905fe0fd846902f6243444191b102fe0cfc1a5834314ee2aac53586890e3e2aa23cbc7170f251c7e0fd81fd02f6463c210820112ce13d41c8864f03e21cec8e789bf155a1d9c3808d2d0efa240448186cf11761e5c62d417f83f607f40bf8705876e1a168c7842082ff11a40bd820103f6259c32983fd02fe0ad48d2417f88d205ec8d8820103f6259c1c8890d03e233ec68891b7152205fc3468aaa86d71df4556417f88d205ec0fd868514d62434100896703e246c41c88cfb1a220f8c8db8a910d162aa43e7886310be278c452890502fe0fcc324836b0f261c0438f8aa30bd614aa342c1f108d205ec8d8839119f63444486868502c914ae0b281b10a56010c0278ce086d711a41c8817b110607ec0fe89bf155a1ccc3be87050d521c045358a5514620b2c1b551b780b205928d8c1fb0f5e1eb4554868915551a160fd846902f6194c1fe86850f5e46963788aa88d0b11a40fd817b121a08044b3804302fe013c3e4887b00b22a4417389150722220c32781f103fa194c32483e30f9e06c456491a51546105420e8cbb096a1a1434f866317721be42a451a583fa07fc290812c948b1c5c38a812c87ab015c15883d502c911a60fe8469148629128d1c72b0f31290e32483f30f221e4c379918f0eeb1a843b6446983f607f44fb83b5121a0e4c2348a43069616243ba876f231e1d9a3bac1fd03f6220c32083eb1a2a1e8c21081fb03fa27dc30987ab040225540f8919b14820ad427a89e310da23b43ba8740a337194c1fe86f088d31dbc486918f0ece11a28c8c719147911a64418d1503fa08044aa81fb2322290435386a91592282c1598ba700b2015c51a868d14090ace10086530c9207fc159868d08d2469403842b384020fcc1fe81ff00f201cc12b82b2a32307f4100895503fe1a243438a0500f2015c5d3518f8c820fac3d2518b8d421daa441c64107d61d2c3d18882a2fb08040fd895f056a2a1a516c1fb03fa2a240be8a2c880307ec0fe8400935307ec0fe81ff135205f44db517b948605ec55549bf82f617c4556490d83f607f40ff89bf02f626ba441c64907e61d2c3c8820103f607f43298421229a34844c8917b121a0ab415a888324e62c82486c1fd145219241f9874b0f222c942f8839d03f62a1430983bf03fe275410089910f5207c48be89e3121a46f48c58b210e562c8c3438b1909e6161c436518b83e2278c46b820118b626428bec1fb150a184c0ff89d5040226443d481f1068e0d2c55c8b230d122c8427a868d0dce2c6446a8587117545ee0fd81fd084219241f9874b0f224534690865307fa1bc436a8b2096bf04dc19f8b5f03ad45360fd81fd0ea61d3c25d4d2183f607f43a6840188022a2a671c20103fa0fcc1fe828b004e02d2661cc31175e125c61b48a7869a0ce2447c08506d216bc4538795111d315e681819497ff167c2464bed856e0a2a5eec4450892112c2a58cd486df0dbc1714bc78bf207025d6c1550c4207aa597c6a309112c3e16081129607165c2a4454181021f2229dc53b0a820652571c4a709152b5601f87c895a3021456a4ab3888e13e42244aa79a3216b49004a8f891613dc2464a738d321bcc3c1876a94df00b426691a094bb224423e4a5185ce2866290813093bf0e0c57849c1881224e42e6865d0a3d26f614f829701e92666171834d05c9261610782d304da0d84134496d8d3e47a2410c4f70df2170437c9183104214724aec51123621d524a2c72d0c2e122a471c6f30cda473241ac6a307ca0dfc62b8c428fbb116433486928117022c32486410fba14242ea85d303fa07ec1c4819a818309bc4da408b81160302286c67b179d022e0458483840207ec341867b13d231fa060c6530c820304045843309c9022e3ee84830a1a2afc09f8ae1138207ec0fe81ff0b3e066c1b08835025a1484288889f109e0b54187815701162f5419d8bac906b04fc0fe81fb03360d8457089c103fe0b9c169884d113a144c2a5815901162f542ab8bac8a1b030423f89708907030423f8483040207f44c78cb50a1a2f9c03d8835176d1436060847f090632d410081fd0cfa2ffc03d8835179d04fe09f807b01022eba09fcba900fa2f82060c6a30181022e03d808a81a3149c65e850c818b07ec0ff8b0f154e04dc4ef40c18812238c062813f0c9e19043ee85090ade167c06086671772198c37b80d10cfe) (ReplayFast.packedGroup 6 0x48bc46c881d039234440b041a7841212ec2f88201132207ec54280af0d4a1904329839516421afc58d84ef01261c4c3e8889301f2127405f80cd034d1c4e1008991015e082425d839516421afc58d80fd103e06c21cac5f10f5608044c881ff13aa07ec5428791015e1a940f881fd0eb613d444191d9149a235446b86cf0ff2278455c868d231e2c6421085870c2622ca104c0fd0402264405786bd0d8e2c8458d80930bde082440f922e841308044c884f5056a02bc35286410ca61f4444986cf115a127437280bf099a069e23884e3163903f63c881fb150a05e4100899103fe275449480af07e619241ed8399034e0e541ce8ac515d62c9435e86b7164203f402b805904122ae458c870114621e3c37d86dc81fb08044c884f5015e1a9407e87f9254d082656280af0d6e2bac100899103fe2754494805700b2013c0218ab916321f14108883104121b743898c5e92d71e04277896a8af70ad427a857a92ef07f4100895514521e4405782ad056a282c35e89ec92031aec69048db89ea236c52647798f2227940578a730e021a940fd81fd03fe1aa42108a4503fa08044a889a903fe100469085e30ef224043678a4d14561a243438977140127960578a730e021e44352820103f607f40ff81830312252c4d286a908421d4c4fa89fd07261dec48086cf149a27e4344868712ee27924fac1ff03fa2912178c1fb03fa1e440578a730d5210844fb83b5121a1c040f88365229a0da438b8a150686487c90382f093db07ec0fe8a4102f62aa24cbc1fb03fa1e4432083eb0f461084486820103fe1a24343807913da22c402b805d132d27b60fd81fd140a05ec52949e180ae0d1c07e81a713c5260e100899103fe27543448687157225de03c805711632e9c5d187951735220e3c88883164512ee3c881fb03fa12ea452c17b1429220e0fd81fd22f521763c881fb03fa2bdc536817d142d20fe0fd81ff02b11b0634c86c1162520f65ed8766901b08040fe89770126282a3fac69d04d51e5e01a91a08f2307ec0fe819f13551dde20586628ea31a6c257848a8dcf1bdc18082e28dc7194c3248409080a12d236dcc2b0c9e194c4a9846f00911b4e12b821e8d5319041f587a28d4f2e1423d468584da09a2057c1fb03fa067c05789aa8c67254c4c1452b986230dc10081fd091e330c24980b91492338c61542b38f4605fe0bf87510e9e2aba0bfca8d150902be15981fd02fe02bc0c4820103f6060c4a5919b13f213d415a87af03fe269432783f907e61924295879313fa178c1c9918f08420edc31985890e9227ea319c1fb03fe07f44d2864f03e221b419f834b13da473c4fd452b856607f40bf80af031208040fd81831296466c4fc84f5056a1ebc0ff89a5110607c43808a4313fa178c1c9877d120622ec2c1858913ea27ec38c918f13d610841a18632856705fc0fe81fb0af9090e3d28420815f08040fd865307fa0acc4af80af09ea1bc454340af8ca60ff4378817f135202bc516858903e207ec0fe82b313de1794121918f0842182c45d88d50402257c54386d518b5060692a8164815f090c0fd82b302fe07f429580af030215f63058684848707ec0fe87a90d0902be0fd82b303fa05fc4d488830b0615f42c38a81150629ec8c784210d4e1a1c8be81fb150e463c295820112be19041f986530c920ff40ff868d149e015c1a380fd0fea1fe441e88d504861b9c10186db14fe110426e86a315e2310c245828b174e02bc03846a783f608044af81fd13de194c32480890126217453e452b83f608044af846989ea13cc543868714f506060bf81fb03fa0acc4f785e50402257c4d481f1117621a431b8903107e46e4905925503022a1c3448687149e29ec1a391b6830305fc0fd81fd056627bc0c085e50402257c4d4888307e6194c32486e3056a11a4380879308021ccc35386a914fa29542958a810da629a41a19227236e022442e8a7a8da707ec0fe89ef073a1b4c04492328da70fcc329864907fa0a2c25f866b04221074349452b83f608044af81fd13de0fcc1fe8709116229a4044828b040608445278057068e090a234c1fb0402257c0fe89ef07e619240648a8b0f261c5438b8a8114d20d0c1ca91b70a550ace0bf81fd07e619240ff82b30f2611a45228a2c88d307f40bf817d233618340fd918f08421ea432483f305661e4c380879118861a7c4d4834b0b12195c39c820103fa254451584f503e2194c324868f0e8223ac45d85e10bbe288c8ac8a26856708040fe817f02fa25448cd8a2b09ea0ad40fd918f08421ea4234860d1352220c0f884010ece178c68a86a90d4e281c51182b3145a0d2c2c4886d11761ddc4758740856708040fe895105662e9c02c805714421a34500446983fa07ec8d8417f82fe194c1fe84690de22c82234c1ff02fe27542348b230b120d2c369892903fa28a4100899103f62a140f883f30c921d6c4f087910f261bcc8ec81cf072a2bac38e91cc839f073c27a82b510da0f8c0d487f9101622b40e28160839f0ad40e7475b856a16241a5839d0eb6073e0e781c907c6202c0b0475b873a17c427a82b50b120d2c43681c7023511a6369817f03fe27540fe8201132207ec54288830c9e0fe43cb8469068e0d0c55c8aeb0d12463c590842109ea184c3a481ff13aa07f451481fb150a07c438087190e2e2c7c4f085eb0b06)) (q (ReplayFast.packedGroup 6 0xd2c4318cfb120e484c1c8869904e20f54210427183fa0ff41f587990e5e09c2178c1fd01f207ec4fb8791041228a41da81ff135e07c41f9864905e10d1e10481fd01f228a43c881fb13ee0ed40ff89af03e20fcc324834705e31d2c1b2878f0e021aa421087a905e2220c2c4834b24e233ea1a3c20903fa03e4514879103f627dc0c281ff135e08044aa80af068e010402b804f008628143e28831072a0e3c1c68a0b0416285435b8a0d04220c745f1439583fe07f407c89af041208044aa834700ae281402c8a350d1a220c1a587ad145207ec4fb83b5122202bc0f883e319f6209c90983910d320e541eac7590db90e56057869903fa03e451481fb13ee0ed40ff89af0f220fe40f883eb08421db430986fb03ae2d7c099833514390e460ff81fd01f226bc5028a350d1a220c1a5858907e619243c787010e810d1e10481b103fa03e451481fb13ee0ed41008955015e193c1fc81f101f61fe41a388830e920acc39d8a73142a2dd41c683e2868f07f410080f912aa06c407d87f9041228a40fd89f7076a07fc4d780af0c9e19041fc81f107d61eb41a5857507c604cc09b8139071e0e3450e8a3f1416285419a856f0d6e1b0c16c8776856707fc0fe80f9135e0d0c0cb8a14841306c40fe80f914521e440fd89f7030a08044aa84bb041217b42f48ac9147a05fc8c7876705660e441a380fa872307fc0fe89af0402255402c804f008628d4670836b883a32ea1a3c17f03fa03e451484bb07261eac0fd89f7076a07fc4d780af0d4a193c1fc81f10fe61fe493183e30ef60d2c380874911050ace8c7876703f607f43c8842102fe03e41008955122202bc4e88bd901e2287c4584271a4562872104c4bb041205fe3a5864107d607ec0fe8791097603e40bf8a28841307f407c8a2907261eac0d881fb13ee0ed40ff89af0f2202bc352864f07f207c43bf8903120a278c1a58343110628548c784210c2622ec2c191910e9106c60fe80f9145207ec4fb83b503fe26bc10089550f2202bc35281f10c6a18b427784f5159227b435f86bb09760e6c0d8877f120a278c1a3834b140a073e344888283631e4432081fb03fa0fac3a5817f8e9e03f63d1842081f31e4407e817f03621c1407c41b1840207ec3c880fd02f6259c05781fd0f5e1eac4f68aad0d761af454a80b901262da20bfc64107d61e9410081fb0f2203f40bd8967056a27b405781fd055a295435f8a950d7a26fc25d83910d4a05fc39989030f9e06c207cc1fb0f2203f40bd8391121a07c40fe83f30c9203e431585830b12161c55188831522463c42f842113c60dac3a5914d0e2a1e3a07cc1fb0f2203f40bd890d03fa03e419f834b068629dc4418a6b231e10840cb8767229a265c38f89ec832f193c39d40f9840207ec3c880fd02f6259c1c8890d015e1a940f881fd0f72487c1f186cf1556065c1ea80f9039e21b44df85ef15921aec2bd89ec839f1e4407e817b03f6294c54880af0d4a073c372868b13d9073e05f81fb0f2203f40bd864103fa194c1f584d1153613942208aa50c1e090a07cc1f101fa0e4490f819713c624143dc87d1040207ec3c8817b12ce02bc352864103fa0fac2ad80f90c5202440498a5515921b1c25d877f0e960aca0cbc20103f61e4407e817b12ce0e4405786a503fa13bc27a8ac913da1afc52a809104e103f63c880af040207ec0f881fd03fe2a144ea899101fa065c104839511061eb42c4849d14e61aa421083bf039e0f7c590455b8f7221b43e881a901f112760ff89d5072a220c2c487ad041203f4100899103f62a144948791015e07c40fe83f30c921274590875b056a13d40e78b25077e072c0e3878f084215d434c875900ae016455c86dd163112760fd8a850f2219040fe83eb093a0efc121449d83fe27541ca88830b1208240cb80fd0402264405781f107bf1eb435288c90e822c9447686bd13c60ab456243958412065c07e8201132207fc4ea8791015e1a940f891d9072a2dcc2bd8b210d121a1c55c807900ae2e7a1cac79123b208240cb80fd040226440ff89d503f62a1405786a503e207f453986a908421ea41ca8b21056a073c4f1862b0b06241458f87810e2a2c921cac1fb03fa1e440578a730d52260c2104209832e03f4100899103fe27540fd8a850f2202bc35281f103fa0f7c1a5834311062bac8c784210c26082438b871909762c7c2f885830f021aac4818091012622ec5628ac909ea1afc590420983fe27541a58883067e217432791ce832f07fc4ea864f0e02065c19f834b10ba473c44141a78df2198a0cbc2011322069c56282ad01fa1e440f881970c6218ac2ad87cf23b20f8a0cbc0af07e619243808197164a1e3c34c82011322069c5628091055a07fc4ea89290f22193c0fd81fd0e362c64104862d0bde17ac64e8ac9163e015c20e8ab90a921be436e4209840226440ff89d5034e2b1438d8b1901220ab407e81fb150a1e440f8855b126a20743e780571a222ae40b0868d038e220c3d683e2832f08044c881a7158a024415681ff13aa07ec54287910be208244418589069622fc0e38196841308044c881a7158a0ab41ca8b210f5603f40ff89d50f2207c48ec86890d0e2ae458c834715560f8a0d3c0fd040226440ff89d503f62a143c880af041212ec3d585f1034e0f7415882b515722c8434486bf11062c6c2c484ef0126) (q (ReplayFast.packedGroup 6 0x1bf417241978dfa0b8a0c0c605076105fe20491ca82c71a845aa411b87d20fdc19840fd86da26f207cc5dd0c72176a066c5f70f1d02be1d2875d0f1d013e3c991ed0f1d010e32081fb03fa0fac3c8824302fe1e4407c8043030607ec0ff81fd031226941a585890402252c3d680af0d4a07c43a9860b076e013c4fe85e307261dfc48189051176278c27784f5055a27cc4fc86bf14a9013e02183b701f205fc3c8818303f607fc0fe8189134a0d2c100894b0f5a02bc35281f1009e17844f986bb0d8e27e452a838f0af5013e057879101f2010c0c18189009e0edc305875302fe07ec0ff81fd134a16243d681f10fbe241c8d1404f83fa08040fd894b09de13d44f986bb13f1010e0bf87ad01f21e44057820103f607c40fe89a90b120d2c0668a73008605f42f2895f0d52108430581c901f207ec0fe8791015e0334539804302fa1aa4210860b0402257c2f2870102fe26a42c487ad03e2013c27788bb11d6046a027c0f90f22010c0be81fb03fa02bc0668a730d521084305820112be17940bf89a9069616243d686a514fa013c13881fb0402257c0f88a8709ea060207dd20b1009013e0fd8a7b0402257c2c487ad00ae065c5274043815e0334539879101f226a410081fb03fa25444f7818701f601640278043144203f42f085df0b46288c670836b144d03f607c879103f607f44f7820112a226a405780cd14e61aa421083bf0c1a1c040bf834b0b121eb40f880fd02c623ac47688bb13c613bc27a8a2314561afc35d839a82c7162408dc72b1a1903f60fe820112a21e4407c89a901f60164510805714020ad43458a2a81f707ec0fe8791015e033453986a9084203e44f7860d04022544380817f13520d2c2c487ad0d4a07c407d80fd1456046c1ed82ad140e1afc35e8a2312d6100208dc1fd03e226a4100895103f627bc30680fd14560efc10484ef039e240451140fd856a13d410440fb8f2202bc0668a7301f2168c2d081751a15033610081fd01f21e4408d817d12a2061c4d480af07e619240e385e30bc2177c2d084011446289c3c786b5019a015c1538a00819b02bc3c880f9038e178c200811b02fa07f4100895101fa28ac27a82b5121e05fc4d4834b0b121a940fd80fb017e07140668163144a202417886cf08421b5437242a783fa288c487820112a2016402780431442338436e841d0df232aa07dc20103fa254427a82b501f61fe495441c7840207f407c8791023605f44a880fd145618340bf89a90b121eb405786a503e2236a07ec1fd01f21e4408d817d0c1a05fc4d485890f5a02bc0f882b301fa2804153863724aa08040fe895113520d2c2c4816500b2071a153c0f90f22046c0be81fd01fa2804100895109e6071e3458a2081fb02bc3c880f902fa0acc10081fd12a218340bf89a9069616243d6864103f607c41f582a709de288c35d8401038e1d2c3a680fc838f05f40fe820112a207c44d4860d05660a9c2778a230d76100435f839b00ae0ac435281cf0efe071c47f8d1102c50ace0fe85e30bc2100435d8a22854f015c1588209841218dc39880fa839f08040fe89510d4a07c431684ef14461afc35d839b0802278c482877e823705fc3c880f913520d2c2c480af040207ec0fe895f13de17940e78a4f00ae463c08d84ef09ea29f454382718d7e29541cc80911269073e07c81fb03fa27bc2f2820112be05fc3c889a9069616243d680af0d4a07c48c784210c1607240cb8a7a82371e4407c81fb03fa10840e7860b13de17940bf89a90b121eb405786a50c9e19041fc81f107e619241f581ff1176240c39984010f1e1a643b686fb0df2046c09983350ade2f020e7c3f30c921d2c3c78d20832f07ec100895f03e21a2c0cb41c980b213cc0c0c1810c6d065e46d8a8682ff03e43c880af0d4a08040fd81f103fa07fc0bf817d0bca060c4af89b71512065c346868914f611a454385870f5e293446a857d1175065e07c879102fe05f40fd8183151207fc4db820112be02bc0fe8a4f00ae065c53986a913ea10846908879174d065e3c880f902fe060c0fd817d1512193c1fc874882ff03e43c8817f032d06c600b91ae832f07ec0fe8a2d031227ea0bfc0f90c9e0fe43bc874881f31e4410081fd01f228a44aa819705620ad450289ed039e02bc07c81970f2207f4514820112aa0ad44f681b112ee12ec1568a0b0d7e28dc2f684ef0d721acc1588a05054e28441ee83e103f627dc0ff89af12221a940f883eb0b1205fc0b18133026e072450e88bb10c2240c45e8a1505b2198a0bfc0f9032e25dc25d81fd040225541568a0b015e1e4451482b513da1afc51b85ed07b61a94402926302fe1dfa104c1c5039a2bec0b141b183fa08044aa82b1140a07fc4d780590d1628d20cbc1fb03fa03e44fb81ff135e28a43c88209068e071413883d9071a28540cb88830b12058405781fd01f2082451482710f220e3c50586bd13da06c435288090d9e1ba2138c1fb03fa1e4405780f9122208241a380bf13ee08044aa80cd14760bc421087a9038a28a41da81ff135e193c1fc81f104e20d9444182b319f634440b185830e921c5451e43658b120d2c8b742f18c82194c1f587a309c61b0434c848a84e30bc40fe80f903f627dc1008955068e032c5088791039a02fc1048a29076a07fc4d78911015e07c402b8059140a28d434688830f5a) (ReplayFast.packedGroup 6 0x2b2626690f2958b17443a84a558032124c52a481588962b9a239c81505a9000e0019257113a11cc20d48c99192106a3e7c5ab0f9d2b064aa8a14957316ac04287c90f9f227c44888e10a961f3a556c5d109150a262ba866705112aae3338f18955306940964aa583fe0fcc0fe83f913e12a8e33390fc953b19948734a9180fa37f2546c67d1fcd2a2e0178d4a8e3b1c743b24a89893601ec8d74a87807646ba542c0ff01692a0e24685c50b7221e2540c67d1f5129fe144857494fb3ea433c8fac94f719f484a4a778cfa42320a1c19302860b52536c813032529ae225914e94d32b9c01784631b3d298e6ae8a5d88c62b9a4a4c71715ce221c225894894ab020c940448d891a20bc2454a53838a480a51bca37083510064c38400949f13644c38c3e949b30fc4d78364948b227c43d88ac94873fb433c8fee948319f48054a3fa01619e48074a3d8cfa3e4a51dcf930cf23e5a51ccadd146f0f842884a35806a1502516c66721d528ae333900c9453126c5124a2788fe309a512c26f1085100665a84d90801288e04285ab22c11c5e04287169417124c5054a21810a13244b38a5c943b123c1de49918cd2264250bc4c915a1284e3328a12940319ac5004a158cca285221dc43b11c1284e3358a12942b199c8354a138cce4092508c6650cce445a505c0850b56474c08ac5270229282601c8541099222449234a078032005c7134a058fce20c2500c667202d10de293843693fb09bc92d49fb8cf639d24fcc62503d527de3338669219d27d624d826f014127be03d8ea093db126c03e91ae887b01f43e44437887a10dc66a4807875a09a203bc071100e01da4b5c1c512d527ae33d8e5493cb45d416949e385de1c524f0c07d0f89243e177890e93ab01ec3e249bf80f633824dbc7ed01b120560c98815109926be14684c10fdd26a60af8144932f265c41849a58a9204b24cec5d10919265e01c899c9323199c33290d693072d94423497781de03624b5c369154d259e01c854092bf03fc0594957953a2b724aacabf0cae254614e8b3b1361251614e897a92731a0c33d90428e3f149c38f4935912e4604494c7fd122306140a6490f9062083a486c67b2261241e33f8ef091f3213c47c4905807a15543064903889a149c382c705083124061c2826891ff149c1edc5ab010a0f6a47dc0850b56181452e48ed8aaa2b42475c6390c8a137246dc67b2269236633d90d891af0f3c0f548d5891a12242cf848f14c1226e01e889b195d23269358874917f00ec74a48bd84ea09a245bc617254522ce92b9163158225d2144cd1304aa08bc11881f1051122c692b889d115b494420c48a5873e09a2449c569088d220e0d9812a90f311440ca84d30911218e2a5857490c3124c90741098212138a273c6450bf6139a161c2c3059202da42fc6590cae0de417283c904d5217676985271d9920be26b8450903f02cc58b80ba903b0c341d4812a8ea712bc3a992ae901307f410080b2900b00f43e247fb846a08323fcc3a7073e2bc23fbc20f0d6222dc41647f3a2fe143a3e8c3c900d906f60de80ba8f9f2bbc52d47b9804606ec13f80b28f67113467047af87d20fdc1278a628f57006c12a810908d601d23d4c64b0f3312d427344a3878203d2228c4a308a11e4626b8cf48f1f08cc58a822e8f030954118477f8cb21dfa0c1c7810f1e27ac0c18a6a8f1f0624452478194262bac0be8a68874b1d7c1d2477f8ac2340c28d43a5874a1e3a3bdc48d151e1fea3bcc32717ae08c2128c25104611dde1e781ee8ee707fc0fe812885131104144877282230aec08847738882333434b475b8ac2117c2234759841a1dcc4174289857a1a5a142c289050a03d23a9c617169213f4272474d8cf619fc78f473b9e1e1ce633c8f128e6720cc42786e48e633c7433c8f228e5f0bbc372472b9dbe19e4770471f9412106238dc36113a11c6633d8f0e8e2f16ac23d471590621c4e42686e58dca0832382c877231232ba374c26d06c22bc2372c235251a0b4236ac67b1e391b3e76086c38cf23b12360c25500ed1af619682e0886b227c43d850f086a106235dced30cfa3c7235cc67d0c551ace3598ed08d6f0e144e846b588be158c22346b38d023c7a355c67d1e1d1aa634086378cfa3c7a31ac6830bd918c639c870a8c5b3b44315c6791da918a62f985fb091511d624984748c1b181444f88e08c1705bc03b4605810a1f222f7c5ab14b517b63408efe8bcb0bbc93a45e3870a065a2eec65b035d176e1368c188b13172c1598821091915f62f981948af745cc42291708aeb118c223455b8b5602148b6447388e6144227ac2ef147113be44d8d0889770e0c171449d891e2b72234c27f02c5114625681948843175c021441d85de0da42d6918c87c3167c1f04401984e12321f0c48f09150f7e0d2826d01750f762258ce087b7226c288406f8d3a01ba1ecc3c11a2d0f560418b4c876f07dc22843b1810a2f421cdc263184500961e18024873311545a14395967a08ca1c9c6a325410e462538944871f003c4ab438d853608ba1b5cb0f0f650d9659f8232848b0a54122434b803623ea064c5f101910d1e34d8ae285e31bf428f42198046086215ac6a116b50ace34f87f685630e0c0d142ad8dfa4a12153c40b127109c6351848a84870f2c5d64209959632920f8c58f239d073e351826a838f)))) (q (q (ReplayFast.packedGroup 6 0x19f42d6850925fe4bdc42e854b010225aa97fc3690b5a294c4ae86bb0ee23b3a529c3690b5a020452952fd8cfa41da946cd1308c6095400e928ca5f701f470252f9810200d40e281931022475c3df52f78a4e1424828857520d6367c42e80130102050a808d0110412373a949c081006a4a4a82ac67d20a94bd642792f5149e4bdc33e8ff0a5ef00648ac8a3505de3c9297ad055202213d488552f386d22e528fdc78323f54bc62a9899ca5df1a843c182830da14bb61739152a5d700dc74a52e998ce3992973cebb089e36224a2cec1128a38aa972d0ed19ab19e48744aad957e0a7418e82ff04ce0dfc1298aec933b006466a49838d3e2ab249ac69f13391fee17387fa831700f42aa8319246e24d40c5818713060cea49ac03d0aaa24d428949299252225a971c67f0d062ee483a52e19b26113c76252718cfe1a0c93852df99ae2e7c80752dda09e19e482952dba21219e4881500d889e372a668d00d19a2319c73141f7a39a44220f9c68121d905160f981f702894b6633f867b2155402e33c900aa5af1a5416386f0930b0bbc4c28a38a5ab4b2c76352d38cf6452251cc87b113e28e2968d2cb1e0149c67508fee887b005c21e40afa4e227443a885f7015d49c6351828324e12d1e42588f5168e0b4a967d1030cfa41425a3cb470ea94b367b68a6d1dfd4b2e14e8bb525951d4e3a9875091470c6445152cb863a26c41e0838aa5930c642ab902496f32de49609052a58f43fc33c90faa58b4234961c67921214b0633e868122094afe7b692bd8cf23da295dd10d0cf2441a95cd0e90cfa412295bc5ad0b5643ba95aceff256719ec78f52b18b5a43ba956cfc507b643b2955c5d704e14aa694992a70102381a953c01700fa4a4a950cf390cf23cda81ec67d20794a7e041807b1c894a4e3e491af113e123c6508510a5231a74140837304d12f762938bdca51b08bc6328074a50b187c3d051b18d3646c2940d03b24f719e481e48cf919e225247cc8f90ead49d601a927381061f1292fc235252d408692f9020a4e312bc368526ba25219e489652618cf244a292fc679203d496e1a7833287a70f4c3d2525981020da45895255898211da929c0131b251fce2ab85270fe62eaa8e6c6f32399493e33c9072a49719e483752398cf23c8291bc55706321f0492287ff109605340c4833aa4670c642ab812682e305c4039522b806a46ae04191aaa45347cc19d4b0f8032149c5878a4496d31e0c5b48a72a44f118422152258f061c9a90fc681242d091e183824701e9487626b8448a42f19f489e43ff838a0ffa908c4951c6d482e01a87c8a4133df433c8f7ea40f020c8f05201810a02047814ad380262b4a8f7c67d1bb547ae0e28192a3cb1a744a851e1892a483a5fcc5ab17f21c5a8ecc2ef22b1474e4278a44a39700ec01a8ece962700ec5894143805e485c3e092451022212c0a151b98b562bd27e5c07b1c3930b67e580831d5d2f766168bdca36f149c52251b189a6135c0ca84ab0b76122a676c49519d946ae2d48af58f9249144488af4a353124443648ad8a4e22b28d2c2ef022a261444f51a3a356157a20ec527083932f633e9128902b205465e471f8b5a1c7a65ec527197a0452210c3eb0c920fcc1c58420a3370a04368519184fa088a8c7c5a920bf020c5374cc58b56417a616c5a9098230b239eccc50e7946062ed820aa2ff453c84f517d8cf240ea8bdd09921292dd65ba90598cfa1a0488f4b7596ea41628bac68120b545be1b4833b006a02048f951618d0219f48994bad90f622445d649859066213c4c24bd18cfa443a5cdcb9b17a23f6a8acc833109e083c374c6e905a5419618a831920c9453e33c90a0a13319e484c50af8cf242ba8a6cc1b20c543f657b910ea0d713642245025810200d40e28d159a2a1f0278cc45f0e861a3a770c67d22393b7e2d6836914db020401a81c514da1f02766ccf118ce39ba750cc8b18ce38f26facc7718ce38d24f0c01713c1348600b8e829a2f1494291886c9a2b1ffc0a64d0d86d2098258ec59f163933d65f38c671be90c1e13c830699c700d4661c557248932d62ab87f3067509265658248995f0da416a4cab8cf24062652c6811f0932862cf8270993b01f40408e0298bf09ec53249ed802e27b262dc67d18871a048164c378d4209aa613c4c1165d308e01b920e983719e48324c1988ba1bc25edc67920412f5e1b9827f04c925a634f91e0897b1bec8e64249897a4acc12489690462088415b83c91a3e03d25e8c6811f3d2f063408f44975b124c04291a8973f492c12582211942087a5cdc67d0cf23e825cac19302820b525c2cd1f00d92dd633c905c96e700bc01d8d9896d31d8c1e3c3c70f492d9630084be96bf319c13d880892a32afc4a84b5b899a491a541c69f15052d560168540969b124c0428b94968f1dbc5a341a78d3e069a5a3c2e70e4d2d0e260848f165d2a2601b8a88967f19f48794a2b8cd628aa59ec67d1ed12cee13688c2964b36c433c8dac964719e47be4b218cf23d5a58fc03710c12c76247827093e307fc32483f303fa0fe4327854913e10946193825096370d8416a4b19862a2ca258bc67d203d2c4e18a91fe961f20cc427872e919f08d44674afb9f9e19e47e84af78cf2444a555c66515552bbe5a3897495d7124c4594aa38cca2a8a571c08510c12b4626d84d50329) (ReplayFast.packedGroup 6 0x42c2ab8319204a049c1398279060e1834877838d1de90c1e2ab8319024e00bc183838d0cf23bea1c6c6a115590c1e780844f1b9d09e620486a317724b42139c5570632049c8128273029200bc30690eb1dea1fcc17f824b201105260a485270fe632d480883610d420c746a982091d7109ce2ab8319204a1024139923700fa09e42938cb51252143a13cc62f1cc509ce3518409005e002c0a48527196a00741b0831d1aa505268068efc821702ac0bb81330596335c0a4810b2212199c13c92ad21da148404285ab0c0a1f144488831144643fc34e82730de647343c180090e421c9c15a92df0f5e0d6417380f5041a08d41c6427382ee0b2c88692cb04e509e60bb82cb08121a8c8e6910d259616b4139c3692599042e055814902ee149c08592ac829300d40178eff089e3732085c527015625ac949900f14ba3bfa055c0ab021605245bc41898cfa379a0a4c4070026006400b800d0cce47340a485570632049c40a88390cba1a0471f8c8f18cd05260a4830b0311042e0558b79080e199c8e6810b0aae0c640938681249d042e3338407239a042c83c85ad06d229b476a8a4f102e4172085c667080e473408582730cfa4522139c40706d22c4c82a8085048318bc737410b862a00ec3338407239a0b2c099833702ee293c351818f0a9615d4120830708221484285839306c20da45788d2d1e4e40d413c82730616319c8bc810b1d162f1c078898887272c4c82a8081180e3b146338e06860f1a8c15582d506c20da45788f2704da0204175d15516090aae11d8847108a20dc8b98229054b176c58242419bde49646af418f824e409479340ab84820aac05541898cd6088c110827b04ae35120a4c4070c5e38ba055c241080e063c29382a5059604cc19b85090d420c1c2ab83190fe632d428788f1204a0d8444b8895113e1ff48ae884f0726106416884eb05d615445be866b015605241ed8df48293112c0bb8133005e111c22283b70c3a05242b781890c86162c2ea8b088157125421e80ab16e515465278af11d6609f43358cf509363b3a183c4070a4e0c1c2088551007600bc7f780ab1b4115461ed90190cd63b3421e8a4488234a4c5278ec51daa301c335803b18ce4aa2183c52705de25ac183905d141604541ed906d112a00bc33288b51b4218c446743078a4e474c27a4241831e149c15282cb02660cdc1208019002e00340008509026615c40bb840d0d420c1c2ab8319196a143c5838361112e1ff40a6818902f62c3450d85f30a9218ec2c985d515f22bc4208886715f90c1e8078e650cd62d7a120c18f0a4e05dc12083070aae32d428788970ffa2db41c9c03b1732061491b4307a0a600ec9564241854a1a840c782410a1204cc2b8852705960cdc0bb840d060e155c18c8cb511e22c1c1b0848f0c5209c42a485c50b2e0e4c4e78a75030a04d491b4307a0a6335c807803b0cd64a9c97442418a4e09043f9896b21d9063e15292cf031e0aae0068302831f0c1c350818f055615442ab92370c1a01f480b8e6d19d228046334551a0ea448c81880850c0a19ac58c889105ce288c8a080292321063e527818f0aae0c648128ec318063b4c335803b18ce4bec91b418fa0ea40c4791803b062a02040e29293204a1f0458c85210a16204c173818f034a45e2183c019060e15442ab82ab0c1a45d2155c03b0556416a2a8c01920ea448c01d8ab8860f006452783070aae0c6481286811da50c1e00c90751e4600ec04087c5162620c41b0836715e22b7c6f542a58596142437f8b79054a005c00c8013060e149c2a88839880e20543358b63181a37bc3408da2902b101c3178e308aa316b41b48a531a12228c44f884f05aa0c5476a8fef1c7a49b46d04307854a004c5bc83070aae0c64093885c860f0d9c6f542a596f20a9418388150a4e142416586ff16ea05fc52792930cd64bd47634307854a2de418388390a120b2c37f8551083b19ac0bf42a596f20a942938815083a1fcc893896b8d462612152c20316f20a942a8883890bb4bf48a34839a24648cc892455196f2142416586ff02fe1a8c52786650aa225ac8a345518b5a0da442e88a322890d9e2038a1e86c72e3c5cf8d8686930c2c11042ab807629a2120c5ab010a1544293811505de0f6c44a918d163200bc8b988b506ce0d8c6388c75041a083c3858349055609022a8c08520a2333c669803b062a2c4c58c860d06c20d9c1b182e90aa220e4693c28d186d20e604287c510720f6c11482370ab6124468b4a5d84960bfa44cc019102e2c3c20380850c5e3a2424a928d1bda00bc306924d19c1205e2d5808506d21f3c40b884f172a1812183c08502ee04cc44c8a5d0a4241dc819803b163219ac014860d05ce0c1c09781310a960884111835b0aea09ec8ef86430381233e2ba84630a961a5446788e0854b006404288990a4a148c52e8d2b1a4e41dc01d831516262c6430687c506ce0d8c174854b0aa220c441c85751bda08ec5828229054a46a42ad4a5d8b5602141b48b13028629746cf48998b56021428883db1132227c01d8811109e4bcc83b4b1980762c6297bc62f1cd928de44f887b146d261600c8984a5eb0da46848a53113e213c16a83151d6610747695055802e01f4589496ba0aa4bd444f887b12d6149c97e496b8a22143c2cf854b091615d4247841b15ba004c6ca485d86d2)) (q (ReplayFast.packedGroup 6 0x17cc2ea4929803a059c4b241c1825204bc2ff81c092271bdc17145918b222c2a488c08123d523c64788901920216ac2d690c89203434c2d790be91e33ee47d985a91f6123b64678f991f2216a47c748cfa04616bc2d69012916b2bcc312929b046507ae194832d03d5229e62b84e491471a8c1bc91fc9137226c8338f9d0b5e415a44dc89b0b5a16a47cd489b998a3e8a44cc6fd0a391dee314877a912f17d423f85d890fb1a8c1334847838e229c0cb414d8aae46540a64807900e066a422c5710ade163422240a9858202a4145483781ca27e407448198dfa0b823fac7f5051508b6196822c90170e0c13242c98592043a400c6f50a391dee2c5877a8f9717cc2c58615032913ce27e8444850f0a1c21744f180fe125423d43b788961a5218ec8e123a21c5a143c431050e1472155c527133908e630e84e2846f10bc216858b17c908a622e926f0d1d074690c819a831316b45364165a392268a0a5c6671031051645e82a282370e6c04340f78a4e28da051c1b3103d021e204800b00521a0c33e8681205a1a8c18a803b0d0219f41559105010e152c2ba8188810f1a0433e8d1d044a4414527831500760aac0008471063a149429187cb113e21ec289859f0916123c20b808706c209ac13482b705460f3c0d18b9a810f0c5401d82d51626211c42688450ffa20dc3f39173029605340a28087230208a2043c315059604cc1128239046e0edc27884f3010e2ad4136826704d20f0c15182bb057a046c4c5408782ca344440182ed040a03dc67d80a303a2021a3e5c31500760aac40087cb109e45640a5814d028a0b5417682e9076a0d840b2826b10160a341f18237045121e633692ee815f196405741a78812069a433c40912d1162634f858890bb1a0c960483988162b3a40bc6a112010e4634d8390902b1bd48c341f980362cd20e4c1f903911fce1c488e68e0b0a3406d441d883a171c24642ab84761a8c15582d506c2073c134828d04da266c11446c18cfa356a342c67d1b91191e0e1819a8c6339942edc1b30335165e0e181a28aa3167c0d1441d891a16ec43c43638cfa380a1a4c14b06c60b4218eca39133a255c400884f09d6052c1688343076d0c1e005865f041109e600c8904841326c417f831d07822c520c5c6f30d3219b443841878f061d8a0c2c4630d2900060008185030e005c00c80130316082413c42cd899223b2104c18b0a12000421981330ae2061c0098019002e00340c285550596082412a822f0f021ebc1e4833506a60d4403886c10a0a10cc0bb813305fe079c270800b0c8e244c49786f1038a251426392e684f3155412b866b04962dbc17f8d3d142e34c212bc67b1b1d062e1cd81878002061c482818b031f19ec88f41878002062c0c2803d0aaa05dc16586a3030e09cc965818f061e1e0413c80811e4e095c6af4279a48a09e42d6844d1bdd061e000818b030a05240c382cd01020e346af89031e450b3601e8555113609e4293844d1bd5061e16585090dfe10740c3421f81023c1a0c3c6a3030a000401e855502ee0b2c9658187061e1e0410f85271206042c9498d4a843f087c0408d5d1e4a095e22683071a31087e92282790b5a11346f641878d4605dc1659025024e4b540858f24830b00043418185001a005c00981870cd60b3412b821e859b19ac00c80170d4649c20c3c0190821061600089050d06062c82e803d0aaa1a8c0c28fef0cd63a84953843d0a4e15420c2c001120a1a0c0c5905d081200f42aa810b0aa2200442787c9087a45641a481851c7a0b346d0844d00460c1c38285130a42061a2a8c6a30812227c68c92e320f10d2621e81af1c79095e1a4825718be34d2208c67b1fd9087e34180130032005c00684110cd6087c6cc8d351b3e282c5af869d1b35087e3358257043e2dbc13e8e351c76282c71b44119fce23b42638fec873700348e2439386c21a148a94187830e200442782d3028e0d8e173815f025d0c1e44b889510fa457421f8b43082d09e69228b1d19c1061648882d48293102450f410b8a4e25aa000c10b001a0c0c000414384f2199c18340ab8cd62e7a000c10b0026006400b800d000202ac0a181490cce0d8c104900a8293155c18c812720221a840a481c5029a1ff444b850f0a4e28ac6684143a01e08246e6410b8286155c18c8127204a02ac085840702660b2c1cd81850cce473491c4185859604cc055810b0736050c28483070aae0c64812840700160e4c017923700fa10442938cb5148a0614400814c8823008c7024393880e357458791971a950c1e53f866504f3344c2ba846304aa187434a858f0add050e09980ab0596042c203839b04f2199c8e6830702860e4c0408edf224e37bc2d58a6f22910e4e78588171e4d050e203800b02863b7c6968a4c82873c9c6af85ad06d2050c03e80231c0d0c1e2ba87810a960c3c0c74279859604cc055810b0736101c13c83070726020451a8891148a149c891862f0b561834743854b092a4954224439b880e0bfc14e8abf1362092c129839500160cd434e83e5240a0f2c13287b701c90e4e78588ff1e450c1e085827901560c1c94985271a462932183c6a3149e3c8c6038527161e0d949548ec50736323213cc0ab006a00bc13c8a4f05fe092c12a838d1b2622646eb42799e46357c587820925c109ce204869f1771042e05581770596) (q (ReplayFast.packedGroup 6 0x491444f88d280a7012438882150ca22344639844d18d9014602080490e2208541fc820107fa07fc029805100aa05ec49f405d80ba1c44570881a80bb010402481fb03fe0b3c32881590a96017414982dd02fa01640bc89b285bb08040fe81ff129a01644d3429383f607fc38881570ca2101c024844b042a2b8432083f90402194c32483fd04ba19ac22284bd0bae010c16e817f0cc6098c149417d859e194402e81fb03fe1c440ac854b008208541fc820107fa05e44ac817b94ce09720bcc17902fa1a049228d0680bb01243888ae10c8208040fd81fd0c9207fc02d805d127624f40be817b128e28bc4a042cf8d061c0a024c20103fa012401186e280931c4410a842714ce2afc5708049017e00b409f82cf178631cc5868c5101e2274a167c711042a0b3c3888ae1009202fc09f8427005a299c10a800f01e225b46458c6313a708ec4cbc99700c525b60248427001e07ec0ff871102b2152c3288ae1017e04fc01682150d0231e43e092452312234e2cf896d15f101263888215157e234c4c784070091234e388821511a525b61c280428093012400547038e2208544c74427884e008c5854427957e1c4410a898f157e2c1c3888ae103f607fc32881590a9625b4024813f16120d9c388821515c22e045c98a53248a167c2d68a6f008501260fd81ff0e22055c0ac8651080e0804329864913a603942208049130e29a416e825f04c61c0c3318427096d2c261b38b7a92db07fc0fd871102ae194457086410c9247142ea896d00852c1e0068b0716162c345848b77002a2e0a586cbc3002a3142585c20103fa1b8e05a880905061b8c0054b0988c62932583ca670e212bf633c8c7e957f2afc3884af98e2208545708c2518f2346464747118e22328c33c8c9e95e708040fe801b01692a4e26685ee92db0b5c3b940cf8f4a25b2065c0cb019e2a4a563c67d0d02346a55fc215140528ce00c820c9057193c329843308de20aa4c9c48f19c11c4655f87110ca2335c33c8cc88e0708040fe87031466264c0488ac695bf0b9c59448d183fa07fc29b88d0884b109428e4ad78cfe318a55fc67b0cfe346a55bc0110476455a4bfd171002247ca41fd2450f8a167c4268b1b00851c464bf8abf059607ec0fe81ff107e101c0ab8159061e152c55b85210a1e227c42782d506c2066c53484210d3e1bcc3888850956f101c16581fb03fa07fc09682e705a2213444e85130b3e067421089c98cce473241fc64f0c8215b441f497f957e0b2c0fe81ff13e200ac09587730a420b9c0fd81ff02ae0564187854b156d015e008820103fe27244bf80570eb12b3e9349244957f341c33c8cfe93e3193c324854903fa07fc095802913e11086320842094d319040fd81fd0c92010c0cd85d493972fcc5c888431789269633f8ba2932f1f6c3de48d391a62f9a416c82d18d9258637c91ec80130024331492d899a32c2416c683194d1b1632081fb03fa19240ce819b0712174a35fc3f907fa48b2274c3f907e60ff41f58a6885530aa420484e9001518ce00c820103fe3384003844b22e62b5c03c44e9803a13a2175c03105d513a6136840d0ca6192462e82a9134a167c045847f09d20fcc1fe828b0d8a1afc2478633040207ec4168b8301ce2dec00c8b770d4610242478995125a1a4c2228235171e265c4da492d881a193c329844b08de25d42248877125a152c8c48513172520b63518409081a123c3278653002620b44e98acf157e20c48b382350d262654225846f19c200b44968bf6905b0fe41f983fd07d647d44218be3130e120c628463384da0fe410081fb03fa0fcc1fe83eb12c218cc8fa8c210336097c075884317c518ce1368961105a2ebc319884317c118ce10081fb130e27a4319482d81161a8c136820103f607f4153819b04be03ac56783f907e60ff41f58bc913960e3c3f1882d10ea459c92f8974959f004c0fe81ff11aa148455f88311a4a083a55fc0130fce495c3e28975005a011c04f8ba892c31a8c0fd81fd03fe2e0c5c08019054e066c5708b9306c22e2446a8521025a0b9c4b044e9855210242744633984a2e043198c20957715549224aad97de29b460a42a9881a194c32482a90969269620484e9134929d62418c7293af1a0c4eb4a6f870a2e9a4d2c40d0ca6192462e83f307fa0a2c36281fb03fa0674021840d07e60fac537838b02fe0b6e32781fd0c9207fc37b82db0dfa2692537c043070a05fc37986f913e129a65fb884317912976014830b0ee5294e0168037170d293610081ff00e528e632781fd0c9207fc3b9812b06161522515c59f06c2010a3d9c0330f651f56623868318a1150e44e9163157514f629e854303291cfe3ea873e943718742b74a17939e08cc1e780f493f3319403c49d58b3e05d23c9c61905e11e363c687930b6a17f444c49cf84620ae411949a3858a044a369c66b0da5266e2c585fd0329262e1e5815b03d122be1b887c690d321a47dd92b121c921a643490f90b5e3ef2434c5ab0b523f1a2d8c869115e16c24c4c2b900e1261633386948a0f2cdc11742c98a0e0b224b5c65f117925a61e5925a92cb00dc4ea42bf875a03d415f82c100e1255e0b38128824b0b5c44c81250341200629888008b230d442c841bd9012065422881bc89470d3425149458dee34123e8c34d102e1f448df492f8f061a6453987650c32) (ReplayFast.packedGroup 6 0x2b844168bbf0e0603ac138859f15c21c0c41540eb985601f410a8cbb0c8208040fd8649195217642d7804300ae27a4636803b0f921efc448881108fa11ec0c884c1013203ac12f880c905b011c5708c2b19760f5c320820103f607f432480b9016a00344168ca90bb216bc021805704be0392416c20103fa02d400682710b3e20ae2108056903708040fd81fd14ae279c049895a8e07005438147d597c62e0c4c3882b18a11c4600e812a8e0b299c5d9470394ce31322ebc4cd179d0f5e1b0804714ce1904324804303f607f402a819b0bb225c40cb82e701162cbc57881cf04da175c1eb87050e062efc0bd8c4c8e071c0c38287c51062083c3ea4705842a00ec01e8c728baf1904324804303f607f402a819b0bb2073c14684c10816085410089e9001600344dc87ef13550f5e1fe83eb130e0a8a130c035038a49fa02ac0430c8207ec0fe86490336175a023c1fb03fa098402383610335011e328826100aa025c1eb805d192e0854023808b143e2e44569884d067633c21ebc2610ca2025c045859f07ae1c14362821512e22eec00b871100761b8a388c215248a155c65147058d8a085408d897113e2297437186dd0e07005c00c8bb28dc7085410081fb005e00d48e2801d170e27a45bd46dd83fa07fc3e487c5113e21342888d2f05a51afe3e480f687af09843628651012e05dc4b88141842a3264045820103f625cc00b8b1318f227a45fb80350f8a213419d8d06812f07ec0fe819c80ab09840fd81fd00aa022c0ce40558ca21c0c02a800d002600640678b7717660d9c56583d680ab09843818651042a08040fd8097092601544b88bbb16260b545db884d13d21f1401a8ba880ab098436e8651042a08040fe830f028202e4141805519360c5463d4141842a2eec18c8bd4812f1b7410a820103f6025c4f481410dc60c3c18c8bd500ab08040fe80b900aa030c12f86be8dc708040fd86e28e0709843288703061e08040fd8017092a1b8e04b89e9042a1b8c01a91ff02811b8e10081fb13d207f45f482d5109a458c371847a8e0708040fd82610ca2005c24a80970dba08540fe87030e2204dc4b189f301221c1452b4711840207f40ff89ad128602444e2870584be08ca09dc21503f607fc09d4141842a05045f4920b1121025e02083f907d60cc404b821518d6050401d916a8e0708540fd81ff14e2273409a87bf11160506381847a812f08540fd81ff012e1c0c23d88910f9204ee09d814113751c0e0fd81fd0dc7167c0ce4097842a07ec0ff82d514e2273442681350f89023e10081fd012e023c4a746dd83f607f40cd416582ca1efa328ccb10cf232da210c20103f61942130c2150c8208040fd83f30c920fac1c580430b3e176459781cf09820a342108c91185632ec1b4826117d619464f48987105910861f583f30716190432480430bb2073c1468b2f0982085410081fb084230a432880170fde2fa44f4898711c919464b88bba88430fac1f9838b0c82192402185d9039e0a345788b2f0982167c21086510dea1b74371808902fe19d61f983fd0ce91b7610a8b2f098208040fd8c4512e22f6400b87ef0db919461f583f30716190432480430bb22cbc328870312e22f62381c1cf051a2cbc26080430b3e1b8e25e8971042a2ebc6868ba88ca308541f583f30716190432480430bb2073c14684c1011608040fd80170ca230f469487ef06d2300c58989e91909194600b821507d60fcc1c586410c92010c2ec81cf051a130404584210ca212f45f080350f8a1efc418884d2392036c0788b810dc63094565872f18411b8e1fe83eb044a0a8a25ec98713ae12f2328c017042a0a34260840b040207ec3f7865106d21b7660589e9130e275c6474651842a2c4c25e8215143e2dec017897f232e2f8a25ec20103f627a44c38a74890700d48b6442780721f1216ec4c10e090b3e01180cf840207f406740c38036030c57942938d3210148f142158082305c33c8c1c82fb1bdc5b1417b802a454a02ec1fb03fa01720bcc6650da1033e05a80c38552202202ec5cd0339015610081fd1491013e8df83850df6012c20380490d420fcc32486dd0296013c02a8851046101561fe83eb0545012e2238049080e1a845dc804b0cb21994020864f0c82194c2b7805513fd015e0208c2b17d629b460940558c8219241f585cb019d012e020864f0c82015a024c049040207ec4f48a7513ae0126100804903fe118c00e8072809308040fd89e90092012c4c38ac700a9015e41c856e80ab101c3508041182231dc017805518d62b8437d8b5d184a47b4636808518f6004c430405598ee0104608802f040207f402a8c47149219ac5db8c8b107201fc18c8c790aae003c41f405580820fe41f582cb06621a842038bb9190a30441f9820305de0c3402b83191915012e241804a80a71bec1c282e480a30e140e3404d8082303c2ac8c40808f102420586c5008d012e10081fb13d2263a024c20103f627a406140478c821924204840b0ba9010602080490896011c5d1801d1499011e3408711042a2bf4645404180921c4410a820103fe0104028804b009a011c0198031127e0a4c63940518e220854570805100ba30940298c7900aa31b401588cb0a420f6c8e28c7680ab014402e8711042a014c63c804915c230940fd81ff089a31cc20381590c5e152c5db807d087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc4bf405b8c92194c02384b700b30b3c328405784160852025c6fd0a720c0439340478096011c4b88bbe808f016465082150096011c02c8983185602345f581c500820fe40fd83eb00ae324402d8015001e31345c58acb18da0cc418a808f14e1016e025808d17d6011c02c89831856085459784c100b5015e10a804b011a2fac01a804700b2260c6158081012a09b4381805706c2299c3e392ed18990236025842100b3011c02c804b008e02540248beb04da25c45df82150c8208040fd865318560714048896310862e2c046804304be297c065836709bd02360258c2b042a011c04a804917d608040e281fb0122258c4b88bbf03fa27cc0468a35112209b44218b8b195201fc2cf847709920d9c6534091842a012c023809500922fac61581c5006a32a44b88bbf00fe125c656827d189a00543de87ed0132024c0484099842a00d43e08813013102560258971177e02e404a40eb8816258205cc04b008e085402488c317d607146154091925a0362025c047042a01041fc81fb07d6012c0068019002e004c04880b903922f145d98b7717762b2c5db8331062a1b4c13e804917962ea42498a71038a01645d740b9840207f405a4091808e0acc0258017003225c45d9804b001a28e2027c555007a4912025c0470096260c10a86410ca609c459780490b3e022c2e584c101222fdc5f0800117d2013c2724091842a0fe41f983fd07d600d402d8c3501222aec6174091809e09cc4f8405b94da1fbc1b08d268097011c10a820103fa016c0258091175e30c405c804905062f840678af30a5600d4041920f0db5025e3af81788123011c02cc1fb03fa0162025c04703f607f4025805994b21b12025c21500b6011c0248be1006a30c424a809700b20854023804917c200d43e4887b092a0254048813707aa30bc0758c2112ea112c02540eb94ce00a46148adf0ee5025e045807f012e30c204ac095103502460fe81ff135a08040ff89c50122250a04cc1c5031a28ac130405b808e0124075813b00fa083404c849500b2016c8d78521102e2a9202dc0eb027601f404c849503fa07fc01491b30255016600387e103fa07fc136809f235e148409682e719c2454c145884300b2016c5f1821113850a2e1458b83003a232a145c1ff03fa00a40954099808e03ac09d820d009201f404482150c9e07f432481ff19d22fcc0e280951036026424d8cdf04fa314c8a982e705de04b464b85e30a9102664e591af003a14844654095840207ec0fe809513e602444b14095840207ec0fe8099012a252a106c049042a08345f981c5051604f4532881b19be09bc629428b80fa022452e826d0de608540bb81fd07e60ff40ff828b18a6454c173812d0a72336c4978001070a325a106c04900fa022424a820d04da19d452e8839009208540bb86410c9217540218361070a0cfc00085ab14da2fa219fcc5509d218cc5c9420d892a1bcc4f08831087a21ec448807d03fa07fc09e8a65235e3384290812d05ce083462c8a23251e3152106c44b00fa085410081fb03fe454c106826f046a2fec03c81c5172e26ec02c8962836312548d7413d8cda47ea09dc047009204ec075821502ee0b3c5d4813f14da1f142cf884d00860e145dd833b17a904ee075804706c2010c04587c91122167c1678bc514b601242eb8ba881d7011c02480ea826b007c36940eb842a00d40178b7b007a0d9c5f74047808e0f5c0758135027604f416781b0841700bc01a8b7a8363085410081fb17b22f142d781c914da2ea44f48bb7007618144488873119904f609a80eb008e04f40d881c980321c120d8c13d026a04ec10a82710b3e0f5c5368ba9130e14345e1413d808e03ac09a813b02ee0854138859f101a1bf41eb820103fa02e452480cf0186003453687d5027a00f40178b8f130e2dea09ec00d04da022c8a9800705ce45cc171820b04be08d449b8b7b160a08bc5f3413b808e2b844d54135897a20fc09a807f00fa30c209ac6410c9212f441f85d901d6005c1eb8047042a08040fd813513d204ec6188c45184a125401d916d0b5230cc44c8521150d04ee25e883f008e0f5c0758135040207ec4f486410c92176400b821503fe072420a813b027a06c468585ab067d06c62d7916c827b190432485d9042a07fc01d8c7911360c7409e89da827708040fd89e9042a01041fc83eb113214840d8803b0276323c2d7833915fd105602383d701d612f441f8135040207ec4f48760867f491454a813913b5072624a8760826b190432485d9002e085409a849518622fcc01a81c5067e0bcc37e851f0132152c8128a67061e314c17082e702f504d632086490bb2005c10a83f907e60ff41f58135039230c46228be1186a16a424141c983fe0cfc5f98c0b039216bc4ed433f842a0cfc66d88611a150cfe10a8a6d031216ac67b41c9842a2fcc5fb831d027a156a09ac6410c92176400b8215040207ec0ff86fd0a3e22642a58521026a2dac67b8c3117e607145368a35204a26ec4b185a70b4621ec19f84150b0e072209ac6410c92176444c8521002e08540fd81ff105620b45f085af152a276c09a916c905b005c41648618b5e29b2415c017042a20ac605483f95c2011a416c215105700d48d744bd808e2b8425e480d8c82192495544bd897a26ac07583d704e2167c10a801714da26e2075c3d7008e) (ReplayFast.packedGroup 6 0x8861e0822304420d3c0be482f880a0084005482d892a2bba415c4b30e4920961c2881b85c6206c172482196b21da422c861d101118863108625138103860708110903b133424a924690370d340e78af1189e01b2186c34d06660f9418642d985ae0b64428481786560de416f480d9152242a404c02b085a10bc27b839481db03942c380ec900f32cc19783cf02ad200e4188a328fef207409747dd893609bc3fb4641833a19040d045cfa532173c1c4812303411f56134826706fa0dcc3e547d18ba230221b2c6590b9a0d9428f47cb852a02423ddc5b723591ec67ba856921d904ae952812a86cb196432b85cd06ca14723d1d1dd1dd1017632c805d0a3d1dee2e5851c8e3b196432b82d70e391dce03e800f0f811db6178836511311d8617282df0cba02e4134474185c6266403647078df6492419f84ba876b16141da861102720756401882503a91c160a781ee8b3b1c1c2ce425d86b60972381c37b0eda0f3417246e38c96163c22384e483fb11643b48b590d6a187426981fd0132129421446dd8c2e138a36dc38b0786099a369c4cd01061e5a364c52f0d8a1464220851d0cba122c47546c58852196428e435d8cd246143ee835d0d4f2d4c5ac46758b1a0262329c6250c3a0562328cbed0f4d193e1bf80908c930e2c1e1897a8a731bd429c851a8b3b0d143a0435f86be16748ef4641878a07ba319c5fb0baf13fc04c45d58b3a0d7c3a445a7873e0f0c0484041865a010215fc2bf02ad168e49a85d1071220f22c4c65716ad161e27e89a28afb01f44f7453d8026005c699453b87e20f94151826483c7078c0ec80e304d62ed41c54537951e15a426c84d70a3218a4167452ba0de0bbc81d450d83b2055a283cd8f1b5a0bbc6f244e99e9e154c7a844df9eae3ce41778f88897b18842b644b78d0643da251c45d013112363418f6c89073d2423fc67d1f0907b64c581ec88a719f484143e38dda1b2a0d6c1ad07c511463418868870f182428585770f7621aa143c02b0a6e0a1a092c5cf249204941c344218c2e112220ed23d110a15a408786b50c2e0fcc55985b7013110561c182e487fb0dcc40343fb84ea0a5413243f982ce05621fac4f708ca10b211bc61d085a13dc11b43f38a3622dc28f407588c601d21f6c69f08010fae04184c917390a1e143851a87bb0b94170920507b30e7c04843d78cb222142b4805c808301044a2428780820a1a1ccc041170908de0208236872b010429e43778082266a1b2c0410ef50cfe02087d0866301043e543118082128a16dc0410a0d0b3e02088a6857f010450b42b380820afa154c0410839091e020824681570104055428b808246c2142c04118cd085e0208a26842b010461d421380822b42108c04115050836020848c841701042c4420780821142100c041105d07fe020828483fb010429d40fd808203f20fdc04107b107260208c82837b01044de4195808220820c6c041166d05f60208aec804b0104012414180820e6209fc041187d04ee0208364826f01041ca406f808201ba036c04100d904d602083fa821f01041fa40f580820fb2067c04106ed032e0208310818b010410b40c38082084a05cc041040d026602081948123010407a408f93b2149c464408b93b2149c8ea405d8082112430b8ab30a361dfc2be405b8026240a024c4a70cde012202cc5a90d4d015e08788550f610156502838e809b1f2443f843e8083010420281fd03fe00ac09484530255012622c8428808f13249234043894e1a6c364404180b6011c32882a90c9e1904329808f03f607f402d80410086017492180550092102402382db13290126351805a8087010c02d804100ba05dc02386510552193c32081fb03fa194c0ce819b06c20124026808f02810136026865100b6085408d81fb03fa01040cd8361033a022c2cf86e30db90136328800d019e0242024c04700b6022c2cf804100ba194415482150c9e19043298c95193200f42aa9245011e0242021c05b0082011c0fd81fd033a11fc222844b00b6261c02381fb03fa01040ce847f1a26015c04584090ca2123c005800d19c1010602d8409008e0fcc1f5804d00b212bc34d8049132a010437c86fd0716010c23f851708850106024804d0082193c320856f088d012602d804700b212bc048804d130e0124328848f0896118c02b8ce0812b1fbc5809024812719b40be405980b6011c32882a90c9e1904329864900b1013602d80470ca20aa432786410ca619240268059811e12fa026c04d00b2016c02384af0d36335c3288bc3002e283c02d80470ca20aa40208641040207ec3298af113d20d8455684e517fd016602d8047095e08540248651055208040ff803d01221f2443d8059026a024c225807904aa280a049c651008e123c4ba8ad680b3012402d8047095e02443288059089a2692048c0470ca20aa40068019002e004c5d986d316ed013602386530c92013425f865100b6011c2578baf002e0854617803d0092123c10081ff0122260412a83dd00f102463288baf002e30bc024895300b3085401e86511326011a026c0470ca20aa404480c30db62022024c05b042a0104327864107f208040fd83eb0122016409f8987185e01244f48c39188a1e8c2b98c41067201343ca80c4812301f402d80470ca20aa432786410ca6023c5e7867917a9023e01181bc811b)) (q (ReplayFast.packedGroup 6 0x155c5d0473f8a4e4bc2385c2f70f6919b601b803f1bf50ece3c683ab115d0d0638583b306821cfa16ec50b081e10d2031c65b00c618bc4ec406380c628444c884950cda0b74551466d9322018c50884951426264400c806314220a9455580830cb6287c93b89da85bb018c50882a51556284c3368990854b2b04152803113b600fc1b38aa2854b1a0c55180631422196c005802313b201fc4c884951426006490740638cae274c46589db139a26444eb8a1300321ef43f680070fb2196c005862f003a27644ed80f1054a2a8c22687b300c6123c3418235165e285416e822e854b264450980190cb6002c00e89db0c5e276407889d70f7a1fb400391730cae04fc4f384c1142a0a9406d49e792aa2aac4e689d70cb6195c10a813709820a3431780db01e227624ebc657101e275c4ec49e5803647124f0c9e52325276e33386651bc1276633286671cf9028e01180a293af01ec4e9caab12aa100450a86831545273632b802d00662aac2008aa290bf196432b885f0e81272e32c8019138b1efc3e4888b138721ec94749c18aae2b6a42ac85505c114ee13f853a8d8f0ebc3638bec937f0d5c03649bd869e0d5440c49bb893609bc02a80c0858b0fa416249b98cb20d441ab82e0936f073c8e183610b3e24421eec9cf0cb20f7468f82e08f6b22bc3da89b3864602424d6c6fb05ca1dac17183ab069a02424d5ca8f091612ac04c42c5858a20da2a1c5431061269e00880151a6d2106420803b134d21064208e8f0062351a420c037006a26aa0f4c84103d21894224435b86b6324a10fc085043d1c4e0168712935700b46b249a7806a00bc6a64543810a16ac2a1417b80fa05ea389c0070f8a45cc38942898cca0a224d2d0dd0cf2438a4cdd0d10cf243324cad0df0cf243620bdc26f02f5264e33e8dbc878b0f14072498f9f6a19e47db49539dda24be33c8ef091af123c5fc45b38b660262465c65b143d225e24d89be90ab24ec172482d986e11a40de46e387d2232a130c08104c1183e497813c82c3183c0b040fb8b0603ea2ccc5990dc51f7603f882c8f67004c3d94745802e1f721cec00f10a903261ce80c883fb19a40fe47038df61c0a123c029048d0efe333874483af0efc0eb47df8046235a382c3cb0e091dee37c877a8a7b006429e40438cde010a3cfc0190831092630b8896803f007c12446338cce3c62313c5930c650e962fb83a487a7189c1e94005800a2e52123c245048d02f614a80bc8e8b094c3a286908efb007c8e245058a0a043239ac26f16091c8624b807f0b5245b2376c2bb0c7e0a8a33bc3cf0792055a309d2d70d1d075e30981d68cdb00641ea45f19fb2436489880011f0514fe29f813c89d342442aa90a0819303242f8867686370c5c18d84e88c3f3dec18b8f50819f033c8c14619a3461f7a2efc5c9013113fe1e883c30ec90f1e30f83c6870f1dac30c876484ef0f0c03641878bbe0e1a09ec6f30f06254c336872106b204f41d3869904ee02441bf8765030e30da1ecc405080e13fc237418787a201b209ec13d0d3219b43c186cb0a021bcc39081870e862da42fa8098830f1a6433687830d961bcc390895306b21bb40c386190eca169c1334187830e29cc3cf83d88abb3a8c7648e8f00023b2a0b0c7350aba05822f4c5e90ef916e630b85b909a602624c5c9410b8602622b9c6150ae6190c2ec498780a20cfc2f1474187061c8c3a08268930316dc29985188a171f2443f88910a1610d24b9c5ab20bd25c600e91c085ef0bdc17d809091f323e419d43958cde129c396839107290ffe04083fe9103495c44e88ac872b220458884f9072925be5278947068e0e4439680490be60b3a012c67113a200944bd496d880e3cfc33d8f44811f1254047496387060b7a4b0c0ff106d256e1f7827f0fa9235e0d980b28b1717345e984870cba135c269851d0a3e19042c585ff0131202626b84d300560e5440481410861180613487670c022b3211bc459046d22ee07388d701d121b60088b2a8b9f102c2e7800a8f3b1f848ae80a10836069450c452984de125c1c74343879e2cc20b0c7350f3903ee1a1852901f60582406c3cb01210c7e45d886d10b60bb418f479d87721e722aec80d0ab9253637e832d129a0b824acc49f0131254e379866d2449061e3798699030d253e40c894d9276071a4a5c02b2389251e2698b7e92770e7c90289cf12752516334828692870be44574655836619524a0c51f0a3a24fe2b2852f013124f6249896f08f524ee68f8090926f0c3c81242378cd2111c11b8444925b111c50d8444920718940718776904319a4410442f8dfa0a1a212c6730a6a1bd42148425085d23962268013006610fc23e854b0b3e1064290851891a70bbc59448d18f9246da184c87b1159038627e80e0857f00740b3812f06120c1415f406586020192453cd930cf2363a12bc019114e004c006830304ae361a465c5a7079e066a45bc407232d22a66ab8d471a9e00046a448a7801a02aa439c0831749053618c814c90ab01ec01680f1136e1ef2412c6fb104905760e1854b02b9142e21f850b08f920fe28f87d78a36112455986170be6340c04c477d8fae1df205ec69d01790c461cf83108fff16643a4445b8d2a306434843f585720fdc1f486a103190d2633480210aea291c22d8d130b1617ec30e83f50131088e3ff884b0691) (q (ReplayFast.packedGroup 6 0x2e6c35089510032101c5dc8acb14fe0cfc5688b0f14f92b4652b8fd51d5e30b493c8d7c867f0cfc0294acb880e1a845dc8a75159619e45684acb880e29d43508bb915963f62568cfdf161e3eb2565cb0f1f5129d637d91ec94d718bc70c48158df60cb440a89c680df082434e829d19662ed4037495592aa20e22dac5b523590b6616c844f889e29d2534c6791f81113e33c867f1f810b6657d8b9b080e0b6451d8a5715963edc7f0801914d63f5c5348fad14de113c37a8fdf0ee20bbc3a28af2889f295c20e8f2d089e2712537c40700fe2bca227c02f006a35fc2278eb094d329ac7eb8a571fc2101c5688aeb118a29a47ef877114dd2b46131832906460fcc121894d080e020c03f800b1d622b8470f4a6b94ae00645768fdf15de3eb417791e51d62020c535830f15f22b447964af99d62295c7ed84cd080e224c22587dd15e718bc70f4a6b94ae2bb47ef8aef1f5a0bbc8f28eb1010608c45358781046a3cb46bf8a3315a620c2577c4070dfa25f20c2c25503092bb620386f512f92b2e56586791f692b2e5cd840705b228ec52b8acb15da2bbc33c8fd31fb23f747d4877105de1d145634aef84c60fcc21b82430cf23f647e98fdd0ee22bbc0418ead12aa1f3411484410c252bbe2038aeb118a10d4317826f1c392bb600c840714ae1bd420e86791e563f4c576807f158d2bb620389c5005e35ec317928c94d3199c5344ae1853a0bfc4f4877f15bf029c1b6826495b71bd452c4acb947600645cd840714ae47944be86f50dfa19e47ec8fa91d5a0bbc0418acb1f523cac56bc31915a300d45944acb880e295c91e88930982112c3ee8ac78c5e3872534c175009617dc67c42d985b229a416c8a3b1736295c0758ac71f6e3f5c7e2801909260e341ea8eb0958f28ec16c8ac70cfe3eba563c0eb1736295c00c8679071a2b1c2498aca959b020c01689c495973f041ea8eac958f19fc7df4a6994d23f4253acfc5076719ec7ed42d994762e6c52b8ac115f603ac0878a7f05b23edc7eb8f2d1afe00bc1c68a7510710b6633c8fb50cf203ac1c6805100323f647d48fd31d5a0bbc249808311661c52028c6a10766178c16c80509583101c4e4470b8eb6199c8fc83f3026a24ec2b28445013213ec349824f0e152afe04c845d04252aee20589c8955b09bc1754aab80622ada552c2ef0a4e4632551c23b10050f7629383dc952b096c0384a878cfa3f3a541c683144f19f47e044298cfa3ed2124c4590cd214d45138769049210a207aca3901e929d67588083139529be21a862f04de387a535c40b12fa1bf434e8a6b14dd29c6249804691cb13244724a6fa47a46642b48625250d29ae91e81e3233129a633f8fbc867f1bec19f48478896299a19fc385067e0b8a109c213088d0f3641c8385079a211a533c2351695244e01b92729163055c600815a8447148411148038a4e006417788b110050bde17b891294cb20c4060473f889a1cfa110c02905fa0882429c44d0f3d1f5e37a87d710a5084e109844494bf1bf4442c5690fae221252ec0290155295e52b8fcc9033004411d83150eb1088640c8221032d2966333887094af19e47e44a53802e225a49dc5b51001205649d82e08f5b122c5478b648eff486c048424d820e0934038473d8ad21462366c77b10de14642e686da8d930c5c18a8f748ceb185433a466f862a1232109c5610425188e31187a08b171eb417782ed0e7914be31384448a371a0c84441ed83da0562243cb590ed2152c2608b9c890b16a412b849300b211ec2a5888714d6111a22bc3f105450d1e27d872c818b19cc29a8815018a10a2066c36905a5010e337869b00860d1c36683af0199115622b8454888717345e9848722a2162a1f9c6fd107d033e297893f019e262c1f9844288af14b422b877f0851115622a8947090a16cc26b86c888ab1a2c32e851b0a5a14bc2238455243a026247cc6fd1035044628181108f2b1e5447c46c5867643da345c68b0aca15844ac84d3088224fc2d986c48d172dfc2b2856112b216cc2434485928e16cc24242c7858e1a2c6668444949b16cc04c85c1090d162e26c858a8ec71a841e3d18b078e1d8a51cc455147210a2524c35916a528e627b8b7e945f47a41e391a69457116433486128b1f251c2c780990c3a1da2513c459084922ee45d8113252a0fa493e4959894a256250bcb2f0b7209c24d5ca030d3626ac50b848894371a6c145848894332cbc1388a1789a616ca024c049128e0cc41a346c98d92026250ac42909f212224e1c89113851f2e3d386a107fa1f2a175c01105d5284e24d871c942306ec36d4a0f8d023bc2502c2e5073e0b822d9c5bf0b65280e25584a1013127fe4ff8015001e36124ffce25002234e24f9c0190026362a4f8c02d247d1fd611d8a328e3b14f420b45d7888a11242b585d68be30f241e083e907ca1fd4132443783e20d4c3ff8446886b124c35843dd886e1f2421a43cd8cae1bec1bd81c7032e0f3438e91e684c71bf420383dd04660b941318662853f17c48544297852e0a7c03685a704d127be4f386810cfa3a0a4f3c9e71c79041604881bd0209053e0a780e4820b041441b49e78cf238e24edce070cf2380a4ecc29506da0242457c8af1d0d275e3b7870c93a700d43c649cda4a21e7a4c8c2e7003a04c2388c1670e2122be33c8e808f6b152c812478d8a4e) (ReplayFast.packedGroup 6 0x168c1378735151227d48a985210a4e06941738131003a27246ea45a38f824624003915d080e172c3508bb90b45172e3e09189000e45744e685210a4e04f477045a59e0a09bc39a89ed13ea454c6aa8521034a26422d1c8ad222d16862038a748b1f1f24431412b810e05dc2c78037006200ec3368ef51dee354c74a84950b5600740b38a610a4223f409585f90c0624ac50f458f810e12b43e488910b42163c72e84f121c916561c287c68b1f12b43e087c9112246242c78e5b022a288c7318e5f027a14841ed458f895a1f2444884f1095a1f048c487c511ba20c477a85952112168c2c7459580023d8c28885950a42149c873813d21d5168e3e091890f8a20c40bb8943178e1444290852721d61b9c180813d0ebe04c4157812d21ce00742ca835e8b43021c25687c91122168472e8ef721ca207487945a18b3e12b43e09189000e45743e288dd109a20c42d585a50b423bd46608cbf1cb6163c84480011ec6165487385cb21d6149c48485e50f36168c56e45cb827a29cc290836115ba1e7c28791770b4713ac2bc86188b2b1cd40608897108e37122c7c6fb0d420e1417186e70ed60b9c4eb90ea895b02140408a908853101c4e48e6c812f0c5481240878d06021c2148097148110a634f8409177203ac1e34087810e025c58b41958cfa39d204bc4290ba224d44c18195012e136404381458d062cfa04bc20b010e025c2568225028a2a1a02ac26f00aa1cd2256c3d10853025c043820b150d05164c184ad0ba22b1434f83890f4e20d40a240b193061f4405888c2810f27741e88595147a0f442ca80870d3e100454140878d06021a1e8c5d113060e243d388c30d8e168c1e88766810f021c2ca84290af6289a254c58f0951129600682368853260c25384a50ba2260c3d388c3106a172a043c5d5085224d42e880870ec6219a043c4290d76175400c80870d8224d42e887628d83006474a8e0d006e1b02214c59508521aec2ea85950032021c33e8f2a8d77175435d87470ba224d43b1870720f51d1e00c89350ba21d1c3b1c4d707121e9c3bb81a28e8f1d1c01d87630d821c1c72146c180f61b023b1c7071db11d1e3838f4e8d83260c24789350ba21efc3f186c10c82069459d80a08d8318945b046bb8b2a1aec4128fa48d77165435d88251c291aee2ca86bb104a3a9235dc07b006e00642ca869f08121f2407b882517723eaa2eac5950baa1aec21445d58baa1aec2ca869f0812042c33e8bb91fb117562ca85d50d7717444c183890f4e230c0d186c703b6168a2eac8251501172e36385a28953171425445958cfa025c621456380fa02046f944a992b2285a1f6ca1f1bb50f7e24783de87271f1442682ef072645c2108c2e71555025e341809682d7454c173879c812f4b040b58211104a117c204869f1772192c04b880f0c26008c2ea85950e8e1fda14fc6ed04cd05ae960869f08022be496085c502d6285c4ac829f07da00c401b8d5087db05ac96085c5142e256414f8a03104a172a14fcaf9095220941f6869f08122ee414f856300fa37dc0858e048ac7006411287c90d750a7e204869f25822ee400c816b0b8a285c4ac848f140602042ee8ce10a42112c222844709a616e404c87ad0c061d8c32c86130baa2924096416b844a4b0457c816b053e00c401b88411aa2158c65c429f82d64b044128af907da0a7c00a80110cfa350214fc69f08122ee42c78a0f0b1e1ad42848177010219f43e2884d053d163e325864312de163c515429f853e420c27a8f5a8b1f163c5ac416b844a4b044128af90b8a0fb40bb86c11082158c0b581ec8d830064112869f08122ee435a86c115fa10f435dc0f70d752bf66fb80011be11b0600c840d0a1205dc04086c08b971a7c2048bb90cfa395484190d90b96435257dc01d00e92be61b392c095eb19f4404c68121b51b0633e87c901ee0a7a2bdc66910121da2254c031006e1b02245c2ef1555025e34f8751095e27441418096885b15ec10740c3804e12a45c6848b0cd2030c2164a2f8076330a433c68121751dee34091088bfb440c290837f827a43ea082c105037a0dfc61b45c589ae17148e145dd810200dc8d743ed8cfa0fb22e5c2ef02f50f1e3bd8bcd0df2172c34f8565078d0fb634f84091772082c87983ed22623c3c04080370bba219c899909f062e0bbc55b8b291bb600641a490cc8bbb19944129129213e0bbc55b817b1bb6177473a43c7945e17f41e3426b80da09aa576c445125a187432584e2959719a42174ac78cfe3f6a197c749239e0d64170432785fe26c426a89a3048627a2104c2ff041226c414e8327065e0632537c6a116b908e6350841f12a20d745ac876909f608e252bc55324890b66227882105b128ee01c85a92341218e44884f085b30ecc16c429985322ef21d9c67f0765142e226850a85b328ec16c8a691f890b6616c898e8e2700b40418af4890b0bbc008871285b30b645658b9b14ae218c53f8ac71fae3f845378484958f101c576807f0cf22b1a576c67915da3f7253fc255176229fc2318d130cce488a576c4851fa5218e16c8acb00322e6c52b91e515da3f847588fdb14de16a4266905f173a218c6bf4aeda3ca2bb48f280190cf23ab4203862f251a38746bd849524ed2bbe2d486d295db020c33c8eac95c333741968a97139e0a6c568c9d901220be416f4acb85b2)))) (q (q (ReplayFast.packedGroup 6 0x10746b842119b8a10746b640978d0608440408037095a008437c8087128a025c34084f50b2a1a8441c8a5915560bbc03189c521bd165601b86f908161a8441c8bb915560bbc2da44f5806e020404386810f82212c37c90ed083a1a8452c859509ea448a04bc6f9128a00dc04087c11096025c07585dc88a7378c4e28dc0812f371420e8d6d012e13d42a585391ba908463418021095a021c04080370df225142f585e9042203ac30789c508a5183e34090a68bc7420c4e290a48423020410885e28bd31be44a285eb010200dc2f48da501d627146d545e98df208942f486848bd729ec01b80810bd61f14418812b0fea0b9c2f145eb8df208946e28da90bd303ac20e83cc8bbb020401b868101eb485c4e285d4819f03ac37c866908b203d429a852d06ba033c3778ccd0ed1175633e90da8ba3152c41f45b5a1722714031459587263dca2afc669107112ce4e290fa895b25c4010448b8cfa03ac87d43e38df216d20cac68321650086341802082f71c942e88a4680430084008801500320034112867d026208dc5bc41319caa36f409890b682571a0486341158c8624b2010c6830041009e2d58a2080430454013808700423bdc20392010d422ee419f81311e223b6c2458d56822b021c0139201067e2cfc3508407177200dc33e86a10213427c1c9913080eb1a848729093080e2ee41c9911080ab006c689857500ea18740844027804e015404385cb0bda1794507811500622b9c33e84631ab504562ad867d09263c5a013c0870042015434c82250cca0a0c0ca88711dea16ac08a8ee5004e12cc41580b7105247da08ac6b71db227441b08aa51dfa21e409e848f0a42298202ac02100aa021c095817b022a0e5e0138236822b101c04080370f824624003915d010e1a845dc833f022a0e4c7704131880e06ba095c0370256009c33481f307b61484218848f0ab504ae04080370f9222440f98a9321f6288c85b4055810e008404080370f8246243e2884d00aa168409585d5026104ae34c8407177216840bd812a832b199434c828313a225ec31f875d07c60a8a0bdc081072d04ae04080370f824624003915d0f8a213408a89d107260d848bb9122822b41f4456909680ab020401b87c911221f0440987c5109a022435b81f30b562a4c4e8836114da06440c981cd211a4914169917707b615dc17685eb0abe22ac411922e8043021c25681150256008402a8ef71e1a05ec1a48d5682f72ab46ff4055804204ac08a8087167e0d2465e819517a2125c02a91ee804304ac08a808702f60084043834908b216540188ae71aa9165625687c1231216542ea8dfc8b2b1f048c485dd0b2a172a2eec5d51e0900862568ef51bf63be424b826f0b2a0bac01d87171aa63a5444380210fc245cc04f80c101de08d4596417b8256045404384ad02f600dc3e091890f8a20c433e85dd0baa39aa2eec3490baa445439a8dd282f704ac04380370cfa3984874859521f504ae8b08115010e12b40958363006e1f043e49189112217742ea817a8bbb396c5498e6082570454043812b0bba172c2f2c45915cd177609585ec8ba3148446b412b822a021c25680370f82462409585d10bab2d9c47045d192ca21342d081318d3210145dc867d212a447c2f2911c825712b40f980370f9222445498965109a04ac1ed8521148e04f43bd908d0bca0bbc5558dcc82571a645ae4115810e12b408a812b026242cc72990bf1dd2432c24b80551b7209bc01b8913000e20c43f080c1013e08d40778afa826312b40988e511c9e37e41cbc037237104c60988ee71dd6125c13785950e2e0bac01d88871aa23a4c3f091730142083c0d282e7003a255a098c0370f821f248c4889102620e5c2d585950baa420456085d105de435a2eac7c123121bec1c282e305ce1746289854b0aea2aac6dd4595892e156a1cbc407006e4304137915305ce1a845dc90c505de165483e4131a16242d42d5849708f504ae08a8087095a04ac8598ee9006e062c86785a120fe0bbc594831721a104ae08a8087095a04ac7288df9006e1f244488a931ca904ae08a8a0f022a021c2568037025646e44b2884d006e1a640bb85a120fa04c41c990c482631bcc307836122ee431a095c0370f9222448588a93216d04560958087095a04c408a83971bfe39a458f8e72872f021c25683971bfa3804505857f958238121cbc0370f9222441cb8a23152639ea1cbc0370f824624003915d115a10a208ac195010e05ec25685ab022a16846fb83970a22227c4278e071582179470243978a42149c09e8e04822b00dc0c587c10f924624448811515263a020bdc67d1cd504c609581310ba217540bd86aa82d705ac003417b810e175419f8495095a1d2c01b89650bba3384418884d118a112c35085a3072e15fc13784350e1205ea2bfd09d05de13d455b8a331eee299c6ec4397a2561254670857f04de10d48a983970bd11866175866c8bab125420385ab18c2156c01b80310d422ee453145d1892a021c2e885d50c3200c4336c3671aad1866256920e8bab021c2568495184517462d58c610ba2156c0188a610a4204f41b38d5c8ba300dc2ad4131810e2f440438131006e172e3408f0a8b4b09bc24d87288b47101c5dc41318256021c25687c5000e1f0441887e122ba462409888ad1e12062c2d24131800e1f843e28831080e) (ReplayFast.packedGroup 6 0x101411b86831b8e06bc72e410980320034181819480eb021c0958075019e217203ac68302560cfc04b808705b201d40428109012e04ac417803123dd042620286a1177219f40844075905e0cfc1088a7900e904ae341808705b200840bd8085085a0d8c21e86f9021e03ac09a86a1067e20e4152848b00621a0433e812b2109122e6d28d691b7e00ec1c942a5810a122c01889c50c1e0e4c152448b810a122c33e84f4826b24ec09a8212891700ec3408452887b025c8b04363885a021c16c817b06c6219c042868500621be44e2848a885b0d9c04b8971167d0d8e04b8b3e86131f244488495236a13c2108c0310076374437c821080eb01d403e8e6882f7021c82c4097810e0b6404b830906c61a0c0068237002200540bd8a791a750d8e34180970022005400c800d004210a4005840706c6393a214c00d060636d2184c097002a006400680870d060c221b1c3630bdd025e5748096825745143508392812f1a0c0958097010e0b6404283f5085210b421e82ef1556264a21ec0852172146c6df442d8cfa0d9c85b44298d4202148d284290cfa440c28d8de4885319f41b3910287eb1bcc3508a5910b904ae341812a844f01f472841f385de10b2095c097010e0b64095822703e6104c214422780fa0fd40f986a11dc20bbc40188810726089c59344298852396a1fac67d0de61a8452c90e886130c0c8588a791cb5025e0108097001a006400a8011067e0c248ed8e410bde3692184cae91c820d8c6d24097810e0b6404b8309010a16ac19f83f50b96178421e43f58d0616ac1fa84ff1e9e423c01d88fe8bdf11a401180ff020a05bc54a45e1807e295c4828f56887b3d3c5179090812f021c16c80210612021419f8ae9087a172c83d8ad51122025c84145cb95d202141b38da50a3700c48dc443d8d0616ac1fa843d09ff101c1b3862f09fe00c455c44ff9b5e023c69b443d8b56423c2938c6107b612540188e431b4e008c1b143f58d421bcc52c8a7686130cfc184851a86c7059c07f807107ea096c0fb434984de126c0b5430995d241f4350840717720d9c31790971b5239140188773087a462418441f788d2193c41641318d0629da010c683026200840088015001a1a040fb82371b9907de2028349035e3992098c0210022005400c867d02610086341808706c607dc01082d90d023bfc22c8669080a1e9c8e6835d088a111c30e92210dd6138a0fbc68303ed13ae4a290f283ef0d8c27585cb0cd2020c01b8405010e008416c868103ee0d2435083930bde47346f541f7810600dc33484050d420e4c0fb44eb810e008416c85cb06c613ac03d80870d0229e473744eb806e178417786810d42107c891436389d613fc2e5808700420b641b186a1118609b430486831dc918262038bb91dde2af418b8ef086c7021c01082d906c61a0c30486b100460c0c77b46099186173c1368dff1dee01fc30c43638b96021c01082d90d060d8c20985ec8bd70e242f587a686c71824203836300621a844618bb906ce09b46ae8d310a4e12542bfc2ef24b90d8e2bf82ef06c515fe2bf807f06ce101c35085ef0c7f2ee46ae43638bc201fc1b146099bf601fc24a87a7118609b41758d53003a18fc45f816a89d713fc043802105b23b9c2e78f03118609b435084eb0d063bd2275cbf517e21d2c2038367177235547848b050a4e13ac41844ff810e008416c84ff0c1219b41c485cf0cee020c01b802311ce167c18187a3234119de46187a70712020c01b87c9113e19da336c023060619b2304c699010e008416c88c304da173c27f81d30f4e0e2404180370f92454c175887b05ce1824493865511ce176c29085c9079e1c1490a877702a226346ec4609806e020c8a982e70f92227c304469989fe021c01082d90d32173c01183030d064392358c02323811a66043802105b213fc35083890f4e230c23488bd0d320b9c47385db0caa17241e787770d5705a4048469984da021c01082d9232620c444e86778046239c2ed86090b3e0f3c28889bf0a42220a275d257113a2b743cf850f09d61442304c92724ce239a2f0cb3b22a515e60e1855089d718242f0857909d616c227fc5cb010e008416c84ff0b9e19dc461826d0d06020c350803707260bac3408e65080e0d9c5dc8d428cef394473484290d06396a214c42906ce2a8c69e463f803a059c494867704b60acc036812889ff01ec01b85cb010e008416c874b0c7e1a643d388c30bde09b415b803700f61a841c98681044a1aac358868309fd1ac62038367177236fa27fd0b5217213fc15146ab80f61f244488495103a05ac00e8de68d33001c3f087c9118e125c13786b122a6028417780c88c7f01ec2f786810c7d19b634190b08c7f1a0c6eb836721d917be461826d05d517ae47385db0b921dda2f4c67d0d0642da2e5c5cb0bb90e1e3c186f30d320e243d383870eca13fc3d245dd8d0219f485544ff8d321bcc3c184fe8b97021c01085b58e0e0b622cacae51d2912b65d690a4812f131c2f740218d0600840438097095a17b40088031019e03ac2ca80850c0a1a0477880110df2270c78d4595810e025c2e544ad895a025c010808700321be42ca80cf141d16564a28ee4895b025c0108087095a354c6aa8085044a355437c80cf01d610746a88d591082271204bc097095a008400c80110df225144c944f59b92)) (q (ReplayFast.packedGroup 6 0x11242238ab30fae15d4260844b033e1b7427182d90e7a1894290919902b205a4187830d02320ccc1e08183250201d47f882ef20ed01d623e80751d6511f604185af06d223348d0888d005a212c6c091711b3d060601683928247128c046862d14864a0409181810cba1bd42f7803501060e4c0d8d24b20e90606205897d0bde00d404189c50bbd048e04190471e7a410c18c803516521b4c177859f02ea4112046c47106c611c4205812305b202342b48449088e2acc2ba84c1089622d436e818123321cf4187862f0a4206c475a8ec71d8a223c76041b180ea3bcc3ee8e08830315a4223844b089213043eb8ab3010a11c420588b50dba466439e830f0c5e14840c0847d200e3654718802d036111f646688871122457420c8b551b09060604280750cee106443a887b1116213c0c08b55168237b20c0d0ad103a393203ac8cd110e22348ae884b0f3e32bc03a408d811a060475a8e8d1d8e3b1476083690b5e1e520c0c08d0eb6102c0c086590dea146c0c2848b0b5e11f4336836910c23cdc82f8d62830325f453f81810917145481a418188fa12b40c092a0811b02143ad848b0c16196437a851b030a02347718f271d3e35847928319005e234a046c0850e560da42c486750cf2357c0468f228ceb356c0468f1c8c17102c4be8a7f0c16254a307c6791e4d182e04285890c1e19e430544ff8cf23a62245c0850eb6102c24586590dea146c0c286990cea1adc27f8a35006a22449398831109a1b9417791470c5e207474446b7a15e42b233ac0850b5e19b41b488610cea35c42428f828cdb16bc04283f5095a19b443086d3241e0d8424a89d11c911a66042847d0cef370c843848521c1122e205897d14fe122c33b8699146a2eb489f867922851a6629a8f868d0b28d44e146778b5e12b41b488610c1219d633c905f1ae91826042840b1ae218245aa89c2895b16bc3368a350da612b2336cf570cf23d4a245c9a508fb16bc23e836910c235a482f8f5a88fb420c3698f4c83030da443041238eb611c409187af08ea20fc2b2848b08ba193c222851b098205d42cf818108fa1b3a28ac679205d11f6041879725410606238812308ea11f40c044758eb619b20c0c47102461ebc205875b107e25f42b28a7f0916117432784450a360d7c26084fb0cce1a4c0ba82350b3e14544a981811062458c23a8f170cf23c6a091c40b001615a42248ab309c61b740ee819d02461cf223ec75b08fa19b632c86f50a3608a4328c40b0016122c2b285c30892189428c8123033911f63d7808308161d6c41f897d0aca29fc245845d0c9e111428d835f098213ec3338693046a05d42cf851508fa221c8b98651030328cc1738727030204b2328c0830f2e17fa327c45d0452111432b84fb026e1a5c14d834304a60ff40484619882a1d041e4872289472b2c25145f78b5e1b4a2e5d24f20f1128e251862d08e21bf420e85e101061bf420585ef006a172c33c897d138a41b22e5c6fd081625f44e29068894711c437e841d07e6253c2a5830f06c6172c17d82d90d9e4094950446d9e62409475b42fb929e0ca41f985650eb61bf420e874108da128c17d45cb88e21bf420e85f705b202142e585890dfa102c4a986190cf225f453f860b9e36182c6af46198dfa102c4be8a7f0c1f3c5c6ad860b805e27122e5c94f061e0fcc2a584710dfa107420590250c1e11142608ce519f22264290860b0b963d844be8f81092648548af8b5a8c172334443915d0bfe4854305460f87e6152c4a7830f204a021423886fd083a102c22584630c1e35dc7b0897d005a27147c0460f810a16bc2ff893d0c17182433c897d1efd18264be8f7c8bff3d6c33c8f5e8bef253c1f9856508e21bf420e85ff0bee0bea2c4ce990cf23a7217dc44509c613ec17d85888bff217c43845f787e6253c59985650eb6117404c85b7056117be26a8f448bc3411c33c90428bbf41b433c906888db16dc236889886ef17dc1bb88988b973e1c8128f2085f70ca419182fa86df262c2db894085f7199c349877f05f60dba0cfc569156648f436e84e30e7a07748cc815906a2046419983c1033d172633c8f388aff35d40168e9c8a6b19e47c6448b813216dc245451b8e92473c94e44ff9aee12147c544f58cf241e226ac6791e91122e0db864088db17fc320446b8b6e200221ecb590ed214d42b28a3909c510a676480351e750fd61fa8d4f006a359a1fac02d005e3a421b1cb59018b1da42b28ce5246a138c27d80c506b90a9631e879882f713545bf409797723d7203ac0972105000e34180030043208442e400380ea173c8b0817b07ea008403a8429118609b4001867d054a17a487d91030a4e124c2bf42a59186104c1528650800705ec1fa802100ea0d8c461826d03a61a0433e8de7160a0bac418807f1caa3a04293800286c71e9c1c488c30d42287c1b18661037a0ff41d7842d87a61d92214c0750e0e1772152c8c30f4e0e2435083fd075a038c0d08445089216f41524363803a096c0b7836300e211b423580df0336068c0db85de86c7007412d860a854b117433a42378aca2afa108c07f061106561128683257104d62098e6a825700740d98a84821317240f0819c812f19e4842407580ea025c08486f9128a008404b80750212004400a80190d06102c21481af1c9e118c1f182128213004400a800d0212) (q (ReplayFast.packedGroup 6 0xc0c006805100d6152c41f84490cba1304087406b806a003404081c50a82025481287bd10f6130426884c5061e0c6418987ed0ffa11141188233218e33cc6778147089608d4035828d083225d48ab8dd701ae179c2c180f3063d167634091488b3719f427a45998ffe1a422cac6791efe1d6c34d89ab09ae08522c4c36914da0cec2cf8175228916164d7813a8b0300d4914453da24619e488e45378cf2431a295c6791e0d141e33c8f708853281c72880151ffd0f5e783830d8cf23c2a108c2111b810bf67af80191e71004e80180131b1d0ab67f180151c65088600b89ee8437086c00c80131b05086e7f980111b49060e5a28182842319e46de40f5a4a64012028c0f500a1070633c8d40830748c47f141198cf2437207ac00d238103ae1b485af08e5031600b8019080e18bc710405180a21aa408c80eb0422031408c86f900a2020c01b80f48233060c08c8051044a067e37e822105fa0ab4014865707ae0b841e0833907de26f44dc821b00520bf430c827b0381060e0c1808300a200dc3e48891044a11c4340867d247a45240cf84c1119a2e6a0c1c5370306014433e8119061a0314404430d81062c4c1b0830d0d3a10a2186c681010619f401b913d138a1974186442984fa09a2186c03701061a045898361191a09a413e920f0926125473f411980a204640018c5a82330464295423b85b217448124119818a046437e8051080e08ec4be921e84771a042ea8083006e1bf44e241838bba0142091c07f1be5046629581190dea01442388123010600dc20386810cfa436c4e2897d22790466028822508e210a42b48575033e0b640288225247a11c42b48ab309c618948cc830d0dba1cf40ac811902d20ccc1e0818302be1304449844b0d52021401b867d0a82141c44889f1119a08ec8174429885214de23f80508a571aa4028447f8d0211fa229c493012d10a602884530d0218dc01d8428818b03145ac4453862a1772214c0830cfa105e855914511a640b21e6c77108690846340805083db1bf410841258b3607b2087d1f1026d025e5a8841680eb4a2c125822f079219ac3d78335069a0d4c326827d08b5014645b805080bb1254421405180ea0f340758a7f08e2033c08786f900ba014404b81251d1a114c6b1412588e201740288097019e173c29582d908523adc2368ff2812f03ac0878ebf1e6a3fe4236812505b1014602e80970a6e03ac23880cf021e14ac21480511e9914de075810f2411025e02e80eb14fe11c406780970a5610a42e782d90a7a00d494485368a7b03ac0288ed68a6f101c2368da50a5218bc72044298df210a44e2452b88e202142e782d8885303ac53f810f07ea01463858050812f017407584710b9e0b6421487010a56021404b452b80a23b7204bc4290e0211c407585cf05b2033c01a846d214e19e404b446d87e6253c2a58936812f1be402885e280bb03ac53f8471019e043c37c805d012e3a346b18f3508a72b34798409780ba03ac53f8471019e043c20385cf05b202142298e931ad21a84242809688a7021408780eb14fe114c37c843315d62714418884d0afe1b9433c82ef08da3a6c333859488db043c37c860888a735bc74b8839010614da02ec0eb14fe11c4067810f0df2114c2e782d90a5614f441c805d200a152c18c846c8a7b021424989c3241e28d4545452b9d7e409c41c83190f6a0172229cac10a5611c42e782d90a7a03ac53f8471019e1be441c805d0a96254c0428035204a0c6486f848508a514f604280eb14fe1be42038aeb0926270c426920f146a00bc6af86a1175618fa295c0eb14fe11c406785cf05b202142958eeb1b7620e429bc48500c514ae0428abb0a5614dc78d8de3090a450229bc3190e2a2ca456980351ab114ae177842980c620e21e6c52b00ea03ac23880cf021e1be42e78b9b010a0f342149037138a40e2295c07501d611c4067810f0df2173c5cd80850a563cbc7f58fe30d0a3aca295c47100ea033c08780eb0b9e2e6c04286f9080e14ac3508839177214da295c08501d611c406786f9080e1a845dc852b010a411c83686851da914ae18c852b16520b4401a91cb109e270c765452b859619e429545379e8e3cf47a182ef1386272c4198841041e06bc1378e0a818b1a2c0624531869e1dfa253c0891425010e25380428a5b1c0c4d642c585720b1228ac3e70dc5136e29b923c86ef18e41bb406f8d3a01ba24fc49f142912b614d89d8894714b449f447d8c761662210c6150841093600d824c88d714f44ff433d8d461db20eac5810b39012e333804a81530eb405440038406000a09cc611027207542c2431f867a0c7a0fac0170f3906b6350860081c707d40d640058b9601d423880e305b211f42f786f50cce0da42d78085000a1304689844903e614c45a387c1005e11aa23eca4306d216bc0d89171109a21248b188f30eae11f446686df1e8911f604280050982344c5b8846b9b3a19e46d04005810a296c8d0888d1026212c00240e381c610f637a846b046f20fc0f9c561046d038e52185ef036210f42b082370b6e25c420991ad036e19740d0819d06c245c40f9884d04da27bc92b826700fe038c5b884451b2e112c24a871c887b11242238ab309b6117c4c0809880eb11c403a80c516b201d2091c669087902361ae8a2b199a0fdc3a440758946023423881230ad2) (ReplayFast.packedGroup 6 0x1645b8005018a029c0d340c58d02001402880c523ca45f2062c00522fa101c028829d136245a419a83e5240a0a8413287b70015001645b800508fe0014062869d02f608945ba8141000a031434e8adb00760c5420391d7044a18bc33e89ef00fe105a062c0050282043c23f822516ea00ec067822506ce19f462d90db227a379c00c8493241e206404282ef173603cc8a24005880e465c053810f019e050482e9047018a01ac0024199853a26c48b485f1066905063408407232e043c0cc80cf819e05020ccc67900d6029c0878b752086031400240a780a2101c14e89b122d20cd490285f104ca0a84053800a82f7014426c82a703310506028875b02f611645ac814104260dbc28b8424842709240a0c0510eb605ec22c8b590ed2128c21581410425067e9428623089106662448199255e12842df85b3117615849134185851206120a0c4b10119049643286ca821f1d6c02884d9080241ac106865d0aca2932079c43d00a101d624a916509e101ae37c805107c608da028c06b00ea067c028810f00eb01d402885690d6a2acc3c885b3013214cc39e407581e601d435980f300ea1ae2079c05101e60144092814100ea2e6c02886a300d617342218365054e2a3c14284d70c82180c25f8c5d01324a4457885611a061b320a0c051024a01ac028814102ee01d4120827d04f609b410b823b042a120c33c8bc0842b088410a8e4b214e126c3be88431b61088604083690442095c33e8d211625095e71e906d09361df44218da0844308848b7423b80ea050411d859d20e50906351887d15e20f0c22b86da847701d40a0859a842f01d410b88092085085e03a86790cfa411a03ac07500d50856340917c834f40f4855414180a205040d3805100d619c41e3414180a21a7c477806a80a301440358a5d16e901ae03580f306c601aa079c68b08aa111c22484d7028101ae03580f30dfa0fcc3ad8565041a02642d991ac841b134c8dd4207a50a1e4c3d042018b9a1db2087c6fd10aa0c8c47c84ad027503ce0358a5f021e01ac17d806b00a20b6407990151d763ccc5468fff080e11b421481af04ad03ce16c80f3021f01445ba40f380d6014421983f301e63c2c3d890c7003211b2079c0510a5601ac1f986fd10aa0c3c2a58051015a00648128506815b19e4861406b80d61cac035805101e602b484a81251ea502b605680f300d6049459040f380d60c0c07985dd00a24254099903b063e02bc7d440f3860602b4035867d026603cc18f927a81e749ec33c8fad015f00342c2813e815b014484c806b80a201ac0568f07015e049474c40af815a01ac359830300d602b409980511e0e082c760800d063e3c7c18c813300a23c1c09f813b09a6135c14d82410dea3c741778abd0eb209b411a8af104620e2c1f78334815b01ac181800d00a202b480a902d015e049479b40af80a24054105902f026645bc7c985cd08861a8c100813e815b01ac05680af01e6049465240f3860601ac05680af01e604947a2831f021d080654784d70419043e0068f2b0102043c016801d1ae1043e1b487c1109645c47c181750a72085c2b08a1881e7082c0928f86815f01440878f70815b01ac181800d026600d4079820b015e0c54340914924b21a8c7ed82a70b9a110c1b284d702fe190437a80ad040e105a057c06b01e60c0c057820b006a04cc006914920e208047ed85cd08860c4c32e86f5042a451426b89e30c821f14056820780f63a0a100c03501020da43e0884b22e21622057c30300d603cc01a8133001a08048b7800d015e3e7c2e6844306ca1a8c09f800909ae1bd4320906f015a0e4c03d8e38815f003418f8fb50d4604fc3ad8adb015e135c50c82071fb21dc470e82ef0e8902be10a84d709a63f4c12086f51fb202bc7e5839284030c0c079820b026601ac006907304020c7c7ee4201863202048128ad70a960bbc41f86f5228d03ce0288b75060601ac028911f218604cc0068201224245bc16c875b0f5e03cc23a911514fe20fc6e986510c9e117428d84450cce13ec34982351376008c7354201a23e0c6411d406b80d61b0c154806b041619e47788f270eb61a8c09f8a1915b6135c1008a031e46381c78d82ef0ee21d12154c06b00a20c32035c30300d60b3c1548679024a3ce2167c67d0552003409986791fde04ec09f828d0982134c26b87ef048211d47cb42a980a232aa11dc00d0df2173c11d410f8ad2101c087406b8cfa0aa40358125059e19e47af813f09a6135c12086f509be3e242ca875b0ee228643a282071c210b3e1548125041601ac29a41258ad222145598893247a197426b84db0b9a04942d942a980d6014420384330cf23dd43d8810f910a2acc91e810f09c61cf4312811c80d70c0c028803500d62dd433c86a3059e01ec0408e3d1f420aa42e685611a061462167c00d07262b6c83a420d8c82180c16780990ac21462035c133060601ac33c813f09a6135c1208475027e134c26b82410dea003409d828d09821fbc35180351fbe0e4c03d8e1f0eb616cc106431f88ea0c4e1b284430b9a20fc438851d0aca12042974241907e158450c85c1013101ae099806b05b219e423a87af00a2431c203883f0ac225f453f91191bae1944327845d0a36111433384fb0d2608d44dd8240828f19e4893410f8a2e112455986dc81e7101c23a897c80d7))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc6c9442d8aae34542bc8cc2885302bc8e24425884604ec35188a313be04fc14a83991206258c1fe89b288470e0c1968a970462107614d876083e3069432340a5853a029432e8722830b06142ba827303e21e0211cc4a90471035614e8bd701aa0fec0ef916901211066022901283fb00b40b240c38d46030a05cc6170ba5023614684c102c901264a38b590ed207f435a8049011900f601e8604814b0a7420a84bb10160ca405c82fe80cf470405281d913d2105c03382fe86670ccc16c42a78d460a9a20bc29d035102960ec840b00161f344f484fd014a13742e192408247020c09142a98d3a0aa2153c5cd054e2f4c54784e50c7218844a5842303390fce2cf87f2859f19ec16743ef8d461c8c4ef838311460cb41cc82de87c702f40a043a58d460e921e3c5630afa384a1d2c283095e25ec3768b4885b733743518cb305b50e2e2f985d2870f1a8c1044377865a26c21b7c6f70c31050666e8140835b06b4379877486cb190c31d85d282f30a040bc40438e5a0e44021834709c90d8e35183e507e20a8c5da416580f6059219dc4c711f502c605883d0866701f471342fb969e0bec37f432f86d22442193c805109a00f419d83190ab20d842cb8d14863f165c06e4313891e2b0a0aec30f02b90596007816485f719cc32584670e86184a167c67f20590b1e1c189d085532744257875105060a861d28178849b0c3c032424981de02d211dc97305b107063e4889f112211645ac87690a9613040e04215810612120e0c50f08f21484247842a830720840c18225008a070410a8213082627ba10ac6810cfa000c8a441c195ea060a0dac0231d15060e0da806f008a101c0c181c10cf241e4109862f1c790706022841320e6084c4f74183836a11c41b3806f0306011435085a3038219e483a823b04da230c8d282d883831a842d1841313de01fc4f7906f0a4e33b20dac06f0bc10556041822280df01141658367036a00640aa81c1082601bc2d482130e26276c076c47105960d9c076406f842a19e4745807f092a22cc0f588311e4e0bfc03782350182450a10ace8500fe125445981eb10623c8417f806f046a030489f41c18826031410981c11a8903160628dee83c716a43894155808a06d458783670d420e342d18413080e055410a86791e3a078c0f54215842a07ac7914215892a124c10a41eb8032020c93b41e3892a124c74088e31cf506d6022847105960d9c0da82110022104c4d285a90e26254c076c2ff053a26c40cc830f01da070c0ec80eb05b106d6350838d0b4606d44a98083090a26520dac367042105566f586791bc9043e17f829d136206640aa80ec808b00140228bdb03c503ee0169272808b01140029160808b20840224075800a3c545608f10808b088403a80fb08e20b2c1b38005008a043c8f2873a81f706d400880fb00e906d61b382a0835303b411741a78cf23c3a087c10f000a104c0d481a703d63c3c03f82ff15d608d453241a7800a27cc1508413035209240d382ff053a26c48b485f1049e02441b981b5033607640cc42498cf2124c002920f005e3c4c7bd82ff053a076407641a9800a49aa087c00513e60a8407dc413005a020c3e48891055247840f54075800a4334002867921a10116002824905b2104c022824d20c50116002836713e601146c58e2901f63af44a8806f0d4240744678b4d00ea112c08740fb800a2d54448881d203d011600289f3010a03ec0d48045058e479478791e5000a1ce2022c085000a2d345d68493241e1fa441982cf04de0304022809e859f37fc17f829d1362090c07642c7810a00147868e7312a226c424a86a1061e22cc897884d195d06a60028d571a7e0bfc0378495046a37644598a6481f700144f9808505421214436802d16aa20c442687bd000e224443d86e50fb61f8415481eb092a03c4079838f235e027422582050352111c222805f01f6152c26080948553001440e86791cf10a860028ddb04c7001412bc6791bb909360028c1a84930b641b380051b72410480084131ca60924774838d05fe0a74037890101f2433416390cb0972125c59c86d915b109260028011010a101c2428b55219e27dc44891cd120221cc86642238632155c01a87c104462e8211dc881121d08de33c910e802f005c2c74221800a453210bc3890f4e230c350838717da0ff43c2842c842b3a1c0c58e7e842701fc0f9c5a9092a01d4926805883d7001473a41e3800a407a0d3c08300fe37fa0bdc11d00a905660d287108283024414d8cb2823b118c12a81f9251903ce00b8c04811f419430f8f4080ab00142ba84631a26050c3c082551762054c02a89f880d7005c0474051900e09340484005800a15a4028906b00d603cc5ba40eb810a03aa035c47100d600142b48051080e0504178886f08424a8c0ec811c828322dc079847100d601440028569080e107491e865d03c646640ac83510c5e17c419940f3800a15a402889510cba20fa067c019002e3882025d2652421001620380050dfa25f4028883f03e619141bb85650eb618bc0258533235a1eec50f832f0bf222ec07980cf08820b84172861305ea0de432b829706d620da087c327088903ce028800523820a7413182ff03d60394194853115be268a067c591048604b417a833907d20f2408980e4818b19e46f440a78372068203ac01700e9) (ReplayFast.packedGroup 6 0x54587839300fa3aaa09bc13f098204ec14686a1002a01ec01a80af03fa0e4c1398d7c81af1a840b583670d4200543a5807b01ae04dc14685a300f600d43e48ceb19ce44446ea911d000229140b284c509a2149429184c10b622b3a076c6a101da058c4a9813f098204ec146807b03ca07f41398dbe83cb121410841639dce36dc03d84850b464312076c0ed0b8a04ec058929b03ca07c4139813b052a0a6c09f81631d3507c6587873a83cb04fc260813b051a01ec0cc81fd04e604ec14a829b027e35cc0b1c77901220dd40b183af107a1ad42dc4199880e2c3c242825707d903b635080ed02d73c0c58785a31e1103b6350807b01ae168c29e40d7961e12146e84009802a00240768ee5216201ec01a840901621efc50f8faf239220446da81c501e20e7406b84c1051a26da076c01502d608240768ef71dea00040588ea881db1a8400a807b0f7e1f8c8e481e5016203b40cc800104e63f0a0f2c07b21ca371400080f105b21e9c4618389051a09b406b81f1013505ae00e91c51dea439403d822321d90026350801500123b94858807b0812287c6da802d072609cc85c400980123bdc77a810b04e63bf2004c6a1002a01ec0b5800901da09cc96d419984e643d2076c10b01da0e4a004c07b0d423d8c6e2802d090a43ac3798a2d0012066487382b507c505ae00e91c501a903b60168dc68113060c0d4807f08e2005407680891dca42cc85d80350aae0c642c0860d01df0d8421682d8811311c400a8089092a03bc77b8eff0002270416c8efd0de6085a077c07f08e2005401a87bf1116207407782d9118609b40b540ef800243ca076c44308e203b416c87a711860a6c1cc829904da125442192bf097200740b38251056604a2076c49500fe1a8400a80ed1dee3bfc2d5806b14c23bf429086f3027a3be4511826f110e0c7439b8ab50cce0b9c00481f481db125403f8015257e03b407790f31b9216ac2428a250bfa2982077c81d11222d5425840ed892a005400e816700e643cc2d5806b14c2440c290813d057e04bc87d830f05ce03b2039c167003a125403f8015099a20743ee888708961f848ae8073083603bc2908159013905ae24a807f002a00d442187bf02d6222c00e881d1b9106a637c894503520794002840b041618bc72d41e5835200141058ef52162082c002883903ca439c137849b1086232c6e241e5800a1a9454e41a98df225140f281a9000a090c14ccefb0cf23bfa121c015000a110c00288390df20c2401688cb0971082601a802f1aa50796002840b0c5e12fa0d4c005010602142e78ea8833300541a4406780ce25540524113892a3922033c0a5081618bc104865d014a0a640d48471053a2ec40338233000a044c0cc841703ca090c2ec851e81e7113407942ff88161bd445041d983b2066a116d2d32219049e33f812683f719fc33d914483530e1c052800501ab125c97240678816002c14e91691362001403381a903f60352113c005089d032e85f804520fd029e2de80cb014d02961c680a4821f006408741d7802a004469d41358d7a1fec11641278cf644f208ec67b0cfe436a087c0111b7103b61378ab481d70044019860d087223ea05fc01103ad01be864806f210d029605f80a501d6063425090fc81d7293c052c0bf014a089c16c818d095218bc4d88a1f061e105c0e180ed08ea422c07590e481db236c87c40bf831a03b408e80a5017e10ec16c841306ce479417f8235021e112422384c10896131c199917b024e01f409a84d98cf239ba263c01903062d343ee8e46866739c42d2911a823b029405f843b05b2104c076840d031a479408e89b108d60c3c20b810f0386131c19980eb169a3fe2199c2d91fea0ccc09344c7a0362d34814443b949e02fe0c68227014a0a74254862f0466287c16c830f0676105c0e180bf257610ec33c908d01d643a221dd0ed01d6424205fc4810cfe19ec88f90ab1d06021405f43b98cfe452219dc2cf147d089e0c6838683af00cc3e240ed831a029407681d70826293c1b382d90676479417f8821046a089c093908120fa39042a180c0824f26c418782ff0b5a0da409384730a96070c224858713d10cee0eb80ed149e20848648183210d075e0528387067612a45748a1f0c5e23c416c822703ae420c33d907a844f021411341d793620c3c1b484730386105a05fc3690b5a02fc112801508762414418884d11ee0b4c16a87570eaa0ba418783b904620c8411a885b10ae0304413926303ae13b4901433b814a0e1c254800b05b22ba450f800d219242f486e833b1b85115633d90dc81db11542098a4f10423fcc80380ed1ffd11561678ae91ff90296052845480b3125403f8058897f398433c8e6489733724258c6791b99110e22190b688ab12a450f862f053a06a220cc4191fed0dde22a867b258506a61bb81d9035112a632f8208894707842e940b991d602e21bbc2330f1e0f2c0d44265a1d616a4885418d86ee029414e89b105fe45a419482c5031a024432e836d05c60e9c132445588aa4232250c04522fd10ee0429163113a1f1421d88cc867700cc19d44978cfe063a236c67b08d9120e07f801b00e1120633f92d288ff43dc23cc67921e511d633d845688db19fc7c244678b321a4a22bc67f2265115633f90aa888719e485d41138c8a23ac08980e88883068c0d5819c887b)) (q (ReplayFast.packedGroup 6 0x1e405780b11bb604ec09f828d098207f44ee8e74816302c433c808d13ba001473c40b184c601e60028575051209543c084630286054c03c869313ca0b22057c821001202bc08780b0826f05dc016807b000e1f6407881fd073a0a340e1822f046645a411a824f061e110402f82d50b3e0ed4922410f961e0064106813b027e0a3414d82950982135c0aa8137005a07f44ee8e810cce043c70e929b010200041b485ad0f8a05347074137827e135c09d829505362c3c1068de50cce379c09b810f81921bc41df8633012202640dc8373021d04de2098d4100f62c3c6f2866702760a3409f84c102aa135c14a8019041a35ec94d800106d216b46b886b5028204f404c878b02ba377c24d826f026e031c04f87e51096462416a87370a2505763518a03233505566f4841303fa3a12058cdbd027604fc14684c103fa277472a40af816202ba089c2e901e207f41ce828d07761b8414786d9045e162c4cf8689134103160ae819281632c3c00c820d0d4604ec09f829b052a135c0628679016227747438d450cce00b4089929b1c3e020400083690b5a1f14708814da48a21342a5919d05a902c633c813f09ae130409d829505360a343518b0f041a07f46f5866702262c3c09d828d027e13040fe86791bd601ec26b82950d46083494d8d7f000235d435a814101321e2c09e814d0162378a0a6c5ad06d201ec00c849b04de04dc063809f0fca1f9c47a88c50d5e1d5a09ec5ad06d211cc8cf8aa6826f01ec922924d14a503168e280c50cf206d2089c0c924420efc31987d50122026412f83ad021f16ec0d040c982760a5414d80c9027d031609f84c102760a340fe80c48163280c0bc40af815e02c2064c28b2522117c23e809104a61a52058c67913ba3962057c13f098204ec14681fd0cf23702050c07b01410236016808c814f07340e58d16811b04ec046813e814303c44cb406b9dda2c3c78e402f83760242004c00906ee002411c802e80bb0204468402f8e560014017909f000a453a017c6a10b4600bc03582d90f4e230c1c4829b052a017466e86b502821f2c3a480a7075e0f4c0ee80990eca1964114405d87121e9c02e84491566240c36e8b6080d70d9c035802d164901ae04083670436101c03587c90a96224443d8449088e1304225862f014216ac54984770226420a050cff5212e1fac83e406b81021f2444f88e10a1e425c293907c80bb00141a181a3084221142b7864b0db900be395840723ae471409f813b01620014624805d005e3e9c0578f5080bb09cc0c2813f02761a84624802f14fa0204057805c805f04ec14a802f027d01761fa8f550d7e3d32006c05d0cf20034881405d9b9a1214884400d890a3722004c009147e1b3c11c8005001a10641b38407001a18bc235806b02ee1e9c4618389051a09b4050802d0192043c801805d1c55043e01680830f7e472482f84cd0b3e0c7a064ce2700f61f2444f887b021d0286235874b1b1234cc6c28d8f0106125440e8887111a1f848ae88c12312028445680c91b2210d40c58d8c80d711ac35082d900d62d5444f887b0f9e043e2038fff115a405c50091cc80d70b646c48d331b0a16ac03585a31b21003600280b1027604fc8e28367051a130401183c7001a362c0fe8e28801b043c8e28023001a04fc260813b051a1a8401681fd0f92389407b82731c59043e1b388a681db280c50b40d795923bda03ac01513fa270a004cae90352002403a4089892607aa03ac07506ce022406b84070c5e37e469c802d08d61a840c18e510162385c13980810726395a06bcb0f080e18bc06b8273115d035e58786a10306168c7364089880e18bc0228e531cd237fc0588e1b010206641398e7680eb1a8403a808901ae3b946da8e4f005a004408785eb1f5e02041c990b901da09cc858410f804636d40a691c51f5e42c4076c973216d035e06b800101da10240588a6a81db04cc16c85eb097d035e06b8409021618bc1398e6281af006406b80ed0c5e198408780d50532053409e8136829b11a401187a7118606cc14d829507321aac094413d85b212e4016897316aa0f6c448852114460dfa09bcdcb220625cc82f83f305b1043e00c86a105de149c399889f11be1444386859f0ede1dac1c482d90b560352076c0191cb637ec69d8083005a1efc44582151cc61bcc076821705b103b61ed8a230a4204f472f40d780321a847b18e0d1d2a35ac2f58083005a3ca43df839307b6222c7b58521144604f47b340898d4242cc77b8e5d021e371c011802d01da17ac7de8b55010222441c990f501124714872408981ae0222076c4690046371c8e290e50106121487a90f301ae2d6c4488b5502820b6414a87a681af123c249887921e101d600e91c500ea3b9485990b11c9e11a40288f590bd600d416c85ab038a053485d4075803a471400c807501ae04cc00082d90bd6396c6fd81551cc9035e95f84bf08d2014203ace5d1dee11a40288f65006a00748e290e50106006493a87bf109a222c03a90f1092602265ad90f280eb27441b086c480a3059c1288050805f1ad40a08a170b720dd415a81ac80131a8400a81a9011200241b380ed00ea058c05891c501ae3544753802f00fa0e4c1398eee81af04fc260813b051a02bc0fe8d7880eb04cc1b386a10e96035c05891c5026e22a4017816500ea00041398eae82cb) (q (ReplayFast.packedGroup 6 0x2ba44b3887b007203248878ddb19fa340486684c9089a1ecc429804d0922061c8d040c98072032433f911e8193132447d40c18cf60022051c009014601dc351867b1ab600cc1c982731e39028e00484810d4600e41c9867b04e619fc8a2408d8992233203bc67b1e41003e33d821e801b19ec6ad4009801a28fc0068005001e3fdc0048ffb00ee3fd42d48eb501060d9c6c18713090e086a03bc079001a003c75a8d8313ba0234711404580d64052007c41306ce003c0068077008a048c2d48ae908d6028c3898df303e63ada051c1231a6607cc6c24077801a01dc655901480ef229c367808d1c5619e4717400f801a00247638e311b2a40bc03d800f005a1f24448808d20362074574900680d740bc76081e31b1d0036035800d258901ce409884b0195014632f862e801b01ac14c800d12e20034205806b01de18bc0eb84b9010600b42428ae900a242dc73091030dea0c22028c083005a1f24448905f0b3e05d4731881d21710036039800900d60034051807708fe138406a80510032030457490b6818319e406040518b52020c02884cd10e6307c44885210e660b9c49380f9126206ba028c01b035e197c0648f6902ce014413f88a50d590326041803524ea3b7c3e48831109a0b6444f86e50366294491d40778146007412a878117620a6c14a807702de059c19a40c1905e42ea039c00900d6003405180d500e6399c27080c900320302064d107099a20bc12a878117621eac85e8295035e196c48b80c922020a0c4e8891b0622081448f40c98d4a124c3789297012d01ce8838015010620bc85e881d00e622449058f6e814701ac05180110971028e004806b001a0324077811308fe020c006806b001216a425c802d01f6463c3e492452342331c665889f1122130c26580a3021e144423d90fb05de15dc2f384932419044e23f81d7010616a425c802d231e1f24730889f11221c8491d84f108f643ec2908313216d028e011869d017a0a0c4e880a31422207a087c84d1062033410782d305b209b41b083fb014503be035800d25c9032687c8dcf002243bc0648e67220e008c041802d0f7a1fb43e48891099a25cc82f8b5b05b2167c24781b3033a02d40e18976819343bc0418011005a001c3f0852922021a741c9910b220e020c3e4889116b6207424788e92179030641790bc801b277400640af839e239c2ed85c70eed017e3a982a6801b0524006806b097d003602f806b0d46003417f847e801b01ec006405f80d6017a04ec4090cc60e4439684e5093e11941a3870f0d1d017e0eb8ae900f61a8c25c802d0f9201bc1738443146e017c11a8205045e210c146848f184e07f202fc52100f600b400387e10f7a1f6c07880a100be103c0af8aa9013901be3e29153109a1ba2035c06b0e5601ac037800522fd01be077806f080e02bc317806b01824a7c84a81f31c910306035929f019200648c79098815f01bc077836700d603041cb907d043602ba060c06f01de0d9c03589a7018201ac1b389a7253e11645ac87690a96187491a842b0a422f7c1b384871b5103be4ee80ee821b020427740ef80f201ac09d813f051a130459280ef03fa3922077cb25027e130409d828d0cf207f472540c986ce36a40f98d36818341f4057c1e31b4901be0358407001201bc84d8367010636cc008802d015e421c060862f1c9903061b38db3005a0044903909a815f426c00281c1214501be03c813b027e36cc14684c103fa2774726406b801201bc03580ae816318bc70140af815e060c78340af83060c32035c005015e10340588f211e1e01ac09d813f052a135c1b386670182032475680011d321ad40a0878902b903060028f0f081a01ac33389dd1c0604fc26b84d302760a5414d86a31e2e48841df8633012202643fc81bf0f1618a409682af23be03bc11a868d0182111c418854b02a222741fe8d191d5903be70180051e1e08c4349870508960ff42538ead10ea21ec43b8c9d1022213c065d189018902c605780050e72183c33c8b0f027e135c09d8295041a3c8c33380cb01923ac400080b11d39032e4ee8e07161e3c8c09f84d702760a5414d86a300f208349108f1b077e18cc04880990ff206fc314812d019620c442680c1046a08c4187870505aa0ff41b48eb08197495c44e84a70896111c2a581511a320ff475840b18d6a050404c878b02b902be00280b1015e3bb2058c821125d02be5ac876900921a8c4b784d705f615ba037c009015e01bc05880cb03060d9c002910f2242101c3178e6b161e00b400c807b10da1f243e08831109a227c43d8a4510261b9429082e9223a447c0778f710d6a031416c813709821114224844b08ba152c2b58ce1094e144c04c848f222a167c0db87870c0d03161b485ad1a32031416a40ef80020c64077858081970d9c0c18dd2816301bc00c80af001202c4065810d231e0112086c009015e01bc0028af701620d9c203819f021a01ec31784d8821b00b400c840710da1f24418884d0cf229143728cef19e61494291862f1cde043c086850509e5043e07881130982131426886df0dae1114435899f24261a1c0ea89a08197060c0a340b186ce060c33c8dd680df02bc1b38821000a0024065806f1b7a004486e81e3218501be41080af000a032c1b3800901620044037918f0a6d02c60c18db6814300b405040af800a) (ReplayFast.packedGroup 6 0x17600c800902ee01a402e8881106202fc54b832d116208c41ad823514660b9c25682de817f01542bf4069801201847c4405b80120304004800f001a012403486790012109402d8f2a815f0d6c2564069801e00640bb80af00ba00b433c8177001204ec09f91c509ae01a42d6871f18c2112c24780950c86018449640699f0e37a419688b100d208c2057c0090cf23e0c02dca97065a22c4451823106b601da024c03502660064024805b221a1a8c0578fc50e460e0c30c86f72212149c07b88d50f92240c03d8630815f28d40c480f706c21b9c884405b885200d420480190d46109403e86f71fbe03dc3e4807b15e5012609980190092016c05f807b0cf23f047308383015d02fe4e986791f82440c351836e80b700640248679017e016c060c6f700f902fe2ab81330032149c4e0899d091e112c2238445125a18743218095884a4aaa03ec855064604ec256881a80b710947ec40498aae00d40409025248a274c18785ad009201948854049812a130409f404380fa3a9a007c049001e0472015c67b21b5003e024800f105e00aa007c00f08ea0122007c82f0092003c021805b256502b619682d9046608c41c1841c80f3450c049914a80b7002402d8433092e013c11640438cfe0122007c00900b6101421986a300c2030c0a580430cfe4ad4351867b024e11b4741800f1bcd012602480790886004441784b880f302b402480110422015603c8054815b1294024c049015a0a6202dc6a10df60a4c02d40ad809220844a9405b883e016a050c035085901260248ae908850186451832d01420b6a024c821133601840248055104202fc05681190b5219e43898dbc817f436c86390e3231e370205ec69d07064a443918269017a0a6c1cc80910646258a051c7ef131d012602480091146109409d813f051a13044c787ef0bfe0cb4050ccdd0141012610686690ed21164024896f125a11f430940a1846201de256876080c300340048077013a42c485b90b3099a018204ec5a1080e1a840a5805a80ef29bc0044061a1620e1438389c705b23d6401a88fa80bf24dc16c405b8df60e14350805310a20ca464383ab0f8d0036412800980120034167404d8106017a006c009001a016c00c811c801b0034026405f899200e43e482dd07a9011e040807b1c2d003602389710019011e004847500be00240238083092d011e004805f0072016c3e48891092e132402382dd0239017e0a4800c80b720bc006c00915d2003400c8011017d013e26480831475003600680c0801f01ec03b8a24801b01340068009001e013c01c8083099227548d0400f809e0024007805b08ea00e404184c9086619fc8d085a90459016e264803901061ef43f687a7051a03740e183890aa24682027c009092e003c0068009009e05dc33f867b00b62774741405b8d46199c2198061023a02744748127091e2892027c67f0cf6379a006c00d009b1d34004400d809a002401c804f001a125c004404fa4e6278a026c1fb00110036007800915d2013402786d5120e173402d800c809f10cc02780a100be1734051805b889a09c48ec848f00b5028e177803900de19ec07540a1809e10cc02f80ca809f10cc027805f014603bc03d8a290f6603cc247869b17a5013e2e6843300be0a9c86f8e57252201ec19383e31eb901365748009009a013a02dc87b12e9013e35186d523b2241c07b8718809b0024574804f13ba032c05086a3044a013401c839300f627ea026c44d05de0134293805b0e7e0aac43d88770a9a213c45c917106822d02050c0390216028469f40cb8d4600e41c9807b13d5028603d80ca809f00240078ae913ba24340518177009e2364079869b01de0186226803900f603c405080070f921ecc11f87d910fe123c030848909820e740fe843f077604e2027c0cd01f6123c59782710982167c0278a2901dd013e72b807b03fa013c14682db1eb903ee51280ee819b00e46a1867b00f60332079c67b227503be33d8e8081d701ec6a040cd9bca032e177806e819313242268452801f003c060d2d9001102fe33d8dbc814719ec6f2407787c2013a026c52710a500ce32b865d050d003e004800f00570064008867b15d236f2007c00907660024015800f005603044ee8c9c80570024015804d00ee19ec0648ae90066102c317800722ba3c1c0778d5a806700cc6ad407792ce22440468496809b00ac1b480090d46013403b867b1ab600cc4bf82ff1e3901de00480c11e1e356c2d68033017e013c3e0884d1d32204c065404d8d460da401c842712ce1f041c9884d11ee21ec40982d500ee1424574867b0146033422687b310a6123c59782710982167c026832f0eae15dc0b040cd85fe4362051c2ff1bc901de213884d019a0ba4112867b08ae0da4213884d05aa00e43e0881312ce227c47b85ad1dbe346433f854f0326072c1908859121646f43ab402b801200ac03b802b01460024075840b0c5e157c33d8f071ab600cc003915d01df3bb40798e0281d719ec064cf071ab603ac787402b814600244b3887f112221ec064867b00562ba46f4912111ca1152015c039005644842648de9226a142c86e402b805603bc2a386730862123c504912081df109c42688310e5e449401391368193002406086a112ce21ec448887f00720e4c0648ae905fe447486c88e51bc9032635080390726)))) (q (q (ReplayFast.packedGroup 6 0x6bc7374041946a125c1168891011900ae2af802a8067001c00480330d460802019c007001223e41b0833d0b3e089c1cd8a6c801f19fc006c041001e00cc0068007000a00240248053009a13348824053800a108c7b6404d8012001c02f8471000a159c16c88cd110e45cc7b680190dfa0cb43bc8135095a071a024c041001e00cc00c800d010611c40038005001200d402682d900924412026c0190dfa001430c869d138a43fa024c4cd006a020c37e80050c0a17dc3f789c303da0a34880897b1ccd01060048007000a012400780330032003404184710012001c37e8005006a19e4883804105b2186434e84b2808300d404186fd000a181443089c306c207b496389d11cc100ce0038009006601340208033801a001c004800f00a61bf400280590c3200cc85d405988e2001416c9105000a102c02c8015002239940d78dcc80bf00148864059800a17dc8864053800e00140048679216e1bf4002850909d5003e0048987000d00360048007000a0034972800f00a50136002894d1ed901264a692bc801f2534024400d800e001400690ed001a003c00c80070012001419e88f90b3e17341b08a6d1f89003e00380050012003c02690ed00a70014030404d801e0106003800500824af2024c005257901064a68008801f001c002800d21da0024003840b067a23e42cf836125f20cf42e686a30dfa00145a78fae801b0024003800501aa1bf4205833d11f21a8c30c859f06c24be40028a68800f0034003873a801b00340038474801b001c02090f7000e01040068f7b15c20022006c00f001a001c020804d222600640998009226644e426685f705b202f48968493012e112c57684468083001c23c8009000e012402086f710aa0cb403440418012003c0068007008208dc0299261017a002400380490cf23de41968a97139e0a6c458835b15a1014e203808315d6231402c4049800e11e40248041000e003400780190012014c16c80bd14aa498202cc679226a44c41e6862f04de39d2029c083006a2b8c90784950cf244d48948e750e362182024c007001a08da020c0070012010404e80948083003c00c800d000e08dc0048707013a0b6406b91c70fdd001e02080070e9901060038299001e00240068007009201341eb801900823a74793832d0846215416c86f7010a2f74791404180120034003804907ae010404282d9084613fa020c00d000e0134007800900920f5c00c923917ba19e478e80411d3101260268049000e003c0298eff1e4e101c109862f1c0d014e003804d0092003c2ab86791df63c8420380590161013619f80088093001c00683d6800f003c00c8007009a001c219800d01a9001e02980070012003c006801900be01940248f6c80cb00340bd405f806a05ec88290ed099a2bbc47d85b52219001e029800d001e0064004800700be43b48828dcd1eda25cc056405f801e003400c8009013a2b847ba857f23563e32003c053001e003400c8009000e017c88290ed15de443202fc707220a373411d90ec800f002404e800f080e00d400c805f010648ac90787c1000e124c8c4915d115a01e202fc00f001202740cf807706460ca4187800d0032375c88f912700be217c1c180bd223228a473783fb01220bdc5eb843700c9017e01a813305b207a407c8081038a16b43de8aaf0dc20ffa029c053001a003c00c800900aa1e045d8832d06460ca414a84ad05ee4afc01a80a10d420302029c0530012017c57092be80bf003c006801900122b8402f80bd05b2141c2d586790e2635c202fc009001e2b84006805f164619e40448d7080bf01dc196850680a70024007800d00a6155c00c80bd00be01da029c053001e00340048557003202fc061801900ee0c3c81282d901970e0c37340c3806a0306060808319a903063c68265198502862ab830f06520c8c81282d907061c8c0508295010601ec048895b1cb502fe2ab801900ee0c3c05f90250cae0b641c180a1010601ec37384070aae10dc11486130896267429392f680ef08cc118829b04a601da05fc40702960c3c21b902505b2217c391829500cb08ac22d4053801e003400485570d42006402986fb061e409430c82d8801b01940068f13001a01940d340698cf23de2032c065001a002403480af1ef5025640a8f6480d3019400680090cf202bc7bc4065801a11d4006800900ca43dc21284291fa1019633c90f3084a10a47e7405b8dee05fa024c32d0f010036024874d001a01240078009017e01a400c805b158e0fbc04a85531f09016e01c89670102016c44f8a570a223e14293832d00ca451205fc67b009101a600c81330aaa19ec03480810766025600c88a30d461c8c4ef805d052a09b42cf85c70a2607bc44a83fd22e60244107832305ce258a034c555026600e4922859f00b60ecc02ec6a30e460ac448191c280b716b41dc404980920a6400780190012003402e8f27084a01f4057813f1d621bdc26b85ad1e46318402d871e80bb003c006800900ba19e40578e9880bb006409985570cf23c84212807d027e3ab437b84d70b5a3c7463080d100b7123c2258115012901260078009001a012402d805d00c302bc7b6405d801a016c004800f009219e40308f6880b70024007800d0092016c004806901820172034c00900d202be1968231152e228c2118761015e22c2034c4251e59) (q (ReplayFast.packedGroup 6 0x2442479061058607fc8fb403d8c5a02041b0840b080a101c204896d00de071404d90412096415c00c84c9007a0bcc3de8891034a1fb492380d9091e092204dc409080e10141b0896d011216ac1668a6d003240fa036c015007601b41f483f107ee027c16b809b07ee0fa407f801b058a0ae40be8d0f02ce03941de86250696189c097409f802a01b433082e104b20fdc07f8409080e120c0fc809f04ee456c072862509f2137204fc01b022e257a04dc483037a03fc0a7896080db198403682e100ff01fc1a8834f090501fe1e0801b035602441d0895e80db03fc1cf80350b4e0f14048403586ae0d542414015881200ec16c840b003e198400d82e505c60d3401a801500da18b407f809712d602441d383a912bd01b6205801f080a410400c840920ae101c82584c90072021433082e305ce102c00f865f0812006c4b38a2122a622442cf889b04da491c296848f020e02da01ac66105c60b9c172840900760b64205801f080a101c00d809b010a16ac036896d013e028481f801900fe18b401a82610ab60f7c8a9407f869a01fa050c09f0816007c036896d081200ec16c809b080a19ec13c9042813f102c00f8407013901b6204803b05b2026c205801f080e01b404ec4111fc901b6205801f080e4b7433082e506560b8c1a6840b003e101404e904707621304264862d22b601b42a98a1d06390276330808505c6102c00f801907ba19fc180907481371024205801f080e022203fc0ff00fe025e1e483cb01c901fe32f829712c100ee330865f0c31007e32d801f002100d601a803b0c59019618a82d105aa0b9c032401780fe005a04ac24b048a09f434e82692516023e188821c811b011c00180088113417433f9048810f06cc0b387110d62195429082e7010e0d840d081d10715021e16989e1109a09b492b849d043101f61f3832502da056c5fe81568027011c043400780260634003407386ba28ac37883f70d4d01961b0806480df00e401a8f3e808b1a744e88283053e1ee43ef8648808724e481f400f8406004c940800f0406004c021803316e9003e10180132502080c0098043008a003c2bd9042801f011410180130086003c83483671b3a293c7688a29082638e2022c0430af6003c02186790406004c823906d0d460d9c6d0804513ba38f2022ca2908023b52007c2030026003c11080438406004c016400f8406004c04686a3072a003c1e8802d0112192c29f8a4f00ae01140219043021641ba022c01d08c205c2021c203008a01bc021807c80df042c33c9074801f080c009800f005b00b4827867f20e100b633d8b78801f293c1018013011a27bc1018013011a0e5402286a3001e3b4463e9043190201ec1b38d9d10da00b407888310f921efc0378a370fc60bb41748525027e13040fe839d051a0eec43e826d136a026c04f823d0932029c071400f8406004c007807b0c55003e1018013011a0e5402286a3081201cc047836710821f241c9867920ea3e848238c891daa36840788a370a4601bc0cf813f0982134c14581fd06d61d0c14782910dc2003c4d0408f88120e541018013011a0114039867900d23e82039c203002605dc039855d011e3b7c26a408fa0f24b247a54073943e13d403987c10cf23b540168da0811b25ec25792af16920e9407f80e081131714076407d8d46411476581811b2d01e61d1895e80ef149c03f8cec80eb0e0c20a8999101901ae1c181a080d31ad450d828b0956175a033cccd19b22cba032c5db0caa070c4d440618a4e043202fc0370062356a02cc03100fe1254941405583be176a023c8b710b900860108af48087011c0218df880a7076c2ed404d800a217201fc03f00764baa025c40d00950126165808e808b033c1564041831a0c1a019c203030500ae0118882802b00447f4401380ce001a008c0a5000d003e1a2858a801b18e41524009800e316c52140078012001c002833a8013001c3678007059e28fc02a8007059e28fc00680070012101c00780110026407c8008d8b202618bc0168083099a38a440e849501e2222444387ed0fc2036c1c7828d04da202a009c011001e00340038009002a4054009809d084640bc9158f36802b0044007800d000e0024203862f08d602742118679203240d45778f3880230024212800f800e4084003800f05b200340048011102a005480a801300d5005633c901901ea10f2008c007001e0b64203800d00120274476862f08d6122c022808100222bbc671901880233ccc4b98d62801f0024057800d000e00240078f931e6e40b480f9003002602042ab89d3204a0934815400f801a001c00489dd078e11ac03e86f70b9210a47c8813f098204ec146842901463e5c4e98f94801b001c1678821147d001e00680070e9a001414c400d8012001c007800d129a11b2007c00d0012001c00780330022005437e840b10be2d8c25d82e70032063c041867b024e032403a8de715623a0a00ac85f085e0472008c007000a00cc270800f001a00242b382d9002200644c38005008100460e2840b0056081c026854b10de0bc42cf8053002a0044969804909921f0c55083610e9e065c3e98a9e80a7081c0e28a3514da22441b081970fa6014c046911f099e2a843a78a9e80a7449c3699148809b071409980050816010400a801125a6012426485af153215cc54d40499bae) (ReplayFast.packedGroup 6 0x9c40d86f70362149c32c8af1039e0adc13680231486006435180f711aa20cc8b3820f046a0b9c16f8817064a0244140922108cd00ae015802715e2073c15b826d0046290c00c8037005a00d410782e7102e0a8a01ac81b0dee06c4013802314860064351883301ed00b601b8035005900de527800a806b01742cf80231486009c00c862d0cf23d140008ce3005f01ec4f7402d95e2073c15b9053149e0a8c62783cf12c6066c09091c4805710cc0054027804a1784005896f128e01cc339805a804b0094011c023001500960078a428047080c00fc8b71485006e04982a8802b091433586a3012a092c03380152516023c578401584961a446348c6f0391003652e801080172174016400194f2277435881b3004600d4012802b0caa00042f587a708d2074c1c481bd11ce176c18285bd01be152405a864b0969000601286550056277400581b300020034024837306fa006c32185fb0be6151410c8015033a28c404883590071006e4ee802500560034024837d06e6195435881b30046006c3ef8219005e040425a809112f60c1406f854906ca067200dc9dd004a00ac006804906fa0dcc01a80230082000432a86b104ea28340488359060a15242c9803a801b0004012802b006a277435881b30046139c00f8283001a006a00fc6b1004a195401181b3000200ac27389dd006a007c2a4830b0022002c10c802f008a12d2012c001006a277435881b3004600f414180250bd6003432085d306ca139c2014025807a09fc13a89dd0d62010c0128173007d00960218413004a00d401b803d04ea09741af89dd0d6206cc0118403007206742f985d30c7a009a01cc023006a06cc20181e10071012635888e70bb617cc2514043804a00d401b803d04ea09741af81b3021207dc1ab81730072249a01fc36501220df447340398826008c01f80b50072292c04c85010d2d00fe209810308de00ee01d862e804f0d7c35881b300460d94201846f023e17cc4c28026807b00d41af8025006e27740d980230fbe08640178039096a25ec4e8929107860aec048825d02e618bc1ec803b8cb61a52012c03513ba06cc011827b004a08640178001096a00e632185fb080500de35881b300460044020824504f6000440f40358d62008c01a8039006e00443f88246807300d400089dd0d6206cc011802b0caa00e413a827f050602441a683050a1a139c3d4854880731954015800113ba1f7c10c802f0bf612d44bd869d02220a5c1a6850c806f00d40d9802302d200dc1b9809104ea1f7c0808051053d00de0b480350366076429d809112d618ba01ac37d00a500be3ef85030431002e35889dd0015009e4938b030ca9007e321863b0037174c32040158366008c05a82c10431002e0d98707070601ac2ed861b0ba617cc2fa802b124e08641ab82f904ea01d4048865d0a2a1c8a000c01b0016196c32f828500020054205801f080e003c04e4001805e000400a80ff0816007c203816709060d2c013858d097a15b432980e6805f005420381310812101c0ca8009005e00640468001080e102401c80370106244c34186810f921f0401a884d221a227c40980c5010e0b6201cc4070c6900be20284070bd1009e4c6896907f100063408407091a102c00f8015066e101c2b88027080a102401786832122403c85d83150002248c16c803f04b605bc241402f8816101c25b4027802a102c00f8407066e00e40138681009212dc00a840b080e10243419091221a43b418a85a9124a00bc05c915a804f009c00a840b0072007c19b84070ae2002401e8923009e00ec02185590aae422a021c4070085013e340803f880e00fc2058049096e101420384090aaa42ec77f90ed0032020c93a87bd109a1ff40324049880e123201ec40b080e102401e804f062e1b2418a80491eda3a741f58f8c809f101c09840438cfe3d3a01ec40b080a101c204831b00761b2418a80491eda3a747c682fd009d009e00a840b0072007c19b84070ae2102407c8027124a24cc18d866f0077102c20384e91ead00e60468039007600bc4b0403b807202341f281048073023401c838100a900e604680ff007200bc0744039811a00e427b812a8073023401c81ff080a101c20488eb096a04aa01cc0ff0fbd00be32f801b037a09fc03c8268804f102c203840908a1005601d8015004e00bc01c803d01fe025c41b86610cbe0a5c07e82e2807b102416c865f0d06312c203840b011a102443480f903ce245401e8407167900f620381c50bd900e6017866105ca2814170865f00360de4048810704ea02cc1338117131100be17a83f7002a102401d82d908161984203801b05c20b8c1a8834f00fe01c4004808d01f200bc01a80390d064ada01cc9211232081448e40358816101c0a2402f850602a4094402780761984013807d064a00d417040278cc2197c01382e505c60cac1358268804f197c00d837906da0244083827504ce059c4c440158812102c00f84070112102401d82d9002a01b4004840b003e18b400d803d00fa10142038043007202041b0840b003e101c00c802700de123c249904d0cc2006c0b3883b005d01be2d5847b11922234290881302b2064201cc40b003e1014203865b0812006c820904b003200e2017c1ff016e02ec083802e8073415c2648039010228843e4889b11220dc41bd924714e2))) (q (ReplayFast.packedGroup 4 0x379403d8a2905d644ec031826d10fa2bc41e18004801f002c0048019000219f45ba8a4f06ce017c468802f0d520002004c0010cfa011c57480090606104c52790031c56007480a80591b1d001e0268000800b000411283630d46004c12f82a300460af40924001800a00a40558000800b001c000c00b080e18bc00d80050022005400082d9001e002c00f85e100322dd40428407067e172c5ee81b11292024c025401f800a004400a800105b22dd42f2800a8037007c00540018016007c007801116ea1c1c1c185cb15d2178400d849500020b1c4f3400180222dd457485e107061c1c2e5801b0002012a00dc01116ea00142d4808b0dce06c2002c0052299005645b800a800b001400540118022005400d914c804709c435182a104d1006e002800b002b005400340118036142400a8010803700b40138025067e172c01580231486002c527862d07060d8400c86a30812052c0d8852711aa134c5cd85ad01021c7c0308c6112ba480c225848f0ede031c069844704e20cc42ef801b0cca015c368825f12f100b60138025067e172c015838306c21a8c204814b0362149c3b8895d0b5a2e6a015c02515e209b40118a43004e0064351833f1036172c32c86f7036200ac01680f71066459c107823505ce0b7c627833906a62e6c1db871e805b) (q (ReplayFast.packedGroup 2 0x1c8b080008007002c002800300ee27ba001c005001627bc23880010012000c33e8047092a252416c8367001e00cc06585dc801f451c6f285a90062005a002cb75001e0004005800900061a0433e8407149e1a8c1b389ef000a379c78f814b145201ec855913d05d6046c1368f8500d20902002c0010e62) (ReplayFast.packedGroup 0 0x7001a000c01080008007002c203862f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36534 : (runProg 6 (evenMask 217) (s36534,get4 s36534 0) p36534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h67 h69 h73 h74 h85 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,Z7524,(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5077,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6156 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6896,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3653,Z7692,(R u1 Z205 1)⟩,⟨(R u85 Z1130 85),Z5261,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1900,(R Z6435 u119 119),Z1900,Z1900⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7031 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z382,Z3877,Z7790,Z382⟩,⟨(R u74 Z1343 74),Z5679,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2070 112),(R Z6639 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7144,Z2946,Z2946⟩⟩,⟨⟨Z627,Z4828,Z627,Z627⟩,⟨Z1508,Z5970,Z1508,Z1508⟩,⟨(R u48 Z2254 48),Z6793,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,Z7391,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R Z7550 u123 123),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),Z5138,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1753,Z6294,Z1753,Z1753⟩,⟨(R u112 Z2434 112),Z6946,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z272,Z3708,(R Z7716 u123 123),Z272⟩,⟨Z1191,Z5291,Z1191,Z1191⟩,⟨Z1953,(R Z6520 u119 119),Z1953,Z1953⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7068,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u74 Z502 74),Z4452,(R Z7814 u119 119),(R u74 Z502 74)⟩,⟨Z1385,Z5743,Z1385,Z1385⟩,⟨Z2136,(R Z6700 u119 119),Z2136,Z2136⟩,⟨Z2993,(R Z7169 u119 119),Z2993,Z2993⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4902,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z6020,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R Z6816 u123 123),Z2302,Z2302⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7421 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z3528,Z7590,Z141⟩,⟨(R Z1014 u52 52),Z5183,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1796,(R Z6342 u123 123),Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6982,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z302,Z3810,Z7743,Z302⟩,⟨(R u96 Z1241 96),Z5417,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z6571,Z1977,Z1977⟩,⟨Z2777,(R Z7091 u119 119),Z2777,Z2777⟩⟩,⟨⟨Z529,Z4740,(R Z7846 u123 123),Z529⟩,⟨(R u32 Z1420 32),Z5813,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,(R Z6727 u119 119),Z2179,Z2179⟩,⟨(R Z3078 u52 52),Z7325,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z721,Z4942,Z721,Z721⟩,⟨(R u96 Z1599 96),Z6064,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R Z6846 u123 123),Z2333,Z2333⟩,⟨Z3323,(R Z7457 u119 119),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z163,Z3613,Z7613,Z163⟩,⟨(R u85 Z1077 85),Z5227,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1853,Z6392,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R Z7005 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3854,Z7767,Z336⟩,⟨(R (R Z1304 u73 73) u81 81),Z5564,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2026 u119 119),Z6612,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u51 Z2805 51),(R Z7126 u123 123),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z588 u10 10),Z4774,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1466,Z5869,Z1466,Z1466⟩,⟨Z2217,Z6747,Z2217,Z2217⟩,⟨Z3150,Z7361,Z3150,Z3150⟩⟩,⟨⟨Z765,Z5053,Z765,Z765⟩,⟨(R u32 Z1640 32),Z6110,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6875,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R Z7488 u123 123),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,Z7531,(R u65 Z23 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z5092,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6164 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),Z6900,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z247,Z3663,Z7697,Z247⟩,⟨Z1141,Z5265,Z1141,Z1141⟩,⟨(R Z1920 u69 69),(R Z6441 u123 123),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 Z2672 116),Z7035,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z392,Z3881,(R Z7794 u123 123),Z392⟩,⟨(R u74 Z1352 74),Z5688,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2083,(R Z6648 u123 123),Z2083,Z2083⟩,⟨Z2965,Z7149,Z2965,Z2965⟩⟩,⟨⟨Z634,Z4844,Z634,Z634⟩,⟨(R u85 Z1512 85),Z5986,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2261 48),Z6798,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3202,(R Z7395 u123 123),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3488,Z7560,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z957 u17 17),Z5143,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1759,Z6306,Z1759,Z1759⟩,⟨(R u48 Z2456 48),Z6952,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z287,Z3719,(R Z7727 u119 119),Z287⟩,⟨(R u32 Z1210 32),Z5303,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,Z6538,Z1957,Z1957⟩,⟨Z2749,Z7073,Z2749,Z2749⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4536,(R Z7823 u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1397,Z5749,Z1397,Z1397⟩,⟨(R Z2159 u10 10),Z6706,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2998,Z7298,Z2998,Z2998⟩⟩,⟨⟨Z680,Z4910,Z680,Z680⟩,⟨(R u96 Z1557 96),Z6030,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6831,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7440 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z149,Z3557,Z7597,Z149⟩,⟨Z1018,Z5189,Z1018,Z1018⟩,⟨(R (R Z1817 u67 67) u115 115),Z6352,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6988 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z306,Z3823,Z7747,Z306⟩,⟨(R u96 Z1247 96),Z5476,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,(R Z6586 u119 119),Z1990,Z1990⟩,⟨Z2781,Z7096,Z2781,Z2781⟩⟩,⟨⟨(R Z535 u9 9),Z4750,(R (R Z7851 u119 119) u123 123),(R Z535 u9 9)⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z6733,Z2183,Z2183⟩,⟨(R Z3101 u123 123),(R Z7330 u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z737,Z4979,Z737,Z737⟩,⟨(R u96 Z1603 96),Z6076,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2337,(R Z6852 u119 119),Z2337,Z2337⟩,⟨Z3327,(R Z7464 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z181,Z3617,(R Z7623 u119 119),Z181⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5236,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u116 Z1860 116),Z6400,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7009,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3862,(R Z7772 u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1309,Z5597,Z1309,Z1309⟩,⟨(R u48 Z2038 48),Z6618,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),Z7130,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 Z594 74),Z4780,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1485,Z5879,Z1485,Z1485⟩,⟨Z2230,Z6769,Z2230,Z2230⟩,⟨Z3155,(R Z7366 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z772,Z5059,Z772,Z772⟩,⟨(R u96 Z1645 96),Z6126,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6880 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3445,Z7538,(R u1 Z38 1)⟩,⟨Z920,Z5110,Z920,Z920⟩,⟨Z1725,Z6242,Z1725,Z1725⟩,⟨(R u48 Z2408 48),(R Z6930 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z261,Z3670,(R Z7703 u123 123),Z261⟩,⟨Z1168,Z5272,Z1168,Z1168⟩,⟨Z1925,Z6494,Z1925,Z1925⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7057,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z404,Z4172,Z7800,Z404⟩,⟨Z1371,Z5701,Z1371,Z1371⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6680,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z7155,Z2978,Z2978⟩⟩,⟨⟨(R Z643 u9 9),Z4854,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1522 32),Z5998,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6803,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,Z7404,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7564 u123 123),(R u1 Z91 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5147,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1763,Z6318,Z1763,Z1763⟩,⟨(R u48 Z2466 48),Z6958,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z293,Z3756,Z7733,Z293⟩,⟨(R u32 Z1218 32),Z5308,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1967,(R Z6554 u119 119),Z1967,Z1967⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7080 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4632,(R Z7827 u119 119),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1407,Z5792,Z1407,Z1407⟩,⟨Z2168,Z6713,Z2168,Z2168⟩,⟨(R u51 Z3008 51),Z7310,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z697 u10 10),Z4920,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),Z6044,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,(R Z6837 u123 123),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7445,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z154,Z3564,Z7602,Z154⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨(R Z1843 u52 52),Z6366,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),Z6993,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z315,Z3829,(R Z7752 u123 123),Z315⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5501,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1997,Z6590,Z1997,Z1997⟩,⟨Z2785,(R Z7103 u119 119),Z2785,Z2785⟩⟩,⟨⟨Z545,Z4757,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5850,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,Z6738,Z2202,Z2202⟩,⟨Z3115,Z7346,Z3115,Z3115⟩⟩,⟨⟨Z741,Z5001,Z741,Z741⟩,⟨(R u96 Z1607 96),(R Z6088 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z6856,Z2341,Z2341⟩,⟨Z3335,(R Z7472 u123 123),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3632,(R (R Z7628 u119 119) u123 123),(R Z188 u67 67)⟩,⟨(R Z1119 u21 21),Z5249,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1871,Z6413,Z1871,Z1871⟩,⟨(R u113 Z2555 113),Z7015,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3868,Z7777,Z354⟩,⟨(R Z1330 u10 10),Z5636,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2047 48),(R Z6622 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u119 119),(R Z7135 u123 123),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u74 Z606 74),Z4789,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1499,Z5942,Z1499,Z1499⟩,⟨(R Z2239 u123 123),(R Z6775 u119 119),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3163,(R Z7373 u119 119),Z3163,Z3163⟩⟩,⟨⟨Z777,Z5063,Z777,Z777⟩,⟨(R u96 Z1649 96),Z6137,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6885,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7500,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3451,(R Z7544 u123 123),(R u1 Z45 1)⟩,⟨Z927,Z5128,Z927,Z927⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6280 u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6937,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z267,Z3701,(R Z7710 u123 123),Z267⟩,⟨Z1180,Z5286,Z1180,Z1180⟩,⟨Z1937,Z6506,Z1937,Z1937⟩,⟨(R u113 Z2712 113),(R Z7064 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 Z498 74),Z4296,(R Z7810 u123 123),(R u74 Z498 74)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨(R Z2131 u73 73),(R Z6692 u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2988,Z7164,Z2988,Z2988⟩⟩,⟨⟨Z654,Z4875,Z654,Z654⟩,⟨(R u32 Z1533 32),Z6012,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6810,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7410,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7583,(R u1 Z101 1)⟩,⟨Z991,Z5164,Z991,Z991⟩,⟨(R u51 Z1782 51),(R Z6334 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2472 112),(R Z6967 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3761,Z7738,(R Z297 u69 69)⟩,⟨(R u96 Z1232 96),Z5368,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1973,(R Z6564 u123 123),Z1973,Z1973⟩,⟨Z2773,Z7086,Z2773,Z2773⟩⟩,⟨⟨Z519,Z4732,(R Z7832 u123 123),Z519⟩,⟨(R Z1411 u123 123),Z5807,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u74 Z2172 74),Z6721,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,(R Z7318 u123 123),Z3052,Z3052⟩⟩,⟨⟨Z707,Z4927,Z707,Z707⟩,⟨(R u32 Z1579 32),Z6052,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6841,Z2329,Z2329⟩,⟨Z3317,Z7452,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3575,(R Z7608 u119 119),Z159⟩,⟨(R u116 Z1034 116),Z5217,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z6382,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2508 113),(R Z6999 u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z322,Z3842,(R Z7763 u119 119),Z322⟩,⟨Z1284,Z5554,Z1284,Z1284⟩,⟨Z2016,(R Z6596 u123 123),Z2016,Z2016⟩,⟨(R u51 Z2794 51),Z7119,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4768,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5862,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,Z6743,Z2209,Z2209⟩,⟨Z3132,Z7353,Z3132,Z3132⟩⟩,⟨⟨Z761,Z5016,Z761,Z761⟩,⟨(R u32 Z1632 32),Z6098,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,Z6864,Z2345,Z2345⟩,⟨Z3351,(R Z7483 u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3639,(R Z7632 u123 123),(R Z192 u67 67)⟩,⟨(R u85 Z1126 85),Z5257,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6422,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7020 u123 123),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z377,Z3872,Z7781,Z377⟩,⟨(R u74 Z1339 74),Z5666,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2061 112),Z6628,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),Z7140,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z620,Z4819,Z620,Z620⟩,⟨(R u85 Z1503 85),Z5956,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2247 48),Z6783,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3179,(R Z7379 u119 119),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z6144,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6891,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,Z7517,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z7527 u119 119),(R u1 Z4 1)⟩,⟨Z883,Z5078,Z883,Z883⟩,⟨(R u96 Z1658 96),Z6158,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R Z6897 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3656,(R Z7693 u119 119),(R u1 Z207 1)⟩,⟨(R u85 Z1131 85),Z5262,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1911,(R Z6436 u119 119),Z1911,Z1911⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7032 u119 119) u123 123),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z383,Z3878,(R Z7791 u119 119),Z383⟩,⟨(R u74 Z1347 74),Z5681,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2071 112),(R Z6640 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7145,Z2958,Z2958⟩⟩,⟨⟨Z628,Z4839,Z628,Z628⟩,⟨(R u85 Z1509 85),Z5974,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2255 48),Z6795,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3189,(R Z7392 u119 119),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3458,Z7551,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z934 u81 81),Z5139,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1755,Z6296,Z1755,Z1755⟩,⟨(R u112 Z2435 112),Z6948,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z273,Z3710,Z7717,Z273⟩,⟨(R Z1199 u119 119),Z5293,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1954,(R Z6526 u123 123),Z1954,Z1954⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7069,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u74 Z503 74),Z4492,(R Z7815 u123 123),(R u74 Z503 74)⟩,⟨Z1388,Z5744,Z1388,Z1388⟩,⟨Z2138,(R Z6702 u123 123),Z2138,Z2138⟩,⟨Z2994,(R Z7170 u123 123),Z2994,Z2994⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4903,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6022 u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z6817,Z2305,Z2305⟩,⟨(R Z3260 u123 123),Z7422,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z146,Z3536,(R Z7593 u119 119),Z146⟩,⟨(R Z1015 u52 52),Z5184,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1812 u115 115),(R Z6344 u123 123),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2477 112),Z6983,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z303,Z3813,(R Z7744 u119 119),Z303⟩,⟨(R u96 Z1242 96),Z5453,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1981,Z6574,Z1981,Z1981⟩,⟨Z2778,Z7092,Z2778,Z2778⟩⟩,⟨⟨Z531,Z4742,(R Z7848 u123 123),Z531⟩,⟨(R u32 Z1425 32),Z5814,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2180 74),Z6728,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u116 Z3092 116),Z7327,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z724,Z4943,Z724,Z724⟩,⟨(R u96 Z1600 96),Z6066,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z6847,Z2334,Z2334⟩,⟨Z3324,Z7458,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z164,Z3614,(R Z7614 u119 119),Z164⟩,⟨(R u85 Z1083 85),Z5231,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u116 Z1854 116),(R Z6394 u123 123),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7006,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z346,Z3859,(R Z7768 u123 123),Z346⟩,⟨(R (R Z1305 u73 73) u81 81),Z5565,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2027 u119 119),(R Z6614 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2840,Z7127,Z2840,Z2840⟩⟩,⟨⟨Z590,Z4775,Z590,Z590⟩,⟨Z1472,Z5870,Z1472,Z1472⟩,⟨Z2224,Z6765,Z2224,Z2224⟩,⟨Z3152,Z7362,Z3152,Z3152⟩⟩,⟨⟨Z767,Z5056,Z767,Z767⟩,⟨(R u32 Z1642 32),Z6114,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6876 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z3437,(R Z7535 u119 119),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R (R Z906 u17 17) u50 50),Z5097,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),Z6919,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z249,Z3665,Z7698,Z249⟩,⟨Z1147,Z5266,Z1147,Z1147⟩,⟨(R Z1922 u69 69),(R Z6442 u123 123),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 Z2673 116),(R Z7036 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z400,Z3883,Z7795,Z400⟩,⟨(R u74 Z1353 74),Z5692,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2084,Z6650,Z2084,Z2084⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7150 u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z638,Z4845,Z638,Z638⟩,⟨Z1515,Z5990,Z1515,Z1515⟩,⟨(R u112 Z2269 112),Z6799,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3203,Z7396,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3489,(R Z7561 u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨Z967,Z5144,Z967,Z967⟩,⟨Z1760,Z6310,Z1760,Z1760⟩,⟨(R u48 Z2461 48),(R Z6955 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z289,Z3724,(R (R Z7728 u119 119) u123 123),Z289⟩,⟨(R u32 Z1212 32),Z5304,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1958,Z6542,Z1958,Z1958⟩,⟨Z2750,Z7075,Z2750,Z2750⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4604,Z7824,(R u74 (R Z507 u73 73) 74)⟩,⟨Z1398,Z5752,Z1398,Z1398⟩,⟨(R Z2162 u10 10),Z6707,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u51 Z3004 51),(R Z7303 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z692 u10 10),Z4911,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1558 96),Z6032,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,Z6834,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7441,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z150,Z3559,Z7598,Z150⟩,⟨(R u116 Z1019 116),Z5191,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z6360,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6990 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z308,Z3826,Z7749,Z308⟩,⟨Z1254,Z5478,Z1254,Z1254⟩,⟨Z1992,(R Z6587 u119 119),Z1992,Z1992⟩,⟨Z2782,Z7097,Z2782,Z2782⟩⟩,⟨⟨(R Z536 u9 9),Z4751,(R Z7852 u123 123),(R Z536 u9 9)⟩,⟨(R u32 Z1432 32),Z5837,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨Z3105,Z7331,Z3105,Z3105⟩⟩,⟨⟨Z738,Z4992,Z738,Z738⟩,⟨(R u96 Z1604 96),Z6082,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z6853,Z2338,Z2338⟩,⟨Z3328,Z7465,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z183,Z3618,Z7624,Z183⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5242,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u116 Z1863 116),Z6406,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7012 u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3863,Z7773,(R Z351 u67 67)⟩,⟨Z1311,Z5603,Z1311,Z1311⟩,⟨(R u48 Z2041 48),Z6619,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2878 116),Z7132,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u74 Z595 74),Z4781,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R Z1488 u21 21),Z5923,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2233,Z6770,Z2233,Z2233⟩,⟨Z3156,Z7367,Z3156,Z3156⟩⟩,⟨⟨Z773,Z5060,Z773,Z773⟩,⟨(R u96 Z1646 96),Z6130,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6881 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3382,Z7496,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3446,Z7539,(R u1 Z39 1)⟩,⟨Z921,Z5116,Z921,Z921⟩,⟨(R (R Z1733 u33 33) u50 50),Z6254,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6932,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z262,Z3675,Z7705,Z262⟩,⟨(R Z1170 u21 21),Z5277,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1930,Z6496,Z1930,Z1930⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7058,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z405,Z4232,(R Z7801 u123 123),Z405⟩,⟨Z1372,Z5704,Z1372,Z1372⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6684 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z7156 u123 123),Z2979,Z2979⟩⟩,⟨⟨(R Z644 u9 9),Z4859,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1523 32),Z6002,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z6804 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3210,(R Z7407 u119 119),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z7565,(R u1 Z92 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5148,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z6322,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6961,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3758,Z7734,(R Z294 u69 69)⟩,⟨(R u32 Z1219 32),Z5309,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1969,(R Z6556 u119 119),Z1969,Z1969⟩,⟨Z2764,Z7082,Z2764,Z2764⟩⟩,⟨⟨Z512,Z4676,(R (R Z7828 u119 119) u123 123),Z512⟩,⟨(R Z1408 u123 123),Z5798,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u74 Z2169 74),Z6717,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3009,Z7312,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z702 74),Z4921,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1573 32),Z6046,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z6838,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7446,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z156,Z3566,(R Z7603 u123 123),Z156⟩,⟨(R u116 Z1024 116),Z5203,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1844 u52 52),Z6370,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2485 112),Z6994,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z317,Z3830,Z7753,Z317⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5505,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z6591,Z2004,Z2004⟩,⟨Z2786,Z7104,Z2786,Z2786⟩⟩,⟨⟨Z548,Z4758,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5852,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,Z6739,Z2203,Z2203⟩,⟨Z3121,(R Z7349 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z743,Z5002,Z743,Z743⟩,⟨(R u96 Z1608 96),Z6092,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,(R Z6859 u119 119),Z2342,Z2342⟩,⟨Z3337,(R Z7479 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3633,(R Z7629 u119 119),(R Z189 u67 67)⟩,⟨(R u85 Z1122 85),Z5250,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1880,Z6414,Z1880,Z1880⟩,⟨(R u113 Z2556 113),Z7017,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3869,(R Z7778 u119 119),Z359⟩,⟨(R Z1333 u10 10),Z5649,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2048 48),(R Z6623 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7136,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z607 74),Z4803,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u85 Z1500 85),Z5943,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2240 u123 123),Z6776,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3168,Z7374,Z3168,Z3168⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5064,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z6138,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6887,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,Z7512,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3452,Z7545,(R u65 Z62 65)⟩,⟨(R Z930 u81 81),Z5132,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6284,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6939,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z268,Z3703,Z7711,Z268⟩,⟨(R u85 Z1185 85),Z5287,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1943,Z6514,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7065,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 Z499 74),Z4340,Z7811,(R u74 Z499 74)⟩,⟨Z1380,Z5720,Z1380,Z1380⟩,⟨(R Z2133 u73 73),(R (R Z6694 u119 119) u123 123),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2989,(R Z7165 u123 123),Z2989,Z2989⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4880,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),(R Z6014 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6813,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,Z7415,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7584 u119 119),(R u1 Z102 1)⟩,⟨Z992,Z5167,Z992,Z992⟩,⟨Z1783,(R Z6336 u119 119),Z1783,Z1783⟩,⟨(R u112 Z2473 112),Z6968,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3762,(R Z7739 u123 123),(R Z298 u69 69)⟩,⟨(R u96 Z1235 96),Z5386,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1974,Z6566,Z1974,Z1974⟩,⟨Z2774,Z7087,Z2774,Z2774⟩⟩,⟨⟨Z520,Z4733,(R Z7843 u119 119),Z520⟩,⟨(R Z1412 u123 123),Z5809,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2176,Z6722,Z2176,Z2176⟩,⟨Z3056,Z7321,Z3056,Z3056⟩⟩,⟨⟨(R u74 Z714 74),Z4928,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1580 32),Z6058,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,Z6843,Z2330,Z2330⟩,⟨Z3318,Z7453,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3578,Z7609,Z160⟩,⟨(R u116 Z1035 116),Z5221,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z6384,Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z7001,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z323,Z3847,(R (R Z7764 u119 119) u123 123),Z323⟩,⟨Z1287,Z5555,Z1287,Z1287⟩,⟨Z2021,Z6602,Z2021,Z2021⟩,⟨Z2795,Z7121,Z2795,Z2795⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4769,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5864,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2211,(R Z6744 u119 119),Z2211,Z2211⟩,⟨Z3133,(R Z7358 u119 119),Z3133,Z3133⟩⟩,⟨⟨Z762,Z5024,Z762,Z762⟩,⟨(R u32 Z1633 32),Z6100,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2346,(R Z6865 u119 119),Z2346,Z2346⟩,⟨Z3352,(R (R Z7484 u119 119) u123 123),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,Z7688,(R u1 Z195 1)⟩,⟨(R u85 Z1127 85),Z5258,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6430,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7027 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z378,Z3874,(R Z7787 u119 119),Z378⟩,⟨Z1340,Z5671,Z1340,Z1340⟩,⟨(R u112 Z2064 112),Z6636,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2937 113),(R Z7141 u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z621,Z4823,Z621,Z621⟩,⟨Z1505,Z5958,Z1505,Z1505⟩,⟨(R u48 Z2248 48),(R Z6789 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R Z7381 u123 123),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z6150,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6892,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,Z7521,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R Z7529 u123 123),(R u1 Z8 1)⟩,⟨Z894,Z5083,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),Z6898,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3660,(R Z7695 u123 123),(R u1 Z212 1)⟩,⟨Z1137,Z5263,Z1137,Z1137⟩,⟨Z1918,Z6438,Z1918,Z1918⟩,⟨(R u116 Z2670 116),(R Z7033 u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z385,Z3879,(R (R Z7792 u119 119) u123 123),Z385⟩,⟨(R u74 Z1349 74),Z5686,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2074 112),Z6644,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z7147,Z2959,Z2959⟩⟩,⟨⟨Z632,Z4841,Z632,Z632⟩,⟨(R u85 Z1510 85),Z5976,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2259 48),Z6796,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R (R Z7393 u119 119) u123 123),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z7558,(R u65 Z67 65)⟩,⟨Z936,Z5140,Z936,Z936⟩,⟨Z1756,Z6298,Z1756,Z1756⟩,⟨(R u112 Z2436 112),Z6949,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z284,Z3715,(R Z7723 u119 119),Z284⟩,⟨(R u32 Z1203 32),Z5298,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,(R Z6528 u123 123),Z1955,Z1955⟩,⟨Z2734,Z7071,Z2734,Z2734⟩⟩,⟨⟨(R u74 Z504 74),Z4496,Z7816,(R u74 Z504 74)⟩,⟨Z1389,Z5745,Z1389,Z1389⟩,⟨Z2141,(R Z6704 u123 123),Z2141,Z2141⟩,⟨Z2995,Z7171,Z2995,Z2995⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u96 Z1549 96),(R Z6024 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,Z6829,Z2308,Z2308⟩,⟨(R (R Z3262 u119 119) u123 123),Z7434,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨Z147,Z3553,Z7594,Z147⟩,⟨Z1016,Z5185,Z1016,Z1016⟩,⟨(R (R Z1814 u67 67) u115 115),Z6346,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z6984,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z304,Z3816,Z7745,Z304⟩,⟨(R u96 Z1244 96),Z5459,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1987,Z6584,Z1987,Z1987⟩,⟨Z2779,(R Z7093 u123 123),Z2779,Z2779⟩⟩,⟨⟨(R Z533 u9 9),Z4745,(R (R Z7849 u119 119) u123 123),(R Z533 u9 9)⟩,⟨(R u32 Z1426 32),Z5815,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2181 74),(R Z6729 u123 123),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u116 Z3093 116),(R Z7328 u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z735,Z4957,Z735,Z735⟩,⟨(R u96 Z1601 96),Z6070,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,Z6848,Z2335,Z2335⟩,⟨Z3325,(R Z7459 u123 123),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z165,Z3615,(R Z7616 u123 123),Z165⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5232,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u116 Z1856 116),(R Z6396 u123 123),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7007 u123 123),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3860,Z7769,(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5585,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2028 u119 119),(R Z6616 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2864,Z7128,Z2864,Z2864⟩⟩,⟨⟨(R Z591 u10 10),Z4778,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1476,Z5871,Z1476,Z1476⟩,⟨Z2226,Z6766,Z2226,Z2226⟩,⟨Z3153,Z7363,Z3153,Z3153⟩⟩,⟨⟨Z768,Z5057,Z768,Z768⟩,⟨(R u96 Z1643 96),Z6116,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6878 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3376,Z7492,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z7536,Z35⟩,⟨(R (R Z907 u17 17) u50 50),Z5100,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1712,Z6168,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6923,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z258,Z3666,(R Z7701 u119 119),Z258⟩,⟨Z1148,Z5267,Z1148,Z1148⟩,⟨(R Z1923 u69 69),(R Z6444 u123 123),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2674 116),Z7054,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z401,Z3886,(R Z7796 u123 123),Z401⟩,⟨Z1355,Z5693,Z1355,Z1355⟩,⟨(R (R Z2105 u9 9) u33 33),Z6652,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7153,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4848,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1520 32),Z5992,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z6801,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3206,(R Z7397 u123 123),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R (R Z7562 u119 119) u123 123),(R u1 Z89 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5145,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1761,Z6312,Z1761,Z1761⟩,⟨(R u48 Z2462 48),Z6956,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z291,Z3733,(R Z7729 u119 119),Z291⟩,⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6550,Z1959,Z1959⟩,⟨Z2754,(R Z7078 u119 119),Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4620,(R Z7825 u123 123),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1400,Z5785,Z1400,Z1400⟩,⟨Z2164,(R Z6710 u123 123),Z2164,Z2164⟩,⟨Z3005,(R Z7305 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R Z694 u10 10),Z4912,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1559 96),Z6038,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,(R Z6835 u119 119),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7442 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z151,Z3560,Z7600,Z151⟩,⟨Z1021,Z5192,Z1021,Z1021⟩,⟨Z1822,Z6362,Z1822,Z1822⟩,⟨(R u112 Z2482 112),Z6991,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z309,Z3827,(R Z7750 u119 119),Z309⟩,⟨Z1255,Z5480,Z1255,Z1255⟩,⟨Z1993,(R Z6588 u119 119),Z1993,Z1993⟩,⟨Z2783,Z7100,Z2783,Z2783⟩⟩,⟨⟨(R Z538 u9 9),Z4752,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1440 96),Z5848,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2191,Z6735,Z2191,Z2191⟩,⟨Z3108,Z7343,Z3108,Z3108⟩⟩,⟨⟨Z739,Z4993,Z739,Z739⟩,⟨(R u96 Z1605 96),Z6084,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,(R Z6854 u123 123),Z2339,Z2339⟩,⟨Z3331,(R Z7466 u123 123),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z186,Z3619,(R Z7625 u123 123),Z186⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R u116 Z1864 116),Z6410,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2553 113),Z7013,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3864,(R Z7774 u123 123),(R (R Z352 u67 67) u69 69)⟩,⟨Z1312,Z5621,Z1312,Z1312⟩,⟨(R u48 Z2044 48),Z6620,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2879 116),(R Z7133 u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z599,Z4782,Z599,Z599⟩,⟨(R u85 Z1497 85),Z5934,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R Z2236 u123 123),Z6771,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3157,(R Z7368 u123 123),Z3157,Z3157⟩⟩,⟨⟨Z774,Z5061,Z774,Z774⟩,⟨(R u96 Z1647 96),Z6132,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6882,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R Z7497 u119 119),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3447,(R Z7542 u119 119),(R u1 Z41 1)⟩,⟨Z922,Z5122,Z922,Z922⟩,⟨(R Z1734 u33 33),Z6258,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2428 112),Z6935,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z263,Z3697,(R Z7708 u119 119),Z263⟩,⟨(R u85 Z1175 85),Z5280,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1931,Z6498,Z1931,Z1931⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7059,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z496 74),Z4236,(R Z7808 u119 119),(R u74 Z496 74)⟩,⟨Z1374,Z5706,Z1374,Z1374⟩,⟨Z2110,Z6686,Z2110,Z2110⟩,⟨Z2984,Z7157,Z2984,Z2984⟩⟩,⟨⟨Z647,Z4861,Z647,Z647⟩,⟨(R u32 Z1531 32),Z6004,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z6805,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z7408,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R Z7566 u123 123),(R u1 Z99 1)⟩,⟨Z989,Z5152,Z989,Z989⟩,⟨(R u51 Z1773 51),Z6324,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2468 48),Z6963,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3759,Z7736,(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z5312,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,Z6560,Z1971,Z1971⟩,⟨Z2768,Z7084,Z2768,Z2768⟩⟩,⟨⟨Z517,Z4692,(R Z7829 u119 119),Z517⟩,⟨(R Z1409 u123 123),Z5801,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2170,Z6718,Z2170,Z2170⟩,⟨Z3018,Z7315,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z703 74),Z4923,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1575 32),Z6048,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,Z6839,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7449 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z157,Z3572,Z7604,Z157⟩,⟨(R u116 Z1025 116),Z5211,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1845,Z6374,Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R Z6997 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3831,(R Z7759 u119 119),Z320⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5508,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z6592,Z2010,Z2010⟩,⟨(R u51 Z2792 51),(R Z7105 u123 123),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z557,Z4763,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5858,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,Z6740,Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),Z7350,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z5007,Z747,Z747⟩,⟨(R u32 Z1627 32),(R Z6094 u123 123),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2343,Z6860,Z2343,Z2343⟩,⟨Z3339,Z7480,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3635,(R Z7630 u123 123),(R Z190 u67 67)⟩,⟨(R u85 Z1124 85),Z5252,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6415,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2557 113),(R Z7018 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3870,Z7779,Z366⟩,⟨(R u74 Z1336 74),Z5652,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2050 48),(R Z6624 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z7137,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z616,Z4804,Z616,Z616⟩,⟨(R u85 Z1501 85),Z5951,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2241 u123 123),(R Z6777 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3175,(R Z7375 u123 123),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z6139,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6888,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,Z7514,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3454,Z7547,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z931 u81 81),Z5133,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1749,(R Z6286 u123 123),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z6942 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z269,Z3704,Z7713,Z269⟩,⟨(R u85 Z1186 85),Z5288,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1948,Z6516,Z1948,Z1948⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7066 u123 123),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R u74 Z500 74),Z4352,(R Z7812 u119 119),(R u74 Z500 74)⟩,⟨Z1381,Z5727,Z1381,Z1381⟩,⟨(R Z2134 u73 73),(R (R Z6695 u119 119) u123 123),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2990,(R Z7167 u119 119),Z2990,Z2990⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4882,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),(R Z6016 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z6814 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,Z7416,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3510,(R Z7586 u123 123),(R u1 Z103 1)⟩,⟨Z1001,Z5173,Z1001,Z1001⟩,⟨(R u51 Z1785 51),Z6338,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2474 112),(R Z6969 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z299,Z3763,Z7740,Z299⟩,⟨(R u96 Z1236 96),Z5389,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1975,Z6568,Z1975,Z1975⟩,⟨Z2775,Z7088,Z2775,Z2775⟩⟩,⟨⟨Z521,Z4734,(R (R Z7844 u119 119) u123 123),Z521⟩,⟨(R u32 Z1414 32),Z5811,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2177 74),Z6723,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3075,Z7322,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z715 74),Z4929,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1581 32),Z6060,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2331,(R Z6844 u119 119),Z2331,Z2331⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3579,(R Z7610 u123 123),Z161⟩,⟨Z1036,Z5225,Z1036,Z1036⟩,⟨(R u116 Z1850 116),(R Z6388 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2515 113),Z7002,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z326,Z3848,(R Z7765 u119 119),Z326⟩,⟨Z1293,Z5562,Z1293,Z1293⟩,⟨(R Z2024 u119 119),Z6604,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2797,Z7123,Z2797,Z2797⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4772,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5865,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z6745,Z2212,Z2212⟩,⟨Z3138,Z7359,Z3138,Z3138⟩⟩,⟨⟨Z763,Z5028,Z763,Z763⟩,⟨(R u32 Z1636 32),Z6106,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2347,(R Z6867 u123 123),Z2347,Z2347⟩,⟨Z3359,(R Z7485 u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3644,Z7689,(R u1 Z199 1)⟩,⟨(R u85 Z1128 85),Z5259,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6433 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7028,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z379,Z3875,Z7788,Z379⟩,⟨(R u74 Z1341 74),Z5674,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2065 112),(R Z6637 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2939 113),Z7142,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z622,Z4825,Z622,Z622⟩,⟨(R u85 Z1506 85),Z5960,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2249 48),Z6790,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z7388 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z6152,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6893,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z7522,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3434,Z7530,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z904 u17 17),Z5091,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6162 u123 123),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2399,(R Z6899 u123 123),Z2399,Z2399⟩⟩,⟨⟨(R Z218 u21 21),Z3661,Z7696,(R Z218 u21 21)⟩,⟨Z1140,Z5264,Z1140,Z1140⟩,⟨(R Z1919 u69 69),Z6440,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 Z2671 116),(R Z7034 u123 123),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z391,Z3880,(R Z7793 u119 119),Z391⟩,⟨(R u74 Z1350 74),Z5687,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2076 112),(R Z6646 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z7148 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z633,Z4843,Z633,Z633⟩,⟨Z1511,Z5978,Z1511,Z1511⟩,⟨(R u48 Z2260 48),Z6797,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3201,(R Z7394 u119 119),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R Z7559 u123 123),(R u65 Z68 65)⟩,⟨Z944,Z5141,Z944,Z944⟩,⟨Z1757,Z6300,Z1757,Z1757⟩,⟨(R u112 Z2437 112),Z6951,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z285,Z3716,(R Z7725 u123 123),Z285⟩,⟨(R u32 Z1209 32),Z5302,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1956,Z6534,Z1956,Z1956⟩,⟨Z2748,Z7072,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z505 74),Z4512,(R Z7817 u123 123),(R u74 Z505 74)⟩,⟨Z1394,Z5746,Z1394,Z1394⟩,⟨Z2144,Z6705,Z2144,Z2144⟩,⟨Z2997,(R Z7172 u123 123),Z2997,Z2997⟩⟩,⟨⟨Z679,Z4905,Z679,Z679⟩,⟨(R u96 Z1556 96),Z6026,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6830,Z2311,Z2311⟩,⟨Z3264,Z7437,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z148,Z3555,(R Z7595 u123 123),Z148⟩,⟨Z1017,Z5186,Z1017,Z1017⟩,⟨(R (R Z1815 u67 67) u115 115),Z6350,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z6987,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z305,Z3817,(R Z7746 u123 123),Z305⟩,⟨(R u96 Z1245 96),Z5464,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,(R Z6585 u119 119),Z1989,Z1989⟩,⟨Z2780,Z7094,Z2780,Z2780⟩⟩,⟨⟨(R Z534 u9 9),Z4746,(R Z7850 u119 119),(R Z534 u9 9)⟩,⟨(R u32 Z1430 32),Z5816,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2182 74),Z6732,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u116 Z3098 116),Z7329,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z736,Z4971,Z736,Z736⟩,⟨(R u96 Z1602 96),Z6074,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,⟨Z3326,Z7460,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z179,Z3616,Z7617,Z179⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5233,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u116 Z1858 116),Z6398,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7008,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3861,Z7771,(R (R Z348 u67 67) u69 69)⟩,⟨Z1307,Z5586,Z1307,Z1307⟩,⟨(R Z2029 u119 119),Z6617,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2865 u52 52),Z7129,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z593 74),Z4779,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1478,Z5872,Z1478,Z1478⟩,⟨Z2228,Z6768,Z2228,Z2228⟩,⟨Z3154,Z7365,Z3154,Z3154⟩⟩,⟨⟨Z771,Z5058,Z771,Z771⟩,⟨(R u96 Z1644 96),Z6118,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R (R Z6879 u119 119) u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,Z7493,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3443,(R Z7537 u123 123),(R u1 Z36 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z5105,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1723,Z6234,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R Z6928 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z260,Z3668,Z7702,Z260⟩,⟨Z1158,Z5271,Z1158,Z1158⟩,⟨Z1924,Z6446,Z1924,Z1924⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7055,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z403,Z4148,(R Z7799 u119 119),Z403⟩,⟨Z1360,Z5697,Z1360,Z1360⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6676 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2975,(R Z7154 u119 119),Z2975,Z2975⟩⟩,⟨⟨(R Z640 u9 9),Z4849,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1521 32),Z5994,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R Z6802 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,Z7403,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R Z7563 u119 119),(R u1 Z90 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5146,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1762,Z6314,Z1762,Z1762⟩,⟨(R u48 Z2465 48),(R Z6957 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z292,Z3735,(R Z7732 u123 123),Z292⟩,⟨(R u32 Z1216 32),Z5306,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,Z6552,Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),Z7079,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4628,Z7826,(R u74 (R Z509 u73 73) 74)⟩,⟨Z1403,Z5788,Z1403,Z1403⟩,⟨Z2167,(R Z6712 u123 123),Z2167,Z2167⟩,⟨Z3006,Z7307,Z3006,Z3006⟩⟩,⟨⟨Z695,Z4916,Z695,Z695⟩,⟨(R u96 Z1560 96),Z6042,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6836,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7444,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z152,Z3561,(R Z7601 u119 119),Z152⟩,⟨(R u116 Z1022 116),Z5197,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1839 u52 52),Z6364,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2483 112),Z6992,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z310,Z3828,Z7751,Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z5499,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1996,Z6589,Z1996,Z1996⟩,⟨Z2784,Z7102,Z2784,Z2784⟩⟩,⟨⟨Z544,Z4756,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5849,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2200,Z6737,Z2200,Z2200⟩,⟨Z3109,Z7344,Z3109,Z3109⟩⟩,⟨⟨Z740,Z4996,Z740,Z740⟩,⟨(R u96 Z1606 96),(R Z6086 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z6855,Z2340,Z2340⟩,⟨Z3333,(R Z7470 u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z187,Z3620,(R Z7627 u119 119),Z187⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨Z1866,Z6412,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R Z7014 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3866,Z7775,Z353⟩,⟨Z1316,Z5624,Z1316,Z1316⟩,⟨(R u48 Z2045 48),(R Z6621 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2885 116),Z7134,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u74 Z605 74),Z4783,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1498,(R Z5938 u119 119),Z1498,Z1498⟩,⟨(R Z2238 u123 123),Z6774,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3158,Z7369,Z3158,Z3158⟩⟩,⟨⟨Z775,Z5062,Z775,Z775⟩,⟨(R u96 Z1648 96),Z6134,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R Z6883 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,(R Z7499 u123 123),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3449,Z7543,(R u1 Z42 1)⟩,⟨Z923,Z5127,Z923,Z923⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6278 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6936,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z265,Z3699,Z7709,Z265⟩,⟨(R u85 Z1177 85),Z5284,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1934,Z6502,Z1934,Z1934⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7063,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4284,Z7809,(R u74 Z497 74)⟩,⟨Z1375,Z5707,Z1375,Z1375⟩,⟨Z2121,Z6688,Z2121,Z2121⟩,⟨Z2985,(R Z7163 u119 119),Z2985,Z2985⟩⟩,⟨⟨Z648,Z4863,Z648,Z648⟩,⟨(R u32 Z1532 32),Z6010,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6808,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3228,(R Z7409 u123 123),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7578,(R u1 Z100 1)⟩,⟨Z990,Z5160,Z990,Z990⟩,⟨(R u51 Z1775 51),Z6330,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2471 48),Z6966,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3760,(R Z7737 u119 119),(R Z296 u69 69)⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,(R Z6562 u123 123),Z1972,Z1972⟩,⟨Z2769,Z7085,Z2769,Z2769⟩⟩,⟨⟨Z518,Z4720,Z7831,Z518⟩,⟨(R Z1410 u123 123),Z5803,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u74 Z2171 74),Z6720,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u51 Z3019 51),(R Z7316 u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u74 Z704 74),Z4926,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1576 32),Z6050,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2328,Z6840,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7451 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3574,Z7605,Z158⟩,⟨(R u116 Z1031 116),Z5213,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1846,Z6376,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z6998,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z321,Z3832,Z7760,Z321⟩,⟨Z1281,Z5520,Z1281,Z1281⟩,⟨Z2014,(R Z6594 u123 123),Z2014,Z2014⟩,⟨(R u51 Z2793 51),Z7118,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4767,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5859,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z6741,Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7351 u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z749,Z5015,Z749,Z749⟩,⟨(R u32 Z1628 32),(R Z6096 u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,(R Z6861 u123 123),Z2344,Z2344⟩,⟨Z3341,(R Z7481 u123 123),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3637,Z7631,(R Z191 u67 67)⟩,⟨(R u85 Z1125 85),Z5253,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1893 u33 33),Z6418,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2558 113),Z7019,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z372,Z3871,(R Z7780 u123 123),Z372⟩,⟨Z1337,Z5658,Z1337,Z1337⟩,⟨(R u112 Z2058 112),Z6626,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),Z7138,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4808,Z618,Z618⟩,⟨Z1502,Z5954,Z1502,Z1502⟩,⟨(R u48 Z2243 48),Z6778,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,Z7378,Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z6142,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6890,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,Z7515,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3455,(R Z7548 u119 119),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),Z5137,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1751,(R Z6288 u123 123),Z1751,Z1751⟩,⟨(R u112 Z2433 112),(R Z6944 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z270,Z3706,(R Z7714 u119 119),Z270⟩,⟨(R u85 Z1188 85),Z5290,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1951,(R Z6518 u119 119),Z1951,Z1951⟩,⟨(R u113 Z2724 113),Z7067,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4440,(R (R Z7813 u119 119) u123 123),(R u74 Z501 74)⟩,⟨Z1382,Z5733,Z1382,Z1382⟩,⟨(R Z2135 u73 73),(R (R Z6696 u119 119) u123 123),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2991,(R (R Z7168 u119 119) u123 123),Z2991,Z2991⟩⟩,⟨⟨(R Z668 u69 69),Z4900,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),Z6018,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,⟨Z3253,(R Z7419 u119 119),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3514,Z7588,(R u1 Z104 1)⟩,⟨Z1003,Z5178,Z1003,Z1003⟩,⟨(R Z1787 u33 33),Z6340,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2475 112),Z6970,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3764,Z7741,Z300⟩,⟨(R u96 Z1238 96),Z5414,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1976,Z6569,Z1976,Z1976⟩,⟨Z2776,Z7090,Z2776,Z2776⟩⟩,⟨⟨Z522,Z4735,(R Z7845 u119 119),Z522⟩,⟨(R u32 Z1419 32),Z5812,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2178 74),Z6724,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3077 u52 52),Z7323,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 Z716 74),Z4932,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1582 32),Z6062,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z6845,Z2332,Z2332⟩,⟨Z3321,Z7456,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z162,Z3589,Z7611,Z162⟩,⟨(R u85 Z1070 85),Z5226,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1852 116),Z6390,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2516 113),Z7004,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3849,(R Z7766 u123 123),Z334⟩,⟨(R (R Z1301 u73 73) u81 81),Z5563,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2025,Z6610,Z2025,Z2025⟩,⟨(R u51 Z2804 51),(R Z7124 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5868,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2214,(R Z6746 u123 123),Z2214,Z2214⟩,⟨Z3141,(R Z7360 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z764,Z5046,Z764,Z764⟩,⟨(R u32 Z1638 32),Z6108,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),(R Z6874 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3361,(R Z7486 u123 123),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3651,Z7690,(R u1 Z201 1)⟩,⟨(R u85 Z1129 85),Z5260,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,(R Z6434 u119 119),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7029 u123 123),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z380,Z3876,(R Z7789 u123 123),Z380⟩,⟨Z1342,Z5675,Z1342,Z1342⟩,⟨(R u112 Z2067 112),(R Z6638 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2942 u123 123),(R Z7143 u123 123),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z626,Z4826,Z626,Z626⟩,⟨(R u85 Z1507 85),Z5968,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2253 48),(R Z6791 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,(R Z7390 u123 123),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6154 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6894,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,Z7523,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36534 ok36534)
