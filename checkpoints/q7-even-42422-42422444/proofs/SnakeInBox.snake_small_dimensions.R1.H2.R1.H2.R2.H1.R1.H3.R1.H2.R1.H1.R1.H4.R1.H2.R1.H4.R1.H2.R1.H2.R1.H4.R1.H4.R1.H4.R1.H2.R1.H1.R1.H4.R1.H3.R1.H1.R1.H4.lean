import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32435 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3547567) (lf 9224281872839343685702) (lf 1138823)) (node (lf 52228882882575) (lf 7600896314765679738910) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 1157536164304470028) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 666610812592488462) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266259734699) (lf 9371864816135868874792) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860459298954) (lf 141298653020196) (lf 119860459298954) (lf 119860459298954)) (node (lf 62129722466349) (lf 747678906567671828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 7379454317788934766616) (lf 14161191059) (lf 14161191059)) (node (lf 11879702673) (lf 9371864819434403758126) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 1157536168196784198) (lf 14027448465) (lf 14027448465)) (node (lf 2039993) (lf 945847186716147748) (lf 2039993) (lf 2039993))) (node (node (lf 119307280507029) (lf 6862963500321660567580) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558541550665754) (lf 9372062992111659581512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 945830694041976840) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 1125991174495567910) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 5167980613) (lf 1157562552718147598) (lf 5167980613) (lf 5167980613)) (node (lf 8523604055) (lf 1125977980355772430) (lf 8523604055) (lf 8523604055))) (node (node (lf 43433863553039) (lf 7526983229984559317008) (lf 43433863553039) (lf 43433863553039)) (node (lf 846773498580123788) (lf 6862999537914772619308) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114362968260748) (lf 137449758998564) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773255855) (lf 1125981278891212820) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516071190675) (lf 7600842268271616311320) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058197) (lf 7822320307239519846454) (lf 12685058197) (lf 12685058197)) (node (lf 120410953375891) (lf 141301337882706) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144052860663316666) (lf 111055640870948) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1270046982769180699) (lf 8855274910680699322396) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 9298239990318203011150) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 666609715228344332) (lf 14564270233) (lf 14564270233)) (node (lf 3293467) (lf 1125993373518676010) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 161631296618535) (lf 7379481348182792060968) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570228358) (lf 1157518572789252118) (lf 117661570228358) (lf 117661570228358)) (node (lf 778321) (lf 1071934784022134798) (lf 778321) (lf 778321))) (node (node (lf 113810124955783) (lf 9298077826646756917264) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524510375) (lf 9371783753541599313964) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967755) (lf 1157536166317735978) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731607728) (lf 945838390623371286) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47830836387863) (lf 8043708241229526974488) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282290327) (lf 9150485882748046737466) (lf 12282290327) (lf 12282290327)) (node (lf 14295916693) (lf 639585916293333000) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186097745982) (lf 108858899480612) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120409073901723) (lf 9372080982320913285148) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 9372081028500401651824) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 1071933684510392332) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 115454224400434) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3309935) (lf 9597722763) (lf 9597722763)) (node (lf 57727112224777) (lf 7379535391378320605224) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211819656) (lf 1157518573057687578) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 675621310382129172) (lf 1777873) (lf 1777873))) (node (node (lf 82208726765350394861289480) (lf 6715326495137909162008) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8781505959783715651750) (lf 8855419034664868462636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 141304022384690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555109834932) (lf 1071941381091786778) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 118208171532435) (lf 8043492070646436053020) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 9298239979323086733370) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 74774038741000) (lf 14564384967) (lf 14564384967)) (node (lf 3252619) (lf 7305676356389798494246) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 7527046288075924013086) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 891801246032773128) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 76972793675788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506477) (lf 1126008766681628740) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 106505) (lf 3211591) (lf 9224317901636362715206) (lf 106505)) (node (lf 86441664369572614550798350) (lf 8855274911780210950174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 1157562552583929868) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 693632410356760590) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417261) (lf 8855419032465845207080) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 17247387684) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 7305676346494193844244) (lf 1957999) (lf 1957999))) (node (node (lf 945840594210685075) (lf 8043537104443686584344) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16174686381) (lf 9372026949020989390894) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 141300532576326) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979451) (lf 1125991174495322148) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280490633) (lf 7600842270470639566876) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911211163) (lf 9371900864724097204300) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 7453376393276635529224) (lf 5973385241) (lf 5973385241)) (node (lf 3277079) (lf 9224263840848648126502) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 270353) (lf 8855419026968287068190) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 88520618557460) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 7453232281387094294542) (lf 8523603999) (lf 8523603999))) (node (node (lf 1216014783430770703) (lf 6862963493724590800912) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103365704237196) (lf 7822230229749414133804) (lf 103365704237196) (lf 103365704237196)) (node (lf 1695823) (lf 141298384797734) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 891795194289356822) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117110136283283) (lf 7600869289869380583448) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796951) (lf 9371864823832450269238) (lf 31339772796951) (lf 31339772796951)) (node (lf 119861130453138) (lf 17247862888) (lf 119861130453138) (lf 119861130453138)) (node (lf 2072701) (lf 130849266090020) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 9371846795140289593372) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074909) (lf 9372062998708729348180) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 693631310845132812) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440925) (lf 93465468239914) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218610196615) (lf 7379508369780556333096) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 1157533965952270358) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056857) (lf 78072305451022) (lf 1056857) (lf 1056857))) (node (node (lf 7600770206283894702214) (lf 9372080975723843518480) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221927) (lf 9150485875051465343020) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 1157555957527330858) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007667) (lf 7453376400973216923670) (lf 1007667) (lf 1007667))) (node (node (lf 1252047977422454807) (lf 9372080980121890029592) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655849) (lf 9298077849736501100602) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 675614713312362504) (lf 1761367) (lf 1761367)) (node (lf 17114718399) (lf 1071967769371164708) (lf 17114718399) (lf 17114718399))) (node (node (lf 8043618172539944263818) (lf 6715371534432717832222) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 17247830049) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 747674508521160716) (lf 138003542139035) (lf 138003542139035)) (node (lf 3309863) (lf 137447141310514) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 101166882300070) (lf 8043618178033072422952) (lf 101166882300070) (lf 101166882300070)) (node (lf 118761216090248) (lf 84671052939290) (lf 118761216090248) (lf 118761216090248)) (node (lf 1712289) (lf 693635711039127572) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849055752) (lf 7600770210677578252312) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8781505959233624260750) (lf 9372026947921477763116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 141300800766020) (lf 5436465229) (lf 5436465229)) (node (lf 17114521783) (lf 747682207518474266) (lf 17114521783) (lf 17114521783))) (node (node (lf 7895918115861830975622) (lf 9371657643955939688476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 9372080998813587701818) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 747672309497905160) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 91264028917798) (lf 3449251) (lf 3449251))) (node (node (lf 8117288054694580748428) (lf 7379481342685233922078) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325175) (lf 88519813693448) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 909804095509397516) (lf 1810525) (lf 1810525)) (node (lf 3309875) (lf 1071967769371164740) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 172045) (lf 3342663) (lf 1071972167417921618) (lf 172045)) (node (lf 122606218076311) (lf 7527172388865490616350) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515697) (lf 78073983172622) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 78068681310222) (lf 16980353181) (lf 16980353181))) (node (node (lf 774704907479523466) (lf 3506559) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59927477723179) (lf 9372026945722454507560) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710733) (lf 141300532297764) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 891794094777991188) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46731190542357) (lf 9371702677753190219800) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439284441139) (lf 7822320306140008218676) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 945866983227408458) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523833435) (lf 909820588183601188) (lf 8523833435) (lf 8523833435))) (node (node (lf 7969822190145161576596) (lf 6863008536317934354460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855787295844155546) (lf 9150666036628746534988) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384981) (lf 8781596009781667708936) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 9224281855247157641254) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1319057) (lf 9298239963929923944478) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 945837294265974804) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070879) (lf 9224119712466432475150) (lf 14967070879) (lf 14967070879))) (node (node (lf 87420906365063) (lf 8043555114444149587984) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 9150395803058917769260) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 91270270484518) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946257) (lf 1125982378402283542) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 7379535382582227583000) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 9372026953419035902006) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 141303216980076) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227422780) (lf 115454224400420) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 102814874558611) (lf 9371900838335818137628) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107741) (lf 9150666044325327929434) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 765688905285795852) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359007) (lf 7748524317148222898218) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187435657) (lf 3309929) (lf 110511187435657) (lf 110511187435657)) (node (lf 100066833784966) (lf 8043591156435308150824) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729259970569) (lf 141297311350806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 7748524301755060109326) (lf 1827033) (lf 1827033))) (node (node (lf 7600842271574514024582) (lf 6862891440528599253016) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971431) (lf 9298077842039919706156) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439694991) (lf 17247535154) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980582581) (lf 747682203089272858) (lf 16980582581) (lf 16980582581))) (node (node (lf 100615582834835) (lf 6641539521041959993372) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639541) (lf 9371873833230728282170) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 747672307484622856) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 1071972167417741348) (lf 1056893) (lf 1056893))) (node (node (lf 15944730714125) (lf 7600815249972386922526) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 666607520298729480) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 765688905822715916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 1126008766681628722) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 101166882300040) (lf 9371783751342576058408) (lf 101166882300040) (lf 101166882300040)) (node (lf 181424653697099) (lf 945844442769276954) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129453998121) (lf 81368424153108) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015049) (lf 9150296712871999160344) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 8043618181331607306286) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 141301337702468) (lf 5436448841) (lf 5436448841)) (node (lf 16644751542) (lf 909811792090791962) (lf 16644751542) (lf 16644751542))) (node (node (lf 7896026205551422750854) (lf 6862945485923151052828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 67624059232283) (lf 8855365006862502707272) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038151) (lf 765686708007419912) (lf 14967038151) (lf 14967038151)) (node (lf 3383707) (lf 91266713272358) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 1157503178955145228) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 1071933684510654476) (lf 6241869853) (lf 6241869853)) (node (lf 3359035) (lf 1071972167417741380) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 565269) (lf 3162443) (lf 565269) (lf 565269)) (node (lf 8191075032088930599054) (lf 9150485867354883948574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 1157540562485264398) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 945833992576598030) (lf 6376087631) (lf 6376087631))) (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90673421238059478307651596) (lf 7600842279266732589100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 10805379108) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 81371108769812) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 3557007381) (lf 6641611576436974796824) (lf 3557007381) (lf 3557007381)) (node (lf 29140480991253) (lf 9372026952319524274228) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 1157555959674814538) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204713140443) (lf 1071950177184858148) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 32437673631771) (lf 7600896313666168111132) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486385306) (lf 9372062994310682837068) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564368585) (lf 639588117464072204) (lf 14564368585) (lf 14564368585)) (node (lf 3522841) (lf 9224317884044176670758) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899086345) (lf 3391835) (lf 4899086345) (lf 4899086345)) (node (lf 1315079681447624741) (lf 7527046293573482151976) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393151111) (lf 1071945231933227028) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587343) (lf 9224137726864941989902) (lf 17114587343) (lf 17114587343))) (node (node (lf 113810124972175) (lf 9371729694952907980816) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810447) (lf 7527109346167288709164) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 141298653085738) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279994892218925104) (lf 7748380190965030502422) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 954862087519248530) (lf 9150485864056349065240) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639127) (lf 7822320309438543102010) (lf 12416639127) (lf 12416639127)) (node (lf 14564368595) (lf 1157562559160598638) (lf 14564368595) (lf 14564368595)) (node (lf 1153060609606779068) (lf 137447141310500) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102815008776339) (lf 9298140883638609985564) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091067) (lf 9372063002007264231514) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 909804095509135372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490079) (lf 9224317886243199926314) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900803498022609030) (lf 3342701) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31338833174565) (lf 7822239234749645635624) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 1157555956185153558) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 945833994321805326) (lf 1810649) (lf 1810649))) (node (node (lf 44531361898505) (lf 6198817661073102192664) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015105872015) (lf 9298086849239174463532) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 17247830066) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072789) (lf 909811792090529818) (lf 2072789) (lf 2072789))) (node (node (lf 100615582834823) (lf 7526983236581629083676) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656798742) (lf 891787497707962376) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105597) (lf 137447141638180) (lf 2105597) (lf 2105597))) (node (node (lf 85837127537679366701088780) (lf 6420241643651337650206) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341871) (lf 1157518571849728008) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 76970377756684) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375405) (lf 945864778902454340) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5167521805) (lf 3506553) (lf 5167521805) (lf 5167521805)) (node (lf 163830319906859) (lf 9150485872852442087464) (lf 163830319906859) (lf 163830319906859)) (node (lf 113813212455051) (lf 1157555956453589018) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621357445551554600) (lf 81370840072212) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252850312) (lf 6420223625954293252120) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7583703081) (lf 8855337970971087274030) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 17247862852) (lf 7583965201) (lf 7583965201)) (node (lf 1693423836756377656) (lf 91262820859940) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 84628054252200188107210760) (lf 8043537106642709839900) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 9371909869724328706120) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 945830694041829384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326223) (lf 945847186716393510) (lf 3326223) (lf 3326223))) (node (node (lf 34636696870927) (lf 8043600158137004769310) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056825) (lf 88520081686540) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 8781541968785162420236) (lf 8389369933) (lf 8389369933)) (node (lf 3440961) (lf 1126030756914511940) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1204359) (lf 3178821) (lf 945864780378947654) (lf 1204359)) (node (lf 52231030431767) (lf 7822257243650597011486) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564849) (lf 141296640262156) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 6124985643284297842702) (lf 16980353243) (lf 16980353243))) (node (node (lf 86321394720907) (lf 3416479) (lf 86321394720907) (lf 86321394720907)) (node (lf 95669055742090) (lf 8855364989270316662824) (lf 95669055742090) (lf 95669055742090)) (node (lf 119860593516682) (lf 3355738145) (lf 119860593516682) (lf 119860593516682)) (node (lf 68726792233005) (lf 7305658332095684329492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403111059) (lf 7600815246673852039192) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 8043708253324154880046) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 945864784204152902) (lf 14027432137) (lf 14027432137)) (node (lf 2056315) (lf 91266444738596) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399583387) (lf 9372081006510169096264) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401625) (lf 74773770567688) (lf 5973401625) (lf 5973401625)) (node (lf 3490065) (lf 7453376409769309945894) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 270367) (lf 8855364983772758523934) (lf 270367) (lf 270367)) (node (lf 5704884293) (lf 693635715132768276) (lf 5704884293) (lf 5704884293)) (node (lf 6376054815) (lf 747675606824828942) (lf 6376054815) (lf 6376054815))) (node (node (lf 1215997190170869775) (lf 8043492064049366286352) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 103365905588394) (lf 7379508371979579588652) (lf 103365905588394) (lf 103365905588394)) (node (lf 990906280989769868) (lf 141304022384676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084813006) (lf 747680004066017302) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 117108257235091) (lf 8043564126041450856472) (lf 117108257235091) (lf 117108257235091)) (node (lf 103366442524820) (lf 7896107283534492270646) (lf 103366442524820) (lf 103366442524820)) (node (lf 119861130461395) (lf 141301337915474) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144052860663316666) (lf 115454224252964) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1270064574955225115) (lf 9150422815860589019164) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124061) (lf 9372026966613175435342) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9224038646573628030988) (lf 16711884953) (lf 16711884953)) (node (lf 3326235) (lf 891806189405896746) (lf 3326235) (lf 3326235)))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 161631833489447) (lf 8855220874082240544808) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 88520752775190) (lf 1646665) (lf 1646665)) (node (lf 1056863) (lf 891790796243107854) (lf 1056863) (lf 1056863))) (node (node (lf 113811198697607) (lf 9371864802941729341456) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318524510351) (lf 7896107278036934131756) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 1157540564364312618) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 82470351962134) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447000599) (lf 9371873814539030609944) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552431766) (lf 9371846811632964010042) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368533) (lf 639585918440816648) (lf 14564368533) (lf 14564368533)) (node (lf 14093889002892771967038) (lf 1071965570347876388) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 6862900449933387776138) (lf 6346436652957855711262) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091053) (lf 9372081032898448162936) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 1125976880844144652) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211559) (lf 6979878962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3342703) (lf 10403029131) (lf 10403029131)) (node (lf 97318121824393) (lf 7600896320263237877800) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362699792520) (lf 88521021210650) (lf 114362699792520) (lf 114362699792520)) (node (lf 2105561) (lf 675621312529612820) (lf 2105561) (lf 2105561))) (node (node (lf 82209907356971112272592904) (lf 6862900447727854010392) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781442908838841073806) (lf 9371927868729675431980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 108862456250436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114800343) (lf 1125984577425539098) (lf 17114800343) (lf 17114800343))) (node (node (lf 118208171532423) (lf 8855148809891132719132) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 1071931485487136776) (lf 14564384919) (lf 14564384919)) (node (lf 3285391) (lf 7453250308979743342630) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 7600833264370896437278) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325179) (lf 1157533965012746248) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 76973062111244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359023) (lf 945866977925742660) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 172041) (lf 3227975) (lf 1071965570348154950) (lf 172041)) (node (lf 86441664369572614550765582) (lf 9150422816960100646942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 141296773922830) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 693632412504244238) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416811) (lf 9298140890235679752232) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 10805084196) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 81368424267796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 8855193843688383250456) (lf 1220629) (lf 1220629)) (node (lf 11879653521) (lf 9372080992216517935150) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 141300532609094) (lf 14027399313) (lf 14027399313)) (node (lf 8389615707) (lf 93461844148260) (lf 8389615707) (lf 8389615707))) (node (node (lf 119309428007061) (lf 9371729701549977747484) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001528610987) (lf 8855419052257054507084) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 7748524298456525225992) (lf 8120901705) (lf 8120901705)) (node (lf 3293463) (lf 7748542329347709157414) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 11208417415) (lf 11208417415)) (node (lf 1319071) (lf 9150566932148176764958) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 81368424128532) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 7748380186566983991310) (lf 14967070935) (lf 14967070935))) (node (node (lf 87420906365067) (lf 7379472327789397770256) (lf 87420906365067) (lf 87420906365067)) (node (lf 103365905588364) (lf 7896017206044386557996) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535523139599) (lf 1157533967026012198) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654017433774) (lf 909809593067274262) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 99516339658901) (lf 7379517368183718068248) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 9371873831031705026614) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 141303216980072) (lf 1744981) (lf 1744981)) (node (lf 68727732019261) (lf 137447141163044) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 87421711769739) (lf 9371864809538799108124) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107765) (lf 9372081013107238862932) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 6125012663782550487052) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473693) (lf 1071950177185071146) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059360903) (lf 7600869298665473605672) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1157536164975558678) (lf 57729796874311) (lf 57729796874311)) (node (lf 729121) (lf 78072573886478) (lf 729121) (lf 729121))) (node (node (lf 7600842263877932630150) (lf 5829873772398985314328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 7600977387255553949740) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717255) (lf 1125993376136511530) (lf 131405532717255) (lf 131405532717255)) (node (lf 679987) (lf 891795196571336726) (lf 679987) (lf 679987))) (node (node (lf 1252047979033067543) (lf 6198817663272125448220) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9371864826031473524794) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 675614715459846152) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445881521099197104318) (lf 1126010965704917028) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8043618171440365453450) (lf 6862945487022662680606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 17247862817) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 747674510937079820) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 909835981346619442) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 96768366002312) (lf 8855274917277769089064) (lf 96768366002312) (lf 96768366002312)) (node (lf 1663051) (lf 141297579491354) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 747678904554389524) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 79724190736521) (lf 7822131139562495524888) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719401) (lf 9372062976718496792620) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 115454224400417) (lf 5436465225) (lf 5436465225)) (node (lf 17047683286) (lf 765696603612069914) (lf 17047683286) (lf 17047683286))) (node (node (lf 7896026205551489900690) (lf 6346436651858344083484) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16711622809) (lf 8855355999663247949896) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 7748380183268449107976) (lf 14430134471) (lf 14430134471)) (node (lf 3482023) (lf 891803990382493734) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939732) (lf 7600842271570151194654) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 141296371826696) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 945832893065232396) (lf 6241869909) (lf 6241869909)) (node (lf 3391797) (lf 1126010965704917060) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 303117) (lf 3408201) (lf 1071972167417954386) (lf 303117)) (node (lf 122606218076303) (lf 7600959365160463040542) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 141296774184974) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 78069889269774) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 918820095555379338) (lf 3539327) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 59926403964941) (lf 9372062974519473537064) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 141300800765988) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740367253582) (lf 909808493555908628) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 3556974613) (lf 6641602569237720039448) (lf 3556974613) (lf 3556974613)) (node (lf 3691421747) (lf 7896107282434980642868) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1157540566511796298) (lf 5839167571) (lf 5839167571)) (node (lf 8523833403) (lf 945849385739436068) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969822190145161576584) (lf 8043600157037493141532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261226) (lf 9298239989218691383372) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384969) (lf 9224317867551502254088) (lf 14564384969) (lf 14564384969)) (node (lf 3424537) (lf 945847188192903206) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 9372026940224896368670) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 141297177133076) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038159) (lf 765690005334343694) (lf 14967038159) (lf 14967038159))) (node (node (lf 96216999387271) (lf 8855211853688846254096) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 9371756731943835041836) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330891) (lf 141298385092646) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722695761) (lf 747680006079299606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810733705035423890) (lf 7600896311467144855576) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638307581975) (lf 9372062982216054931510) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762089264516544363790356) (lf 137449758998636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14020102025498287898684) (lf 6979878948) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 120407060603027) (lf 8043744272225569259548) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 9298239996915272777818) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 76969169682444) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408159) (lf 9224263843047671382058) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261177481) (lf 3342697) (lf 110512261177481) (lf 110512261177481)) (node (lf 100067236438150) (lf 9150395800859894513704) (lf 100067236438150) (lf 100067236438150)) (node (lf 99135754527527676485877828) (lf 88520753250326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827025) (lf 891790798524825614) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 7379400274593406222360) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 9371864818334892130348) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717199) (lf 141300532297778) (lf 131405532717199) (lf 131405532717199)) (node (lf 2040021) (lf 84665751076890) (lf 2040021) (lf 2040021))) (node (node (lf 118207768879251) (lf 6715326497336932417564) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 8043735281518988918842) (lf 3825541145) (lf 3825541145)) (node (lf 52232641372183) (lf 765686706262540296) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056889) (lf 1126015363751493668) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069845) (lf 7822176178857304195102) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 725162012505718792) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 765688907030675468) (lf 138003676356763) (lf 138003676356763)) (node (lf 3260715) (lf 1071967769371164722) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 7600959370658021179432) (lf 1400875) (lf 1400875)) (node (lf 181425459003467) (lf 1157540563290570778) (lf 181425459003467) (lf 181425459003467)) (node (lf 66527500509225) (lf 891794094777729044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316510998665) (lf 9297870665461944008728) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288702993) (lf 8855274920576303972398) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 10805379140) (lf 7583965261) (lf 7583965261)) (node (lf 17047404726) (lf 945840589646626842) (lf 17047404726) (lf 17047404726))) (node (node (lf 1253401) (lf 7379454319987958022172) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 9150512912042392404040) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976533143) (lf 74771354501128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 1071947978161668134) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 7379508364282998194206) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 88520081571852) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 1125976880844406796) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1126015363751493700) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 565285) (lf 3195211) (lf 565285) (lf 565285)) (node (lf 8191210140627843104918) (lf 9298059819944828796958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 141296774479886) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 78072305188878) (lf 8523604059) (lf 8523604059))) (node (node (lf 1171471) (lf 9371648630159615164432) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 8855220876281263800364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 17247830052) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735759) (lf 1071938082557165588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704491029) (lf 6715398552731947221016) (lf 5704491029) (lf 5704491029)) (node (lf 93089501971846011145191444) (lf 9372080995515052818484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120410953392339) (lf 1126010968322555978) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 1125993373518610468) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859676187) (lf 7822257242551085383708) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998013082) (lf 9372081008709192351820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885013) (lf 7305550241306580729868) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 93463052173354) (lf 3195163) (lf 3195163)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 8855211866882985787432) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 88520752660502) (lf 117661570236615) (lf 117661570236615)) (node (lf 14966972575) (lf 78069889384462) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198713999) (lf 7379517363785671557136) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049777679) (lf 7600896322462261133356) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 93469293445162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 82467935895574) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087519273109) (lf 9298059816646293913624) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015642742935) (lf 7896107285733515526202) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 630578717038575624) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089087) (lf 909835981346619428) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 9371927859933582409756) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058221) (lf 9372081016405773746266) (lf 12685058221) (lf 12685058221)) (node (lf 104575551798932480008470554) (lf 945832893064970252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3522847) (lf 9224443987032766529578) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294115631238) (lf 3211631) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 22542605918217) (lf 7896026211044618059816) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 1125988427595989014) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 8781596013080202592270) (lf 1810641) (lf 1810641))) (node (node (lf 26939175837705) (lf 6346391613663047041048) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 9371873825534146887724) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 17247862834) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2072757) (lf 945840589646364698) (lf 2072757) (lf 2072757))) (node (node (lf 118207768879239) (lf 7600770212876601507868) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639145) (lf 9298140900131284402234) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 909801896485879816) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105593) (lf 1126030756914511908) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 6641602572536254922782) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 88519813251080) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 891789696731332620) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391789) (lf 108858631045188) (lf 3391789) (lf 3391789)))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 163831125213227) (lf 9371846801737359360040) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410282221707) (lf 1125988427864424474) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361843598065704) (lf 81371108507668) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674638256168252833928) (lf 6641584554839210524696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583703057) (lf 9150485876150976970798) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 141303216980036) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070709319761976) (lf 91264028819492) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 84628054252200188107194376) (lf 9150341751067296202780) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 8855419050058031251528) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 74773770420232) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 91266444984358) (lf 3375377) (lf 3375377))) (node (node (lf 52228882915343) (lf 9371765731446508404766) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056817) (lf 88520081833996) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 9224263826554996965388) (lf 6241755165) (lf 6241755165)) (node (lf 3473729) (lf 909835983359918150) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1204363) (lf 3227973) (lf 945864780647383110) (lf 1204363)) (node (lf 52231030431759) (lf 7896044219945569435678) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564833) (lf 141296640294924) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 666610814739972110) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 102266125508746) (lf 9150512894450206359592) (lf 102266125508746) (lf 102266125508746)) (node (lf 1679437) (lf 10804936740) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 7453232284685629177876) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14161207443) (lf 7822176175558769311768) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 9298086850338686091310) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1157540566243360838) (lf 16174948557) (lf 16174948557)) (node (lf 8523849851) (lf 91266713174052) (lf 8523849851) (lf 8523849851))) (node (node (lf 119307280507017) (lf 9371720694350722990108) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001394393259) (lf 8855365009061525962828) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 1071931485487398920) (lf 5973385289) (lf 5973385289)) (node (lf 3522833) (lf 7748524314949199642662) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 270365) (lf 8043735266125826129950) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 88520618442772) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 747675608032788494) (lf 8523604047) (lf 8523604047))) (node (node (lf 1216014782356914191) (lf 6715371526736136437776) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 96768634470540) (lf 7527082324569524437036) (lf 96768634470540) (lf 96768634470540)) (node (lf 120960038027404) (lf 141298384650278) (lf 120960038027404) (lf 120960038027404)) (node (lf 139654084812974) (lf 82466727821334) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 99516339626131) (lf 9371729699350954491928) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8043681236124437119030) (lf 1499191) (lf 1499191)) (node (lf 117661972979858) (lf 1157555960211685458) (lf 117661972979858) (lf 117661972979858)) (node (lf 138555311210682) (lf 6979731492) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1270064576834273307) (lf 9297996768450533867548) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9372081009808703979598) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 675616912335618060) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 909820588183814186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 161631833538599) (lf 9150368779262130241576) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964805) (lf 141297310908438) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 909805195021025294) (lf 761945) (lf 761945))) (node (node (lf 113811198828687) (lf 9372026932528314974224) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221931) (lf 8043681230626878980140) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967751) (lf 141298653528106) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663295664) (lf 1071939182068793366) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47832447049751) (lf 9372026936926361485336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 8043699252721969889338) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 666607514057605128) (lf 14832803989) (lf 14832803989)) (node (lf 17114816751) (lf 1126008766681628708) (lf 17114816751) (lf 17114816751))) (node (node (lf 8043492070650799079562) (lf 6420223629252828135454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091037) (lf 88520216551438) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 6272640659568023879692) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227943) (lf 7248314418) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 7822257249148155150376) (lf 101716168335497) (lf 101716168335497)) (node (lf 118760746303624) (lf 141297579343898) (lf 118760746303624) (lf 118760746303624)) (node (lf 1777825) (lf 7305586274501646270484) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 7379409281792660979736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8781505959783715651726) (lf 9150666019036560490540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 141300532297796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800311) (lf 747682205102555162) (lf 17114800311) (lf 17114800311))) (node (node (lf 118209782210711) (lf 9150296715071022415900) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 9298276008120105762874) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1125974681820889096) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 7748398214159633039398) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 8043555122140730982430) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 909815644542287880) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1125976880844259340) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195187) (lf 111057654333508) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 303113) (lf 3260743) (lf 9224444002425929318470) (lf 303113)) (node (lf 87421577519247) (lf 9297996769550045495326) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548449) (lf 141296774037518) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 747675606019506190) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 9371927866530652176424) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 8657600548) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 945837291111596052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1946361877) (lf 9150341748868272947224) (lf 1946361877) (lf 1946361877)) (node (lf 16174686377) (lf 9371765743541136310324) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1157555959406379078) (lf 16174948497) (lf 16174948497)) (node (lf 8389615675) (lf 93463052107812) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 6862999529118679597084) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610971) (lf 9298140910026889052236) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 945830695518486536) (lf 5973286937) (lf 5973286937)) (node (lf 3326231) (lf 909818391442309158) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (node (lf 1319069) (lf 9298140884738121613342) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 88520618704916) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 747675610448707598) (lf 14967070927) (lf 14967070927))) (node (node (lf 96216999387275) (lf 7527046280379342618640) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 8043591158634331406380) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 945847192018108454) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 945838390623109142) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 7600878297068635340824) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307680295) (lf 9371900852629469298742) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 137449758998632) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025499227553884) (lf 108856349327396) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 102815008792731) (lf 9371873816738053865500) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 9372026971011221946454) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 693631312992616460) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 1125993373518823466) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 100067236446375) (lf 7822230227550390878248) (lf 100067236446375) (lf 100067236446375)) (node (lf 57730333745223) (lf 1157540563022135318) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194915959185433296928) (lf 1071934784022282254) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7600842271574581174410) (lf 6198808653873847435288) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105904807) (lf 8855355984270085161004) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 1157562554597195818) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072825) (lf 891795196839772182) (lf 2072825) (lf 2072825))) (node (node (lf 1252047979033116695) (lf 6346391615862070296604) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639543) (lf 8855364999165921312826) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 693629111821877256) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105473) (lf 115455700910116) (lf 2105473) (lf 2105473))) (node (node (lf 8043618172539877081226) (lf 7379454321087469649950) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 1157503178686709768) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 747674511205515276) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162411) (lf 945864778902454322) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 101166412513416) (lf 9150422822457658785832) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033081294923) (lf 1157533966220705818) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 765693303332306964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 97316511015053) (lf 8043492068447412797464) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719377) (lf 9372080991117006307372) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 115459526115396) (lf 7583965263) (lf 7583965263)) (node (lf 17047683254) (lf 84666959151130) (lf 17047683254) (lf 17047683254))) (node (node (lf 7896026202252887867526) (lf 6420223628153316507676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 9298077857433082495048) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 747672311913824264) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 945847186716246054) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939724) (lf 8043564129339985739806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 141296371859464) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 76972793823244) (lf 6241869901) (lf 6241869901)) (node (lf 3424565) (lf 115455700910148) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 565261) (lf 3457353) (lf 565261) (lf 565261)) (node (lf 122606218043535) (lf 7822320294045380313118) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105529) (lf 1157533965415399438) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 891790796242845710) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401546) (lf 5829873768000938803216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403915789) (lf 9372080988917983051816) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 115459526115364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386740367253550) (lf 945837291111743508) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 5704458261) (lf 7379472332187444281368) (lf 5704458261) (lf 5704458261)) (node (lf 1378133375436881971) (lf 8043681235024925491252) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6107603027) (lf 141300801011786) (lf 6107603027) (lf 6107603027)) (node (lf 69827243499579) (lf 93465468026916) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7969822190145161560200) (lf 9371765730346996776988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004373065261210) (lf 9372026965513663807564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 639588115316588556) (lf 16711885015) (lf 16711885015)) (node (lf 3473689) (lf 945847188461338662) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1677860873) (lf 3539287) (lf 1677860873) (lf 1677860873)) (node (lf 3020234789) (lf 9372080983420424912926) (lf 3020234789) (lf 3020234789)) (node (lf 118211393167559) (lf 88520619032596) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 765690006542303246) (lf 17114587351) (lf 17114587351))) (node (node (lf 113809185431687) (lf 9150359758868735950864) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810471) (lf 9371765739143089799212) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556239) (lf 141298385125414) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991998988336) (lf 7305658333195195957270) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 954848893111279762) (lf 8043618169236979400728) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437260579666835947542) (lf 9372080996614564446262) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12544200349672429731860) (lf 141304022384748) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980599005) (lf 7248314404) (lf 16980599005) (lf 16980599005))) (node (node (lf 102814874558603) (lf 8855419025868775440412) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107373) (lf 9372026973210245202010) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 76970377641996) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440927) (lf 7748542331546732412970) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 9371756729744811786280) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 141297311383574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105567) (lf 9224263827654508593166) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854093) (lf 7600761203478323494936) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458746027) (lf 8043708252224643252268) (lf 131404458746027) (lf 131404458746027)) (node (lf 131406606491847) (lf 141300800766002) (lf 131406606491847) (lf 131406606491847)) (node (lf 2039989) (lf 84666959036442) (lf 2039989) (lf 2039989))) (node (node (lf 87421443301511) (lf 6862900449926877265948) (lf 87421443301511) (lf 87421443301511)) (node (lf 8120639529) (lf 8043744288718243676218) (lf 8120639529) (lf 8120639529)) (node (lf 103366625961301253300994070) (lf 74770146426888) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056881) (lf 137447141605412) (lf 1056881) (lf 1056881))) (node (node (lf 51129237069837) (lf 8043537107742221467678) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 88519813136392) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 7305676342096147333132) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309867) (lf 1126030756914511922) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 7822320299542938452008) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459019851) (lf 141297579786266) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361844068098120) (lf 909808493555646484) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 114908697043081) (lf 9371657641756916432920) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703085) (lf 9371783754641110941742) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 17247830084) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 1125984577425801242) (lf 2039929) (lf 2039929))) (node (node (lf 84628054144109948558278664) (lf 7600815248872875294748) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 34638576050203) (lf 9298086864632337252424) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038103) (lf 891787497708077064) (lf 14967038103) (lf 14967038103)) (node (lf 3244303) (lf 891803990382641190) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 8043591150937750011934) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 141296639705100) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 7748524300655548481548) (lf 8389369941) (lf 8389369941)) (node (lf 3375425) (lf 137447141605444) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140627843104910) (lf 9371864810638310735902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 141296774512654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 78072573624334) (lf 6376087583) (lf 6376087583))) (node (node (lf 25840603766799) (lf 6346391609265000529936) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292621) (lf 9371729710346070769708) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960239378634) (lf 17247862820) (lf 120960239378634) (lf 120960239378634)) (node (lf 140203907735727) (lf 1125981278890917908) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 6862972505321892069400) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608667668) (lf 8043618185729653817398) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 118211795902611) (lf 1157562556744679498) (lf 118211795902611) (lf 118211795902611)) (node (lf 139654890217690) (lf 4563812388) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 50031738724379) (lf 7896044218846057807900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 8855419053356566134862) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 8781289767206029213708) (lf 14564368537) (lf 14564368537)) (node (lf 3244315) (lf 891806189405749290) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133852274697) (lf 3539291) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724216359) (lf 6641611585233067819048) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064070) (lf 747686058896179222) (lf 113263121064070) (lf 113263121064070)) (node (lf 17114587295) (lf 891790796242960398) (lf 17114587295) (lf 17114587295))) (node (node (lf 113810124955787) (lf 9371765723749927010320) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 8043618180232095678508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 141298653233194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541456) (lf 891795194289618966) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237015) (lf 9371846792941266337816) (lf 1237015) (lf 1237015)) (node (lf 12819292327) (lf 8043681238323460374586) (lf 12819292327) (lf 12819292327)) (node (lf 14832804051) (lf 630578719186059272) (lf 14832804051) (lf 14832804051)) (node (lf 14093889002893577404478) (lf 945864778902454308) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 102815008776331) (lf 9372026939125384740892) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058205) (lf 9298276037806919712880) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 76972793561100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195173) (lf 108856349327410) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652502150) (lf 3244399) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 57727112241189) (lf 8043600163634562908200) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 1157562553255018518) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 1125977980356329486) (lf 2105565) (lf 2105565))) (node (node (lf 44531361882121) (lf 6420178589958019465240) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 8855392013067104190508) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 141303216980018) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980287669) (lf 84669374955546) (lf 16980287669) (lf 16980287669))) (node (node (lf 118209782161559) (lf 7822131141761518780444) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9371927876426256826426) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 945830694041714696) (lf 14564384979) (lf 14564384979)) (node (lf 2105585) (lf 765703199473877030) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 6862963501421172195358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 88519813398536) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 909804095509250060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440941) (lf 108858899480644) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 163831125229611) (lf 8855355982071061905448) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410416439435) (lf 1157562553523453978) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 1071938082556903444) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 6715371531134182948888) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8855355985369596788782) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 137449758998596) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070709319761976) (lf 891803990382395428) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 84122774184073) (lf 9371702679952213475356) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949019) (lf 9298239987019668127816) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 891787497708224520) (lf 5973401685) (lf 5973401685)) (node (lf 3408145) (lf 91266713419814) (lf 3408145) (lf 3408145))) (node (node (lf 52231030431771) (lf 7379535385880762466334) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 76974471544844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 945832894541742092) (lf 8389369885) (lf 8389369885)) (node (lf 3506497) (lf 909835983628353606) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 9799024774) (lf 3162439) (lf 8781596043866528170054) (lf 9799024774)) (node (lf 86441664369572614550798358) (lf 8043618172535514284062) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 1125988426924900364) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 675618013994729486) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 102266259726474) (lf 9298086847040151207976) (lf 102266259726474) (lf 102266259726474)) (node (lf 59928820162635) (lf 8657453092) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639371844329504812) (lf 765693305077186580) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14161240211) (lf 7895963151853741735960) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 9150666020136072118318) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 108862456528966) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979483) (lf 1071947978161569828) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094446217) (lf 6862972507520915324956) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393243) (lf 9298086866831360507980) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 1125974681821151240) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 8781541983078813581350) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 270361) (lf 8043744273325080887326) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 141297176576020) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 7305658328797149446158) (lf 6375989279) (lf 6375989279))) (node (node (lf 1216014783430656015) (lf 6641602564839673528336) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 846773498580123788) (lf 7600869300864496861228) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120960239378572) (lf 91270270189606) (lf 120960239378572) (lf 120960239378572)) (node (lf 131957436039342) (lf 82467935780886) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525670547) (lf 7379508360984463310872) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 9371846809433940754486) (lf 31339772796967) (lf 31339772796967)) (node (lf 119860996235410) (lf 1157562557281550418) (lf 119860996235410) (lf 119860996235410)) (node (lf 139654822838458) (lf 7248166948) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1270064576834289691) (lf 9371783744745506291740) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074925) (lf 9372026969911710318676) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 675616914483101708) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391773) (lf 945849385739649066) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059377319) (lf 6715425583125804515368) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 88520752922646) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056861) (lf 945833992576860174) (lf 1056861) (lf 1056861))) (node (node (lf 6420178585566483398790) (lf 9372062961325334003728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 8855337969871575646252) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 141298653560874) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007699) (lf 1125982378402545686) (lf 1007699) (lf 1007699))) (node (node (lf 1252030385236410391) (lf 9372062965723380514840) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655861) (lf 8855355991966666555450) (lf 3825655861) (lf 3825655861)) (node (lf 990910679573217428) (lf 666607516205088776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114816735) (lf 945866977925742628) (lf 17114816735) (lf 17114816735))) (node (node (lf 8043618172539944263826) (lf 6641584558137745408030) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564735) (lf 88520619204628) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 747674507313201164) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 130849266237490) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 828759099802173576) (lf 7896044225443127574568) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 972891882211819656) (lf 88521021358106) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105553) (lf 693635708891643924) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072136) (lf 7526983234382605828120) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8781505959783715618958) (lf 9298239971626505338924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 111061479538756) (lf 1712209) (lf 1712209)) (node (lf 16711868599) (lf 7748380193164053757978) (lf 16711868599) (lf 16711868599))) (node (node (lf 6715326495144419672198) (lf 9297870667660967264284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 9372062984415078187066) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 747672308289945608) (lf 14967038163) (lf 14967038163)) (node (lf 3416479) (lf 765703203097755686) (lf 3416479) (lf 3416479))) (node (node (lf 121508719730829) (lf 9371720695450234617886) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819292319) (lf 945844441561317384) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 891789696731480076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277107) (lf 111057922768964) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 565257) (lf 3293511) (lf 8781596046065551425610) (lf 565257)) (node (lf 105014032031895) (lf 9371783745845017919518) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105533) (lf 88520216051726) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 765690004797423630) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403964965) (lf 9298239969427482083368) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625469003) (lf 17247535140) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856700463) (lf 81370840186900) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004497941) (lf 9297915701458217795608) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 8043618184630142189620) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1157562556476244038) (lf 1728595) (lf 1728595)) (node (lf 68727731871803) (lf 891806189405683748) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969714099905612644488) (lf 8043591149838238384156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260044443) (lf 9371927886321861476428) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120901657) (lf 945830695786921992) (lf 8120901657) (lf 8120901657)) (node (lf 3375385) (lf 8781559997477323096102) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 1319065) (lf 9371927861033094037534) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 81372518055956) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587355) (lf 747675610717143054) (lf 17114587355) (lf 17114587355))) (node (node (lf 113809185431691) (lf 7895981161854204739600) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189349391) (lf 8855247897879028072492) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 1157540564095877158) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 1071939182068531222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 9371765728147973521432) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680279) (lf 9371909859828724056118) (lf 34638307680279) (lf 34638307680279)) (node (lf 51132995625029) (lf 141304022384744) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227553852) (lf 111055641018404) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 9372081014206750490710) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 747674506507878412) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522845) (lf 7453376411968333201450) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92919001391241) (lf 3178857) (lf 92919001391241) (lf 92919001391241)) (node (lf 95668787273862) (lf 7896017203845363302440) (lf 95668787273862) (lf 95668787273862)) (node (lf 57729259986953) (lf 88520753217558) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 1125977980356034574) (lf 1827037) (lf 1827037))) (node (node (lf 7600842271574581174406) (lf 6420169582758764707864) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 9150503889449974857772) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491851) (lf 10805084210) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980582613) (lf 9224263832052555104278) (lf 16980582613) (lf 16980582613))) (node (node (lf 87421443301523) (lf 6420178592157042720796) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 9150512904345811009594) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 693629113969360904) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056895) (lf 115455969345572) (lf 1056895) (lf 1056895))) (node (node (lf 1286173) (lf 7527028273677414498334) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 725160912994074632) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 8781397853597086302220) (lf 138003676356811) (lf 138003676356811)) (node (lf 3195179) (lf 1071965570347876402) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 828759099802173576) (lf 9297996775047603634216) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1486237360290627659) (lf 1157536165243994138) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642281) (lf 81367216193556) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059469) (lf 8855148807692109463576) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583703087) (lf 7600896323561772761134) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 115457378631748) (lf 5436465169) (lf 5436465169)) (node (lf 139654621479094) (lf 891797393312874522) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 7896026205551489900678) (lf 6641584557038233780252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33539064422427) (lf 9371864833728054919240) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430134423) (lf 765686706799460360) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 91266444836902) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 8855220868584682405918) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 1071945231127920648) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 76973062258700) (lf 8389369947) (lf 8389369947)) (node (lf 3359031) (lf 115455969345604) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 303125) (lf 3490121) (lf 303125) (lf 303125)) (node (lf 7010483411371519295630) (lf 8043681222930297585694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1450145) (lf 1157536164438687758) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 909805195020763150) (lf 6376087639) (lf 6376087639))) (node (node (lf 918828892453707914) (lf 6862891436130552741904) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90671650296583557193433100) (lf 6641611587432091074604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114897932) (lf 141301337702436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718479918) (lf 81370840334356) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9371864822732938641460) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 141300801044554) (lf 6107619411) (lf 6107619411)) (node (lf 8255135803) (lf 93465736462372) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 7379535384781250838556) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 9298276018015710412876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384921) (lf 6124958620587021942796) (lf 14564384921) (lf 14564384921)) (node (lf 3490073) (lf 8781596026274342125606) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751602697) (lf 3359067) (lf 2751602697) (lf 2751602697)) (node (lf 3557138469) (lf 6641602578033813061672) (lf 3557138469) (lf 3557138469)) (node (lf 113812943986823) (lf 141297177165844) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 7453250295785603809294) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938927759) (lf 9371720687753653223440) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770743823) (lf 7379535393577343860780) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197523471) (lf 93469293297706) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 7453232285785140805654) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087250813074) (lf 7600959361861928157208) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639143) (lf 7600959380553625829434) (lf 12416639143) (lf 12416639143)) (node (lf 12544200349672429617172) (lf 1126030759531855982) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980353213) (lf 130849266237476) (lf 16980353213) (lf 16980353213))) (node (node (lf 120409073885339) (lf 9150566931048665137180) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 9298276025712291807322) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 891789696731217932) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473695) (lf 8781596028473365381162) (lf 3473695) (lf 3473695)))) (node (node (node (lf 756688309946753158) (lf 3195245) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26940786663461) (lf 7379517376979811090472) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 1071945232067444758) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 945833994053369870) (lf 1826977) (lf 1826977))) (node (node (lf 26939175854089) (lf 8043483061248158040088) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971407) (lf 8855364991469339918380) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439662223) (lf 141301337702450) (lf 122609439662223) (lf 122609439662223)) (node (lf 16711852213) (lf 891797393312612378) (lf 16711852213) (lf 16711852213))) (node (node (lf 118208171548823) (lf 7379409283991684235292) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 74771354386440) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105599) (lf 130849266565156) (lf 2105599) (lf 2105599))) (node (node (lf 85835946946058649289785356) (lf 9150341752166807830558) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228243487) (lf 747686057956655112) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 7748398199865981878284) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 909835981346619460) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1946296333) (lf 3473785) (lf 1946296333) (lf 1946296333)) (node (lf 1342104577880981547) (lf 8855337967672552390696) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 141297579819034) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 945837291111481364) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252850316) (lf 6346436649659320827928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288670225) (lf 7600959373956556062766) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 10805411908) (lf 5436416017) (lf 5436416017)) (node (lf 1693423836756508760) (lf 765703198936973348) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 84628054252200188107210772) (lf 7895963154052764991516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 9150539933640156676168) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430036119) (lf 909801896485994504) (lf 14430036119) (lf 14430036119)) (node (lf 3293455) (lf 909818389160558630) (lf 3293455) (lf 3293455))) (node (node (lf 52228882915351) (lf 6863008537417445982238) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 1157518572118163468) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 891789699013197836) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 137447141638212) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (node (lf 8191210140627843072142) (lf 7822347315643144585246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 1157555955648282638) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 1071934784022020110) (lf 6376054863) (lf 6376054863))) (node (node (lf 43432789811215) (lf 6862900443329807499280) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059277) (lf 6715425585324827770924) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769868) (lf 141303216980004) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507191861423) (lf 891794097059708948) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86321931657363) (lf 7379481339386699038744) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622741) (lf 9371783759039157452854) (lf 12416622741) (lf 12416622741)) (node (lf 120410819158163) (lf 115459526295634) (lf 120410819158163) (lf 120410819158163)) (node (lf 139654890217658) (lf 108856349179940) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 9150666037728258162766) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 666609713080860684) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 945849385739501610) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 1324087980348211239) (lf 6715398561528040243240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661167575174) (lf 1157516373765963798) (lf 117661167575174) (lf 117661167575174)) (node (lf 778329) (lf 909805195020877838) (lf 778329) (lf 778329))) (node (node (lf 96217938911367) (lf 8043618164838932889616) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 8855274919476792344620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 1157533967294447658) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541424) (lf 909809593067536406) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 30238650343447) (lf 9371864807339775852568) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292311) (lf 8855337977568157040698) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785941) (lf 7748263089678137262088) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093889002893577273406) (lf 108858631045156) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 120407194820747) (lf 9372062967922403770396) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091061) (lf 9372063014101892137072) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 76973061996556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309861) (lf 111055641018418) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 57727112241161) (lf 9371765736944066543656) (lf 57727112241161) (lf 57727112241161)) (node (lf 118761216090310) (lf 88521021095962) (lf 118761216090310) (lf 118761216090310)) (node (lf 1810593) (lf 1125977980356362254) (lf 1810593) (lf 1810593))) (node (node (lf 44533509398537) (lf 6641539518842936737816) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 9371900847131911159852) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 137449758998578) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1745077) (lf 84669643391002) (lf 1745077) (lf 1745077))) (node (node (lf 100615985488019) (lf 7895918118056491204636) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 9150666026733141884986) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 74773770305544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 765703200681836582) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 7379472335485979164702) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 141296371531784) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 945832893065084940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457325) (lf 1071965570347876420) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816082665643) (lf 9298077839840896450600) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263389532298) (lf 91270269943844) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727060930605) (lf 1125981278890655764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 6862945483724127797272) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 9298077843139431333934) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 141304022384708) (lf 16174948559) (lf 16174948559)) (node (lf 2040025) (lf 909818389160312868) (lf 2040025) (lf 2040025))) (node (node (lf 101715094462613) (lf 6641602571436743295004) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924883483) (lf 9372026963314640552008) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 909801896486141960) (lf 5973401673) (lf 5973401673)) (node (lf 3440913) (lf 1071947978161815590) (lf 3440913) (lf 3440913))) (node (node (lf 34636696838159) (lf 7527109338470707314718) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 141296639967244) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 9224317869750525509644) (lf 14832853205) (lf 14832853205)) (node (lf 3522881) (lf 8781560015069509140550) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p32435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc741fe90d98fd6220c3fb50d78ea614dc41690d58ece21c437c42b7860a0bfc4ef90ad074e0c743f587ed0ece1da43fb87dd07fa0adc14b479d90de1e72867d0b711b1323e6478c8b083942c61be8f9a93fb003c00489d1801a36d2323c00d0012003c3238db4928304cc6d04933860a0eec491cbf517e61072323c1cf03e6065c09e8039006a00dc06b822901a6026c0058009001a00cc4a080050122248c1a284010812430449988d906c20d6c46f88e10752272c85e839104fe191c46e49cb875227f2499c40908020d141b1836706ba42c44e589c9138e0e4413f83a9138a191e1e886470639248e06981cf000a024c04882290136248c4998403080a274486750b7880609c24e8c18d2146274409085a1075227ca499c197216e0a7414f8932a18f3284651841ca17f08bc8518663083942de0e78197217e0e8c4e888d911ca431c18290b721a70eec15150b78a0604ec2cc846893a308bc0c690a30242048c2d085a313e6285450c83510bee077c18e87a910ea1fb24a0c1cf03e6065c09e8039006a00dc06b80d30136002c0078009001a00cc4a080650122024c85b84012182274446c8361026639c24e8c22906ce42c44e589cd04fe001c2d08503138a02844e890d1886e118285bc1cf01a60194048829d124642dc867c27111b142de0e7806501220a7485185a104e22732499c271216d248e0cb809b0456085c0cb8933033a248a863c197217e39bc1bc8e6c9283073c0f98197027a00d401b80d70452026c0058009001a2504200840921820e4485e90b111b20d841ad813311be23841888e6ea1630e8c1a2836306ce0d744e389c913fb0c441e4864706352506005800f001a39c40e781f3032e04f401c8035006e034c04d800f001a00cc86380990122000403389fd128204d42a08f1d1e1a3cbc79883790b6624cc471876307be02848564941880a100c1ff81cf032e04f485186510b3a168410c8139139a2504133819d216127f60e78197218227f409a88e50c0e140c24e49fd832e43040e790a30b3a168409c8941033a42e41d989fca18f065c04d90c7219b0ffc865c4030545431e86090c711b243261828270a18f08bc85186630b3a168409c89cd218b0eec182841ca17f430485c83b5217d430e117818c928304bc85185970a4a194432c85a10bbe285a491c405013608641f586510c6218ec851892301422502860c22b042d42c6201813d2146165c2d089fd07320f748584933880a026c10c83e107d6194431d90a3123b24cc050891ca1730e4485c8217217f238c85289fca17b272c1b388e2a1771eb41fe876d0ff942e6115822f11c542de85b8217083a236433190a2a16f08ac11788d8a16b32e465b841ca167069c3e9827aa1631bcc12983ed0e8a0b92857c3dd072142b64f490a511b9427625a909c8fa71e7c42f87d2a1570db43b150a98b3a428a853c471209209ea847d08f0f0d429611785a10325428e1178192a14312c47ec509f84560f8410b509d815211c43b9c77310fe206a84dc0a90a9e202a84cc7c31035425e1d89088a12b02a43bac7c50a9f21bc3ba454b8a9e152c32650938a82149a848c42f1012423e3af881b08e142363a286f28ec31dd43b087c504811d0e3a786250e85422e3a78742a1131d442fe83fd03be1fdc843c8830f4d42163aa86b707fa21a443587fa8ec7069c3cf8763103e11d2841c5510a9a16e43268837111a2102418c88d106142064468828a0ff1f3442ac87d10a941f68248472a09b0acc82687cf04f1191e3f587ed0ece1da43fb87a907fa191c0ef507b8f8e1e2642f878896031d743ac8757174a1a345d04a6d8eba1d643ab8b0b161219f45804a6b8eba1d6c5368a610cda29aa83cd065085d203e41f880ea0ef0acc13e47d7803a03223b2c7650fad41d623a906fa09209f282bd06f20ae1d643ab871d04761d743ad865d0caa414c35186a50dd61bb42ef84a9055a152419284cb048a41b4669507388ea40ec217506fa0ae1d5c3ae86a5055a1b2c83750718eca1f2a837d0570eb21d5c38e823b0eba1d6c32e865520a61a8c37586ed0bbe12a42a4832509960914682906d8f9610cc835c765102141a60f981a701521e6c833c87f0ee54196407883f0f91417e0f88170903b21bc40e5057a0ae08ec3ae875b0eae199c3318419082a101c66e8cd119b209a466d8c890d5e097437586ed068615dc669845f20bd418e00f80069057217c4155061856a09e282dc0fd000d415e82b905b04761d743ad87570cce198c20c84150dd615dc3658d251a0a09a46908d2319e2117c64b86af04ba417e2238a76a0bb0aec122505b84761d6c3ab8415080e41661a186eca0af08ec8295055888e10ba829c75b0eae105420386eb0dda15bc1a150518f861f923f3c85f0fcd413e075801d00c2032a826c7c30481410e0309042a097411c23a50498faa411e41f8820a08b122c23950438052001a820c4af207f11d481ec433207740a440d480390fa200a81cc75b0eae15ac3755037864a091281ac025000d40ce0309031803a001a817c061000d40b6122902ba04209f2814c87f10111f4643787d0a04f09143b087c4a04b15b42945023856a406412290218f9e1f0e43f87c2a03f12bc219501d98b20ad4620501b8eba1d5c16886a4a0330ad413e5017883210541238268a02b199c331843508bd) (ReplayFast.packedGroup 6 0x1bcc46689111212241c3a785f10c16076448287a70ece210c32685810dae243246ec74f0f0e24f2379c033006a00e409e81af013608ac10f863d0c7618dc32986510de61e1c3ec8a1091b7018c048484985fe28443c3c4670f0e1bcc0178342837b00d40d78033001a0024007800b01b2035c01b8039010a06f442448858e9e1d4c4a34849827a026c115821f0c7a18dc375482d800a02446cf47eb8ede21320dec13d013608ac10f863d0c6e18c430a8229037a23ec46689111212241c1d481d70e9e17c43d287a70c161dc43b38905106e210c2a585bd074f1c1c367890e837b026c115821f0c7a18ec31b86310caa194c32890c10452034c0de83a700061e1c508893d0fb21f863a786108fb3091c1a147878882119a308c92b124e0a6c49843a783960c760318940837b08ac0dc81bd056e0c141da841c856f02444a041af8456021409e8039006e035c06c82290136002c0078009001a00cc0d78345080210441b1836706ba0dac860821f0c2a194432986310c6e18ec31e818f01fe184415b81ad025a0c741d3829b14ba296c3058a58874f299c534860b14c90c765288a4d0c16293a15bc0370c22021401c80d70452026c0058009001a0adc3af81cb074e29244b983a9063a075a3afc00100de094416f46118e9e1d4c54943a7810a00dc06b80d90452026c0058009001a00cc15b83a7063a075c4bb896f12f616043f0431d801600343d387a90ece1da43fb87ed07fa0c7452a83d5148d0e9e308896f000e0e9c4b5827f12320b7a323c76910e518461d48a5114a6293c2f885810be707641ecc64d0f4e220c42142b784520adc2f983a903ae1e9c3d487670ed21fdc3f683fd06360cbc52f83d9147d17ce4ba80a112d90ade51e80a1149506be115813d031a428c328859d0b42168c2cb8219043e0f1c1f083e707de17cc0d7812b0c22191c15b874f0ea62e0215bc75f0bd60adc589892d16451d7e58a892d1649191e5bb8b1116421d4c496461196821d4c59c8b3b167a182e2f582b68be70f1c85b8a6114f2295c4b983a30ea60d3413ad0bb03ad021609e8039006a00dc06b80d90452026c005800f001a065c0f9864704ea1004204841321821fac46588d906c20d6c1b488df11c223c43a9829b03421e6c3af8787029202140f585e90c0a182c47688eb056f185c3ec40858452035c01b8035007207cc3238275013604f40cb840121821fac46c836911e20034005836111be0d6c4708753053606843cd875f0f0e05242c08345010a1f8214dc3c91259021601b8035007207cc3238275013604f40cb840121821fac46c836911e20d8446f88e51196104c20483450016003c01983a707560e7c46d88f3217a068415b86110f36239c0f6875f010a1e1c0a48581053617cc475429b8822100404d8599024e001c413829b11b9209e13f824905bd1fae2098409068a065c09e800b001e0034019836306ce0dac4a589cd138e275c2d0818f025a274c2c387e1074e270c15b89cf0be717cc86b47e18ea60c7486a87ea8fbb142436242b7845a183c04781ec84eb00cc0068009001e002c11480d7006e00d401c819703e6191c15b8a15219e09d23ecc57d0a2219342998843092f220c41643a18eda2124326429b814223a427e90d084eb07cc01a8033001a0024007800b0452036406b80370072065c32382b7142a232c11688d904ea0ef414d81eb0c1e18443f088e711e6236c1d787d8853707cc01a8033001a0024007800b0452036406b80370072065c32382b7142a232c13a83bd045a239446c813d0136049409888eb0fc2236c14d841d061a0bfc47790ad014223a41d0849711ce183c3ee81ec892f17cc34084968fbb13f40438007086e118a1d0c033006a00e409e803711b2232c1de822d083a0bfc006800f0fc2236c0cb83a1075e23cc30881ed21720194141429b8eb21d6c3ae88f311e223bc2fa83af0b0e19fc29b829b105e21d43ee47e1877a0c146474275801a003c0058e7103e600d4019800d0012003c005822901ae00dc01c81970c8e0adc50a88cb04ea078c6da47d98bf21a0c24bc29b092e1f84425882684eb08a406b803503e6191c019800d0012003c00580370072065c15b8a1511be4364465822d11ca236409e80d3083a0c1418682ff11b623bc85683a70eaa028447482750fb207b42f4860f0c22239c479868305361ccc3ef886b11091f6611681e521b509d63aa83a70012003430a862d0c7223b447a83d90d1a43840a387870ebe1e6c0d082750e2a0a5c3a090dd0fb143861a383fd2116437e3fa90dd911a222a86dc4fd11be19ac2bd859f0b3223c409b88eb06a2001408090d7012a17ac47684770bbd4366005800d0e9a1d5c3ac875b11ea23cc47883ab06a20c743f587670fee0ff41e783d50342051c50dc79b143321fc3c34a1580660034004800f001608a406b8037006a00e40cb81f30c8e0adc09e809b0456085c10c83eb0c7627cc47c80a11205284648f80a1126d27ce20189df806609c24a1cf530b663d2a496c39f068e0c441fe90d90635249649280a11285246e48d80a1125924a61378919805e119a46ac919014224a2467c8cf0142235215bc13d013608bc0c690a30af6194432c86630b3a16842d18219139a285450c89570ea604ac4f98351056e435c2f985f51422286c1e2841d03da0f1c04789df074e)) (q (ReplayFast.packedGroup 6 0x23e448182b704ea0e8c1d483ad11fe23ec47b835906ca09fc17286a10dd90ade27e841508221d3c3aa891112161a84361418f882610442008345027a08a404d85a106c60d741b5818f056e0c6c0ff809f063a13f476a80ff0ebe1fc218eca4b150a07244ba431b9296271c4eb89c907521d4c0eb87a70f521d9c3b487f70fda0ff4197831a856f08a415b809d03fe28f44b681c914890ade4a589c713ae27244e283a90ea60f4413a418d8016003c006818d1ce10a5e2088409054509260ff81c987521d4c13a418d81b20d9c1b08085001e00342a58ed481b306b4042813d007200d401b80d90452002c0048033031a072448089cd12e6428c100857b0b3a168c53a8a790bee1d4c2f941c9831a06b4042813d006a00dc06b822901a6026c005800f0012003401990a511b202740ff8201013e23e448181c91b4200340058033027a429446c89031cce13f40318093049223ec14b8405080e0f7c1f281c711fa18b430081450cd6164c483429791b60eec17e800b001a1f7a124c8cd0016002400683a903ae1e943b8888b04920f7c1f288ff0c2223f2124c8db05fa018c0498903063a071c0e1862d0c0211dc08384e10bba1a7c3508703121624443aa873e839336d409e90a51daa03fc031882d026906f6303849c831b06b4042813d007200d406b822901a6026c0058009001a06340de829711ca02740ff8201013e247c49b82491b3e002c00688db039222141d341c991a6002c004800d03921bcc3ec892712621844495424991a603fc2a582b704920fb41ef83e511b90926124893312290ade17f806311b6001c0e183df104d0a5e14b87e1056e22161ff8322868f18b433542b7831a06f40d687e1006600240078035007204f415b806313a10ade07f813503860f7c41682b7068d07261828884838f072400281c6910b0eec3ef47e1852e06f40078009001a1f823eec75d0fb91f8606987e11b6921265fd8bff083920b627e85990fe310dc23347e191b60c141dd8c8e8de70c1418e46c58eba1b1214bc0d3052e06f40c6854b001a0024005882d060a277a18ec00b001a1f8215bc0a1013e42b214bc18d037a06b4042803501ae002c0078009001a00cc15b829707be0c740e142978a961bcc2a580d3013607140e183e3052e13f421b862d1092137214bc2970e9e249215bc18d037a06b4005800f0012003415b47e1876a1f7a15bc54b0de6152c06981c3056e0ed418287df984e309420e460b88ee13722a5c0ff02650e9e1f683df07ca1f821a3c8e9013a2482194c7f707f90a6e3578696852f100c1e38229119e23541d481d70f4e1d9c3fb83fd068e246c19e826e84930bfc1d681d70f4a1eac3b8876b11161f7c14b827305ca1a24350908b127906f6042800f001a3b520d7c2b3048106360d68085027a00e404d800f00120034019822f031a428c32886610b42168c2cb829b035e3b5407f81bd0652070c1ee86ee837b09241f286ee835f00cc09e90a30b3a198c117818d035a021401c80d3001200340d780ff0272431446d89fc835f428c2d080d3013606bc0de429b827a428c2cb85a10cc21944117818d01a6026c14d83a707c63b5407f832903850e9e85185970b42167433186610ca208bc0c681af01fe04e48628329038a070c1d3871b0d421d2a194c00100e20ca21d3c22f031a428c2ce80ff027207140e1871b07660a0c1c941afa146165c2d0859d0cc61984328822f031a06bc09c90c51b5202440008067065310fc26e429b827a428c2d081bd837a092612480a1013e27a2124ca13013a2bda0dec2ff04e106be00290c9012236a20d6c085027a00d401b80d701b208a404d800b001e0024006822b035e06f41a284012182087c30a86310c6e18ec31e8329035a06a40d582491222242447f874f079e1c5414d835911f60e7c39f8381a1be0ff214dc9110e9e23f414d88fb06ca1bba124c653082a1044200809b06c20d6c1b488850702001c12482e70d8a1a8a1c0c22911aa246c14d891c865304f404d822b0802087c31e86370c6218541148329119a244448489070e9e17c430581d9120a1e943d387710ece20dc421864d0a9616042de83a712190ca609e809b0456100410f863d0c6e0d6c1b486ee837b06bc115813d007200d401b809b006606f41f383eb0652237c48088f90142240c31d8219035206ac21b8007049a00c2194c1bd07de0fac1f383e1080e0f1c0d7822b010a00e401a803701ae08a4005800911be2404466891111fe23f447c874f074602840eb89030f4a1e9c31d84fd0ee21d9c3f887f707fa0d34194890d0702167c38a87090cd62424301890e91bf27cc0de48dd91a624f4498892b0e9e0e8c0eb87a50f4e1dc43b387f10fee0ff41a6832912720e0438486d112751f863f0893c909311dc0498d9e886f10dc00347878d4a138a379c0631b4118461a389ca837b06bc115813d007200d401b80d701b208a404d800b001e003401990c1043e194432986550c6218dc31d863d037a06a40d581ad0c220ef420e86f31222242448389030e9e182c050890511f204c4181890b0d161a8c74d46f3877a107409e88488c2308a430888fb1222240c47f80070e9e028414d88f911fa092c1a1461191ba08a43c38a110fb218420dec13d013608ac10f863d0c6e18c430a81af010a00d401b80d90452002c0078009037a) (ReplayFast.packedGroup 6 0x42c07f80fd18ea314410d8a1d03ea425c4d5808b023e230c02b893f0e5f00ec5f546b58eb61d5c5cc875d172a0c64540866f19b2326c20a840f18660c8c3974319875e10643ab875b17321d745ca841504e21ad45b7866d19b21e1c3ad875717321d745ca83af08321054138826900421ad45b7866d179213d42c5840f05561f6c00380750eb22e6c3a686550836101c18c83230242042c094812501fa01645c489ab18a2086c07585f707620adc50e820118350c662078419075e0aac03a841504e21d6c3ab8b990eba2e5413480210d6a2dbc3368bc91936162c3ed80070eb22e6c3a68b170dc20eac1a883190dfa30cc43881270ece26ac3d387f08f0f1d6c3ab8b990eba2e541d78419082a09c413480210d6a2dbc3368c9b081e1f6c00380ff18660c8c66c872f86322c5a35ac40f08320aac3ab807500661d6c5cc875d172a1d340298055118624fc11482fb09f203a42c78357117a1dfa1d7c7570eb62e643ac8b9b0eba2e5432e841b083210542078ad30cfe34a4336866f16de2a0444582710066014c46186b513560ebc3f087cb0f0e07b21d7c75d0eae2e5446184f90eb22e6c569867f17960ebc17a874d00ea0254074806500ce018c3be88150ece220439748d38cce106c20c8099012e018407c48cf90ea1ea2466c3fd0ff222f63b488730df1222e3338663083210540268928910b00bc13748698cce106c20c805301f51e463d388830f2120b63b58868904b009c07c48158e061d5c3ac8b9b0cba19542078407072e178c5a5870f171d1f6e20c840f0556019415146b5839e0a2433f807b01323012259c75d0eb61d643ab8bc3177e2bac33e808d17310d165f18bdf088e2faa14cc86b102906c620c841504d104be1a287570eba2cc43ad8b3303622c9c336858b0eb22cd4333865d1a5219fc33e8ab51652129c03a808d011e22f44ca829906ae0d444978b0d025e20b21a2c757165a197433387570eb22cd43ae8b3103622c9c24a8b29094e01d424e80670eb62ccc3368419082a103c694867f156a023404788bd132a0d141aa835706a2297c4978b0d04e2012400381210645125633e841f19f106c60d880330cce198c23442998eb21d5c59a83b10bfa1d7459884f905f608a43ad8b330e9a106c14c43458eb21d5c59a83b10bfa1d7459884f905f608a43ad8b330e9a106c2c382998dfa21c443987670ed21e9c3bf884503ba0394326819703f6026c0e489fa8363199c33184690eae1d74598875b16660d143378a5f0eb22cd43a688cf00aa0134029892f117a089c2c784f903622ca42fc867d053201d4074877d0f021e0c3b3876b0eda2094423886d092a193435a84b31656405437742998eae1d745988759166a19f432e841b0832103c602807d00fe265455a87cb03da1e1c15341b18eae1d74598875b16660d143378a5f00a622f402a892f009a234c46786670cba06c4253420380e2001a0d8c7570eba2cc427c875b1666163c1138759166a1d3432e841b081e01d4074877d0efe1e043b387690ed61e9c3ed88810f261fec423817b02f2042c1018995011e021c0f58ab5000e06c433f83af0532336c58f837b0e5d080e09e87590eae2cd43a686550836101c2fe83b10c9a07741fe8203032e086c4fd43458eae1d6c599875d16621d6459a86670cc6197420d84151a5219fc33e8ab516520d1446a849d094e019c03a808d011e22f44ca822905f617f41d888850efa1d9c3d381dd03be042c44585470b02163c597892f0a3a23348318190868b1d5c3ae8b310eb22cd433e8b290cfe2ad43ad8b330cc6106c20c8415081e0d541ab88d314be24bc1a2819521460aac01580fd0112001a46acbeb0eae1d6c5998b2d0b0e1d6459a874d0dfa21cc3b4877f0eba2cc4694867d165219fc55a86670cba233c253888580ea023445e82291109234e1aa835714be015449748cf85f20bec52f8053117923363ab875d16621d6459a86670cc6197420d8415032a428c2308bed024600b433f867d000e2ad45948089094d222e0cb87570eb62ccc3ae8b310eb22cd43a686670cba106c207810b03d6265437e873303a221cc33f867d0ed22ad4594877f094e023445e82fb110b13e40744733876217f437e873310e214d64418880892f14d424b8870905b326c00b8c328f331dbc3cc48278e1e31f23f8c5fd03bd1fb684388708fc3331c602828d19391f66331841b082a064400f81948f97197420d840f03de03fc0f6478780de001a3afc40f080e415c1ca46f3998e34c415a8cb48d87343c2578d388d3f19bc51c46118f9641ac21845f38832101c017802905bd0f663648cda87a3041c1d6c069000d0e9e3648cdc86cb1d5c31c866a868f17c430b82b6868b0c14133432f8ea6160430b864c863b0ff437d86470ff10c6e2818460856f0f640ef42498caa1d5c3c341c9880e195410e41b5836a06c4003408580c6025201bc037010a002c0078009001a3b546da81e11ce106b6326873f21ba21020c7c22d0c0a0d1a0c6c2ff048e09ba06cc3e50fb1035e29285de806f06b40428039006a00dc06b82290016002406c8345031a063c48089cd12e60d8c1b581ff1492072453c418f868a0d841b38369124e239446982491271063606c841108020d140d68085006a00dc06b82290136002c0078009001a00cc0c6818f11b2233404e81ff013e))) (q (q (ReplayFast.packedGroup 6 0x816111806300ca01d43ac87570eba2f043ad8bbf0e9a103c2fe83b111aa1e9c3b387f711e22ba41028a9106aa0bc41fe83d3079a04bc8578b62840b1d5c3ad875d177e01540278b7f118a0bcc10248f180ca106420782a2840b1d743ab8759178217f427b874d0b160894421864d0c462eb43fb877d0762198c20a80e901ca00cc01e8205128a0ff4851834d02ba04ba477c2710efa00cc07448eb86ae1be40bd887911d3212c3cb48e580da239224ac6710929239e6848d15095e34aa472c027000d23561d881de8f0f040429243458f0e0d14672844f19e9233e66c86cb1a411fc63ae8757119e19b43f848cf8eba1d5c46a8b7e8e5f19bc39748c78966210241ec79310ea21123c7c6b5000d1dae3b587808f0b198c32a841b082a101c0aa90a3003a087a3afc76f107912ce44687b0865b198c32a810101fa15e2100c201057b33e400d8c9c84cf40e440a4201865a1d643ad86e104ce00cc100810b05f21d5c32a841b0832103c20387330512209415582a30fb603fc07e86b5024201d4049821b09661e14111875f0cfa0af44a489c1175616241ab817b0bf61e4c46781d88ebf1d743ac875717822e9c4de89450bf2161c1d883570dfb05ec3c881de857b088c13982f90e661d643ab874d0cfa25244e08bab0b120d5c0bd81990f1e1e5c5b487710eda1d7c13f87e310f229b437e82ef07ae1abc15e47858eba1d643ab8a350cfa28ca196c8c70a82099c10082f90eb61d5c20c840f11ca1ccc14488250fb60aac15180ff01fa1ad40918093203603ac25986eb0f0a017480a847f11ce23a4245832c91d3101c32a841b04361d743ab8c171a2a34646378c4b03e61abc51948e799a2122c66a478585f2014c3c288e70d96322400d8cd091cf101c32a841b04361d743ab8d21189a31cc60c866d03e628ca472c5411029237e3ad875711bd231e46388e10eb61d5c37648e18eb61d5c20a84070686237e2bb86ea918f199c331845f118d237620c840f05561f6c04948d982fa03f40b648c785f215043ae875b0eae198c32a8419082a231c3998cf91a1634a42238b7f170219bc37586ed14f615e41a08268918f1504100875b0eae198c32a87db000e03f446348159a461b2c66d4787868a114440a47858eba1d643ab8b830cfa2dfa399c75d0eb21d5c3c2873317810cb63658cf084cf080417c8419082a103c203832d217e03f43c382670eb21d5c46c867d0d02209457648d98eba1d643ab8bc10f0a20963ed800684cf199c33184690eba1d6c3ab82671a522efc5bf87f18ce62a423c3c419082a09c2196c419082a09c4333866308d21d6c3ac87570f96099c33e8bc31706252454a866d0f0d099e333866308d21d6c3ab8d2919f22fb422888d51701080617c87570cce198c20c84150402099c196846902561fc4017826f0f9619f46948cf917da32d412f845114f51fc6133820102560cb417c8419082a09c4333866308d21d5c3e587f10cfa209469488d58cde29ea095c75b0eb204b409586e0892b00fc5f5432d8eb21d5c33386630836106420a832d005200b407c90a311922524222c7590eae1d6c5e1875d1782199c3318469170619b401e8bea865b1d643ab875b17861d745e086670cc611844128b8284cf1d6c3ab8415080e008400f905884030be43ae875b0eb21d5c1338bc11786270427982250bf60cb4011801f003a125454a83550cde1d643ab8655080e106c10f8a350eb62f0c3a686670cc6117c60d8cf51a1231445c18201088a230e32686fd0c8e2112399c68115d9125619683af804206c2196c26700020be41d7809306590ebe3ac87570eb62f0c3ae8bc10cce106c20c83af01f22a5405980b50cde2c2c3548ba50d1e34aa196c7590eae1d745e086670836106420780fb05562324576807f0d023012133c00305f21d743ad87570cce198c20d8419082a103c20388c3026a22f419690bf04ce00b4012815b02b2118407c812f0e662efc5c0849517510cb600082f90832103c0218093065a0aac3c248c380060be43ad87570cc619542a086df0266230c011801f118f15e437547858eba1d5c3c248c3917a199c20d8419082a103c20390bf005a00940ad815901f204bc331866708c21d6c3ab841504da1ccc5c08a93118e00fc1a247338cc6199c230875d0eae0d343998345104a2a4401f88c48e671d743ab874d16fe29ec4d48b790cfa19bc2c08732917b106420a840f080e008401590be904b19b41a28cf5102b112468447f18eb6198c33384610eae2e044a38a9300820d123e5c75d0eb61d5c5df894515222dfc339878780822faa3c2c67d0d062ba235ac75b0eb2049c09286e0875f199c20d8419082a01144128266865b336c20a84070042007c65a834318aa0cc409743198ede1e1217cc6b50f0e0ebc3ed8757081e1064155800702161d6c5cc875d172a0c64540866f1792326c17c835500ea1d645cd874d0cce106c3e5819703c226ac04983b104ea0cb40108824865b336420a84071966096c1968beb025e007c1a147cb8eb61d5c5cc875d172a0c64540866f19b231d43e58cb320ae1d7c697837d16951f2e3ad875717321d745ca8319150219bc63a86550836101c015802718a2086c60d81f314391e1e3ad875717321d745ca8319150219bc5e482f906aa103c20c83af055601d43ac8b9b0caa106c20380030d6a) (ReplayFast.packedGroup 6 0xec411285fd03be1eb43b688870e621c0c1ca85e1015d127e02287590eae205433f89c10eb21d5c20386550836086c022867f146a1d6c100865d0dda238439986cb18e6325c626819b051e07cc5dd8cc3093e3062399c7590eae101c32a841b0436011433f8a350cba31946228c89033607cc1478bbb181a32e424fc5df08ee0b3c06842f580c60eba043c0870fde0802043c2f5010e127c08180068e5b1fe417c432386461b8224fc65d118a103c20d81ef093e1fbc20d840f0cba07bc17c8733180a1ccc6918c370eae198c32e854719f214c44d8808115bd127e46282f5010e195420d8407020e1fbc17c8733180a33e42468d170bae071424f821e8d7331143658c4c8bf3212c3d642f5881e101c3b783950fde1c0c10088c5008a0be4279865d081e106c0f6875b0eb21d5c3a6873311e630144df89c1130a209c2fc872d05ea226c440876710ca1ae4337866d12fa21a44d448b9917226ec4d3819f12d122e646a8a0f03362d72439cc790d5e31d23b7c76f010e2314142476f8f9602b43b747cb8eb21d5c38f476f881e106415080450eb21d5c5b48ac10cfe1f8224fc4cd090507260829024815b02b40e4837d06fe32e20e4cccd06f23382043c419081e072403582a7010d11ee3b787ba815b318463e837b18c9021e0e48087015902be3ac875715da279c57187cb158102b6036806b093e1974207841b03da1d5c33384a305f221cc39988f3015e02b44c580450eae1e3c698868f1359072632e840f0836021c0f686670832101c07b88c511ea01cc439847b08f21e3c17288b90cba103c20d81ed008a1d643ab81c9138219fc4c241c988360724333841901ee01143ac875711ee19fc4648b0b174a01ec0508bf091ef01143ab8adb153a279c571868f033631e245cc419080e0b94333841b01ee1d5c6638c05183a34c415c88b9131601ec54e487385f21ccc43948f58cce106420d80f70cba103c0f6875709460be4100873311e63014413889a91e731dc60281d1186d23c6022875b0eae2d9c3378a7091ab06740cc8a2e918b106420782aa8f1f1d743ab86a2810f199c32e841b0832103c043807100d201bc07b849f03de1e3c43982f8916f238437648738eae10642078c05054e209c44d8081116d209e03e807f13091e3e32e80710cce128a24fc6670cba127a022c0450cba1e3c33384a68f1f1d5c3ae841b008a1974207878f137a08040f747f98e6630123c8c2250f21127e24f82008fef161c112835702221e460bd879103b51e3e3c780450fdf199c32e84a68f1f01143ae87570832103c17c82ab15d21ccc0408c0481c30074070443780e6001a070c06b000d021e333865d0832103c0378071054e128c39982f8809306fc00340458eb21d5c3ae8bc10eb62efc0708b19008a01244a283570b1e01d43a686f910e21d9c3d3878f137a021c03181e1000e041c21b478f844e17f408788d4810f011432e841b081e07ac3c7808704011f2e0cd882681c303843e586670cc61054207846900661fbc19146fd844e1bf23f7c7570eb61d745df8049128a163c113874d021623aa3e5c045009201743e540e181c2042c3ab875d0eb62efc02489450b1e089c3a68419082a277c475479782061e4e03180068ee30ff40bc87f90ed321d43c944378eb61d64331865d0a8e1b821d7c0ff000d0bce3fc83fc825f197420d840f035207aa070c415081e0c8a025c26900ad01163ab875d00922514000804b008a00a40128027016602d45848ba30d5203846248c3f18b240742578c4b0506023423f40e18eae1d740258049128a01140588a33004e009420a8407025d01163ab875b0eba2efc33386550836106420a840701f2007c0108047008a087c3f88a33025e3142025c04b075e03820a8c75d0eae199c12486a881c3012c3ab875d01c20544445804a81c3106420a888480971d5c3ae88c5000600040248945044e01d4548803b05ee0bcc3e587710ed21dfc07480e109de026c5d1843700951dc601d87570eb61d745df83570b1e089c33386630f2605e409e8467000600043ae87570caa106c203843700522e8c5e6821f013e28ca179c0490046017c102c6670cc6117a0ffc22702f603a40aec79310ea1dfa0acc22710e621e43b4876d0efe1fe43cb80e507fa07fc0bb412f827e0d0c09741538cce197424e820082a30d145bf404b8eae1d743338419083603e4462866309ee11845bf40498eae1d6c024804b02b2056c377404b8092012c3ab875b02a60544377404b809204f403a875d0eae106c2078407000e0194030806300ce012c0e489bd14660bcc097815d175a188c10287590eae1d745e083b10bfa08943a6840f080e07743d287ad0ee21db43d88887040e1cc41e68703072e2d8a179c7590eae1d745e083b10bfa08943a6865d0caa0f4c17981dd0f4a1eb43b8876d0f62221c10387310c3a1c0c2f18bb485e71d5c3ae840f080e08160cc839116c504ae44687ee8093106420a840f080e012485f404b8cba106c2078063010e08040f5404980ea1d743ab875917821d6c5df8663083610540c8810b02560814003804900961e14021801d15221fc451988c506aa2f246288c1b05ee07fc0f9909718ea07844de42058836105433181910eb21d6c09181210dc104ae20d84150cc6064408587570eba19542038061043e28cc102812b1379)) (q (ReplayFast.packedGroup 6 0x1abc68547b18eba1ec447b86730cde2dc247bc75d0eb62e7c3388b7291eb175c24148bd8eb21d5c2ea871c8fe3176c82b47ad8fe21eb434588bc8ff31d6c3fc47b18eba1d6c3d848e18bb61c7245ec7f10eb61d6445e870914c619bc5a748d5995e1b2c652481591c2235468647f98ff22054522866d148123ce21988efa0521f3a470c4b5096e340246ac4b11a31234e3ad8757008a2ee43378a8c9193197432a85e3020e1772463c75d0eb201145d9870916ad23163ae8759008a1c1c5d048bd950e19c45ba489b88661a5c440c85d101516e62dc873f107720ec425889090432084687486fa0f20912414c82910152176437885c90d719f417c48698eba1d6c5bd8bb10ce62a22432c6c90d8e335a42dcce10d96349a3ddc7bb1a1d1fe63ae875b0ff120f63648cd8905321bc42e8698904f30843648c0c8fe31eb43ae875b0ece1c245358b5f0ce62cfa3b3c75d0eb61d643b347ad8eb61d5c02287f10f5a19c45c048218d8e341240ac66f0ce22bea3fccb07148619cc57c47ef8bf61d743ab8b4d0d1a2d423ecd02710b91eee3648cd28f632a0c542866d14e51eb63ad87570fe22a4a3d3c025041a03423c2c821107e1f54386827c8f07206c34c878190fe216a3b7d06d04891db62a484328ecf2ef4547867316f91d7e38a870f00991c36389870d00991d3669884af1a151cce3828b5a8e5f1d6417c8b490e0e2d12396c48b18d51b7e54d868b15311ade55c8691930201f445443a7874e34e2347c2931599184624882930c1741f413d45fb8d221a3c02245bb98f20dfc69c40a1813e02844f6454b85f21d743ac8b850d162b2c33f8b868a3b1a5c23884bba08e218224ac187026d11960e685290c6e087a231c50d061e03e2222c4630cc211921f8c4fb0c150ebe28186010cd50d463aa86b6865f142c07b432d8b2618cc27e866a86470094063420b8c9a231c1054233844a0e8c0ce81da842f081c2de875f0f7508062c1814102ed07fe114807d0bf6077a0f7c101212507661ab858f0c9a20f40bb41938b2e06420acc611048504a61678286824701940034121820e1e4a072c1110bee1bf2057c84b0f05022e17d84f901c9021e3ab875b0dd5013604387590eae1d6c057812302421b7c58d812915da1f6c04589c1009a209428e86ea809b1d643ab875b1786011433386630fb225240878c330cda19bc5c18a95009a11a2045c7590eae106c32e840f0116023c0f588c9020e001c10b81538bae1202094c7570eb2048436f8b1b024602bc043875b1786106c33386630cba106420a840f02b204a40f58063020e001c011802108be09a40a941598eb21d5c3ad8bc30cce198c20c841504e211a40a9ca950fe2054a094c1230512199c32e8129093a019c04887590eae270409086df1636021c3ad8bc3008a05645c1866d193630cc119810f152a013c4a441598eb21d5c3ad8bc3008a014c0908a950dbe19bc58d81538466326a094c2890eb21d5c3ad8bc3008a2e6c46980990d0234a4336866f1706014c54a4123810e1d643ab841b0cba103c46287ef03de2bb45cd872d01022702090c40f010e10543ac875b064502be04387590eb6198c32e8415081e02262a38322810f1d643ab875b1786011433386630cba080404480af010e1fbc24e845f00ce2e0c003866d020203f41968d091a4231442a88bae815f1d643ab841b0cce10640908029004603e405788c8824304843ac87570eb62f0c02286670cc61054203845f17060d14336802118a232cc66c834306622cd2090c7590eae106c3338419004a007c01680f902a62322044c8c50402042c3ac87570eb62f0c022841b0caa101c03a8089011a023c46489c105f613e41d78193000e03f410d8a3502462eac3708587024225241ab8445006607fa091c04509f20bec08587590eae1d6c5e1874d0252048c58d894906a20ea42c781590df1064e10081930eae1d6404688c9011e270403a810b0006076409a86df02650766235804509f208a43ac87570eb62f0c3318655117a1e1451a83f1174a11dc5dd85f10c3a066c0ec87a50f5e22344008837109a16ec197850f175e10e40ad857887e3011427c82fb04521d643ab8419080e0fc404f8627033203945b4877b111a20a425d86890d1e2c2c13f82e0875f064c02287570eb2080404688c909f20bec04789c1011201d40858197075e03fc24a8785146a07141f884771749125607f8201011e152c36f813483271d5c3ac8201011a232404789c1011201d40c98217075d0fc6114809f0c4e03943bd8781111a21ac3d887ab04120fc40eb42178eb21d5c3ad8bc3008a106c33386550832105420380af02a6008400f801d04d2137410f8a95174a28d4337809f1835064e02284f905f608a408587590eae1d6c5e1841b0cba195420c8415080e064c003810101fa177c10d8bbb146a17c40cd81d918ea1e9c337888311de2a520c9c7590eae1d6c5e180450836199c32a8419082a101c05781530042007c00e826909ba2a545d2866f1836085c04f8a3482a701143ac87570cce198c20c841504e2119c54a8495170502be3ac87570eb62f0c022841b0cc6106420a802f005a008c1348193152a1cbc4a44087810e02bc0338152893f199c32e849c815f021c17a810b00ea1d643ab874d0cba195420d840f080e001c35a810101fa086c24f8aed130a) (q (ReplayFast.packedGroup 6 0x1d64463875f0e0e2d845b2866f14dd231e3ac88c7148619bc545870914d1290e3ad8759176e1c245ac4a418eba1d5c20c840705c20b7c26986a28f97103c20387cb10420e4251fc1f30151248e20c8415081e101c00d8015124528f63ae875709961a8a51cc419080e00a401782e6946b09741214a338d963342517c2bb048128760118006942b1c7481c85de942710d43754a1182be086a4fed04b0fa927ee037838f050d27ce23b85dc93d72bbc3ae875715ea1a2c57949e9803625024ebd0dd2115271e3ae8757138d274e1a0825293a3103c2038392939f3454680844719d1272e1b6871e8e171c2c388804c938f1fe436f8a9c8ff317ec3ae875715ae1a3456d47b18042093a114c7f90bf61ec2097c419082a09c4134802101d601640498007018e047c09741a98352086a0f6c229108621043b5876901ce0fdc0bd41e983d207b41de8136938b17fc2f149c380e60a1c23f89c1818a26c24dfc21b043a009407e89bd80da001a4ddc02f04a526c61f5821c80ab01541b38194935b16642c8843a9357303c609866a93531764083852691ab0ab446a49a7895e11c24cacc51189e10724c5c7310a6a0ca24c2c3d1024236724c0c54912fb1764083852892f713fc362497787760bf420e497598e631c420e49738a0a1b124b7c65f0cd208b4118849d012525b6248848b1bb125ae2ce819092d309541928242929713fc21e4949903a11ca490c9211045251e0078d50928b1d9443149419282003c0058e709283355c00c8d44927f0064737493d81260bf41e082a2842f187410b493b820214fc29349398b4a24de2a485289267170c2e6866a92630d9c134492f802e3a02496cf790566391a076c0ed012124a64078432924f1abc33c49258eee1f52490c76504f1247e1ab87ea923b0ae413c442b895e10aa48dc2b3048924660be805c922b006c488c00d1ad1243e39d871e921b0acc13c490b8e521a12484c4b1207a11c2483c20d06450e361c3838c920b141c07c438d871a107247bc5350e6123d608a814a91d735240078ea691b313fc18686c491ab0c9412948c58a922236254844091070b74127487f8e6a1c9243ec2ad049d21d603481032069219603180ff03c2072a42fc02d0f2d213e258843288cb041c232484d8c2e420a10bc223042d0ade11282b684eb089413a4347844a0d1a425c0711211076611381d8908f1d4c47540d986b6036241fc225211103962c480e48fef17dc3fb4817844a425a400c07111e9080611382008df71d4c37d46f78ea61bda0eec22503b9076e11281da83af08940eb41df844a077a39fc74f0e7d1d063a787408e7b1d3c39e40e38452038a37cc7530df103a611480e882f7089c0bd4175844e05d20bbc22702ed05e611381788e631d4439847af90021eba3f9c84b102d1ee642587b88f471fcc3d1478d8fe61e323d0c83f0f411e2e41f878a906721d4419482f90ea20ba41cc883107120de44688368f3f217c3cf484590fa213a326c84d0c99210e423864c90832114326483d908619323fec8410c990ff63fe83fc8ff71fec1fe45b98ea2186c38385ef0b71081e11182068413088c10440e78452039a1f8c62d07e10cbe118832e832708bc0c9408b8452022a119c5f104650c6e2cc831a902b17ec58040fb846203ea07cc23101f107ae11681ea81ef08c407b41e9845a07a20f6c22d03d9087e115821e843708ac10d46c18eba1b0235fc75d0d7d1af63ae86bc832b08bc0ca4191845e064210cc22b04310876115821c8e971d5c3a547398eb21ce2231c23108c5202603984828fff081465f47f5803e23623f5c3fd0c9a1fac3ff47e58fea0ff23f1c3fd10021ffa3ddc20d01911eb626c802908811e9e03080eb0129139607580c889bf01a43d342e989ca194c26f42e385c6100c174479b83e627aa391c88d0fc50816391875d0eb61d643ab841b0cce19542038865040a32ac68488d50f5a1c742ec85d518da136c375856f18921e6c10f8c15102a07cc47b8a228f5b08143dd479b88361954203806b004e0e9c485821a840b23543ad87570dd615bc2a486ed064a1c8c3ac841b0cce195420382050f961c74829836d071e16942ea851b0436136c1d3879b120a10cc404887f0fca206c3d68315062e1b823d6c47519a91e6e62c8c79183e20540f98433034e202443f879a874f01ac167802701a10816102883d1a5d081632a86670e462354829890d09c60e9c3ad87570dd61524376840f080e231403988f5072a081414382470f5a241c3d848c58caa199c39184e3120a10cc404887f1036231468e847119fe122c69a48c58d923354219880910fe206c23a88c50d5e336a486c40f080e01ac0138129072a242e0838006874f1c8c1d3412980d604a246ac8650eb61d5c33186550dda1bac2bc834111a9242624181c101a1241e25b8c20920b20542578c16920740ec23a48ff805605c247dc2cf004e094a432c865047623ec829885a8473097411c48658476414c43248fba0ae23861c787ca8fe301ac0684723a036414c39187f090431d643ab88e08fe3406c46a472391fe199c3ab875d0d46195435282d709ba1c8c47d88208e471d643ab838f0fe21c8a47fd01b20a6235482b87bb11f71d5c3ae86a50d460ab4254875b0eae1bb437583250a921dba3bcc7f30ef123e684a82448eef20fc3bb48f79a1a) (ReplayFast.packedGroup 6 0x18417a80eb0836086c06446818cce021c32e849d0eba198c32a8419081e097400d89ab19520b3c1518cbd051e2b322ddc0871926006c6744277874221e437c4229887a28e411442678d1621aa0a9c24b010e27ac3ae87590eae199c3318419081e081415181530e3a1c7c2d2836d0b7617ec3408683051e09dc3ea904704ce12bc239848b19c91a0e1028cc1095e1ffa340cc93095e32422ddc40f0832081415180870cce195426d824b0eba1d6432e85bb15b22e84340849d170d16ee2078419040a0a8c04386670caa136c12589eb0cba1a0c2078419040a0a8c04386670caa136c12589eb0eba197456b867d0b75054e2078419040a0a8c04386670caa136c12587590eae101c0a98c931982347414786b915b22b6c384839315751ae61258087040a054c6608c93051e103c20c82a313d61d74333866304cf117c47389cf0d5e2b1a0a9c40f08320814151824b13d61d743ac8267095e1b0c3ff8c91051e054c026868b15cd054e043824b13d6054c4734267881e106410282a3010e199c32a84db049627ac32e82670ff22054341c6830b7712742a54267881e106410282a3010e199c32a84db04961d743ac826714b2333456c8ad70cfa231a133c2050832105420784070e161b2438690752169092e04389eb1a2e099c102874d198e16ec521824a8b77331c15682b90de63074013824e8b7300bc128447da07228cc67844798eba1d6c3ac8b9314fe19bc5cb446580c6078404b441b805a416a1d3d029085d021e1d38086868b078407f8138810f0d1404386c919ad0e9e3638345810e1d5c3ac83450e3a216a1a2c08710b61d6c3ab86ed0dd615242d280870eb2198c32a871f10420db41a285790caa101c10d83250832105420787cb06861ae41d3841b0d9630641ec8974883731941ec8c0c874f13341d343d983e6069c50d814c868b237c10287ca810f021c45e824b87b234d20a8c01d07a1021e0a880870d5e092667a801b1935021e04381f114d60d1445e840f080e11e41cb824908ee106c12544398a9224a220dc1f108f222f453580ac84971d743ac8419081e2d845a3868305462afa124c1f108f201141ed88bd080e29ac20783970a1e11ac05680450eba1d645b085b916ad021e1a280870caa101c124824b08ca10e453588bd081e101c20d875d0eb228c42078407072e31f43848a0888cb09240a8868910e6119423cca6b117a103c203841b80e2175c083841a88cb0d140438655080e10e2125ca6b068a021c32a8407049610e610f821b01820f42125c045009a19fc3ab8419081e0a8c4f3424994d6021c45e87570caa103c203819704360e5c12480ad141d092645e840714d6103c0cb8397010e195410d81510eba09240568a088493101c2078197072e195410d87590d5e34bc662837f0e0a28320dac7770151054e3578a4882a3054c1a2815108fa143c3ad8757036a0924520843904961bb221cc75b0eae001c29086ea854f0084003424981361d743ab86670d4a299412441b58a1e081451e8a6482a722f41a289eb09a6209a0a8c1b502a60d142548087117a1d6c3ab8419081e101c240806d00ce01cc15383970872132c0a882ad14821bb40568247124229d43af44398caa101c10d8c5918f2307c0f985ba82a701c40a941b5868a22f4333865d08ee11e44008107094e01d40da809b099a134c21c80c1130910e6102840f080e106e1c981cc836b199c1a28477020e14a423c80870eba1d6c3ab841b0caa101c10f8465038a06d421c820504921bb41258a4090030d1423b84a9010e22f43ae87590eae199c32a840f080e086c4008205072e02b4539809b04920ab453a8ccd18c231040f98a6e94eb29d462e8c7d14f707cc53cc27d124a02a253aca750d92311253ac27d0f9e419c05481f30d923192539c345100211dc4f5875f8eb61d5c37688bd080e103c1028397068a134c102875d0cce09246108c1b1482091c3af4a71940a27dc0a188e28b7734e43ac87570f1e33242dd8a6f940e28343838a0e900328f44f54345917a103c2038801068a0e5c535d03904091e3e0398284868b1e3c45e834514d629bc1028a6d147229c42204a6f8e1a3332535c345100222f413980ac868b021c32a84071002086c3c7875d0eae199c331865d083229bc3f78a7304e60b84172802700da0324241847f094e03ac0038521088211841a28a6a94e729bc3f780870caa101c400821b0f1e1d743ab86670cc6197420c9039040a1ffc17082e5197a009c03680c908fe129c075846117b21124535ca6b167d29c603988090a42001a537c78f13d529b6039828693d733ec00d8c9e8fdf1fbc4f54a6b966e1a2c5a140878ade021a533c2a30121299681c8d2494c712c48484a618eba1d645b5867f16d9297e20c840f05461fe252ec02d0aee10fa52cc419082a103c2038d35218e0a3c6664a5591ee20f23f0c7e114aa32041498bf494ab0a3c14a8bf694a7199c32a901b059e1382528c2f50a8d293e81c8d130d963352442c419082a2212526cd1d091633fa442c43d00462212396c72d18dd292e103847b0c992926382804494871d643ab8a42948f41bc2384a4584ba0902521c71d0e3e16941b69074924333143af8ccc91c3081481c865d0caa177447085de91e3091c37648d3a0e2214a463c92108e11d7e46388f10ebe234a463c75d0eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x19762c886558c660e62325c7450dd517ee35286ab11b2093a2f9c5d5090116ee24584708a970f8431881c10435146e03080eb0f4e024c270c3c103d5128e32286490c961c241e7898a893f04142b7852488fb033c065863702ca0f9c034821a88f3168c1b5819488a7168c2cb86ee883b164c2d0816c84cf168c0c8416f805a099a0b5c16b000605ba20dc06505060f7c14244198c02181c2934415812e024c18380f8881f04e409a83632145101e033849b08fd0f468338a19015223140a6403f807e25da1d7c03f12650e3601f838c873700fc1d7432d807e0cb20c7c03f031d0e6601f866a872f00fc20e42f987320ffc1cd42bd804a06140a94295808a28b2140c19b1349099e2bb8440849318a41ed81ac8453041c2ec81c4840b2ae44c1819913c106de4a689e5033a27720d8c51b0bbd06a604f809d118d054e0758058825f0e3c14240c381161dac3d540ad86ae163c37d8351105a21da044c37f04f9021e2579090809b01a43dd404596b606644dc403f8b7600fc022901b0eae08143ad88b6808b01343ab875d007e1a8c25486a5055a290c02288c708e21e1452c4045809a1d5c3ae803f0d4612a435282ad1486021c044804d018601143ae8757007e1a9415686a30952021c0568153025e1cb20a9c7570eba00fc35184a90d4a0ab402680ad0186011463b812f85ea1d6c3ac86630cba1054207812e815b16dc1bf90748113293469a404d8832103c1518667010e1974022804d093a018c05680c3000e04840448cc3199a274446485b102a5030e3ae8757007e1a9435180870cce19542f980c309b9013605680870cce197432a840f080e01346308ccd0bc60e5c2db849d02a71d6417c8b8d0e121cba056ccc7091632f2044c7590eae1c7438f804d00c606dc04b4045880e1d5c3ae803f0d4612a435282ad008a290c207841508321d6438f804d071e42d438e85d90d96330a026c7570eb21c7c207840707221d5c3ac871d010e2382022c045010e199c32e84a305f2103c20c82ab0eb201346978d291936300c14a870515a1013620784190556021c333865d094600fc3ae875b082a101c05680891a6a431c604804d052a406c5668acf04d21a7a056c40f08320aac3ac841508f22b44134901b0fc1022604386670cba128c38282f8810b215440c404d8eba1d5c01f86a5055a1a8c2548d35199a302414988c6808b106420a840f080e011424888490916011667c848d180900fe02286670cc6117c207841902a60a8c022803f082a09c4029888b009a021c3ad87590cc619744f580ad010a1f8412483d100d2001c07f8088815b197404386550eae1d6450a840f02a6011401f875b0eae101c1cb86eb0dda10d480b80ad0fde27aa0a9c2052072105401f841902a609a4043875b0eb21d5c32e8655081e101c0d4806f0bbe1c741ca88f1050106a620a803f0832054c134875b0eae23c41414153807e011420a841904e2014c445804d0eb61d64331865d081e0aac41288dd0d6a07ac097c1210111011604386670cba011424e812e808b01141028087007e199c32a81530361011604380451982345c68c86670cba324c1478249093a021c0228d171a3200fc20c84151a2a09c435787a7045206a460042498cce195420c840709c20b944e341a9810e345c2498ce8808b0af44f582490d5e00fc20c841504d2199c043865d093a04bc0d482710eba19542078407008a08a42458491191e32f4424828f0f4e13841728a5f0dbd04be01f80870cce195420c840f054604bc10284e1110904be207841905561f6c151841504d20b3c097424b82422942114c03f083210541348271010e1d743338655080e06a456687e10f4e1384172854b0bf62bf20d4c03f010e199c32a820502a722142708a5300d60a0a01fc24b083600fc4f586af0452122c67a403f84ce06a40a9875b0eb21d5c01f804d14262e1a026c087093d00fe13380870eb61d64333865d007e12745cb403f84ce021c3ac86670cba00fc24e8b6c807f27ac125841b0d5e099c026868d0d6206a40a98427010e162c01f87f310f2021c3ac86670cba127453f83550df500fe3ac86670cba195422b849d170e2bfc53f84e1017600fc460441b84ce06a40a984270496021c3ae875b0eb21d5c333865d177a2e8454783550dd610d45be87670b16345437d88770532106c24e8b92883713c4245845284cf27ac12582670d5e06a4114867f0cfa199c043865d093a0be434688c7198a1d643ab88e10e3a1c1469742678452199c043865d093a06a40a9824b0eba1d6c3ac87570832103c133871d0dd640e423e88e109160a8c4678b9114fa2e145668673086a2982133c2290352054c12580450cce021c32e849d0eba195481c85dd04ce33d4697848b0e0e2e2a133c65d010e195481c85dd0eae1d6c375804504ce1c1c67f801b1945099e3ae8267173908a6114815284cf10d44344229810e293a0d4c9eb010e1d743ac86670cba12740d482f904ce1a2c5c941a98cce021c32e849d13d616ec25a84a902a6092c3318655083210542078407091612444d58cf5109200a41148061088211a400380eb012a032446e81610351099e4f5824b0cce021c32e849d04ce16ec25a85fb0952054c3ae866308321054207840714fa2bf451c843d08d209243408c0b191e195420c8415081e101c00c89230fbe) (ReplayFast.packedGroup 6 0x27e4123c2470826105c13444698cd2105c34e86c085e70a540cc82310456228c179837185f611a2179c295033208ac1b889f5118608c445182210b520e8c17987690fc6222438786dd0e5628921b8c221052a06642d483a305e61da4461810f06e205ea395c111006a05ea387c2950746066406f822b11da17d63988a2c8b5f074407445a984561d54234c70914510dc614a822b0332230c11888a3007a285c01986650cd211a214ac8c3082608c41158221045a105c117896111320f3414a89b906e21b44367898f027626bc1cf834f022e16245e3855712f21c244da82fb05e61da44ef817a8aaf00ec17b88e702f50dc61168295137208ac4b083cd118619a420b89b70d8a26d41b8839f0db6263a1b8c22d0462226417d858f06ae1d4c11087e310f6230219ac7270e710a56115822d12c20f3446183a5052a26dc1ab858f0ea208b41188899044219a420b86c5119a26d214ac3a50ea21ca4115822d12c20f3411888991186037c1108669082e0a5439088b91a661b1469689b50d5e0bec39e888f112614d43f18731069e17d44c786d7135d0a56394822b045a258446180df045e1b94371899302d604fc3928c5a825704ac19a40df845608b4117829506e21b94371816b01be155c1be88c30b5206644d98993028a310a2d4c22b045e05ac4fc8a270286310a2abc22b045e197c20687030e7208c4110822d0cd2105c50388bf16b6267c49a8b55163a1d442fe83b10b06188c1a583d30d8a2d5c17d84f90fd5037e3818657080a1d2c32f840d0e7208ac110822f0b5216d42d7870f11ae0a043a880df0336238c5388a050b062104419855681bf1d44115822f02d608c4110822d12aa225c4c8899d027e0d2c1e985830aae314c41a88310e561e643f287fd01be05e2387c22b045a1c3a1b8c2950cbe10343818739045608b41b88a310e1f067c0ce870f12cd28c63818657080a1d2c118822d134628c4471819b112e13e427789a10d362662518c8d70b1e0d5c32f840d0e061ce414087510b5e16a450cc22104ed282e118822b113e0bec50449a3845608b4505819b13450a06115822d0501238e118822b113e13e42778a090d36280246bc22b045a08bc468819b11c50dc6381865f081a1ce4118822b044219a420b822f0d8a235c1b88a07117e2d6c49a8b5916ae1d4437cc3b106ae163c17d86f906321e643f181f903ea0dde04581d102ed0dc6118822b04420dc41bb88c3033228ac51688a3143228a246bc231044208b4117899f137226dc44c88d7136a0dc41bb8a198ea20d5c2c788cd85f6233237cc87b0df123b60cc85fd1459230e115822d045e23b40cc88d68e671d4c1ab858f11851c2633484170d890a56115822d052a22e2383c0e70ed61fea14ac65f081a1c0c39c82950e0e1cca14ac22b045a1c5438482948e0f08ac116870705030a045064a15882e1034116823114cd284e17e82aa90ff180443f4a0f8c5615e24f5c2b90d2d279e31b821a93bb15fc30f864c93a30c1c07d49cf85ae0a1a4e6c4b505761b0a4e3c43f09fa11020a3c1f3028d26ae24084fb0905262e08385d70a510b4e16982c3072d197627d84190a521974293498585a603ac1cb8983830e015a1f6c38b07da1c9a4bbc7450d4525d616886a68faf08c411587d6929708c41158029099a0322478c0230cca08c4334822f08be23c402f493388860162495c56b088124a629286d30dd5248e118822b045a000c04984770191012e2098231082e08bc0254921980e1b245fc490183b6081c25987a491e3104c20b8271004209a2473c76905e523861d887308eff1bec323877e91bf0f2c1fe48dd845608bc4e6813f120122ee118822f14ae24ac01d88ba91b311442238be0919f0d7412847f98a021fe20d8c36106b20942067c5ff0c5606c2066c0cd0002033a154ce0103e6399a152c2a508160aa2464c05d00ae164c2858398918f12dc82a48c585f613e41a8415d86ae163c0bc815d01cd06361ad818c91830d5c37c48bd8c7a087a45bc01f02e1222e84f83e1043a15a43188528910b16642c8843e910700bc03082d9018e0f9c4dd487780da133423f487388821ba4354486b8ece252c36048698fba252c362485b804e220a428c4d308fd2126015833b04a5209e27f86bc904b06d443048218c1a1ce23ffc7ff104212d425b8fca90433f4c2588fce902b0fbc31e821c900311c404286868fff390471e84af1c7d0d7e1af83968ff30c0405d80f68fe71b1435243ed87da0f8c53643e587ca0f7453647ef8d461f86355830386061b123efc4a510121f6e21e8441073718ac1cd47cb8d5e1a1a3ddc63713611e8e15682828f1b0e3c0e547858f46208a3b9c02f08791d9e28486c08ebf009c16e82528ebb00bc22044a580e611fa250c4a50cb612821b4c36904e11d6e340867a8eb318b431985288e1701ac1678129804e1c2c09447578baa14a23a6c287076a0a0a397c2c1061a0c24127800105050e6e2c9839a8e5b12d423a4705805e1c12386c38505091c161278705050d1c2e127870585060f741ad86b482cb0f9c0b286f38c6e087a36fc4b50d8711d43b980a88d7318ec31e86aa8d6b0c141da83968d3f009c34f46b1846208ac34fc2cf018d1a361c981c28d07111c33c842f0d03203c428467d8a121af2335c6370431199e0a684330f1a2042331c01f0f2d)) (q (ReplayFast.packedGroup 6 0x2be334865f093902863578a76806b08ac11681c7006a317c00d8c66808b0d5c2c7831c806b08ac116840d0cbe037c0228035033e067405080af0d12045c45c8727079e1ce43a08967111e17bc1d288f6822f011401a819f033a045c05780a1045a08c411588950e12258c27c875501be0884206865f0e8a1ce44b385ef074a295208bc22d045608bc46585830b1e257c3718964815f02841168045006a067c118822b033a2254384896309f20bec3aa822f1196037c11080af12ce17bc1d28731110e0e842c485830b1e25744af89650dae1b8c4a888b9069e128a057c6db014208b40228035033e08ac0ce870912c608b411589510462225427c822f1196088436c86cd12ba04ec4b285eb022e30d439986af187102860228035033e08b4115819d045e232c32b84050c2e186c4af88b901421d2c37489530e4a1b6436d895d12a204ec08b8311185102861168045006a06740cf822b01420e941cf89670db62542050c035008a067c0ce822b045a186c45c861912b61a844a783cb0d1208bc465861712be1b8c4b283570c7e08c444a870912c613e417d87550cca0884334908507fa19b405788e912ae10d4233803301d200440bd4035846208ac3348417006a227c0fa822b006a011446b822d12aa02844d1858f03aa17c411081f71172186c1d08879118107de02288d70142268c2c7835703aa08ac116803512aa17c41108277008a02844d1822b045a00d44aa85f111ae037c206865f082e16b42d58619140207dc50481fb0d421d1439c8d331a360a0433f8a6d054606da0fdc58f045608b44aa8657080a1d2c39286db0db227c44608a03021e125a0fbc669082e1a6c36040a183aa08ac01a8045045a07dc0fd80a10c2e186c50286e31171075611580350cd2105c3aa81d483f708ac01a822d12aa011446b85890b06280c50286e311721c2450581fb0dae1b9c36789f113ee0a041d5810f069e0f5441f41fb845608c444f822d12aa19a432f807500fa129c4ff41f7845608c444f8669082e07d627c81d481430114115822d006a25542f88221074219344438799014107563628a0881430114115822d006a25542f888d701be08ac118889f045a25544708a0d0d9e1b4450189f1069e1caa01ac40d0cbe00d419a80a1045a01140cd8709134200d406f87211a6634dc3578d2c814308c411680450336225c38489a109f208ac01a88b90e9e028430e88d701be0884206865f0d121d0444887270e720a042f783a10b1e268c44785351122088411685ef0e620e841d58589131a1b5c4cd415d86ae163c37d4035845a01140cd8669082e00d436289a0806b08b4022819b11ae037c115822f02ba07d401a89a30dca1b8c4c8816b027e1d1462d4035846208b40cd8897130e027427c82fb0eaa187446b82210b1e07543268319006a039a0fac045033607d20aec0a1008a066c0ae81f583ea268c0ea804511ae163c1ab8231045a066c44b84f90eaa187450c41f5880a08b40cd88d7082608ac2068417045e1b94371899102d604fc6298c570d5e26520aec231045a066c44b84f90eaa187446b82210d121a844cc809f03aa05744d186e50dc626444ce813f0b06082a0aec58f02b9075611685ef0bd6269436c899a82bb08c4116889709f20bec3aa8665044219a41d087fd0c9a21b4840831906a212f4073866d084e00cc2338996814308c411680450336225c46b822b07ea0f6c0fc81f507ae0f4c45c8987132211a437289a1134613e40ae803b048e25c2022c0a10cd2105c179822f014224d414a8b590b1e0d5c194822d133e08c445f822b140e088417d84f90df201140fb81d507521b6c58741f7845e24d411888bf0456281c0fc81f507ae0f4c0ae8af1163a00cc01d818d14d107560fb84f905f61fac1fe81d303aa02bc474808b03e605da0fbc2fb03fa07ec0fb83fd015e23a41bb4295865202841178935045a08c445f822b140e037c17b829506960d3c58e8b0f0e121b945ab88b909f218a41178935045a267c1158a0704421b5c3688b53008a17dc2c48a548653028433484170eaa0bce3628b56852b028419482f7052a08c445f80df0e120bcc27c8b56865308ac503822d07b60f4c45c86e516390bde11680a1133e08ac50383a907622c3c368804485e708bc49a822d133e08ac503822107fa0ca4474853505e62d4c2fb858902221fac0fb817685e71b3c02285fd0e610a5611888bf05f61c245ab40a181be08c4115822111860a540cc83a31146028432486450b12163c5128a2b05e60bdc1f983710fc50fce115834f0dae27d217bc22b11121b3c2fa42f3845608b41e483cf13f21b9445c40a184560a540cc823111460e8c46180df044208b417989d500760bdc1a983f311720284514875509f2155c1e489f90dca28ac33785a90efe03a22d4c22b045a103420b807500f60aac0db455786a60bdc01d83fd0aae02bc2d740a1846208ac45182210cd2105c360869b08d2288406689ed09de02841e58bc50e0d0fce4618353046208ac0cc88a305ee00ec1d182210cd2105c3a783cf0aae1f8c1fe81d1112602bc074864109f21d0451486890d810bce1158295033208c445188c301be088411685a905e60fcc1a58357069e27e451589f50e1228a427c86e511721b9c51386210e7e22441d086d111d90bce14a819904560bcc1e583c913da) (ReplayFast.packedGroup 6 0x11fc25481fd0b4a057c2a880750006232c405880d0d961e743c4882b1cde146417a8ed303e6199c0a481a70346003c1a583a28dc31d1435246b3851e16ae1bc827a8a5f000c3a882d10a5b0cdc129442d81a60162181c01b06060064365801b090a057c03a80031e4a3c9c73782f501fa3b4c75281f30aa222f4403880b101a003c401854f0f3a1e242128149029a14b4297834b02f61e6421681a3034e0e8e1d180e4885b15440f98c83190e00142d285ab0906193425486b3085a02a4341823d1df110b6001842d101620342a78789015223540a6415f8036057a2f9c25d124d0af61d88129859e04a447d415f824a257c0c78003000a03ac2f984830fae03244a48631127a16a40b0815f057a167c37845f38a1e061418184d1095203ac2178807108a00642f986cb000632147948f251e4e16a449381898312095402b45f38d9639ba181c4470d963c920c2c0eb0932126c001800509a6120c3eb904f11da252418182dd059616a449e85e10d460af40c287190b32167c02b86e106c209a2092c95f000a11fc25484d3024a06cc4c78681130e17cc0068d730d92361a4c3cd811fda3fc44c38fee8d03001423f84d30952000c0758093012a047c080815300ae3fb47f88fef08860954340498f800a3cc478e85f3131b1b2479c41b3803606ca138c24f04a60d6c13841b3800a11fc26984a9000606cc196810113d121f66aa83d78d923592196cf511aba3d347a784490d5e10bc341880b04aa097c42e8f0110fa0a6a0d9c00508fe134c254800301d6024c04a811f0202015c7a88f4d1e9e09543578682824b257c002847f09a612a40d981250d963c747e18d731f8e261c7e241b392be049400d818f8d96049e0078d54824b143c002847f098607f431683d7000603ac0d98093012a049408f81e5024e063c0a985e1065a167c37087190dd5261e22782610d0310bc340892692e31b2472a495f92be25c47098e47020225e600b8e0492e3257c4b28101003638624b3c4a90fc1259600d80191c01258e32586cd0e39258600d8e4692bf1b2c4aece1112b7006c71d4957800a03d44a78953823e024a0f5c6c91c41025600281b3012a024c1e081ea92a31b2c708494f800603d427e805892971b2c78f49498006001423b81bb019106ce00281fd0366024a49ec47711cd24d646086530ca2117c48fc0eb0006247a491c003000a03ac4828923018e18ec10d83ff080624c6151860e924703ac001890b09f6127432c88f708be0b7416581531262016a482c005120a18ec10d83e1018a0a1a48fc153066b0cd402d490b81d6001449e87a6920b000c00280eb018e0b5c47b88870a3523de327865b09b5228e451805691db000c00286310c5e034418186a291cf000c00288e685ef1a5c17b8a4491cf03ac46086310191238e196815291c3003400b8d469183000c00288c091af0ab482747e18e8a1f844bb48cd8d5e1a4c39d84810e3a121448548cb8aa210ca461c2dd209d2306075904f019222fe1f5821a900b252440248bd8aa210c245cc2d104a507ae0f5808f0c0a07f2451d0c30322168402d489f8b22151a307c091012a183c0f548998af2283c3198482912f0a74142488983c204d225fc0670b520e6425f847e910f13ec24e48858cb6181c20a487b890611fc31586010bc1132626485a8908f02444828096810700042cb8593026a020c02c483f86c6165c8514835845a08c40484771839e06921dec3bd07761dc420583bd077603e404847e383c60a7c04847a3893a10523bfc6e90e4e1c741dc90ae8ee3025c28380908ea3000c00286f905a211a4129828707ba0e5a2d4c4990b511386033849908fe140404984e101291ce6290848313561b92110c0670a421574240849b0e71067e22d80588337066c0cf8951033a27d20cfc19f0441066e4c68b0f033627c239ec3b703d5156e2ad88850a491ce60338655890626ac32a472b872e0cdc39547338e8a1c72398c0210e57099412847218c620862387c02102411c361ae81908e170fac10f4709860203e2383c55d07311c1603285ac8df30b443a646e78a02138a372c63309c51b763a286ec8da316cc23946b18996120c3ed847e8d3f0ad4522469b86fe406233fc5ff0c0e1202324c48b08dd191622384308983019c260849908fd157e2af85248c83041483145fd85121e8a2fac5d50be6197424145ef8bfe0e622f5c6f50c950d7e032908d0b5a0d7c32545e78202048a2f2c549211916be1b682ad050d16b614f870c8b53126c1cc45578bc200d229ac28f1cb112f61cd84828947165c21d4497826642a409c4469853a0b1414141d5844e0752123c227048d011611380448493088c12443f5844e1cca1f9c4eb13b90fbe38289ba83b31d4c0ec43db844e211a1ebc005124509b607e906284d709b4208826a87a71c2c3af43b180d61ac21d5c06b0d3d0ea616886aa874b00ac4e9427787c609da1cfc06b139d0dde036894a86e30fbc45e412f80de04ba133c36b04cd01562d08054866b0d9c0c8432980e6120218ec4b705761dba188c5e70c9e179217bc85d0f890bce2c5866d0df50b7e17e82de852b0bbc1a8428180460fc213bc71b0c5e1d2a123c58f06ae1dc2110c199131d07f6033848083f7117c02c41f78ad614a20fac4d3090507562c7891e827f04fc48041178e8a1c9a06fc03d156d))) (q (q (ReplayFast.packedGroup 6 0x109c0d98107012a126435e832d1e66322c79a8f370d5e138415e88e31df611141358d57089e097c53b44e1830a07ec1968f371e6a3ccc78e81b3012a12640828107084e00144af873909c10cb60c281b3012a1214080810703f60cb42fe895f057a23b44a045fd8202041408380050c7200647338e7b0bfa398231cc10107e3006473e432d812a041c7928c99065a238c0078d5e865b18e42ea86c91ea906ce0c281fb02be109c00180051e623d347a78f5104e20fc437281fd08fe06cc254862d13660cb2372c15f01fa3ab476d86af192a000c00284850bfa257c0c4c00f1aba03ac49e84830952134434181890b5117f635788c7096e07cc403880b10aa153c34385fd01510fc60af89a484e3057c07f89a483f706140028271020e040404a81fb142a0fc44718681803623821f8c2710202006c4c7818504e2040404a84270036001439c84990d920fc42ea89a2812b0404213800503fa11fc09280950b96026c37341fb803609c40808107109a061421384990d7a07ec15e88ed04d6111437286810d5e005c7408d4704ba2642372c0171d3507ee24c801b04e20404426818512be263c00284270e720404082810703f61384340c0171d31138625b86bd084e1abc36483f10baa1c8423b8ec71dea07cc51143f189c2120a0fdc427000a1b247fc85d503f509c6426818502be109c001800504e2006c7e08fa71fde3fc414786af002e3a5417a8ef306f2003413d86c91b021f347f988550d0e12140fe847f0d0217142e783f084e321340c2815f000a1b9404d82bd024a006c7e08fef1fe23de4357825d04e2005c74a80fd1d821d4419887c90f821f143c5884510aa21742f986770d92113c22683db1fe636040a5893d08522332138c0ff04e11b96426818502be109c001800512be006c7e08ff1096e261c4cf82f501fa3bcc76081f30dca07f423f862d1367255c27146e59fde3fc4357842709321af43648ff303f61c8423b8a2283f7120c37281fa933f057c13849278dfe1baa471c49b020a000c002893d0906134447148ed820a24f4002848309a2126c001804b11c716a429c85230b2e238a426c9270202267a31cc005084e1ce424189ab09c3148c27186d30c721baa1f8c3f109c6255c27041fb890626ac27186390e3a1b343754185800a07ec4af812509a6120c42689b311da06124ddcf0b13731b2478d418582be3cc40c289b7801e35724d9c15f03f6257c26980050906213408385db134123b6082810111ce2502426c00503f6257c2698483109a23b408288e71366006c4dac00d1ae526ce0fd895f09a6001424188ed0baa0404364801b1347005c74e48ed909a07ec4af84c1000a134c24188ed024a126c3f085e0909b00140fd895f09a6120c0af81070bb6006c4cc422180363f0a0fdc15f03f6213411089639e463c74080893e8443001450a84c102be000c36489630442268c08080fd1e263b6c7a98ead06f21f843a281f3095229e415682b30bf63c02110cf3104423ce24d1c005142a057c4d28019044239fa4b1c10701fe215e73b80191e6121360fd84c102be11ac42b88d712c6040407e801b1f4e33bc6758fef1de63b047e08379051e07cc364827b1fe61f3c3ea87e120521e8425481a1034e10bc21985f1089621324b1c1fb12c6266e00d898e92c7001450a815f0d92006c00b8e951d3a088611087450baa258a46bc99f0202235a4c9c01b1f81215e07f885692cf006c138c0171d2907ee260815f084e001423486c503f609c44d1899b020203f47988f231e023ab422386c906623d4c4b38992933709c44cd89af90b239ba4cdc00508d2057c36489af1e62322c4cd8f38935f0014234815f134a0064612899b1cfd269600c8e76934700142348f4d1e4a3264364899b1ea9268679184398d923d4a138c4c102be09c4080892700363f0436489a084e3267c00d898f084e13040fd800508d2057c36489a104e2005c61684391d3909c600284691f02329c4cd41fb800a11a4001852f05a208bc118866503f609c24d0c00508d233b47f9852f08723de24cfc01b002e3a5a4cdc2210baa0fb41af4857802e215a4cccfc1132f1b247f9499390de252615686e0924f057c46bc01b1fd9216600c8f1c90af041c73b801b1d291f5e2a780a882bf1b2c0af8f1d1f863f143eb8fc70d5e263c365815f1e3a249c7cd828f00060bd407e8eed1d7615444a4895f024a1214343885710b240a40068765119635cc13c84a911ad1f5e365815f1e3a1f5c4c7c0171d151f5e21386cb02be1b1c7e484c10fc2134c4af84a90a1e000c00282f501fa3bb475d855103e6199c19287d6924f1b2c0af8fc5124e1b2c0af80171e39249e49386c70d96057c21380031d163f2478e8fc31f8e0bd407e86af1dda3aec2a8894912be049415e84991ed21af412e898f127a35cc222826b1323113c53b498f80060bd4002848307da12a426889bf11360ab4141808d018d252600184b703e6226c33382ad05760c941298f68924f1b1c365815f098200142348ccf1f923c747e1852f08723da215ec003000a0af247dc4d3073e0b5c241871b0d5510e636287e10e8a12a435282ad05aa29141af84390f9122667d68ef506f23f223ebd08d0dba165444c4751866228d21d1c30b04e10d2e075809082bf006400d815f0d960c0e73780fd1d49057e00d80050606) (ReplayFast.packedGroup 6 0x2944fc80951e5e1b2479c86cb1e62041c76a8101191604f421380051e66045408d854909ca3cdc25786af085a169428f847510361e0414d89f112820ab448282871c26427c17481f3143d10b604a80a513f23cbc25786cb1e62041c0808c8b000a148c29c853d0da61b6437587250e761d1c39e86930732218482389a713e2250424280f50125046e05289f91e66025479786c91e721b2c79881071daa040409e8427000a046c79b84af0d5e226c4f88941055a241414182871c26427c174829d03e61afc511411b814a27e43658f31020239c4645813d0a5e1d142728efb0a4210b419887270f921f1c1b6878b0fce0c54089814a822b02944fc86c91e72025479786cb1e62041c76a81011ce2322c09e81150b4a14842728f37095e11d440f879f13e2250408d8905090e068a272c52f0e8a192c84686cd0e021c7c1c58342822b14ac05289f90d963cc40808e711916148c2a481151e6e14bc2168efb0f920cc43c588f4822b025405289f91e5e1b2c79881071daa0404738813d203e20344f88941022a1e244828149090f07cc709442d8d9602944fc8f310ace15740808e71191604f4001852f0e8a3bec38e83310e6a1b3400582430dda355c12a870d11910e164bb87e10d761f72052c017014a27e4365837186e2040407e8ec086e3398c0828e94814b005c36580a513f23fbc0808e988563194410f40a5802e0292157c6cb1fc502961578101020e2864158800d051e04f44fc84271a8e39a42d580130f9e1f544ea902920ce411c05284a9096224d470240a5820230bc61581071cd2351c09e8471086610bc23a848f090e15242a9854d088616943268523063214e4052891f1c090abe50c82b1140627e43658e9501fe00341478d811de616ac00987cf0faa37ac81490670f86411c3a88f79055e12a425884af1c8e230c7f842af9bd603fc7798cef19d63604001800508e210cc2178485091e121c2a9854d0886193418c84e5014b07cc05480a5055e03a2158c6c913f2280c50c86cb070a040407f8fa71fe63bcc21685530a9a0dc47bc825d0ea21f243e08013001a203c3bb9047108a0ac42548429095e19e47f886ad12ed0ac60808d811bd603fc7798cef19d6000c002842f08ea11c4221844b0b4e121432683190562139672380eb12a6054a158c1f30152029415880e886e33bcc676813d012a109c15e852f1c8e0ba47f884b103e61abc5138a230e42427c1b88726885b27e40018005085a3de419887510f92004c006880f0f1637ac6c08433109e05342548e4703e21392216cced00060af42978e471fe212c40f988d4870b1b244fc8a0314321b2c09e80031d2a3a1c74e81071cd228942a4838506621d443e48013001a203c3bb878b1b42351c4828e05096207cc0a3842f014a05cc221842c870b041c7348c2d027a02542138e810e720af429784b103e60ba474d86af070a1c845118a278e5e1afa1c2c5230da61b6437886eb0e4a0cf419b8815070a0e5c3978a22944b27e4734813d144a1d443e48013001a203c6d08d47109e24147024a25985a000c74087390a5e12c40f98e9b11ab199c35788d5113528664fc80950d963a4c0808fe28a5f14bc1824a0393f23a5c08086cb1fd927e600c89f90036280a4fcc01913f2285e00d86cb141127e600c8a17032e27e422386cb027a006c04a89ed091642445318015001e12a425786c9143204046dd8e191aba3d447a98a219182194c3f04a19802a109c70089e9126a367a50bc6cb003627fa506c37b04f927fe4ff81070202399a4ffc9ff1db527e636589f89247248c49a4a0b8b4a148a504ca09020203f47564a099cc2041473b4a05888e22f2501c6cb1e9e040473d4a01820e27fe07f8e7693f3006c4fbcf4d020239e24fac01b002a36e2482c095084e24124f6ce7502023d1a4e9c0151b51255e3658f46920b241449a4095812a274c4ab810113da27c64d18db493db255c08089d3012a261e00a89868dcb12a437249eb9e263c0415e8e1892af02544ab89d313bf36ec00a8f3093bb18ec10d49d38026274c080801b012a27523b6c4a90ed9275600b8da093a702544ab89cf803626fe0098dea93671b2c78e49a380260044738495792ae1b2c04a899f9e3a004c6ec4991825e0e3c4fd85db14260f0c39249578d96255a4c3c0191b3d255e00a8095127f006c6d9493d9b62005478648ed87820a12473c8e7002a004474e48e79be600646d1430580060014182484b873e0b5c269884a91c739ac15e8e00919b0c24362484d8e8a17ea39cce05057a3a02182c2d10df20a0c1278305055513867e0810109c11b9e84d842e8dcb1c842414639800a239c24145fd800a12644ab847e84e309c405144e1931e3c72138c0d3039e07ee14480908367006c49f41858036057e00c8e6a824b12dc463888105350256002818503f606cc50a8125020e0414080809502be3c7476a8f0d1d4e3cdc1bc8271031312dc15c8a7a82bf061409280950202041c00281b3142a07ec0af818904e3257c47189408313040431c88c7096e202c42e80191cda39ec35789ea82bf040400c8e78824b00140d98a15030a07ec0af8f131e623c8c7a68f4f1ea209c476d837909c2257c092815f0d5e062407e89a48313057c001800503120422270cedb134a12dc15c8a7901fa07cc756432d8bb6120a0d9c1fb030a)) (q (ReplayFast.packedGroup 6 0x232408a81b91e02006400d819f1e46067c00d8f4f001e35747a68003062238641d18f510d5e122c09e89ff14021dfc1498dbb0ae21a523bfc5ab0e3f41fc343469581d6230444184a90d2a0ab428e43118036067c7a78f4d003227fc50081f306221c7c7a843119e460de404d846b04e6000c18882ad059209f453c88690faa12a435187a1034e16dc3a28942862311ac2fd88150e8a3d4c18882f90b6e281a0dcc01b033e3c0408a88c90036067c0dc87259e8e0b0c70c430583e60de453c41b9833e006c7a78f4d04e6001464a8f470fb61dcc7a884a9057220940f9801913fd06d60dc87dc822b0454464801b033e3c4c78089eb033e006c7a7848b1e9a11ac0028c95060a0fbc3bf8f50822b006c0cf89eb033e006c7808f131192000c002801913fe27b40f98c95022a1f7c1f7886109520ab40da41159e9a3d3c7898003000a325408a87df07de1c947a848c98036067c04a8f3c8f0b0a3c13c4725855a1e1234ac0eb0006001482780c709ae086a0f3c0050d2a03ac392860f0122247c0f3845b093922f61cc83af0a7a148a446c4d7098e0e622b8c57110b7135c220480f896a401a3c2c4a90535045608a87db1f690456344880f02291d1e2398785034d1a56001800501d6242c44180c713ba413a0cfc19f0d291cae2b884d508811ca62ed8480859b0b04166469580361a52368c00304ca260a34ac6cb1e4d1a163658fca859b0b34395419f8032067a2fec6c71fa116b62a4888d01510b0e00180050e8d09c615d8824833f0254365801b1e3e17f4245885b027a39bc07f8ed30b661b4440d8819103e208c833878110aa1e7c3b2800f1aaa0b0c785819f1df200543638db31e5609c470885ad1e521abc15a90190d0a1a541b68729121d16b63d684d90ae22302138c00503e6243415982710345067e36582c31e1603fc769848b0da2003c6aa881910aa11ac0018005002a36cc2d68e11074603ac79486af0d0e0a243d38091023e07940cf849c8b5b1b2c0f985ad1e521c7e25a89528b5b1b2c24586d1103e1e7c2d981f3034e0dfc795836d1036000c3a285fb0e3e0ab436683d1064a1b72161c6cb01fe3b4c24586d1001e355440f879f10361f0c2d98c850a1e04f40018005002a36cc45e8ef90d8e3cac2d688c91c22153415682c3048209544c248c99da63214235813d03e627340d38f2906da13943a285710e4e230e38f87350bbd22f6642846b000a0c1415e83ef1e5238443bfc2ad0d5e1b9625a851c8bfb216c365850f027a001448280ff129e006c7698f210efe3ca445e8f0b11863be415a8015001e36cc6aa85fd0d7a1b944648e108dcb1abc09e809b03e60b8c41286e513dd230e64288c30ee6384425481f312a70ae441248bd990a000c00288bd0fbe384425481f3104a0ab415d83ef1df1253e365809500363c7a49ac0eb0125248e26485cf0b8a12fa482c6cb003639ba412c8250535240e61282ad05760fbc735485b8d9611f600d8f2487471eb426c82dd0ebe216c47a83a308f923d63d684d905ba1d7c42d847d00a610f20dcc003073e0b5c26c81b90fe123561bc90188993120c264848088bb158422e843e9193133431c474790ee13341bb874691870ddc39e48bd899a0ddc3ef489b895229e2182c0050a5e25bc182487b857209f242cc33120b91dce241877308fd203e001852f0996105c43489748fbb000c00284d9073e1eb416b80d107c2279a3edc003000a132c358847f0cbe19a450a84a68dd7152c3f846938cea1a4c37a873b0dd51dfe001800509961ac422086690fc221ea3b9c4770ee60e6c3ae47478fb6120a39ec877099a1dcc25e875c8e733aec07e8e8a8e4b1964330849d0a351c0612f8240885b16cc82240a59e4604147524095885a02540528f268b4f3aec0828fc0812b10b4052809510b20c0a04ac42d014a258c04a842d014a3c842d38ed301fe26ba2d3c5b31e4a3c74245844708e640ec45e455390ba0a6a2a6c0eb0006001482780c7050e18ec1f0821a885b0294216801b0a3f3aec07e898e890f3aec0818eec885b10b400d80a5001a35cc27080a5027a154400980171bb23a2c07f86c71dda3f242d98487089612a42578e3b14423f1a243c9031195112e258903e85ef1abc17b442d814a02541ecc01b1f7d04568078d110a5e3e2a052c0a5022a27e479a43b78a92213a124c2830d4a1aac0e9c30912f504564fc80a50d96045479881051d4d046e1c58286822b02944fc86cb1e62041c76a81151e1a0de404a8f2f020239c4646813d1e661b2479c811b0a9215341db8f37095e1abc1ec85a508ea206c40f90290f021e7c2178693034a069c22581d304910f6676a8f0d06f2062470984af0a461b4c36c86f10dd61c9439d90af0d260ed44309047134e27c44a084850f4d0ede78681071916000c00287450c96423449386cd0e021c7c38e83dd215e16941d7834308160ed41db86110bf636d416e884701ea024208dc0a513f21b2c79881071daa04547868379012a040409e842702363cdc0c48e1313e2248c4a0411b814a27e43658f31020e04543648f390e8a0f6438e86d902350f6605289f9012a3cbc3658f31020e3b5408a8f0d0d923ce43a28379020239c4645813d084e169429086110c9642344938db504ce0c941d7800b07b2355c709894f1269046e3a285230e3a1dfc36686dc822b) (q (ReplayFast.packedGroup 6 0x7c115822f107205a419283410a9215dc6568d0319da32543ae8d1e94430954221815893f3041450b822b045e27e45ee856f003e05a24fcc49f020a08ac11785410ade05a400f89f8942f285c24f85411442002c6164a21806627e250fc11519d9285e365800d19291fce3a287f28893285c2248ce2943312143054a17889233cc2278bdc942b408448d49ff8cae197c2ee89fe8d1b08ac116840d080a041c114868c941708c41168005012527f64fe8278940f195c32f85e313fd280632b822b045a197c0e281c3071e1772478c11513ee2804057807311e2001a501cbe70d962f6a500c00f14010986130825f18fd280600d8bd493ff00d42068405072523663648cca889323645f484491a0d27e60078019179d27de2068417054527be0c08543026926f600e89bc93db16940f749eb80da0342128c25105fe094a439c263058e1ec2186c02f0592093c186887293cf0c2c07d49dd86fe0dec76949d58b2218241cc49a380c6019c2f1421987ce05b410c4839803e059a236c46d0bda20f441c85be931f0254003498580ce001a0d5c1ab0439260e28885bc834716cc0d1430f8a1a0c3a4bdc541026925d6033826c8a7b14f4293471f856a09022dac71f04f10b561a0802b04a1057e035815f000d0b1616a82c48b6316c44ba85b30b6a3faa4bacff30b6e3f8a2d8cef51de616c4778496f8e5e1a924b1c02b02cd254e2b38528921f19fc48744778c0211dc2f1494f80e60a0a476c06f11da070a4a1c36302cd247e06389dd01950c3e18780f6816b024c28080b50829243e2c88654921717fc2c8862b073123ee47d8f5c920b1234239490387260f840e248fb8d963d92471c1e10389225e316839891073eac15d8f5e91030acc15c8f9690570db4415487783e202a2431c06700e236a2430c1e1108d12fe03184be81071644041485380e623ea2b8c0290ae11f8e00a89a28e5301943f144c980ca225a234c06508d1054e00e815287a701c4394432d80e20cb21d8c3d3004e0ec202dc0eb003a016a25fc4bf0ba21322251c5a10945171e0f081c2897f13242e384be9057176c43247f18042048a3efc02301d601843d684d90192413c31b88be8fbb019c35847db89520ab447c42c5858a0e5a0dac02f076201ac0da47d989961102094c027076201ac094437780da133401483768eff0a6c440842e8ee707cc15d86e68ebb111c12e815885b30cf416c82528a3320ac28c473d8b6611d20d3c1f3034d0f6e2c783da8e4b1234146860a8aaf101432f840d072a155a02ac00301fa040c02a4377887a0ddc22046a38d961a563638f2a8b771b1c7ea455388f6224a2a6c6cb097b1b1c7d0437786ee133425e8876847f0954156823e8a5f1b2c790451d9f721b247cf44e58d9239fa167c60d094d06d616783ee82bf057c0da419f83e6209202ac055074a067c0b7863b13610f461bc833120450c0e15a83310fb21a5a138c57704e10af62b5875c85531b2c79e419f82de015406283a4822b006c0cf811500320c0a0afc00302bd09c62b58108833f045400c8a1680ab0d042bb805514b9057e26c82d70f5a05843f8405584a201540b54115812a045400d819f1e7a0404188411582be218408a41fb80361f720afc115020e04040af801b000a07ec3bf848b003239ac6128e6d057a14bc1f788e3055239f4156909c83f70454080815f0036067c13880191cda250408381011cce3094737813d000627dc3648e7f0ad6117422089c709ca22f473e84d703f63802138c115020e04040af801b033e000c0028019184a39b44f687df05861ac425482a91c0239f448187da83cf216415d85530f89045600d819f022a3d3a0dcc0151b7504560cf801b0032280476d8c9502be3c4c08a81b9066204f4001800503ce122c00a800f1b7635744fb86c91ea609c47a881b508d213943a28e1910d2152435181f3029a12a484742719db604f400186af03f638642b8854d11820ab4254851c83f707cc25a827083cf280476d8c95000600144f687250d621f7c0f98f5109520aec3ed41b98036067c791415f8036067c04a801902be3cf40808e7282bf006400d81fb020239ec0dc80190036067c50081fb0202399c1bc815f0662000c0f38e010ad60b0c22087ad13da12a473e85bb209240620fdc01b033e3d3c0dc80190036067c5008edb06f239dc64a815f066204f4001800503ce1c9470c85710916003c00a8d5d1b76117446080eb0952223485381e503f5079e00182b303e641dc1e887ce8373006400d819f1e460404737415f803602540dc8101003239cc00c81b90202006c73d80190372006c0808e6f020e399c1bc8e6b02be11ac139813d0006122c0078d45002a367c2b5843f0882110c2548471214e2064144880303ce1094154852b14161d1a0afc1b90202006c0cf8095000a057c00c8695184a39cc700873d13d91a5604a88831d051a4e42988630d25057e0dc81010036057c00d86950032026c08081070006001473a8e6f184a399c15486b10ee60de473e84a9057229e2464c6f10da6148a441ce0305863a123bfc77f037204040c2477f8efe06e4430c01b02021f7600c8e7a8eff00643bf81b90202041c00d819f0006001473a8e6d184a0b0c29788e30fbe0fbc1548e7d09520ab43edc82513ed1dfe0dc86958202006c04a8311803239ca0dcc01b033e) (ReplayFast.packedGroup 6 0x12dc15d87608d6f3554314c6cb1ab9154e1b9862906f20dec10385530e7d1ad62a08524898b13141174219843208722e2c5c509011ac63658ef88d1b1b2c78946239b6a122c6dc45118d121d02236c61909d211b21fcc6cb1bb90d3e3658f0a868f1b2c6d9422783ba1fb437d41b781f206dc05c80bb13b106de4f180b71531037e17788de808315ec1138041021e04445568aa915462abc30b859b0eaa2104558864706ae0bca020c57b0cc21a340db803300822b84358875501f203ec03a82b70c46187c4f280b915a90106019857b0cc2089c30b8041068e193403a87af01f608cc06f88a8808300cc33081730eaa2afc5728ac7033a166c020803d02762b7451d88b3184614444f380631862041c0e541b78af6089c0db8617069e19343aa83f9157e06743c8434f8f5e1e64119817b069e2a820dbc57b0ca2089c55e8aad158a2b841a787550f2205ec0cb81990f2a1e640db876b07e6087456a809b017222c4348c2fb01cd1a362bd82270ea60d5c346817b11d21da443c88410c2e2b141798ae08d1b1d4c37a85490af6194433080330d1a01d415b83470c46187c4f286b115aa02e407c468d844e00cc07d868d0d221ac42f886170d6a1d4c41e90870d6e043c551803d114d1ade0ec813d0282076c0cb821b036d1ad6564803d11691ac6562803d11611a463488ac709f222aa348c03d09ea22ca346cac3007a22ba024c02b068215bc0b880490a5119a6012820d02d11996198865f848a41ec0a6465d870623b232bc02f000d195607e817d02d117d61318265045917be2a2822e8bcb0acc53c45a9a0da09022abc4fd0a1225da162c4c10b8a08ba01ac035058912fe01a89d488cf00d44874435806a195220bc0351215104e01a84be859b00d4166440d806a22f2202c03511190fbe01a8922875f00d42fa43ad806a16a21afc03506bd0eae01a87dc873700d435842d3806a0b4a1ccc03507350e5e01a865c872300d435a438d806a0fba01fc035007d0d9601a83ae84c300d41c64231806a0d92117c035073108b601a83968457111c8394205806a110431689c70a4a156c2f741f586821b4c37841d1806a120c4d58529099e1c1a0d4c06d03e9023604689d0815f00d42ff85470ad6271c44b8440810312c4238407f8002016203bc56b0fb1012e07f83ac806b012c03b865f0cd200d420b84a680f703fc50e4077815e00d2025c077009630b203bc0171915012e0258ced045a08bc080897a806b08c411681d1006a01dc35b8bfa80ef0744332404b8d96333a01ac1d1006a333c03d89f7009601fc0838412809707446338435006a01ec4fb804b181e08c40f9822b035222840408bfb045a01dc4ac41a983a2339c0408bfb092233da03dc1d101022fec6678231045608b4206840500f6098465d83ab0352319c1c883790d2208120d4c1d119ce02045fd83ab00f6098465d8ccf046233dc24888ad03521b2c607868d19d90eae0e8807b04c232ec1498cf684c3074401a8435009604bc1308c0e83a3006c00a8bf3010308c41168099012601944fb407f845608b40378229140101ee0e88231045608b403f895900f6228203fc231045608b4040807f11290a86036885083a308c4115822d13c2253403e889c806b00d415081d100de119c1d5892088cf00541504035806a0a862f28cce806b1014206839503a2195c32f80350bc601cc1508015046208b40498bf88543101420683950cae197c01a85e30d92119c00a8c0683a307442ab811519fa1b1c67641d1881a10141c980350cae08ac116865f03a20a840e189a312420054332c01319150a8650382a10cca08c411686c9180e1ade03380928ccb281c6678bf9082f019c1d542a1881a10141c989ff11b201d4206841705421d74118822d0d92328414686b68bcb1b2467e452186f206220e8ca0b124204042068405072600d42908107086a08ac116822f0cca30a466f8cb718c607441bf85e48ccb040450586648ebb0de41bd8c7a8ccb1b2447345e591a225540a0899c88cf019c512444985a20a0a1d5c3ab144910d63ae8c3b0036311a1d5c8f11069012e035804a84c307cc633404b846208ac1d58261003a012a209c6cb19d90986118822b0bca0eac130800d18fd0986118822b07561794224802901920984209841704de119c511875d082608c41158405045e0cc41a188fd139222940a0803d14b610d445d44678eba003461d44498bca08c411583ab0eba104c2068669082e10145018467089230f413789950cca113c12f8c570d8229dc3578c52889311242f2823104560eac233875d082610141a18413082e09bc4fc826111b91996334841705ae1fca233c6650cd2119a501c5e5001e338a2f2c75d17a608ac501823107562f5c32b84130cd210141a18bdb0662289c2d285d517ca28ac5f08a2d019a12a426d85e5207d28b6118822b07562f5c15682d7048a2fbc3e484af209528ae118822b0052032406384a9055a0914514d09908e9289e50181ef179e005c5ea4a25846208b40494a23801a321250fc4b50e79285e2b7852884c3285c1308cb0942f096c12f8c98942b285483b475d8eba333c3ae801b190927fe00a8cce8d1b01a434649f98cca104c334841708ce09bc45d47618ec2029a2abc557045608b4206840513fe0e4c03881c28aaf195c2ab475d8d96285c4fc8be7143e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c86e84b3106e03644ed83cd040d00ee1e283c3077e25fc1dc8aa1073a1cdc02388a7007608bc06a80dd03ba01d403e84a715490376550897f045e035430a87a521ba20dc02980d913b60f3404f8aa704620b3a06cc6150c6218f431d8aad15662a9c1e781d680a71e9425990dd154225fc06a861506aa276c318863d155a2acc1e7826680770efc1e18047114e0f144bf83b915420e7420583ff0ca215ec2cf85930b4203645588aab12260d5c029809b007605ec3ca80db8ed61a4404bc6c5155d014e02881db0f521da40bb8201027a087c4ed4051832e044201dc3bf07861684489859f15620d5c3a9859315560f144bf80d90af6194411283b9154210241ce840b07fe026c01d807d01b60374552805103b608cc0cb8199155a276c10d813d03b2187c3108aa715661c6423b40518f5217e4843876907fa20f410083cb0c3e276c54b80c5154d00ee2d08913007628dc019859f15620d5c2c98aab01b215ec0ef87a50f521eac39187690ed605dc0458143155e2a7c0c6826f0ece2a5c11d868907960bb415f4047878a0f0c1df897f044a0ee4550839d08160ffc0288913008e19442bd859f0b2603645588aab0ea60d5c029803301f603e403a81df0f5217e43d787690402276c05b80b9152e2a9c06f861f155e1934274845680a70d5c3a987910dfa065c0cc80750222276c07d80b70436014c54b813d146e0f2c1758246808f0efc1e1805112261cdc1e2897f07720e74205822f008e0cbc07d809b0066014c51b835301ca025c08740e5954225fc06a879103b6160c3d28aab0966066a06ac199033a276c3188aac812f0f0c1df840b008e03ec0298a3700a2244c1df8737045e0f0c20586cf1562129c55286150d8a2abc279866f07e9011e39b822f077e0f0c0288913078a25fc1ce8075012e00cc023805301d628dc1a980e51552092c1e183bf073a0f144bf80e515520ee455083ff022207743d287a921ba12cc41b876901aa276c31b90c1155604f42c1817881ab18541e183b9077e2a841e6820704120504555863304162a9a04bc737045e18541df83c300a2244c1e2897f07722a84204839d08160ffc07c806101aa40bc0128027016200a404b834313b60c6c54f8199079a043c09f40d58e6e08bc06a8061013601d41df83c3078a25fc1dc839d0006025c187810f03be1e94259819b10b611820cdc615154218dc31589db03360d561e68208861f1fb442d831a81ab018430a83c3077e0f1409d8133012e000c18d84d70d9e2a9c2208ab101aa18dc4ed40518812102c2d08051214a03ec0ca80f9044f009407e902e828b07740ed807d0216043c4538051032903662cc85a1021d03561e183b9077e2a841e683c512fe06643a98225073a102c06c8aab028a03543d2908721ba12cc41b82090136027c45380f90066082c55485870fee20f448984eb00a22a8a105c3c307720efc55083cd078a25fc0cc8417097e2ab431a8ab303af1c543a084b50b7d05161df83c301b22aac1e2897f0bee05142c88aa881ab0efc1e180d915560ee455083cd078a25fc0cc8753044a10241ce81db0216075c554810f0b0e064c04e813d01aa082c45341d7877e0f0c06c8aab07722a841e683c512fe06643a98409073a182420b8591097e2ab431a8ab303ae163c4898193027a15a411341d787860ee41df8aa10e2a0f341e2897f03320e742058355061e1d0206cc3c307720efc55083cd078a25fc0cc8753044a10241ce840b0b02075c25983f30ffa13b427480d888af25cc55243f388160e7420483bf07860f144bf83b9154206641e681d70f6a20cc2c085f7155205142ce859912262a8c0a084290ab105161e183bf078a25fc2f88aad0bd2051411741d78b021d4c1128209040e026c04f813d0282229c48980f701f2013c03a803300a228dc551867309d610a422b88130532421c42181d70bee042c4b58aa886ab08944478891210e1ee41d081dd041213bc03a809b10a105161e183b9077e2a841e683c512fe06641ce840b0c5618bc5558ab306aa1d0c4478891210e1ee410482070136027c09e81450282229c54f891301ee1c3403a810b03ad0d561e183bf08160c3e344868b0d822aba167c62d15662ab4133c7150e7d089e480810b0a8d04763678ab0822306640ce89db155a18c410e40d5873a1ecc84381dd00ea11ec25983c3077e0474295810f0216102420580d5032206540288aa30b0a089c3268755155e14341878875059e0442113c3c3077e102c27884f501b32a944b98aae81ab19842d185a10b2e03ec5588aa31556013c3a98a3707e60d5455387e50ff20bac54b409d95420f340cc8409073a102c1038209027a026c0c890c304ce064c330857b0b422ac45558aa3028a2a7c04e88a7009e03dc51b807506aa19cc113409d8ea62a841e6819904460e7404e84f7152e20f484381dd01aa1fac1aa80d9146d2206278883d210e077403a807d10a303dc4534111821e047455287b30966421c0ee807501f6014455184f1083e161463487fc821f043c48981111551043e08e810f122d082e11184ef013e189c105436b86d6168c851483587c2087a3f9c6070a0608ba3f6c6070636140c1178565113d0236283808c878301843d383c101251a4627c86908fbb38ac4408f648f330ecc1ef822c8ec312bc15a90748ebb003c00a8d3a8e0f) (ReplayFast.packedGroup 6 0xf141df83c307722a8401d86d900a600f4321865309ce196c4bf82250136010455386250c3e18645598aab155a1c6437186e90e962ac454f8689069a0f240228aaf0a0a1a7455282a1152e01f42f182ed032e09d2022c2fb0cda4212020c4fb09fe2a94557807d018607fa01ec97f012e2aa42fb865309ce196c112803d027601145578755056e1ff4326807d21021ebc55281db0466140c0cb819900a22ab455189db0136086c0a7815701ae2aac2358041085212e2022c0d312fe2aa42fb84e70a1214145518aa50132107c03e8bfd056d00f64bf8097155217dc3308047032a244c022875517a22abc01e85091545011633084e7044a0adc326807d0f5e2a940ed850300a22a8c04d804503d9011e4bf8aa90bee139c1128033013a2abc3aa88430c9a1dac3d78691008e076a04ec0d3155225fc284850515462a9404c841f00fa3682029c0d307fe0e742048aa112fe025c55485f70cc2139c112810b021e06440ca8033013a2abc28484ff0a0a2a8c5538aa50132107c056807d17fa014c326409d821e1024330810b032a00cc0c8813d07fe0e745508097155217dc27382250eaa027c03e8aa50a0613ec5518aa7015a1ff442184b310620a6404e89db02ae2aac21484550a621552056c61f0c4e2aac0ab89da813f0bec3aa8aa90bee194c273865b044a014c074864d0efa421c0ee81970332067402889db155a055c0a78aab01ae187c2618aa6812f2aa42fb86610c7e16142c385890afa2a8c55889131556140c27e850b0a121b8c5528aa7114e2abc55983cf0d16025c0a281ff0332042c06d89da812f275c3d240538f5e0c640ee80e3008f026c0284045806600f40ca8912808313ec553403b80760f0c1df83c512fe17dc36c8aa88077011c02986ff07860efc0568aa90af60114559803b1546027c55784f5008e025c1e2897f044a0ffc558866d00820e8432687fd10f221b43d7883701722aac06a874b0d120d441fb86fa81ab0f141e183bf12fe0ee455087030e322ab40ce898281730f141e183bf12fe0ee4550839d0b2e244c087813b0466035438c8aac80830f0c1df803b1546027c5578ab10cda02b40228ab3008e0f144bf83b907fe0104344874b0e322ab430b86190c3a2aac55389db0b2e158c2b084db09c6086c087813b1d3e01b404a81ca80830f0c1df803b1546027c5578ab10cda02b40228ab3008e025c1e2897f07722a841ce840b07fe02e455585971226043c09d80d50e322ab430c804081ab3a840ae88711d1e421c1be81da81730f0c1df8aa3156219b42bd84f507fe185c30f8aad154e1c643a586a1152e0a5406a8866815b0f0c1df8045156600ec551809f155e13d402383ff097e166c06e859d15562ac438c89130cda1d2c34480ad07ea0bbc30f8a970d422a9a022c3c3077e027c557804700762a8c05c822f008a166c558866d01bd011602380b9045e0f0c1df803b1546027c55784f5012e0f144bf83b915420e7420583ff01ca2ac4336804481cb15ec11285950b462aac489810f0c42210432682b70ed21ebc03a81db032e06644ed821b027a05d4019803d01f6229a05cc09707860efc01d8aa3078a25fc1dc8aa1073a102c30686090c062a945548aad0b0a02e2022c3c3077e00ec551858b008e025c1e2897f07722a841ce840b008a08bc3068603154a02e4556404587860efc06f83b915420f3c01d8aa30b16027c55784f5012e0f144bf8225073a102c1ff80e51556165c489810f01ce1894553804502ba0bec1778871114e2a5c84380bb00a2076a073c357044a21040ea82b70ed20bec03a817b114e00cc07d40e58c420e8443c86f681bf0f0c1df803b1546027c55784f5008e182425f822f1556167431083f512250106554857b154225fc556819d15462abc27a82251226043c020823315561eac8438595105a20f455888c5052a18743fb88a7006606da06ec3c3077e00ec551809f155e13d402383c512fe0ee41ce840b07fe12fc555859d0082244a06dc157032503667f0837b1f45035632386f6817313c4112819d0e2a11b430d8881154e193404d87af08f60d540ee89db00fa02e4453409f88161b12029c737045d011e1df83c307722a841e2897f01aa194430a864f00762a8c112840b008e229c02989db079a027c44980d9012e193427584f5154e2abc118862d15662ab436087150a21025e1df83c308161d5404b40d987860efc2c2858b023a2aa204fc39d08161ebc23d81dd06aa01d404d80f680a7185411286310c7a18ec31b8aad15662a9c55587150e9e0f3c27580dc808f0efc1e183b915420f144bf80d50c2a00ec551822508120e7427b804700a6244c2c6809f13b618c431e8aad15661c543a783cf0359027e32886150c9e0f3406c809f154e08c43198ab315561d3c0a08a4a81b308243db84b30ed61ff41fd80e680a70e741e283c3077e25fc1dc8aa101aa00ec551805303b6042c204804709ee1854112840b01be276c04e80d901b61eda06fc6150c6218f431b8aad15662aac38a874f079e03762bf81ac81b313dc32886150c9e089404f809d154e12cc118863315662aac3a7857f0ff9014e27b8aa112fe035432886150c9e08943d287af00a6437441b80d913b6027c55382310c662acc555874f0afe1932023caa112fe03543288615006600f448990a3032a04f408581db0f4a)) (q (ReplayFast.packedGroup 6 0x2547488003000a0f3474083551cc60f0c3658e95020e0af42b58e69095210fc74c8e7108861abc34987650d663a1c1c681b5055a067c70243cd822a0f541e68e6887ab045404a8e910006065c1388441087e12a422186cb06e23a5c74c8e710d5e1d448388692879b041c3658e948797000c00280eb04a20f8406343c98e561d144618116878704541e18fed02023a5c00b8f32878b16cc83443c3822a1b2c7e14399800610f400180050882120c1cc847e877f3fdc1478f3885db0efc1768e24877f220c15982b91efd01160228284816f02dc09c43a38b8208ba1d0c0230aee05bc19e817d0c7608621c8c2bb0dc90df61f38a10858f0bf4180860e839f0b1c14a81ce86bf0d0447f421d863e12520bdc40302f5057e2ec821c82bb12d40ae40298052057a05ac00101690d5e234835e86ab015432b404981fe0122162c5cf05890d4e07e89ee8107001404142f982160be2100c0ff0401082e1058140826b040409a435180361d721a6c1030cd1022e1ea808a867b007c32a42c1858225ba19dc02711e9099e26c8266828318040a040ad820e02b219bc5990fe50cbe011845c86370de418a424f8d963e6a020c003000a22e41688449049e14b4020828686331b2c7b4430f8d963b4a17dc2e30602106c1734281803a0a0217cc017003227c204fc591013d0bce27f86aa85db0bb472642ef86622852176c2b51c690bae3658f5085b70c7c11642d989a60cb2123c25d051a091a167c6cb1f8d0b363658dd8857f1b2c77642998c0218ac1174295867a0cdc1164275805224aa137c01b1d4506160c2892f1df5032e16b806b050602340654267805210f2104c6530411094600e806101d6247a125c1e111b5091e38f8233a0424182118c7cf0f021c4434c407f82fa01fa112c0c9117e032a111c2b9123a251414d421d80de0e3c4fd8007039a02fc1f586f28417194432c89f28413133c3f742079e3a08163658f308403078409941ff895e08aa0fac06d075d07b601383a283d31004204839283bf13f428580c883bb130c23f41db926e199a0ecc6371069075e033906283ab05f441c41d188ce14a20d1c2250446068a04ec09d08fd06b60b684790de1066e26a84c48333181c11740bb8a0202ea0c9c33106f240b2098c01b001e1adc00d800f026200144f48d5f032635642b586b48327006c00781310eba019c6ad80611a8227a44f68192826327a400d800f033635640cc81ad1aaa067400380271a82074409887870a4e15242d286c9089635941d78d5a83a3006c0d6800f13d206640ce80070056150405bc0b70d69073e01382d904a208b20d6c00f003627a40cc81ad000d06de1bc9074835b006c0078d5513d206643658d5d035a152435a41ad801e006c6aa81ad1a9a00ac6a486cb1aba009c6a081f313d206643ae819b1ab21b246b2813f1ab612c4427880b101a153c3ce87890152052415681730266073c0d0836d06f20a1c6a941ad803627a43ae83450a82067600d800f0d6d066e01780070333040435b4195804e0b620c9c4b1045506463358528831b0f741f381c282f71e641f581c282f30b6c2fd83e904a505de2a0813682eb12dc3bf416589164242076c06101d905763c1872c82af18c44d8414f83e215240b841458ad603520a1c06707dd050631684fb045d04fe03383ae8277149c29285c10aba08ba09ac53b0abd02ee05d8708823b1d144bb87ef0d7625ca088c56f0ead043e424833b07d6258a07dc01f123103de00f817d01c9039e03983ae81cb017402b850b08bd038e0e288350395037e0b181cc81bb122c53140db80e2176c3c640ad8bae02b429440d78ade07d424f40d5840a14a2061c541135102e60f48134816f20fc09a40ad8bae01c42338526813f165c09a409d83c202d204dd0a11c8d02662ea8526812f0004240800308320742045c6210e7d01f63b580e880a7087c331821c80a30084166404f81fa40d2023c3ff08160b92022c39505f20f7c141404187ba0e4201ec5410f0d00ee1e183bf07720f14204839d154225fc112803b09ce198436c8aa90bee025c01e88a70a1a142c2808507155e2a8c5538aa50eaa107c020810b021e06440ca80ad0066013c4218a37053219c422c404187860efc01d803d114e142c55186d91552141c552841f0a1a2abc3aa850107fe0e7420483b915420f144bf80970bee194c273865b044a010432688410f5e20bc0ed82330a66065c0cc8051155a143c4ed80ab08fe177a020c3c3077e00ec01e88a70a022a9c2858aa30a1a2abc1e2897f0db22aa42fb865309ce08941dc8aa1073a0ffc312861f0c32189c5598aab155a276c38c86e30dd21d2c5588a9f0d120d3433683c905e6421443882ef210e2a5c0ed80b700a100f636c803b077e0f0c1e2897f07722a84204839d07fe014c01e864300822a8c28184fd0a122a945538aaf00fa07fc312861f05f61eac5598aab0ed61b8c04586e91562026c54f834d00a20f2413a404187fe0e7420483c5077e0f0c1dc8aa100761b64029803d12fe025c55485f7008201440ed87a90c8e20bc0238aaf01322a9c27d804481330efc1e186250c3e189c5598aab13b61b8c0b28ab1153e0d341794047873a0f141e183bf12fe1b6455485f7077200ec02983ff1542010402881db0f5220bc20480970a0a0116552841f0a6d01061ff839d0812) (ReplayFast.packedGroup 6 0x3da025c01d00950f2e0f881d4878b010481743c3864a417a14cc59705310efe283829881a300940684285853e019414242778d4e09da0e7c403039d0e6603981a90542134c1cf82d70a960a0c046c08d01990e362fa87b086cf018c2e343558e5e1b12048c09101260a2450c4315896a0ae483a4293852616d2186c3170db6272c18a42bd8e8a1b54376429b89a208ba13ac5390aba148a0f6c25f0e3d073e185891e83431e144928a3e82330d9c467411385720c12086c6cb1f61028e33e8827087901060e78101057a0d5408280a312be04540208119021a044c1bc8a15066209d208cc1cf02020af40838115002e3b52086c1cf0202045415e8041030a0434089c0171e190436051895f039e040415e8355020a04541bc81131d4e07cc08c878b0f420b0c0d085a5021a051c0a483250a92232208cc115022607b479b835506f2000c3ea85ab04fa0ab42fd87450d920efa089c1cf02020f2a020c1cf02020af4089801703da045479b80411df5044e0e783550536028c4af8101057a041c08a80950006001400b83311daa07cc08987770f161e840a3814d021a15240d0836d050e0ab405484a908823cb2089c1f3066200143e487e9048a0ab4143836d062a044c08c81471436068214dc1cf02020af4082811504eb005c75341cf87860d5436581151e620d54051895f022a02547ec800303da3fc40e78f7904ea0ab41598fa7002637ac23488690d921a943a28ff284eb028c4af8115000629143e48777002e0af41b881e5066207cc2d6865e839f073c1aa420590361cf20e7c1ed022a09d408a86cb05360c343658205039e028c4af811503ca0c1415680030d9221347f9430d822a0c3402086cb1f4d0c3608a81ed04eb1b2c7f84205840a1b2c08a83dc840b0e341aa41cf895209d41568355022a02540e782050006094c0f68115087a00343658ff11b021a9c186845b0d890e3608a8095039d081608a820485870de40d3427587aa045404a8fd907ba045413a81e505370af400b8f3084eb04540f68ff100823e9c0cb80a312be045404a8fd9000a000c0f68ff1073610f47988fef0f0a00343ea8d810f42116c27087e106f216c40d341ed86aa0f141ea80a312be045413a82c303da3cc47bc8fed071a3fba0f6c3c3022a028c4af827502020af40f68105078a0b0c14d8eb31d4e0e3615d82f685370454051895f04ea0af40f683c50586079c0c24275871a0f141ea80a312be045400282bd06e204040f283c304ea3fbc0f9829b10490e361e18017078a0f54051895f022a001479a8f31020e041476a8ea703e60e6441282ad05720e347864399878a028c4af8115095212d41cc8f2e87bb015476043c587aa045404a8fd902020af400b8f2c85870f54051895f022a000c25484b508820e642b58fe2853712a425a83991fc509d615682b9071a3e9a138c4bb053507b600b8f348147028c0f68101020e0d5408a80950d923cb479c8271128107b61e280a3022a26ca0e7c6cb1fb1067e0068d4a8147028c08a80950d9607b400b81cf033e04047ec82c31fc507b605186cb022a0f2c0f2c0ff02023bca0e7c0a307861b243658115012a065c00b819f06e203f40808fd91fe615c40e78f790ea21f24009800d208e37ac6c088c1065e12a4202847508e207942a287350b4a121430941cf822a1b2c0808fef012a3f6407e8197078604a40f681951f4e3fc414786b3001a1f346c088550f9612142488deb01d6094436883c1039d09c613a857104e20cbc263840c87ab1b2c1aa43c5822a3cc21aac11509c20d5408a83c51dda03fc1e5c01705790f1608a83c31f8a0d540518e3b012a3ef40018005078a0e641cd84a91f8e088c7cd851f03e60f2c4124223851e088a1e2c115014638ec0cb83c31f8a143c1aa80951f7a000c7df85b3078a3e6c14786c71f920f547e383c906da09ec3ea87a1034e147a1eac4b504450f1608a8fbf07863f140518e3b012a3ef400283c51f8e287c25a881b0f020a6c1e5c2ad05760e347b443c5822a3efc0518e3b032e143c1aa80951f7a000c00b80130e72376436384691f9221a41e486e112ee0db415684a907890d5608a8f1c814704541ee89b3022a0f7404a8fbd0d8e3f240518fc704cf099c26c8384814704540518f69012a3ef41618fbf1f8a0f741e18355027a004c6ec85710d8e3f240028017001a0af46b980ff01d60cbc4608405095207941e582f686ab121c75d85b302de2974254844308ea17cc422881882130ab417b40a3822a028c77681071f8226cc00b835481470d5408581150212028c2d34109832e025408a8fbd0a1e01540844355822a04a47cd82bd0e7203fc1aa8eec879b0a9425086af12da2b32051c11502520d547cd407d81461fec255807c86ab04f40cb83dd0a1e042408a8f1d06aa3efc2d983cd012a3ef40028fc5051e00343638d731f920cbc2b880131bb203ac46084a9080a27f40f283cb855a024c1e5887e879b045478e83551f7e38ec0f983cd1f8e0f5404a8fbd032e000c7e2828f07ba143c3638fc907920db485943dd822a13821eac1150b6613821e6c1f3057213842d986de86ab025408a8fbd000600141cc839b058612a47e38e3b057207cc05490670f9e1e147e242bd822a3a2c0cfc115012a3a44001819f1d361cac36586c91d2a3a742b58745138e249c206419f822a))) (q (q (ReplayFast.packedGroup 6 0x12a426985a9056a3f1a298cf9b022a40cc0078d6e8a5b142c4cd83fd00ce013c00d8eba87fb142c0338247047614b42a8801b1f8638ec20b825d0b520c2c25483fd1f8d14b6285899b00360034295cebb12ea35ca293c6392065148e00d8e8a8a17091c2858013059a145428fc01b1bd5144e009801b1bb1142e285806d00260b3400d8dd31bb237ac2ea83af035204146f883d11b4d142e00d85130036142c0398247002637646f68017083636841368da703e60cc43a887c90f1605342a48551007a37aa28bc10101cd145604a80e68a17006c285851380263662285c01b048e0b3427480131bb237ac1bc85d5142a025429483310ade369a123c50b0036091c288c00d0d9635ca285c5110a160cbc0a142fb85f60a0a288c247059b006c00982cc8a1b006c0098dec8a17091c281c01b09c513de12e840c85df0de417744f186623af213bc4c108d2134c0d4839f05ae1b1413b86a889c71b2c7de447780361382078c0f105a6046a1fac0231309091e271824709ea0fd423b8067076e13be006801b1b0111de02080131bae01cc0068a1d1a7d0fd61bb83f51cae14d411943f58476004c1fa8067076e003423b840d1b1d0fd66fe825d002610341fa42478baa01040fb824689d3006c0098dd2848f0104073813f03ea091c0098dd4848f13a472982471b3513a600984f11bed138e27484ef04120ddc27184f71f6e01040398209001a28746c844f79cb60acc52287c50fa21e1480944ef89de13d600d8fd889e70a84269811c89df010409f84ed09dd13c612e83f5081a3752277c0131bf113b62ea804101330264275c6d90e6513a627490030082026409f8df70a82004474f44e984124044271c5d5008207da26fc06b05ae0a0a21dc10508750ea6032906282df07bc0b7803c86ab1d1416883a90dc213fc1aa43b7808228720b8d029076d05be2a485a5208101561d28341005601540b781710c762702160c74505a20ea416086e109fe1374319862d211a1c7408b83b90529135e49c847489ab170c49d44cf8da6192a120c7c320521d141218241064a0ab4846876d0d55131e0328a1c88a3131c771413b8276114415f44cb86da0bba228c13b00360c3a09dc13b1de6006c76d413b88a204ec2658041099e3bbc00b8e69002600340f7803d1b5a353c2d285492066112c70544cf803604ea265c13b07ee02aa119c2330d3d02ae00d800d1a9d01fe03f81d50fea18dc05544bba04228d2118c2b5095e08c438987170d3212ec23a4231895e0ad43b0823104f9020624580808987059c3dd816c86b709b40be87f501fa018408789630aea014a185c4b7057616a203fc07f01f60c2c1ad82688813102424b44bf8c620cf2228cef100363b6205ec57702de0e8405e833c86ff11441bf445ba03e12bc414413b88b63b6425f8ee10276130a25fc4671dba12fc6a68ed508b63b642658ed7088e3b7c0208da910c640cc1538e091da205d615d817488b7132c76b845b097e3532233c0151da904ee23385c10b963b5402080151b52130411785390275119e76a80410a52149c233801510c5116e76e8ed51dbe010406e8e092066274a21ec5c30a79066e011822f0336116c21e40dd888e0372265c4bf1a9a0fdc26144c78d923b4a262c5490dea1d6c32244c3861e3b6a25fc00f1da9109616e802710990cd619a84310a26145c4028424866b201c4058803103a109428a8472844b0cd402c419989f6066201dc03b10410586064822502c2001a25cc20d018d12ce201840b072512ae1d98392894f3dac3648f8889470cc4836824283231c840c844878a8202e2240c53908d911ee147828d1bc505a610c816883a307442934479889e41e438044779ad6363412e8d5c817702ec25241718aee05c2236c13b0b96149a14dc4c30535118623082bb05723d8a230ce29056a38da026c02500991176283870886ff1abc1bf44599cb21abc72b445783e229e222ac1ef1d211126117867f02751036147904c86ff1c04469840c81130dfc04487d3034d077603681dc887708bc1b285690a51107e4d3903b203d101e2a8844a8757006c0078d4887371b2c1c2c6c71f91082620f84cb070a0eac0118209082626b42518889073623844a0439b883e132c20989ad094622241d5802313d10826265838500ce120c20380770a1e08221c2c077070a0e6c3638df300263ce21cdc38500ee1b1c00a86cb1bc90cde3648dde80ef0cdc03b839b00ce101600d81b8873701dc1cd8023070a10146c986c91af1101600783368747172c1d14337880a01de265833708fe000403b4337883e132c2b587d90876000428184830b960cdc09d4441913211041bf837b1dd911068588eea887f0dec1774405870a2662104c3850bc218bc10443858996101426583850879107e00280030735106e20d8013001300246ab441b9b6a003469e4419803626da20bcf9b1c760acc7b4440d84be19e2202c00107fb047423f43c181d60f021fdc06d054206a4269860109be034410a85e086c3255c79041ab80821d62078c22d05a6007403580f1123d04ce02089bc815705f400f807f00ba0c2c055826908020d840d5813287eb0fd46f743f7804601040a243f5803636fa1f9c28f146a408413d43ef896e23cc43d43e980e2041c1d743e78a92169422543dd857621643ba8a3e87ab17640fb40f7826a) (ReplayFast.packedGroup 6 0x6c7d241b9832e3efc7f48fd71afe3a4c1e883a11d7d03a636580e882573fec7d784f71ff903a62d9800d0026287c15d84b5139a206c0f981f920ce1f0c3c080a7145e417434b84f904b2095c074812b0ef505d6846864b064a091415686e10d5613fc36684dd0c5a1cca08ec07f04d904267e38fc304ba090205ec6cb1aed01de05e8a1c809f01dc127804e81e339cc00c8f2c818b01c42338862809f01dc2ea804f03de10a203bc04f021203c403b811d1e9a031476d832d05b212a443a8f511e9e3ab43578302818b013c0848f31009e04240788077023a03140078d5d206605d42798f5082eb0f4400c8a0880ef0314078804f021238641598f4d038e3b6c19684a91e9e3cc403b8f3d088e05d443783991ea101de03b811503723d420e3c109009e3d340788e19056604740628379205a0c941988ead058a3d4446a87cf0f8607b46ae804103ad047602781091e4503c6027810904763c4c0628f4f01e20884330811d1e7a3d3413b8f510d7a1abc0e38d5d04d6113c12f844514ed071e79e8073003a263a08ec37701e304240278f131e62013c08481c71e7a03147a6823b05ce3b6c70c8073088e003c6ae80f1094a07f425485a5003210bc73b880b12ea153c3ce8ead034e16bc51f40f18212013c0e38f3d047603141738edb01e238647a78f4d001e35740ba8f51098211a436280191cee25d475681f3066204743ed86e082eb05d42238f30838f04240278f4d018a38647a780771e623d4408a82bb03730fd41bf8d5c818b013c08480c51e61063e00e80ca818b04240dc804f8212071c027832d07a6176c16c84a9031e031400d8ff11fde0ff47f640c5838e013c19680c50bb60f4c0c7810903cf006c7d3404f838e0794027810903cd03162ed83d3065a03144c841e5808207d20e3c1c703ca093e020813e83cb04244b08109009e071c033823b03ce0cb42ed82e70952006c7f78fa7051e0acc13c87cf20ce02a400b81f11d2a079447141e780363bca0e3c1090036071c2ed832d07a6063c4df41c7809e006c0098dac831f041c1cb412f820a285a084c10905420cb41e985db095204bc0e381e705b221d4062818f1e1a3c7479b84771d4d063e08a9033031d079e0e3812f02120a8419684a904760b9c0f38f0d1c263c7415983db1d4e198c6ab84791e65079e365812f054208ec08482e703ce0d3c0e3832d0952384475288cb101600643e88e6f105641da0f3c109054204bc331818e838f04bc150832d059a04bc150832d0952071c1278f2d1c263cd478e8ea704123cdc0f38f32849f1b2c09782a104760424173834f022a38447938f1f056608241fa8f29049e35520e3c12f13661b2c0e381090542198c0978e111e4e3c7c6aa82b304123ca4127c37f1e49071e08482a10cc608ec173812f1c1e09d415d825a825f042415083d3065a12a42ed830f07da0b6400d80c5049e1b2c7e28fc7056a0bdc7e140c5871e27ec09780c5011e071a1f6c32d095208ec17383ed0036093c3658ebb082e3f1446588ef0f090fb6331801b0a210c3e08480670036138c1db851085cf176c196838f13f60fb426487270d420b9a15fc01b1f45036e1e980db011e04ba150c2a1057e0c3a1ccc32505890d1e198876e859b13344a54109859a0d1c16686cb0211032e1cc8025019511de15a83da857f0a8400d82be87b70cc42a8876e80f7004c00b841b00f63682150c50f07b5032e26980cb054110a64c389f087b71b2c078414f896e0fbc0a785e4879712dc15d886f0dce0c941e542c580ce423436e8595058a07f424d843486e3384c00a8d9485373cd400a8dbe84eb3c3c1048f18847b008c00f8ea881e3013c11e80f11e3a013c08a9033024d096e78a8d5306fe3c5a11ec04f1c22096c078804f1e463c740278f25022a111c0078d5503ae3a942a881f300322814403880d108a1e240a6814907b619d433d86ad047a1b9c25484b712ee3ca212dc0f1009e3c7c78e811507ea049a123c54903e20cf2084c0151e3903c6078804f1e3903c602780a1802a36ca027c50b0212088413a850b0212088433080f1048e08ec027801b04ee1af4099826b1b02096c2138fef1fda3fc4222844f0141013e078801b001a36042858067021203c4110829b032e006c00b8e95009e3e9c328903311820dc426983d11fe10a6e285810904420a6c13ac5d504e90a6e285810901e2006c006829b1b010ff615a82f6853711dc819422180ce088423f84830b9e0eb2110c06709a20a6c1d685c48213088408481478082039a084c3fd01e2142c12385270036391c006801b021604240f98331001a006c7f68fef04ba1d443e487c10eee1e2c4228147029a0f6c33d867708521ab43578a3f12923fc2293c0f112cd145e02083ae87fb03c411083fd0a2e264a1fec0f108ee142c078813f002e3a32110c0410a1603c411d813f00363fb47238fa7125a09740d787c50fa21e147f741099d8225d46c040f18a160ff4298852b0d96065c006801b0e0a09dc033804f04423f147e38d7301e2149c20084a902120942295c6cb0a5514d62f5867a8a570ff4298850b048e006c0068e3b1f8614ac12e855106163f1c26084690d8a1f8437084a9055a16a2299d0331a8d14c6365899a8a5b005c74343fd8d96091c29685510a16019c4cd83fd009e065c298801b001a3f0c6b9825d0a4e)) (q (ReplayFast.packedGroup 6 0x24d20afc4af056a1dba0a5c0690ba6084c0e241459f9a410c6ef411d9f3a410c6e840fb9b1640cc6fa4087934e021c20f881b088615243e180fa8213106c8218d7c81ef0a34482904920c101fe1b6877080df0104027807f027603dc0378109002e006c702812b02890426037807b8026006c6cc406f801a005c00d80f7009e01fc09d811d00de0acc084807a80df047400b80130036013c03f813b00de052c0af838f13f602f41568fe31fda3a547f784b104ba0bdc1b385a91fe20fac2a48356821305cc0d7812b02123f8a0d7ce931d2a351c258897d0cc615241a38e6282e7005c009801b1b42030c6f5415f9d0e04ac7d3414b9ba602f46f5407b823a003400b80130036013c03f813b00f6052c20d88e1025636020a5c02307aa1e4c6f5407b9bce3a440958fd880df003400b80130036013c03f813b00de3e8c6f38e9100a635f2037c01b029601bc03d8a1d10be037c470414b801a006c27480d51ae105163658e4681bf0e3c06f89fa82570784031812a826f0c7c100412b8bb225f4090822910ca058c0ec411d8d9603da05ec38f00de176405e897c81f703ec4b487f481ef013c03f80f7027504260f08063056612c40d785a50212219206fc86501be0d9a029c38f13f621941b385d307d6014a07bc00d002e004c00d823b1c763efc6b98dd91d16018c0f08a1d1f7a12c407b8f9b082e06bc2d281cb021307141b6845681ef0e3c4fd886506ce0ab42d281f10d85037e2e9870a81ab008c3c940bd82be037c00340b9856a091203fc04100fd02be257873c813712d4238407f801a02f4057809b009e01fc06a801b1c8a00f42a0816f0a92381c05c8e3b1c9a1f243e383310f161f9c0a581730e8a0c3409b40d3855a12a44fe40b981a6381a03fc0bd015e026c02780d5003639146a184d5026a10ec3298197047603dc08e80b900fe222c4d884fd1c6a39341768e3b06f212bc57740d5815e006c4bc40bd801a02f2069ce3b0ea2392205ec0af0036350c00b8013003602bc04d8197019e381426a80d5017a381c0698e4d1c6a0f4471d40cf8036390a057c04f013602bc00d800d0212033c6bf811b83de0f9c01e4109815e026c067800d0036106c6be8d831ae604246b88123005a352c0f9833103d90426159837920562912067c681015f026c0cb80cf021202bc00d811b09620514258812b09621354761825d007a15242b3855d061616a41178ec5055a05c63a282f30dc1051611d80f7017201fc08e81f108860bb4373411b8136033c057801b023605c40f98145066207b47ed4171828a3af208dc4d5032e046a095c1f3066204ac333411b803e05f409a843b0ca615bc0b440af8212033c04d80af02360acc1bc81af04fa16943e781710a51046e084809b019e02bc00b80130036087474384b11d2e398c12e81f30662081425188f90a920ab408d40af802e004c00d8221015e09041778234848336842638e90815f02bc7324235815e3a22110c21d05660de413e87cf0f86291474b421d803e3a1c0918da08237368474d806502360d5a102c4b507b9071e3a2854912510426067809b032e013c08481490036004c0e380b91d7e07cc1988fe503db1d443e4878b025605320e3c033038d04ae2a4803c817b008c05e4109819e013c0f6801b025604247d2407f89aa08ec09a826d01ee01fc21d881509fa142432989b10d5107b6027814882ef15bc267849e8293006c00b8e928257026c027812b028b008c0a240cf8136065c0f6820513360874258801b017200f42a4884f10162034408854f0f1241c475d8fc303e628fc51a814905760c940b98fc7057a05da05cc4d5009e007c0be813501ee048c05c843b102a222c3298727019e086210ec04f07b108160f6809b009e006c7df84b11f360acc0d785a50a5215247e1825d0b5107f62d290aa81ef109c11d833d04da075407b854900fe0c9451041ed8066006c00981fd03da3ef20fec01b1f3607e67e1825d081a3f1205ec55b004602f20fbc56f116d02be01181f70ad60cbc057852481ab008c06a41c98ad600f206ac1c90ada05f406a85cd043103562b6833c817b03542b2819a8137006c04d8e470d9602f2074d03b08e5034e72184c71b3102f64ad809b801a006c05e8d8101d207e405e804f002e004c00d8fe31bd63a540328a1d1fb2026c7f6825d01a63fc43a281fd055a09220fec25d148a16a43e485490eee0d5c8468a3f067e3b02069c3dd0e0e3b04069801f02fa24cc1e541f9817a003400d8d8101d202f400b801b009e065c11d8fe31f4e24b474a83790326285413e8ec1064a1f3c1d081d520ce026c43b40e9932602f602780e9017906be25882b3035d03a636580e8829f0acc0db4109884e065c1bc8a15064a0cc475f801f02fa053c3fa81d509863fa42ba88150dc21aac27f84dc81d3006c7df84b101d2042410241af93fa11d411a881b0f8606ba05ec0bd0a060034009801b0d9607b66b984c71bb106e610e81a7806a046c11640bd837202f402785030b66003400b801b0d96065c11d8d731f863a2c20b8023074229141e48ebb0f920db43d081a68373006c02786cb1f7d02f60068013003606e405e80e903d902f60278685001a07e40328a1d017907e600983f883db37c46c284c71fbd071e7eb8de9098e35fa0dcc01b009e06e407482ce8373003400b801b0372) (q (ReplayFast.packedGroup 6 0x15419d800501a60454821811c81a73da40698f1c800b01dc02a8109032e07247e080150f5a136401181c9084e05146ef80050fbe03ac2b9816081471abc149405580aa01dc051811501c1047605080f70d8e012c00a8de481ef00546e340a3836a042408e80a31e523dcc02585ba814701dc0848055036a047410d8115208616cc0118033014608a479280f71edd028e05080a308f608cc1e68f7084373c2c7ae804b09790476084807700aa008c439886b023a086c00d8f288437042403b8115208611f415284a100363c9c6d9848b0d5e1a3a08ec115084e005408e41b582120724791801b00a90656138873c80ab04240e48fc100ee3c7402a81b5032901560848f1d03923f0402a81959ed2034e025838480ab01dc43981091f363c747e381c91f8216cc0cb80231f8621ac2b8819500aa086c7e2828f0d5e0a2c03080eb04a2034c064428b92da0a942508acc82131b2c14580770212045482181c9080904260e48109132d0a2e03b81c9051604548218404851721cc0ca83db03920cec7988fed1fde3fc435781291f4e1acc14787cd10aa1a1c2428491078237aa0c0c48b0566291a03ec6af072101de03b807d03020a2c00d86948517072400d8f22830301f403b86cb0392006c21c407d80ee0e6c0e4899880ef065c011803307e2060400d83c90d9604547088c8719063be4793842d0032206c4118e6f002a0fb483387c30eca01dc48682b312363a94148828b147e0ccc19581f300f90f260e4819b9e0200b47a6418187e2065c01181c900aa0fdc0c086cb0b6604547088ea503e63c9c24583ed0e8e0db412d83c91e510606197802303923ab47918e19022a07cc7a7848b03023c4c1bc87470b4a0bcc7a8872b03361cd439943f780360fc60e4820700960fc418c810887e3065c02a832f004607241f886cb1d763f0c71d81f31f8a0fdc395874503360d542fd83c90cb63e6c156836d11361f821fbc0231f8e12d411180131f363764020812287e3065c02a832f004607247608e471f823fbc1f88ff10e561d140cd83550bf6196c7d382ad0fc212a418243f183923fb401184b504463e9c0208123137d0fb600d80151e16048c6d94037806e3aca084c1091ef10f9e00d80151b5d0f6e14a85f50b71078e0f182c487ab1b2476343d39e7200546e143c39e5e0d3400c812b1ce90e8600d8f688733006c7e443978d92006c7fc437f804610da1b8cfbf00363c821b3c6c91fd50d6e79083518d923d2a1a6c9f51bd2004c79743479c52012c70b433f9d56012c75b431b9dfe0c4e00d8f76861f391400d8e1685ef0af417b41c987ee072416c430d9e6e003c6b140119d0200446e442f985f2006c00c8e6086070fc479b42f99d4e005c73142f78a5a3c32179c4b502250bbe77d80131b91067e0cf88ea85cf13940d9400b93d235a40058e8085b31a044a042cf9e720b360068d86858f25944bc8e12858b1f8c17c81d51b410af600d80191cd90a8613c801b024d0a366b8800d1e1909e64da8f1c84d7245413542779c1a006c712407b80f60dc213ac2751a82006c6a14275801a003c709426f84de3aca135c9471df502262db808883c70404003413983c604e2133c6c91c71097e11682c90719096e15c86de84b31b247c040df81fe037a122c34106b5073e17f81ce8483018c430423788160b1a0bdc40102f508d6274893c80ef03f403b422181fe22220eac01b130d05961a8841a81ab03fc1b340c381fa075205bc101016d026e71186c91c6101e632987a2806f012c753402d8082012c06181651ea23c8c06a8e19096a00dc75689df005a001c025804f00ca217c789813b06f228542f28577078500de25a82bb0096013c42c82050f9204ec3bb9047014e026c01b807881ab012c82189de80f301e46ae80d51b75059602581651e26030c020810903031014263841882cb030c0258f2302ca386415980410096013c08484050032106450e8e7700c604ec03b81931d59059613380c28213012c798410782ca3d3a061c04b1e623cf40618e1901f703747a740c380963cc4202841900ff0104819406f8d96386202cc1012061012e025823500de235c006801b00260902025c04f00de006c009800d009601046bf90331bd1012e00680170026006c11a806f00b2012c08380c30491012e74a804b1b010166006801b044201bc027813b00b2010407d806b01c2001c0128d4b00d6001c01280e1001a005c009801b0ea21f243d08249021205bc0f785411b0a169405b807f073d03ee0208059009e04ec00680170026006c110806f01f6092426a8181206609646d341818036004c00b800d01f609246a582271a7903ee00680130036096c1224059801a006c11a806f00b201040708d8080b3013c09d825d001a005c009801b044208d403780411d2a3e9c12d825f01f636047608deb003a05f40758059046e06041928a3520a20c6a0c0c7f5083a152422f81810aae3fc211bc237062612ec2d5425fa08637aa12dc3310ea21f143e387d10fce16ac11b831a817b041c05e425982fa121a110c041044109262998da0848b374c8198d70848309046f641af835e376a120d0331b0508d602086cb044108a66f090331af50886037801b0026003410ecdd9206635ca0f6c01b1f7907661c7813a835f40cc6ba4181856a12bc2d4417383020d32034c06903c2) (ReplayFast.packedGroup 6 0x11c78382b3060600546e0812b1dc2064c0a780b91d5d011e00480871e3202240578e1f1e6e030c7a484b1061a011c0108eaf060600546e0812b1dc20de418281f3055a1d8c12985a5064a076a057c30d1e6e40cc05740c3827e02be00a8dc081130024024cf5b00731b247944009810e00e400480491e2205bc17b4049827e08d201cc9bb001301240618039084e002423582e9095e021c04482b9021e044c09e82e3002a02bc0d98db3025604ec0c8879a815f0ae438184af0a1e03140578529160615241f7890908b60dcc244861b0e7e20ec2de413d810e002401c8049018602240878113057212bc2358015026204f40d98db3025604ec0f98a3f0dce055e8338421034504f623580c5015e14a409d85490e1e24242458dbe822711ac7528113015e04ea087c2b91e3a0314294854907de116c1b6873b0e4d02260b782c68093030c01c8009009201b408786c900e200642578eb11e12058c0ab88590b4a28a2024c0c300720024235806d057201c40248ea51e56022409d813100421e4c05040498d9201c4758816302620f4c01087928073012409e80c3001212bc235808702ba00e40ce8e111c1a0ad42b78a1712fa16940db813a833b04f42358113027602bc77c82a105ca06ca0afc16f036502be0628379015d044e15c8703095e143c0cb897d0a920fbc820841f203e116c1e784890225057638184af0a1e3c7470982b9018a14a42a483ef2082107c80f845b079e0de42f681139016085c3eb40c588d616942ec831506f204ea024c0090186021c01c813d142e16940d682b902ba0c5412d87130aa63caa01cc0c30012021c01c80478ade0e9416a835f07d6011a01cc46b0262355c78e8e130072012409d40c38012021c06281132066030a089c46b0312044c47582a104d60cc41e8815f032b260409d4189804e0442089c071001e21f2088d02f02c9043e79582311df103160048087004a001c03080c382de0b12038c98d1e3900260438009018601c4755800f069a356c8198e17096e3c8470b811302760f0c1a8407181860024043810f002a01c409f83af018a01ec6d985211b4901c6087807100da04440b189dd031211420b1cee30a423caa038c019084e01c42eb8381075e0a9c036811102ae02bc00a836d06f6072c0d981e11b65055e1e98f2b1e1239fc265886482233ac43648ea4821f003c0fa89bd10f902be05785288187002400780190186356c1a68e750cc640cc09d8e17021e0de4790410f857212dc08740c3810e0e44061815703ae04441624157801e0594150813f07ad04460be801f0ade285c19e85cb0431041e2b783a5142e055c1af40c38bae285a045c5d700ce0bd40f081c502c6262a036c1eb1c2100260438f2f01163a9c78e800901863bec010898503c601c40368ed50a42384a061c6c9009e3ce2004cf1d00122632057c54907dd022e043808b1e39002609f800881171b240888f38810f0bac0ce80871e62022c2578f4d088e041a045cf471e460dd401089850809021e1a780870116030c05781948347206c4d341958d960cac79040c39d4e3c7477d855106621b240af8f39009e3cba045c0870116081c057c6cb1d4a154420f848b1e4d022e0ce8021040e0d844c28246810f022c7988f13033a3c8c0618edb015e3d1c25781951e02269446a80870f9e10841d341959e8e3c4c76d83791e62215c1a083a50fea0ab47a6854904fa111c477842a8187022c798819d003e06547a380c31e022694043848d05ea36ea061c08b033a030c42b419581163cc40ce80af83ae1012045c34f04c611ac0ca8385027602bc2d9881b103e208c3e187810f3e1d940d186cb01150e160ce8263032a081c3658ef90366021c24686631b650b9604384210795065613184af08d60e9415682e502760e1479281951e4d0b96103819d01861b2c0d942638a5e06740eb8207048f1b2c050410f94f2091c1f740c382fa0d041d282d504c6043c061820d05c9011e02385f480730ae425b837910f61f3c814906700710e460369034870304c4018820286eb3c040278438801300246da419d833a081a1b7c6cb05410d2635189a08283141c0a0804c8173169450b4049809202e2178c5b3080d06b670682311c4102e601583410ade06b2045c4af190e3be415a876101721c7c34d906120821a641b7837506920bc41c0808a814f092c05880d4807310bc01c80a6870b0de42d9907485d70bac79443338d920cca19dcf2b0d8e3c8a199c6cb1ea502960528f1e854b36dc8198d58814b029479082a506573be40278694854b3c8c04a8f1d01420a4e03384c103a212041d14291874607de29d846c814b3c8477c804f0d2a3c8405280ad1e45029678f8f231df23c947948ed30522384425b82bb08f2355478e844704e221bc37380a51d4a0c940f881f68523010478e80151b6640cc1504271896e1dca114c46b045108ce0068d80845300140e4821b883200140e48d81001a081a011cf230026377a002c041000a04ec02a80230f26267c00a893e836b3c2c0b0c01b1f35051636581c90059047636486cb1fe504263648f9880ab1b2c00280410046072409d879300aa277a069c01b1ef1015601180410f26004c0e4851e800b01540028f2100aa00141ec407781c2385a02ac6cb000a07247f181c900363d1a016c02d00963d32002c0770212))))) (q (q (q (ReplayFast.packedGroup 6 0x26146d98f2504123ca40518f26819f015406781ec820f00ac3cb40cf80aa0aac02082a107ea144a051c493014501560868055056a033c70a8f3b0d963cf402080c51e5a003c6ac80f1002a150402e8321027236da062cf43043203140f7405d804201740bc825e819f0154067804105720ad402a810d0d96041c0fa82330e1e13d2119c2470bb213ac4d441f589ea006c09d8fdd0d66035c3ea8ebd0f420b0c00b85a508a9041e15c8055046600843c9810d00aa0ad43658253027607d4801900b05e6041c76541f583ea0afc00d8fde857f12d41798223020e3b32129c2b500aa094a15cc0550435028e15c80a283eb401c80281f504450ad60208055056a3cb43658f3d0baa07bc18842b580aa1b2c10d813f0306091a131c3450b3a080210dc01b0026379a02ac0410392098c02a86cb0435098e0e486cb04c63cc415a83f508090ad60e481311e61098e36581c904c60fd44e74263839213ba0dacf33002a36f2086c041021a06d40f68f1e836b04340da826305570014150410d808204320aec01b002e3a42086c10d02ba3c3c0e4868c82bb057479681310fe200546db415d8392098c0ae428b82be39f213ec1c902b9098e0178436848f00346c541f5901e3942086c2470026098c086802f0d9607d44c28dd6821b091c0098263021909c62ed832d038a18ec071426384c6096c017812302c9098e13182658d9613ba131c6cb0fe237d212dc37f0009094e00d8fd681cf02f4073813a848f004c0e48247057e0724091801b1bcd091e01081c90467006c0068d7c84571b247674189808208ac0c48027205e144a115c189004e3c7481780a0831302540c48089084a0124013822b205e08cc009801b02de37c2119c089004e40bc0f2834c8457062421280490026006c00b800d0491062602086c90456062481982318036004c6f9422b8082062481986c907a508660af8f4283cf08340e141bb837623920d8c6c92001022604483770362079c00d814e83cf08a47f141b181120ddc0b0c00506dd02260948041011210940d84089811204644c98089023213d4044811903ce2394044811902c2086400d8ff08433086400d8fee8433004c257851f051e006c10c813b06f2429c24282330f4e21cc1e082a28433006c147800d12ce36040348fed090a02163e58085134d058600d8fe2811306c421286cb011223941b881610432006c7e342198432006c7e24219851e006c15088731f861afc3579033051502260448f1e842f0e1c13082950e61081600d800d1afd06c602081b083fb057c7ad41bb804e0b743af81a909a627ac0dd86b906f907d61148fb483630d240fe81f50362004c19b41fd8736006c35141f5804e40ba0d8c0131bfd04660448f3c81cb084c2ee405d823206c4132805d092a166407241eb87260ecc20441e38a9a14720edc01b1fe5075e07588a280af03ac02b41b786661a520d6c6c92019068e3648fe0833b00346bc419b83223f34364900883231b2c2fe415f8d12057a0c1c0211309057e0af81c902cf0124078415f90ae1b2c4d7415d8d96053a0abc1c90159053e1148f46827b0124087c6c91e8902b67a280778d923c7a024c04100ee3ca40438089009202f477080ad1e923cdc181830d002a03846e08e1f00ca1fc4258826d1e0e3abc19881f311f2199c1568549050e07f429440af8b4a1d8a056c089010e1454024c04900ef0104043808902ba02b403b80bd08d604ec2578273015e043c1f682a11df2007400f8e111d4a0aec1388157147d043e043808902ba02b403b80af017a11ac09d84af029e043c11585a5142e057c09e820502c705bc0c2410f817a11ac09d80af029e043c7818205027b05bc4b2410f88d6053c087813d00ca001c00f815f82de0be209ec13d00f502be0988021024605bc0ea4077811202b4043815d0082003c00c80bd01ce060c1a68f21027639d477f8d5b00ca038403b826d015e0f7475540ad815a0574044815f0112057405686c9003205bc73f40ad82ba0064044816702ba021c2138183014a021c044815d0306058c00786c907a63d2c7108f091aca075c25b8eb1015a0f74771418382620084091843713e9058e0ae80190112058c0b3c10105cd058e043815d001e038443e415d8082021c04480711e3a051c79780bd1daa0574709816f058a0b6403282a702463bec00f82051d4d05760a38f2f029f0384087c16f05b10416082839081130bac0208207010e022408789a11e8e066c103800f1aba021c202805180ca1c14028828707160e32087c0731342013c78082a7083102260448207010e1a8c08786cb1c22053c79082f1080e04ec2d2801503660e3c4328db2829f003c6aa82731d4a007c1f6413d802a0f9c4fa81d502ca0b946d2410f80e6013c365810f1df1049e2238f24821f0a9c1504089810e022408781271e8e04a40cd4127809e04a4780410f934202261038087021e1b2c79084af0d2a049c752855111960224405813b103a21741c789fb055a1a6439d87270b4a192479341279e4212bc0938ed30b6608ac7924127804a08344fd865d05a60ce40b38183024d044e19c822c821f021c36581290655030e50982ab14da100c1ca40b98cb219442ee40af895e12dc70b40898b664102043c0950011011e00c84e480130024794808900123cdc78c8087015e387c0618f490962) (ReplayFast.packedGroup 6 0xd1c0f7803d1c2616942a48079891601be074864480db0084036403792a20086010803700de3cf40008f0100f2013c0a74079804201bc4d040718c9e01e2037c0010d6200dc4a586a3009e058202ecf35001e358201bc021000200dc780802d9342013c0168f46806f00043588021006e06dc258804900ba1b2c03785a5022e0db47858f1d03023c9a02ec049004200dc0db846b00ba01be3a284b108d6109c23a844b103615243e18174806f00dc027852e806f109c00080370149017e1c1828480bb16942d981d9022d00de1998021839200040108efd006e013c7a286c9039200dc000804788d6029201bc06f039200847878f2d00023bf479d80371e3e3d0424580471e8601f479f4047839202f476b8f2d0a1e03c400a800f09aa36dc6ac846900ca1c143208051066207cc0d38401030e0d5c2a485670aba053411787890aae03d43e3805f047e05c201bc02102ad00be4a980e2804301bc00080470042013c28a8ef68043011c037800100423c34797802f1e3a01242588efb012a05dc01b833103e6071c3334021808e025402e8071009200546dc8019001e11a403287051cea00842a081b880e3046c00c81fb01ba39e202ec06f1e22046c17b404780e2011c02e807780920254364808280bb011c23581c900020292023c05d06b6046c023405d8002072402e80a480df0724000806f0092086477e80771e8a013c79d80c51e3d01de0e4850f007a3c7c2b7843f00a101be0e4850f000201bc77e8f2d056601dc0208f1f01e200540078db71ab204ac76b837903262854028823d064a15bc0be816c80ef07240378f45039201dc037c00100de025404c80811e423cbc03d82b300320d3473a812b02ee04ec0c9833e8103025404c807b056612c40408f1d02ee00dc1988305032a1dba040c2b3012e122c0408909103615243e190372119025e08d81fa80f73bec7828eff01ba3c0a037c00100de01ec3648f4b012a020e14983d280f70724052406f80ba1b2479c8f5901ba3d5202ec06f1e39014675681c91d5100ae079824a804718c410f4001805600040288f2100ba3844011806f9e4a0374793405d8056000478e40518056000478e8115026200540c18db28003020c015800100de01440118049084e02544b2805d00f5020e098805080df0004015806e80a300040158e1280031b24011802b00a2020c000898d00323d2c08d8e7e8043356c08d8d448003008c01580490106014404a80a30002008404b816505b2172c260846d0a761122051c0e70d923ce41e9801900ce028c73f40e782ca0b64080898480a3008c0158049010603ec098802101ce0144164884c81cf008c0158049010603ec0738427012a043406b8745027204ec25881310042006402485fb02360ab415e83051cc104e6011802b06aa0122086c019026227d473a805d80ba1504190813881f7020c011802b0092039c2138f2f0962046c3a280d705820b6417b82f9058a008438785fb044604ea073c0230056012404a80988107008c01586cb040e020c04a80151b76060c09840839e9a03ec7a340518bb2085c08b402b80a2257402880170026006c01580210046109c03d82c718221b2c3648e471c9e1c3c05181010bce00f40f7810d1c1638d47258549010616941b28e49061e0de4359828f2082139c3e787d50c16393481487a1091e10c421981a500ba1134256839d056d014600b801b0056008c02885131d16039c051806702363efa073c0170036014474585130056008c7e0810d1f7e010407382470275039e010819705e207d475d4051802e004c00d802b0046039c10281490d9208cc387813b023612c400b801b00423a7402880d705ee398c74c81a105e60ab44268e9a8467046c6d04149803600840a4834d0bce0bd47d2813b048a07bc7f38ebf0b4a1acc3e982c284470ab4182420580360474011802b01ce081400d8427046612c43658fef12ce01447d382230082091c09d86b30faa411c23a85a5022e1ccc1dc805c84473fbc7f882231fd9091e01082f48467006c15740e7802e006c015823301ce09340c18101048d09363648230848f1b2474e40e7821a006c00b85d50026039a119c02b004602540c182058d96273a073c1ef1b4102662ea809880570a8400d802b04ca0594340812b01cd073602081cc805700ac15041d185220742055c0410a5100ae05582750056008c11982650d02046c1024233801a006c104837904ca05943408101007a15241f782931b09082600d828c815b1b247d640038002000c1d7402b84ea003400d8681015a00ac0008023033a04ec1048165033e35fc0f984b102de361416886f908d20a1c14a836d049a1d8c1b485b70dba0b3a104c023033a04ec006801b015a00ac0cf8d7f05e236020cec01b015a000c0008265075e039e36482ce815b1a040b286cb0bce13ba017c09501cd008e0178023015a008c01781c906760724011802f0665008e011819d03d907d60be83a50682130a0cec6c9005e008c00d8fe082f3150405b410d8082060a04ec0670139033e36480131bf5028e08082a680ab033c7e4402380aa0724051802302f20014086819c82f30724363819d00ce0eda011c0a300aa07243638022821b1b1c05140cf8d8e3f02051c055005e0e6202ac02f0036072408e402f821a01540678e111e3e0aac78e8115005e)) (q (ReplayFast.packedGroup 6 0x4840c481e1044200f40ad817903de018c02180930502121407f834506c60724083816713520c5c144803b053a00cc2d28549004209cc02f822d078e0e240bd803501aa07c40d380190ffe016c3de87bf2052411c219846f1f95016e00d82391f8500660f785a5007a152403a810b00b606b408d80190036393200cc50f0d9212bc7278e5d003203aa0d6c1b3035a006c72241b380363fa20d6c2bb063a12dc1858989160a0c9c12b881680b707244b881ad00b63ffc15d8664835b27340d641a783920c6c03c811b094d041e1a2822106c604840f0806301fe041c1258465034a141c0e282990a49041e0f081a7020e089c05b4107834e07840d98107016d06ce0d380ff044204840e4803102b614920a7c09104f6118c28087d50d52411c0a78474834f26a407f834507760784031903304da432c1c98022834b05540f080630496059c05888472146100c15841a1893a05f20cfc5dd01c5065e10f9033081d05f60f0806301260c1c232416983c2018c07f886501aa18c42ee86590bfe1804110809302aa010c207416781fe018c1258043000d054e0f080ff00c606341a1835d06b20802011c1cb0046070a0a7c14f1f0612d47c3414f896e12c47c74145832a050e0248efc827f012c0f140198d5e116400c8e5e813700641338e3280f3026c00cc001008207240958e27027e38a40a1801903de00f471785a50a9201e471641438256389200cc12b0032380a09fc12b027e365c00a8e248257012c010412583760002034c0691ec1047e183890682330d644a141178762000208ac04b009e00a47884095937200a6014810d0096008404a8f0d002a36c4819800f1aa5043602580490042040616b810309bd00a6014810081fb051402582a88053012c235827d009600a4010806b00961c0c0b380c700421b2c08c8059001e3562014c04b00421c0c344802909be0b5c07e8289018e122c3a286e10d561ab425488008203012c381806908d609f207ec0211e8200a47ab40eb84ba1a0a06ec04b0d961b240ed40c98096006c16640c79e5a012c7f040c58d96011a04bc01b021901a6787804b1f65007616b839f10a6032c26981a907f60074375405b9b123ebc1d48ec8809b1b24023401f9d6a07243658eb88007000c0e4801f0d9600346b5401f800a0cbc08b8143022a0962001c915030a0654026800312ea007c3658066803f03f40be801f029a04842b7812f0b9a05a2001c195009a000c36586c900b6019c0958e311f22046c7c440679f163e147ca8f791f260374715405b80b604ec04b818f00ce046c7c74067896e046c7c68eb71ec611840d04003832a013400180670d961f747cb8f851f2a3de47c981251c55015e080846d03ee14fc11783a312a5000e0ca8057009a1b2c364805b000601a202dcf651f2e3e1475c8ee70a4238aa02bc04113090136030801d01d604cc02b80c5009a12e4191904f042a23dc26d84fb0a35013606280eb003a01840cb814f033e083402687a700b6077c47b849c818b03ac00e8061018a413c063863b09b6198427e8224818b0314064405781d6018408f817d00ae054c0cf8323209e13f410a84da833f0bfc064414f85fa0326075801d00c20b841ff83eb054603240a787a6823f007417a811e829f23dc443411f823e40ca062c41105fe031208fc14f04a20ffc2008403023d053e0cf82e107fe100408fc2a304d2047c0a7419f803a018417e81cf01da047e08f8056832f08dc17083ff126106560a38129825200020bac00d1acd051e0a383a082c707241148f8a828f034c020825b1229034e0b1831302ea034c0a3818281a705d4365851501a50426365810882c7058c00d8f7e82c7058c0c7c01b1ee9060e3658f8482c7058c36580d282eb1b24034c01b1f01011e0348f1d008e045401090430141049e26982cb0d4d0436010800f002a0a92023c17500363c7c0238069803605d2033c101005f019c2eb81e1011600ba023c23b008e05d40c18f2100d206cc0938f230d46008402482a1031e05f402b8255021a3c920c7c1b31da6049c79185b31d4a3c942a88447140a0cd440684230a31049e0108061020240c4150406982ea060c1508021036606247918069090a049a0c4c1e102a2089c0bc4183814205d2093c127066906060ea903313d105d60ba802103f238ea0a0c067028105d60ba8f1d00ab012c02a400980123cb20bac99f0a1e09e4270903282db12c4408882309ae213a0b0cfe10d923ef20acc4010069055e0c7884a80f73ef403d8d72829f01841a5414d92ea0526136812f0ade05240df833c829304bc24f856f097e27120a0c4c10202074207ac6d70ddd00d601a874901ea074c352413983c2018c481886482630ab40b8822e823b1694097411787ea0012079c0f3118d04362238745021a0c9484684c50dd9043612181590f821524422853482071b840b888cc81f7083c06a40f5806a1aaa079d065145d03a61c48201030e08b2073c3890459031600e81d6817b14340da4055823a0152052c10303cd028e33081408117040c045409984620f4a04bc00104ed02261d5819e81070f9c1774057803a015a040c06d1e0101f60c4800080f711ac002406d81120002032c6010bc203fc10185dc80a703fc029403780ca0bea010c0211c3a00841638021006e386403681c91c2a386c0008e0d009e) (ReplayFast.packedGroup 6 0x1040c040978082025a060c04102d902fe020825a8173010408840b1808206ba053c04104910296020821c81470104818409f808210f204ec0411115025602080e0800f010400340938d920232021c0430d62006c18c409181a6050a046cf8100363c22045c04105250216036814480e304ac7274065821a03f202fc15d01e1016e0c9804680a701041d440438a1e01b201fc19b00963cf201dcf11012a3c2a01bc04b045500d602583d4805f3a8c03e80508057020c0048184804f009c000402383063daa00cc0471ed5002607f806303c2006401580090496119401a802f007600fc100803702ce03540e2820b096603e4021840107be008a021c03f001208040b3824b03c203fc01b8035005600bc06a84b301f221d40f5403f807600bc004803508ca092c015801903c2018c07f80530c02082c117863101aa07a4255840302f600fc0b3802301f100fe07f806303c200bc0158053001200d401d84650c0208bc31880d509560634317824b077e03d4110403b81d200fc06a8019005e0024232865104c6014c01d8064807f00fc00c802f00121194328826300a60194125802b0956100c2a182410086088201fc26300a600fc0744053805e00ac07f8865076604e201fc5a304c6006403680ff03c2027c0b981530012194401784650056019405384ab07c61bba017c00908ca00bc2ed80350c021272017c06303c203fc0e2802f006d00ee1b181a4806f002401a846504960d1410082630c0e059c1178213042203e420890a2805f018c0f080ff038a0024017822106c6069417a402f80c6078407f81c5001200d423286070a8608bc24e863b0659008e81980d12145002601590cd0056078403180ff001200bc01183b5072609c401781e100c603fc0048019005601b4144802306da0ed41c9812b007e121418d80370b4a038c327803b093900fe01d800903c2018c07f802f00460ed4049817d082a08b43c98043026d00ee004801900da078403180ff005e008c1da802b072604ac1b682890ca6038c2d285db063600dc242817d054500de30588fa805f00240318663005e00dc1de803e806f014c18f802f00120784116835302fa08441d6866303c2018c01b822f110a00ec110403780420064036865b006e04ac48a40378056006407f803680a700bc01fc2010077055417a40378bba04e2017c85f0cc600ac00c806d00120b7c14481e100c603fc06a81c506da0ed41c985a50bb61c6c2e485d302560c6c0178263045e039c47d402f863e002400c806d01aa0ed401583930256018c0f080ff038a176c18d85a506da198c010822d060e0244104400980c603fc01b83bb001200941068119045a00fc08f400980c607840048037005e03bc04984fb063e00fc066402f80c6078407f8009038a00ac81980d503d617242ed8053006d002607f81e10426002432c8545032d0026109801900da03fc01b9043051200ac0f08063007600bc02d822f01de024c18f848509f6141401f86a70012012c00d80850635002602480970011016e01d802f006e1984029c02b0342434a017c0ff005e261201dc213003201b40a98037077603fc01581e100c604e42ee89850162024c1d690d30a860c2411081270e96114a01bc0ff206600ac0f08037052e125a01bc3450a8a098c100802b03c2018c07f80a5041a05fc1da8393038a09840a5817d014608ba017c0c1065900ae01b803b040200ac06f89fb0e0a0c7c169402b805e00ec110802b01160e241c1820103c2014c07682da80a700bc01d82210056022c1c4838304020a7416d402b805600ec1108037005e00640f0806301fe2214038819e805700ec100802f003203fc3c9805f02d20e2418f822d053a00aa01dc02f003203fc01d90330f26059c0c3805300be016c0b4403b806e00bc00c81e100c603fc01d80df00e2038c2ee80b9110a103a045c01910ca03542ff80e4807703fc01d89fb071e035405f8122807703fc821803700760dac0a9802f0032078404580b9081e283c2ff85dd0c5e1bba045c0ff208600dc01d808b053a0a7c1b58153003207840318865038a0e2413f8213045a0d8c0c58345011a024c07785ee811b15e40cc89730d4e1d2c377408b806e00bc0f080ff08ca00d424e86590c0e103a01dc01900d900de00c803b00da00da01dc03b0402022c14e829f05b5022e110802f08ca00d40de4037807607840bf808b070608b414e8469049603b401b408b81fe03540aa812280770e2407d402f83c2018c07f802f007621940e28329101226ac1f0849b0c7608bc1a9821e807700bc07f898501b6018c2e8808b03821e3c14384c9053e1c2c1f5822d007604da045c5d101fe26140f0808b075202741a983ac811703541c480ff0cba00bc4c2808d129e0a74000822d011600c4209818b01d3150c110408b81aa0e2407f865d011a253c14e808a811b03541c480ff0cba00bc13f824b08ca0c0422e808b845a0c7c074402f81fe036c4c2801903c2018c4de8227013a00bc105808b01aa0234059827f11b50236046894e811702fc2a58a6c805f03ac0e2401983c2018c07f812100320fa42eb802f011621940e2815107c207ac075c0c1101100662a08018810b3dec7bf8f7d010a3dd2073c14f04ed00ee0bf815501aa0ed401d805b853a039a01dc3b521960e4a01ac24b0a0e119200cc1890002))) (q (q (ReplayFast.packedGroup 6 0xec003800b01ae04bc2d280350032010443a8ee8806b001c00580d7025e169401480411ecd0066003800b01ae04bc2d280350082006402440418d9207fc017403586f2002c06b812f0b4a00a401a8725010d00ee00580d705de01fc4888048800f00ec00580d7004a001c0308dcf002a3dfa01dc04900960e5a01bc0291ebd009e36480c88023046c0c2400b802201f4005401f81160022005c00b003e00440e48001004e0f146db402b824a0022005c01f0392002a00fc0110002009c0e483c50435004601481c90076010c00f8011005600ec0228041006d011602781c9021d00ee008802b003e013c03b86c900760cc401480451f5a3fd422083f31fed0116008802b009e006c03b403b8052175c01d804f0d92006c00b8068807700840d48086805700ac04140358d9200ba019c029006a3bda015c011049e024a008c02b0022072404b8f74805700cc008801f007600ac020c04b0662072404b800d1afa01fc01481c901b20102015c0110392025c015403b802200de0e48097043600aa019c011005207240214011802200cc022403580263712019c011006600a400d8f5e80670044014803b022a1b2400d8fac8023004400480490d9200cc01a807f019100d6025801b002e016c0348ef480671b24024804b046100c602c801b00410046018801f00120c6c01480331efe35a40b784af002201fc03c82ed01820bcc3bc87651dca02a443d8a0d00c602341b681f10bb20732019c0290036021a018c00900520034043401f8112072400f80971d79007e03e826f003e008409586c900363b1a00fc01f00fe04cc1a6402f86360794046401f803e11ac017801b00520024043402f805e00d4753402f8066007e0e4850f003e0724287823b006200ba00fc01f006e0142018c01b1d7900ae0e48f2c8033372c03f800d1ad9002600c80310056072404b805f1e5a002410d402b80fa017400d80170056019c02586c900d302640048e9c80cf011c7b4405d8042054416c800902c900e60238ef8806701f47594031806200a417b4031803200a40048234803304ec0188021000200640198039008e0e8201cc0210072016e00d805b0d9201c202dc01b00960acc02d83d480730de40008277063612c40c2826f03de07cc057403380620004010801b0065006601880010052072400c80690d923e7200cc1c90062000409d80390031014e01481c900323e7201cc0010052072401c80438d9201a201cc0010392010c01c84f11ee9010e1bc80010392025c020cf75142a390a018c1c900620b7403e804302c201f401cc1c9012d00c602c80390392025c09d8039003601140208015007a07bc2a485670aba1694029803100fe02f46dc862300dd00c6044803100b604c42f1405380ba01fc14d4045805200ec77b4039827600a401c8f1d1df63c347538379066240b4156898d0087027c0b887450fc206ac117855d124d00e601980590026012c0068017014e00f40f785670bc600c4026807f1be500ce0148f5f1f36012c05640298052005c00d8005006611ac02186c90192025401c4043808600a400b8013001a006c01980a51d16046c71d40438052003400d8033000a072406386c900f500a60218f1d008600a4002810d1319010e0108041004201ac051816500520024002802100920e7c03582d70e9a137c0868159072900a6002803304e6072478f8029021d00ce02280530066008402180488067014c03380330116144a019c05300ce01140028033007a152400d82a102663f0c7e38e3b04ba0c2a033c0530d92019c00d8005009e01147278ff504ba005c74e8099007a022c2a4830b1ff1019e029807301460672029c0530036014c033800500960d9a033c3d900a70114024802109be0b5c79086c902063d2a022c1c9008a3f2c0028f3b009606c2022c053000a013c0e48045027a3c7a022c005009e0724022801b0345014e0458043000a008402780530392033a029c043004201160e481ec8087001402784df073e0b5c0ab84d301960ed482780c28073001409581c91d3a031c727811b1fd500ce002804f0066005c0af803903f900ce002828b0096006c74e86c90a460a2a018c53f1276181405b4005800a01b401380430bce001403681c9022e01f40ca8db7001700547964005805600cc0028031063604ec005827700420bc448a808300a609ba005c045011a002c00284270202021202cc26b00fe020a022c6c70067002c7b68005084e0244002800b006200cc16b84df1eda040c0844033884e019a002c0450d6200c40198005008a1b2c0ba4045806600c40b140338046002e00581c91dfa002c0e4818e8017002c019826a8017023c13b806b0016016402282d709be0274081808c813b1b246b3400b811e09dc04a800a811f0614018811b063501160e48144806300c4021c129030900c609480730086145c0468031008a015e3648f68808b1b2407b4031808604a4039803100b200840a081468063002402185e7039204a4022829d053e023c25280b500ae00c42b7849f025a02740b583e50225027619485cb013a270a02bc043011e077402b408f8086011404780ab020a05e2055c0430252126c24c80730bce07240188135074610d405540458012179c0398517050602cc3948044816702cc22e80ba8087010c09480cd9ef2010c00d80808083) (ReplayFast.packedGroup 4 0x3cf2003c04b0002066a001c003000e3c7c002804b0321001e00080050d9600fa001c001007e0012000c003001a00040148007011613a2003c003000200a4004856f007a0bda001c003001a011c026800b000e04ac0138017003608c40a68e9c80070054001800704ee0004009808d09da004418d40138026000c02b40158026000c0e48f748027006c006c021000f00340148007127a001c01484e9001b004c006804b000e013404c4013801a011c364800d008e002c0038001002605dc6e14013801a011c0058001002a05dc79c400d800600340038012801b001c0068007000600646e4801b1b5d006600c800b000e007c00186c9005e04743084019800e007c005837910ea006200fc003006500660018dab002a3b92009cdcd002a3df2006c0031ed2000c07b4007878a009400f80008007035c0158001800607240038013003201d478f8001001a02c200cc007000607247de80151bb5004e003800300a5001e001800b039215bc01e805e800701f401480870032001c7b480030105001e0098019008e001c364804b1fee3fd427b8e4e802700a40438035003201f401480370096004c7cd403580523ea400cc01b0091004e12e800700521b2404d8fad01e63eea003c00b004a001c024804b0036003400b8013017204140a480a6800f)) (q (ReplayFast.packedGroup 2 0x355405f8002801b002400d802100d6028c000800f003618a2005c001000a002c06e800100420074006800112ad0036000800500ca0cca005c01b0042355403f80a0801300241a780011e260026000806d027e001e000800511f6001c365803100cd001e00080cc8007000403680230002000c0038f0f018a) (q (ReplayFast.packedGroup 1 0x403640058002000c0368039000200143658080800b0014000802c800b0314001c0010006002400280550002081c001c00f00120034005801b0092) (ReplayFast.packedGroup 0 0x18007000a000406e4003800e011c0014007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32435 : (runProg 6 (evenMask 217) (s32435,get4 s32435 0) p32435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h89 h114 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s32435 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7775,(R u65 Z24 65)⟩,⟨Z742,Z5260,Z742,Z742⟩,⟨(R u96 Z1644 96),Z6072,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z7039 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R (R Z1090 u81 81) u117 117),Z5389,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6356 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2750,(R Z7217 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z4942,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1235 96),Z5558,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6572,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7494 u82 82),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z595,Z5091,Z595,Z595⟩,⟨Z1489,Z5787,Z1489,Z1489⟩,⟨(R u48 Z2248 48),(R Z6841 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,(R Z7596 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z777,Z5287,Z777,Z777⟩,⟨(R u2 Z1725 2),Z6168,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2407 48),(R Z7094 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z310,Z4775,Z310,Z310⟩,⟨(R Z1142 u82 82),Z5432,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6398 u82 82),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2833,(R Z7282 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z488,Z4971,Z488,Z488⟩,⟨(R u122 Z1352 122),Z5665,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2122,(R Z6632 u116 116),Z2122,Z2122⟩,⟨(R Z3154 u121 121),(R (R Z7514 u82 82) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5144,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5833,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z6907 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3447,(R Z7642 u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5330,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6248,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u48 Z2458 48),(R Z7124 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z344,Z4874,Z344,Z344⟩,⟨Z1175,Z5463,Z1175,Z1175⟩,⟨Z2006,Z6464,Z2006,Z2006⟩,⟨(R Z2890 u118 118),(R Z7355 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z519,Z5031,Z519,Z519⟩,⟨(R u123 Z1406 123),Z5714,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 Z2172 122),(R Z6734 u82 82),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3235,(R (R Z7534 u82 82) u118 118),Z3235,Z3235⟩⟩,⟨⟨Z660,Z5192,Z660,Z660⟩,⟨(R u96 Z1559 96),Z5871,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R Z6955 u82 82),Z2326,Z2326⟩,⟨Z3498,(R (R Z7690 u89 89) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3824,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1005,Z5363,Z1005,Z1005⟩,⟨(R Z1866 u98 98),Z6304,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2481 112),(R Z7174 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z374,Z4925,Z374,Z374⟩,⟨Z1196,Z5499,Z1196,Z1196⟩,⟨Z2027,(R Z6532 u89 89),Z2027,Z2027⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7407 u82 82),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z551,Z5068,Z551,Z551⟩,⟨(R u96 Z1450 96),Z5748,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2223 123),(R (R Z6801 u82 82) u118 118),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3322,Z7569,Z3322,Z3322⟩⟩,⟨⟨Z702,Z5213,Z702,Z702⟩,⟨(R u96 Z1601 96),Z5994,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,(R (R Z6986 u89 89) u116 116),Z2344,Z2344⟩,⟨Z3533,(R Z7740 u98 98),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3644,Z7781,(R u2 (R u1 Z36 1) 2)⟩,⟨Z748,Z5264,Z748,Z748⟩,⟨(R u96 Z1648 96),Z6100,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R Z7068 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1095,Z5408,Z1095,Z1095⟩,⟨Z1929,(R (R Z6360 u82 82) u89 89),Z1929,Z1929⟩,⟨Z2787,Z7229,Z2787,Z2787⟩⟩,⟨⟨(R Z455 u89 89),Z4947,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u96 Z1242 96),Z5583,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R Z6580 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3109,(R Z7500 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z606,Z5107,Z606,Z606⟩,⟨Z1506,Z5801,Z1506,Z1506⟩,⟨(R u48 Z2255 48),Z6848,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3427,Z7604,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5303,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R Z6190 u89 89),Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z7099,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4802,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1146 u82 82) u118 118),Z5436,(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨Z1977,(R Z6412 u98 98),Z1977,Z1977⟩,⟨(R Z2838 u115 115),(R Z7311 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z495,Z4983,Z495,Z495⟩,⟨Z1363,Z5679,Z1363,Z1363⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6656 u116 116) u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3158,(R (R Z7518 u82 82) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z645,Z5156,Z645,Z645⟩,⟨(R u32 Z1531 32),Z5851,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,(R Z6932 u82 82),Z2305,Z2305⟩,⟨Z3454,(R (R Z7646 u98 98) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z968,Z5342,Z968,Z968⟩,⟨Z1822,Z6260,Z1822,Z1822⟩,⟨(R u48 Z2466 48),(R (R Z7131 u98 98) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z348,Z4903,Z348,Z348⟩,⟨Z1181,Z5470,Z1181,Z1181⟩,⟨Z2014,Z6480,Z2014,Z2014⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7362,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5056,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5723,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R Z6765 u82 82),Z2189,Z2189⟩,⟨(R u123 Z3255 123),(R Z7542 u82 82),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z668,Z5196,Z668,Z668⟩,⟨(R u32 Z1573 32),(R Z5930 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,(R Z6961 u98 98),Z2331,Z2331⟩,⟨Z3505,(R (R Z7696 u89 89) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3829,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5368,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6311 u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2485 112),(R Z7192 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z379,Z4929,Z379,Z379⟩,⟨Z1200,Z5505,Z1200,Z1200⟩,⟨(R u48 Z2032 48),(R Z6540 u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3044 123),(R Z7417 u116 116),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z560,Z5072,Z560,Z560⟩,⟨(R u96 Z1457 96),Z5752,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2228,(R Z6808 u98 98),Z2228,Z2228⟩,⟨Z3333,(R (R Z7578 u89 89) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z719,Z5225,Z719,Z719⟩,⟨(R u96 Z1605 96),(R Z6006 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,(R Z6993 u98 98),Z2348,Z2348⟩,⟨Z3560,(R Z7744 u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3651,(R Z7819 u116 116),(R u2 (R u1 Z40 1) 2)⟩,⟨Z763,Z5268,Z763,Z763⟩,⟨(R u96 Z1652 96),(R Z6131 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3885,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1104,Z5414,Z1104,Z1104⟩,⟨Z1934,(R Z6368 u82 82),Z1934,Z1934⟩,⟨Z2807,(R Z7248 u98 98),Z2807,Z2807⟩⟩,⟨⟨Z472,Z4951,Z472,Z472⟩,⟨Z1255,Z5610,Z1255,Z1255⟩,⟨Z2084,Z6602,Z2084,Z2084⟩,⟨(R u57 Z3117 57),(R Z7504 u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z614,Z5127,Z614,Z614⟩,⟨(R Z1513 u89 89),Z5811,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2269 112),Z6865,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3433,Z7611,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨(R u112 (R u96 Z823 96) 112),Z5308,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6207,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z7106,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z331,Z4808,Z331,Z331⟩,⟨Z1154,Z5440,Z1154,Z1154⟩,⟨Z1990,(R Z6426 u116 116),Z1990,Z1990⟩,⟨Z2843,(R Z7319 u82 82),Z2843,Z2843⟩⟩,⟨⟨Z504,Z5002,Z504,Z504⟩,⟨Z1374,Z5704,Z1374,Z1374⟩,⟨Z2145,(R Z6676 u118 118),Z2145,Z2145⟩,⟨(R Z3181 u58 58),(R (R Z7524 u82 82) u98 98),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z650,Z5177,Z650,Z650⟩,⟨(R u32 Z1535 32),Z5863,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,(R Z6947 u82 82),Z2312,Z2312⟩,⟨Z3460,Z7653,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z185,Z3799,Z185,Z185⟩,⟨(R (R Z986 u81 81) u115 115),Z5347,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1834,(R Z6272 u116 116),Z1834,Z1834⟩,⟨(R u112 Z2473 112),Z7138,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z352,Z4910,Z352,Z352⟩,⟨Z1187,Z5479,Z1187,Z1187⟩,⟨Z2018,(R (R Z6496 u89 89) u98 98),Z2018,Z2018⟩,⟨(R u122 Z2985 122),(R Z7398 u82 82),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z541,Z5060,Z541,Z541⟩,⟨(R u32 Z1426 32),Z5731,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6793 u82 82),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7548 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z676,Z5200,Z676,Z676⟩,⟨(R u32 Z1577 32),Z5963,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,(R Z6971 u89 89),Z2336,Z2336⟩,⟨Z3521,(R Z7704 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3859,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5372,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6322,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2647,(R (R Z7205 u82 82) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z385,Z4934,Z385,Z385⟩,⟨(R u32 Z1212 32),Z5537,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z6544 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7445 u98 98),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z564,Z5077,Z564,Z564⟩,⟨Z1476,Z5764,Z1476,Z1476⟩,⟨(R u123 Z2232 123),(R Z6819 u98 98),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3341,(R (R Z7583 u89 89) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R u32 Z1627 32),Z6032,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R Z6997 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3589,(R Z7750 u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3661,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z772,Z5274,Z772,Z772⟩,⟨(R u96 Z1656 96),Z6144,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R Z7088 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z299 u66 66),Z4763,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1119,Z5423,Z1119,Z1119⟩,⟨Z1954,(R (R Z6378 u82 82) u116 116),Z1954,Z1954⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7252 u98 98) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u2 Z476 2),Z4966,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1315,Z5649,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),Z6616,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3134,(R Z7508 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z621,Z5140,Z621,Z621⟩,⟨(R Z1517 u89 89),Z5815,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2279 112),(R Z6891 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3439,Z7617,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3735,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R (R Z905 u17 17) u50 50),Z5318,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1809,Z6218,Z1809,Z1809⟩,⟨(R u112 Z2435 112),Z7117,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z335,Z4825,Z335,Z335⟩,⟨Z1164,Z5455,Z1164,Z1164⟩,⟨Z1999,(R Z6452 u89 89),Z1999,Z1999⟩,⟨Z2866,Z7325,Z2866,Z2866⟩⟩,⟨⟨(R Z510 u66 66),Z5018,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u123 Z1396 123),Z5710,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u122 Z2165 122),Z6700,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3208 u118 118),(R (R Z7530 u82 82) u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z656,Z5185,Z656,Z656⟩,⟨(R u96 Z1549 96),Z5867,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2316,(R Z6951 u82 82),Z2316,Z2316⟩,⟨Z3465,Z7672,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3817,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z991,Z5356,Z991,Z991⟩,⟨Z1844,Z6280,Z1844,Z1844⟩,⟨(R u112 Z2477 112),(R Z7153 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z360,Z4921,Z360,Z360⟩,⟨Z1191,Z5486,Z1191,Z1191⟩,⟨Z2022,(R (R Z6512 u89 89) u116 116),Z2022,Z2022⟩,⟨(R u122 (R u114 Z2989 114) 122),(R Z7403 u82 82),(R u122 (R u114 Z2989 114) 122),(R u122 (R u114 Z2989 114) 122)⟩⟩,⟨⟨Z546,Z5064,Z546,Z546⟩,⟨(R u96 Z1440 96),Z5744,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u59 59),(R Z6797 u82 82),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7560 u82 82) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z693,Z5208,Z693,Z693⟩,⟨(R u32 Z1581 32),Z5984,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,(R (R Z6982 u89 89) u98 98),Z2340,Z2340⟩,⟨Z3527,(R Z7734 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3863,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5379,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1901,Z6336,Z1901,Z1901⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7209 u82 82) u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z4938,Z404,Z404⟩,⟨(R u32 Z1219 32),Z5547,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R (R Z6552 u98 98) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7490 u82 82) u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z590,Z5083,Z590,Z590⟩,⟨Z1483,Z5778,Z1483,Z1483⟩,⟨Z2237,(R Z6832 u89 89),Z2237,Z2237⟩,⟨Z3390,(R Z7590 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z738,Z5253,Z738,Z738⟩,⟨(R u32 Z1638 32),(R Z6058 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),Z7005,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3616,(R Z7765 u98 98),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7776 u116 116),(R u65 Z25 65)⟩,⟨Z743,Z5261,Z743,Z743⟩,⟨(R u96 Z1645 96),(R Z6080 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z7040,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z275,Z3875,Z275,Z275⟩,⟨(R (R Z1091 u81 81) u117 117),Z5393,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6357 u82 82) u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2754,Z7218,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z443 65),Z4944,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1236 96),Z5561,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6574,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3105,(R (R Z7495 u82 82) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z599,Z5093,Z599,Z599⟩,⟨Z1500,Z5788,Z1500,Z1500⟩,⟨(R u48 Z2249 48),(R (R Z6842 u98 98) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3397,Z7597,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5288,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u2 Z1730 2),Z6175,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2408 48),(R Z7096 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4779,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1143 u82 82) u118 118),Z5433,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6400 u82 82),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7307 u82 82),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z489,Z4974,Z489,Z489⟩,⟨(R (R Z1354 u82 82) u89 89),Z5666,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6636 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3155 u117 117),(R (R Z7515 u82 82) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5145,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5834,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6916,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3449,(R Z7643 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5336,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z6250 u89 89),Z1818,Z1818⟩,⟨(R u48 Z2459 48),(R Z7128 u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z345,Z4875,Z345,Z345⟩,⟨Z1177,Z5467,Z1177,Z1177⟩,⟨Z2007,Z6468,Z2007,Z2007⟩,⟨(R Z2891 u116 116),(R (R Z7356 u98 98) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z522,Z5035,Z522,Z522⟩,⟨(R Z1407 u89 89),Z5716,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u122 Z2178 122),(R Z6738 u98 98),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3236 u59 59),(R Z7535 u82 82),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z665,Z5193,Z665,Z665⟩,⟨(R u96 Z1560 96),Z5872,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R Z6958 u82 82),Z2327,Z2327⟩,⟨Z3500,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3825,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1021,Z5365,Z1021,Z1021⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6306 u89 89),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),(R Z7178 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z375,Z4926,Z375,Z375⟩,⟨Z1197,Z5502,Z1197,Z1197⟩,⟨Z2028,(R Z6534 u98 98),Z2028,Z2028⟩,⟨(R u123 Z3031 123),(R Z7410 u82 82),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z556,Z5069,Z556,Z556⟩,⟨(R u96 Z1451 96),Z5749,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2225 123),(R Z6802 u82 82),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3324,Z7570,Z3324,Z3324⟩⟩,⟨⟨Z714,Z5214,Z714,Z714⟩,⟨(R u96 Z1602 96),Z5996,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,(R (R Z6987 u89 89) u118 118),Z2345,Z2345⟩,⟨Z3536,(R Z7741 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3645,(R Z7783 u116 116),(R u2 (R u1 Z37 1) 2)⟩,⟨Z749,Z5265,Z749,Z749⟩,⟨(R u96 Z1649 96),(R Z6116 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R Z7072 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1099,Z5410,Z1099,Z1099⟩,⟨Z1930,(R (R Z6362 u82 82) u98 98),Z1930,Z1930⟩,⟨Z2795,(R (R Z7238 u89 89) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z459,Z4948,Z459,Z459⟩,⟨(R u96 Z1244 96),Z5586,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R Z6584 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3111 57),(R (R Z7501 u82 82) u89 89),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z607,Z5114,Z607,Z607⟩,⟨Z1507,Z5807,Z1507,Z1507⟩,⟨(R u48 Z2259 48),Z6849,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3428,Z7605,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5304,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6193 u98 98),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z7100,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z328,Z4803,Z328,Z328⟩,⟨(R (R Z1147 u82 82) u118 118),Z5437,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1981,Z6416,Z1981,Z1981⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7312 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z497,Z4992,Z497,Z497⟩,⟨Z1368,Z5686,Z1368,Z1368⟩,⟨Z2136,(R Z6660 u116 116),Z2136,Z2136⟩,⟨Z3167,(R (R Z7521 u82 82) u89 89),Z3167,Z3167⟩⟩,⟨⟨Z646,Z5164,Z646,Z646⟩,⟨(R u32 Z1532 32),Z5852,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z6933,Z2308,Z2308⟩,⟨Z3455,(R Z7648 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z979,Z5344,Z979,Z979⟩,⟨Z1824,Z6264,Z1824,Z1824⟩,⟨(R u48 Z2467 48),(R (R Z7132 u98 98) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z349,Z4904,Z349,Z349⟩,⟨Z1184,Z5473,Z1184,Z1184⟩,⟨Z2015,Z6490,Z2015,Z2015⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7364 u116 116),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5057,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5724,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,(R Z6769 u98 98),Z2193,Z2193⟩,⟨Z3261,(R Z7545 u82 82),Z3261,Z3261⟩⟩,⟨⟨Z669,Z5197,Z669,Z669⟩,⟨(R u32 Z1574 32),(R Z5934 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,(R Z6965 u116 116),Z2332,Z2332⟩,⟨Z3506,(R Z7697 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5369,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1871,(R Z6312 u98 98),Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z7202 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z380,Z4930,Z380,Z380⟩,⟨(R u32 Z1206 32),Z5507,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),(R Z6541 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7424 u98 98),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z561,Z5073,Z561,Z561⟩,⟨(R u96 Z1458 96),Z5757,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2229 123),Z6811,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3335,(R Z7579 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z720,Z5227,Z720,Z720⟩,⟨(R u96 Z1606 96),(R Z6008 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R Z6994 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3564,(R Z7747 u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3653,(R Z7823 u118 118),(R u2 (R u1 Z41 1) 2)⟩,⟨Z765,Z5269,Z765,Z765⟩,⟨(R u96 Z1653 96),(R Z6132 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,(R (R Z7085 u82 82) u98 98),Z2399,Z2399⟩⟩,⟨⟨(R Z295 u66 66),Z3886,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1105,Z5416,Z1105,Z1105⟩,⟨Z1943,(R Z6372 u82 82),Z1943,Z1943⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7249 u98 98),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u2 Z473 2),Z4953,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u57 Z1258 57),Z5611,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u57 Z2086 57),Z6604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3118 57),(R Z7505 u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z616,Z5133,Z616,Z616⟩,⟨(R Z1514 u89 89),Z5812,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2273 112),Z6868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3434,(R Z7612 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z894,Z5309,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6212 u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R Z7107 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z332,Z4809,Z332,Z332⟩,⟨Z1160,Z5442,Z1160,Z1160⟩,⟨Z1991,(R Z6428 u116 116),Z1991,Z1991⟩,⟨Z2852,(R Z7322 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R Z506 u66 66),Z5004,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1377,Z5706,Z1377,Z1377⟩,⟨Z2158,(R Z6686 u118 118),Z2158,Z2158⟩,⟨(R Z3184 u58 58),(R (R (R Z7525 u82 82) u98 98) u116 116),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z651,Z5178,Z651,Z651⟩,⟨(R u96 Z1546 96),Z5864,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R (R Z6948 u82 82) u89 89),Z2313,Z2313⟩,⟨Z3462,Z7659,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z186,Z3800,Z186,Z186⟩,⟨(R (R Z988 u81 81) u115 115),Z5349,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1839,(R Z6274 u118 118),Z1839,Z1839⟩,⟨(R u112 Z2474 112),(R Z7139 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z4911,Z353,Z353⟩,⟨Z1188,Z5480,Z1188,Z1188⟩,⟨Z2019,(R Z6500 u89 89),Z2019,Z2019⟩,⟨(R u122 (R u114 Z2986 114) 122),(R (R Z7400 u82 82) u89 89),(R u122 (R u114 Z2986 114) 122),(R u122 (R u114 Z2986 114) 122)⟩⟩,⟨⟨Z542,Z5061,Z542,Z542⟩,⟨(R u32 Z1430 32),Z5733,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2207,(R Z6794 u82 82),Z2207,Z2207⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7551 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z678,Z5201,Z678,Z678⟩,⟨(R u32 Z1578 32),Z5966,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,(R Z6972 u98 98),Z2337,Z2337⟩,⟨Z3522,(R Z7708 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1042,Z5374,Z1042,Z1042⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6324,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2648,(R Z7206 u82 82),Z2648,Z2648⟩⟩,⟨⟨Z391,Z4935,Z391,Z391⟩,⟨(R u32 Z1215 32),Z5538,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R (R Z6546 u98 98) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7446 u98 98),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z565,Z5078,Z565,Z565⟩,⟨Z1477,Z5765,Z1477,Z1477⟩,⟨Z2233,(R (R Z6829 u89 89) u98 98),Z2233,Z2233⟩,⟨Z3384,(R Z7584 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z735,Z5237,Z735,Z735⟩,⟨(R u32 Z1628 32),(R Z6046 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R Z7000 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3613,(R Z7753 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3663,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z773,Z5275,Z773,Z773⟩,⟨(R u96 Z1657 96),(R Z6148 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z300,Z4767,Z300,Z300⟩,⟨Z1121,Z5427,Z1121,Z1121⟩,⟨Z1959,(R (R Z6380 u82 82) u116 116),Z1959,Z1959⟩,⟨Z2821,(R Z7253 u98 98),Z2821,Z2821⟩⟩,⟨⟨(R u2 Z477 2),Z4967,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1328,Z5652,Z1328,Z1328⟩,⟨Z2110,Z6626,Z2110,Z2110⟩,⟨Z3147,(R Z7511 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z622,Z5141,Z622,Z622⟩,⟨(R Z1518 u89 89),Z5816,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2280 112),Z6892,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3443,(R (R Z7633 u89 89) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z158,Z3739,Z158,Z158⟩,⟨Z936,Z5323,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6238 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2436 112),(R (R Z7118 u89 89) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z336,Z4839,Z336,Z336⟩,⟨Z1167,Z5456,Z1167,Z1167⟩,⟨Z2001,(R Z6454 u98 98),Z2001,Z2001⟩,⟨Z2876,(R (R Z7343 u89 89) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R Z511 u66 66),Z5019,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1403,Z5711,Z1403,Z1403⟩,⟨Z2166,(R Z6717 u82 82),Z2166,Z2166⟩,⟨Z3211,(R Z7531 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z657,Z5186,Z657,Z657⟩,⟨(R u96 Z1556 96),Z5868,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2317,(R Z6952 u82 82),Z2317,Z2317⟩,⟨Z3467,Z7684,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3820,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z992,Z5357,Z992,Z992⟩,⟨Z1851,Z6290,Z1851,Z1851⟩,⟨(R u112 Z2478 112),Z7154,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z365,Z4922,Z365,Z365⟩,⟨Z1192,Z5487,Z1192,Z1192⟩,⟨Z2024,(R (R Z6516 u89 89) u118 118),Z2024,Z2024⟩,⟨(R u122 (R u114 Z2990 114) 122),(R Z7404 u82 82),(R u122 (R u114 Z2990 114) 122),(R u122 (R u114 Z2990 114) 122)⟩⟩,⟨⟨Z547,Z5065,Z547,Z547⟩,⟨(R u96 Z1444 96),Z5745,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,(R Z6798 u82 82),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7563 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z694,Z5209,Z694,Z694⟩,⟨(R u32 Z1582 32),(R Z5986 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,(R Z6983 u89 89),Z2341,Z2341⟩,⟨Z3528,(R (R Z7735 u98 98) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5381,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1906,Z6346,Z1906,Z1906⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7210 u82 82) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z4939,Z405,Z405⟩,⟨(R u32 Z1221 32),Z5548,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R Z6556 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3077 u59 59),(R (R Z7491 u82 82) u98 98),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z591,Z5085,Z591,Z591⟩,⟨Z1484,Z5779,Z1484,Z1484⟩,⟨Z2242,(R (R Z6833 u89 89) u116 116),Z2242,Z2242⟩,⟨Z3392,(R (R Z7591 u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z739,Z5257,Z739,Z739⟩,⟨(R u32 Z1640 32),(R Z6062 u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z7008,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3617,(R Z7770 u116 116),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7777 u118 118),(R u65 Z28 65)⟩,⟨Z744,Z5262,Z744,Z744⟩,⟨(R u96 Z1646 96),(R Z6084 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R Z7043 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R (R Z1093 u81 81) u117 117),Z5394,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1924,(R (R Z6358 u82 82) u89 89),Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),Z7219,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z447 65),Z4945,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1238 96),Z5564,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6576,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3106 57),(R (R Z7496 u82 82) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z600,Z5101,Z600,Z600⟩,⟨Z1501,Z5792,Z1501,Z1501⟩,⟨(R u48 Z2253 48),(R Z6844 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3399,Z7598,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6178 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z7097 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4787,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1144 u82 82) u118 118),Z5434,(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6408 u89 89),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7309 u82 82) u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z491,Z4978,Z491,Z491⟩,⟨Z1360,Z5667,Z1360,Z1360⟩,⟨(R (R Z2133 u97 97) u121 121),Z6640,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7516 u82 82) u89 89) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5146,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5837,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6918 u82 82),Z2295,Z2295⟩,⟨Z3451,(R Z7644 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5337,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,(R Z6252 u89 89),Z1820,Z1820⟩,⟨(R u48 Z2461 48),(R Z7129 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z346,Z4900,Z346,Z346⟩,⟨Z1178,Z5468,Z1178,Z1178⟩,⟨Z2009,(R Z6472 u116 116),Z2009,Z2009⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7358 u98 98),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z531,Z5053,Z531,Z531⟩,⟨Z1413,Z5720,Z1413,Z1413⟩,⟨(R u122 Z2181 122),(R Z6750 u82 82),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u123 Z3248 123),(R Z7538 u82 82),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z666,Z5194,Z666,Z666⟩,⟨(R u96 Z1561 96),Z5883,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,Z6959,Z2329,Z2329⟩,⟨Z3501,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z5366,Z1023,Z1023⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6308 u89 89),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),Z7179,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z4927,Z377,Z377⟩,⟨Z1198,Z5503,Z1198,Z1198⟩,⟨Z2029,(R Z6536 u98 98),Z2029,Z2029⟩,⟨(R u123 Z3032 123),(R Z7413 u98 98),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z557,Z5070,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5750,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,(R Z6805 u82 82),Z2226,Z2226⟩,⟨Z3328,Z7571,Z3328,Z3328⟩⟩,⟨⟨Z715,Z5217,Z715,Z715⟩,⟨(R u96 Z1603 96),Z5998,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,(R Z6991 u89 89),Z2346,Z2346⟩,⟨Z3555,(R (R Z7742 u98 98) u116 116),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3647,Z7793,(R u2 (R u1 Z38 1) 2)⟩,⟨Z761,Z5266,Z761,Z761⟩,⟨(R u96 Z1650 96),(R Z6128 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z7082 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1101,Z5411,Z1101,Z1101⟩,⟨Z1931,(R (R Z6363 u82 82) u98 98),Z1931,Z1931⟩,⟨Z2796,(R Z7241 u89 89),Z2796,Z2796⟩⟩,⟨⟨(R u2 Z470 2),Z4949,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1245 96),Z5597,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z6588,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3112 57),(R (R Z7502 u82 82) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z612,Z5116,Z612,Z612⟩,⟨Z1508,Z5809,Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R Z6863 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3430,(R Z7607 u118 118),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5305,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6194 u98 98),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),(R Z7101 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z329,Z4804,Z329,Z329⟩,⟨Z1148,Z5438,Z1148,Z1148⟩,⟨Z1988,Z6422,Z1988,Z1988⟩,⟨Z2840,(R Z7313 u82 82),Z2840,Z2840⟩⟩,⟨⟨Z498,Z4994,Z498,Z498⟩,⟨Z1371,Z5692,Z1371,Z1371⟩,⟨Z2138,(R Z6670 u116 116),Z2138,Z2138⟩,⟨(R Z3179 u58 58),(R (R Z7522 u82 82) u98 98),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z647,Z5171,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5859,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R Z6936 u98 98),Z2310,Z2310⟩,⟨Z3456,(R Z7651 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z177,Z3764,Z177,Z177⟩,⟨(R (R Z984 u81 81) u115 115),Z5345,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1826,Z6268,Z1826,Z1826⟩,⟨(R u48 Z2471 48),(R Z7133 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z350,Z4905,Z350,Z350⟩,⟨Z1185,Z5477,Z1185,Z1185⟩,⟨Z2016,Z6492,Z2016,Z2016⟩,⟨(R u122 (R u114 Z2983 114) 122),(R Z7365 u118 118),(R u122 (R u114 Z2983 114) 122),(R u122 (R u114 Z2983 114) 122)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5058,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5728,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2198,(R Z6779 u82 82),Z2198,Z2198⟩,⟨Z3264,(R (R Z7546 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z670,Z5198,Z670,Z670⟩,⟨(R u32 Z1575 32),Z5960,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,(R Z6966 u118 118),Z2333,Z2333⟩,⟨Z3517,(R Z7698 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5370,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1873,Z6316,Z1873,Z1873⟩,⟨Z2645,(R Z7203 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z382,Z4932,Z382,Z382⟩,⟨(R u32 Z1209 32),Z5508,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z6542 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R (R Z7434 u89 89) u98 98),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z562,Z5074,Z562,Z562⟩,⟨Z1466,Z5759,Z1466,Z1466⟩,⟨Z2230,(R Z6812 u116 116),Z2230,Z2230⟩,⟨Z3337,(R Z7581 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z721,Z5230,Z721,Z721⟩,⟨(R u96 Z1607 96),(R Z6012 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),(R (R Z6995 u98 98) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3566,(R (R Z7748 u98 98) u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3656,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z768,Z5270,Z768,Z768⟩,⟨(R u96 Z1654 96),Z6136,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R Z7086 u82 82),Z2401,Z2401⟩⟩,⟨⟨(R Z296 u66 66),Z4751,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨Z1948,(R Z6374 u82 82),Z1948,Z1948⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7250 u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u2 Z474 2),Z4956,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5612,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u57 Z2089 57),(R Z6608 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3121,(R (R Z7506 u82 82) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z617,Z5137,Z617,Z617⟩,⟨(R Z1515 u89 89),Z5813,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),(R Z6887 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3436,(R Z7613 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3724,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u2 Z895 2),Z5312,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1796,(R Z6214 u118 118),Z1796,Z1796⟩,⟨(R u112 Z2433 112),(R Z7108 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z333,Z4810,Z333,Z333⟩,⟨Z1161,Z5453,Z1161,Z1161⟩,⟨Z1993,(R Z6432 u118 118),Z1993,Z1993⟩,⟨Z2864,Z7323,Z2864,Z2864⟩⟩,⟨⟨(R Z507 u66 66),Z5007,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1383 u59 59),Z5707,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R Z2159 u58 58),(R Z6688 u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3190 122),(R (R (R Z7526 u82 82) u98 98) u118 118),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z652,Z5183,Z652,Z652⟩,⟨(R u96 Z1547 96),Z5865,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,(R (R Z6949 u82 82) u98 98),Z2314,Z2314⟩,⟨Z3463,Z7660,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z187,Z3810,Z187,Z187⟩,⟨Z989,Z5351,Z989,Z989⟩,⟨Z1840,(R Z6276 u118 118),Z1840,Z1840⟩,⟨(R u112 Z2475 112),Z7144,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z356,Z4913,Z356,Z356⟩,⟨Z1189,Z5483,Z1189,Z1189⟩,⟨Z2020,(R Z6504 u89 89),Z2020,Z2020⟩,⟨(R u122 (R u114 Z2987 114) 122),(R (R Z7401 u82 82) u98 98),(R u122 (R u114 Z2987 114) 122),(R u122 (R u114 Z2987 114) 122)⟩⟩,⟨⟨Z543,Z5062,Z543,Z543⟩,⟨(R u32 Z1431 32),Z5738,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2211,(R (R Z6795 u82 82) u89 89),Z2211,Z2211⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7556 u82 82) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z680,Z5203,Z680,Z680⟩,⟨(R u32 Z1579 32),(R Z5974 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6973,Z2338,Z2338⟩,⟨Z3524,(R Z7729 u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6328 u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7207 u82 82),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z392,Z4936,Z392,Z392⟩,⟨(R u32 Z1216 32),Z5541,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R (R Z6548 u98 98) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R Z7452 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z587,Z5080,Z587,Z587⟩,⟨Z1480,Z5766,Z1480,Z1480⟩,⟨(R u123 Z2234 123),(R Z6830 u89 89),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3385,(R Z7588 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z736,Z5242,Z736,Z736⟩,⟨(R u32 Z1629 32),(R Z6048 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z7002,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3614,(R (R Z7758 u98 98) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z774,Z5284,Z774,Z774⟩,⟨(R u96 Z1658 96),(R Z6152 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z308,Z4769,Z308,Z308⟩,⟨Z1124,Z5430,Z1124,Z1124⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6384 u82 82) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2822,(R Z7256 u98 98),Z2822,Z2822⟩⟩,⟨⟨Z478,Z4968,Z478,Z478⟩,⟨(R Z1333 u58 58),Z5658,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2113,Z6628,Z2113,Z2113⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z628,Z5142,Z628,Z628⟩,⟨Z1519,Z5828,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6897,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3445,(R Z7634 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z159,Z3741,Z159,Z159⟩,⟨Z941,Z5327,Z941,Z941⟩,⟨(R (R Z1814 u97 97) u115 115),Z6242,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2437 112),(R Z7119 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z341,Z4848,Z341,Z341⟩,⟨Z1170,Z5459,Z1170,Z1170⟩,⟨Z2002,(R Z6456 u98 98),Z2002,Z2002⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7353 u98 98),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z512,Z5020,Z512,Z512⟩,⟨(R u123 Z1404 123),Z5712,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u122 Z2168 122),(R Z6721 u98 98),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R Z3233 u59 59),(R Z7532 u82 82),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z658,Z5189,Z658,Z658⟩,⟨(R u96 Z1557 96),Z5869,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,(R (R Z6953 u82 82) u116 116),Z2318,Z2318⟩,⟨Z3489,(R (R Z7688 u89 89) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3821,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z993,Z5358,Z993,Z993⟩,⟨Z1853,Z6292,Z1853,Z1853⟩,⟨(R u112 Z2479 112),(R Z7162 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z366,Z4923,Z366,Z366⟩,⟨Z1193,Z5490,Z1193,Z1193⟩,⟨Z2025,(R Z6520 u89 89),Z2025,Z2025⟩,⟨(R u122 Z2991 122),(R (R Z7405 u82 82) u116 116),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z548,Z5066,Z548,Z548⟩,⟨(R u96 Z1445 96),Z5746,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2218 123),(R Z6799 u82 82),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7567 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z5211,Z695,Z695⟩,⟨(R u96 Z1599 96),(R Z5990 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R Z6984 u89 89),Z2342,Z2342⟩,⟨Z3530,(R (R Z7736 u98 98) u118 118),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5386,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1912,Z6348,Z1912,Z1912⟩,⟨Z2748,(R Z7211 u82 82),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4940,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1229 96),Z5555,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R Z6566 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3078 u58 58),(R Z7492 u82 82),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z593,Z5087,Z593,Z593⟩,⟨Z1485,Z5784,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R Z6839 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3393,(R (R Z7592 u98 98) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z740,Z5258,Z740,Z740⟩,⟨(R u32 Z1642 32),(R Z6063 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R Z7016 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3618,(R Z7771 u118 118),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3642,Z7778,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z747,Z5263,Z747,Z747⟩,⟨(R u96 Z1647 96),Z6098,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R Z7058 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨(R (R Z1094 u81 81) u117 117),Z5395,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1927,(R (R Z6359 u82 82) u89 89),Z1927,Z1927⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7228 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z450 65),Z4946,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1241 96),Z5581,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z6578 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3108,(R Z7497 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z605,Z5104,Z605,Z605⟩,⟨Z1502,Z5794,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R Z6847 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3424,Z7601,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5298,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R Z6180 u82 82),Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z7098,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4800,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1145 u118 118),Z5435,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6410 u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7310 u82 82) u98 98),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z492,Z4981,Z492,Z492⟩,⟨Z1362,Z5671,Z1362,Z1362⟩,⟨(R (R Z2134 u97 97) u121 121),Z6652,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7517 u82 82) u89 89) u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5147,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5849,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,(R Z6922 u98 98),Z2304,Z2304⟩,⟨Z3452,(R Z7645 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z174,Z3761,Z174,Z174⟩,⟨Z967,Z5340,Z967,Z967⟩,⟨Z1821,(R Z6254 u98 98),Z1821,Z1821⟩,⟨(R u48 Z2463 48),(R Z7130 u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z347,Z4902,Z347,Z347⟩,⟨Z1180,Z5469,Z1180,Z1180⟩,⟨Z2010,(R Z6476 u118 118),Z2010,Z2010⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7361 u98 98),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5055,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5721,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2184 u98 98),(R Z6754 u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u123 Z3249 123),(R Z7539 u82 82),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z667,Z5195,Z667,Z667⟩,⟨Z1572,Z5887,Z1572,Z1572⟩,⟨Z2330,(R Z6960 u89 89),Z2330,Z2330⟩,⟨Z3503,(R (R Z7693 u89 89) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1036 u82 82),Z5367,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1869 u116 116),(R Z6310 u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2484 112),(R Z7188 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z378,Z4928,Z378,Z378⟩,⟨Z1199,Z5504,Z1199,Z1199⟩,⟨Z2030,(R Z6538 u98 98),Z2030,Z2030⟩,⟨(R u123 Z3035 123),Z7416,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z559,Z5071,Z559,Z559⟩,⟨(R u96 Z1456 96),Z5751,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2227 123),(R Z6807 u89 89),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3331,(R Z7572 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z717,Z5221,Z717,Z717⟩,⟨(R u96 Z1604 96),Z6002,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,(R Z6992 u98 98),Z2347,Z2347⟩,⟨Z3559,(R (R Z7743 u98 98) u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3649,Z7799,(R u2 (R u1 Z39 1) 2)⟩,⟨Z762,Z5267,Z762,Z762⟩,⟨(R u96 Z1651 96),(R Z6130 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z7083 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1102,Z5413,Z1102,Z1102⟩,⟨Z1932,(R (R Z6364 u82 82) u98 98),Z1932,Z1932⟩,⟨Z2797,(R (R Z7242 u89 89) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z471,Z4950,Z471,Z471⟩,⟨(R u96 Z1247 96),Z5603,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z3115,(R Z7503 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z613,Z5122,Z613,Z613⟩,⟨Z1512,Z5810,Z1512,Z1512⟩,⟨(R u48 Z2261 48),(R Z6864 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3432,Z7608,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5306,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6195 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R Z7102 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z330,Z4807,Z330,Z330⟩,⟨Z1151,Z5439,Z1151,Z1151⟩,⟨Z1989,Z6424,Z1989,Z1989⟩,⟨Z2841,(R Z7316 u82 82),Z2841,Z2841⟩⟩,⟨⟨Z501,Z5001,Z501,Z501⟩,⟨Z1372,Z5697,Z1372,Z1372⟩,⟨Z2141,(R Z6672 u116 116),Z2141,Z2141⟩,⟨(R Z3180 u58 58),(R (R Z7523 u82 82) u98 98),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z648,Z5173,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5862,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,(R Z6946 u82 82),Z2311,Z2311⟩,⟨Z3458,Z7652,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z184,Z3793,Z184,Z184⟩,⟨(R (R Z985 u81 81) u115 115),Z5346,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1828,(R Z6270 u116 116),Z1828,Z1828⟩,⟨(R u112 Z2472 112),(R Z7136 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z351,Z4907,Z351,Z351⟩,⟨Z1186,Z5478,Z1186,Z1186⟩,⟨Z2017,(R (R Z6494 u89 89) u98 98),Z2017,Z2017⟩,⟨(R u122 Z2984 122),Z7369,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z539,Z5059,Z539,Z539⟩,⟨(R u32 Z1425 32),Z5729,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,(R Z6783 u98 98),Z2202,Z2202⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7547 u82 82) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z671,Z5199,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5962,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z6967,Z2335,Z2335⟩,⟨Z3519,(R Z7701 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1040 u116 116),Z5371,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6320,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2646,(R (R Z7204 u82 82) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z383,Z4933,Z383,Z383⟩,⟨(R u32 Z1210 32),Z5534,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6543 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7444 u98 98),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z563,Z5075,Z563,Z563⟩,⟨Z1474,Z5760,Z1474,Z1474⟩,⟨(R u123 Z2231 123),(R Z6818 u89 89),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3339,(R (R Z7582 u89 89) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z723,Z5231,Z723,Z723⟩,⟨(R u96 Z1608 96),Z6014,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),(R (R Z6996 u98 98) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3572,(R (R Z7749 u98 98) u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3658,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z771,Z5272,Z771,Z771⟩,⟨(R u96 Z1655 96),Z6140,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R Z7087 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z298 u66 66),Z4757,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1116,Z5418,Z1116,Z1116⟩,⟨Z1950,(R Z6376 u82 82),Z1950,Z1950⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7251 u98 98) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z4959,Z475,Z475⟩,⟨Z1307,Z5624,Z1307,Z1307⟩,⟨(R u57 Z2095 57),(R Z6612 u118 118),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3124 57),(R (R Z7507 u82 82) u118 118),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z618,Z5138,Z618,Z618⟩,⟨Z1516,Z5814,Z1516,Z1516⟩,⟨(R u112 Z2275 112),Z6888,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3437,Z7614,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3733,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u2 Z900 2),Z5314,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1798,(R Z6216 u118 118),Z1798,Z1798⟩,⟨(R u112 Z2434 112),Z7110,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z334,Z4812,Z334,Z334⟩,⟨Z1162,Z5454,Z1162,Z1162⟩,⟨Z1996,(R Z6450 u89 89),Z1996,Z1996⟩,⟨Z2865,Z7324,Z2865,Z2865⟩⟩,⟨⟨(R Z509 u66 66),Z5013,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u123 Z1395 123),Z5709,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2162 u58 58),Z6698,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3203 122),(R (R Z7527 u82 82) u98 98),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z654,Z5184,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5866,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,(R Z6950 u82 82),Z2315,Z2315⟩,⟨Z3464,Z7669,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3811,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z990,Z5353,Z990,Z990⟩,⟨Z1843,Z6278,Z1843,Z1843⟩,⟨(R u112 Z2476 112),(R Z7152 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z359,Z4916,Z359,Z359⟩,⟨Z1190,Z5484,Z1190,Z1190⟩,⟨Z2021,(R Z6508 u89 89),Z2021,Z2021⟩,⟨(R u122 Z2988 122),(R Z7402 u82 82),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z545,Z5063,Z545,Z545⟩,⟨(R u32 Z1432 32),Z5743,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u59 59),(R (R Z6796 u82 82) u98 98),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7557 u82 82) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z692,Z5205,Z692,Z692⟩,⟨(R u32 Z1580 32),Z5978,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6975,Z2339,Z2339⟩,⟨Z3525,(R Z7733 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3862,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5378,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1899,(R Z6332 u118 118),Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7208 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z4937,Z403,Z403⟩,⟨(R u32 Z1218 32),Z5543,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z6550 u98 98) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7489 u82 82),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z588,Z5082,Z588,Z588⟩,⟨Z1482,Z5771,Z1482,Z1482⟩,⟨(R u123 Z2235 123),(R Z6831 u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3388,(R Z7589 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z737,Z5247,Z737,Z737⟩,⟨(R u32 Z1636 32),Z6056,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),(R Z7003 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3615,(R (R Z7762 u98 98) u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z775,Z5285,Z775,Z775⟩,⟨Z1723,Z6156,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R Z7091 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z309,Z4773,Z309,Z309⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R Z1972 u98 98),(R Z6388 u82 82),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2823,(R Z7259 u116 116),Z2823,Z2823⟩⟩,⟨⟨Z486,Z4969,Z486,Z486⟩,⟨(R u122 Z1349 122),Z5662,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2116,(R Z6630 u116 116),Z2116,Z2116⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7513 u82 82) u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z634,Z5143,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5832,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z6903 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3446,(R Z7636 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨(R (R Z957 u3 3) u17 17),Z5328,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6244,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u48 Z2457 48),(R Z7120 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z343,Z4854,Z343,Z343⟩,⟨Z1173,Z5460,Z1173,Z1173⟩,⟨Z2004,Z6460,Z2004,Z2004⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7354 u98 98),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z518,Z5028,Z518,Z518⟩,⟨(R u123 Z1405 123),Z5713,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2169,Z6724,Z2169,Z2169⟩,⟨(R Z3234 u59 59),(R (R Z7533 u82 82) u116 116),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z659,Z5191,Z659,Z659⟩,⟨(R u96 Z1558 96),Z5870,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,(R (R Z6954 u82 82) u118 118),Z2319,Z2319⟩,⟨Z3495,(R (R Z7689 u89 89) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3823,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z999,Z5362,Z999,Z999⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6294 u82 82),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),(R Z7166 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z372,Z4924,Z372,Z372⟩,⟨Z1195,Z5493,Z1195,Z1195⟩,⟨Z2026,(R Z6530 u89 89),Z2026,Z2026⟩,⟨(R u122 (R u114 Z2992 114) 122),(R (R Z7406 u82 82) u118 118),(R u122 (R u114 Z2992 114) 122),(R u122 (R u114 Z2992 114) 122)⟩⟩,⟨⟨Z550,Z5067,Z550,Z550⟩,⟨(R u96 Z1446 96),Z5747,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,(R (R Z6800 u82 82) u116 116),Z2219,Z2219⟩,⟨Z3320,(R Z7568 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z697,Z5212,Z697,Z697⟩,⟨(R u96 Z1600 96),(R Z5992 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,(R Z6985 u89 89),Z2343,Z2343⟩,⟨Z3531,(R Z7737 u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z1070,Z5388,Z1070,Z1070⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6350 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2749,(R Z7214 u82 82),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z437 65),Z4941,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1232 96),Z5557,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R Z6568 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7493 u82 82),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z594,Z5089,Z594,Z594⟩,⟨Z1486,Z5785,Z1486,Z1486⟩,⟨(R u48 Z2247 48),(R Z6840 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3394,(R Z7593 u98 98),Z3394,Z3394⟩⟩,⟨⟨Z741,Z5259,Z741,Z741⟩,⟨(R u96 Z1643 96),(R Z6064 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z7021,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3619,Z7772,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32435 ok32435)
